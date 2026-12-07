"""Full-covariance tests of the residual DES-Dovekie low-redshift magnitude offset."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from copy import copy
from functools import lru_cache
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.linalg import cholesky, cho_solve, solve_triangular
from scipy.optimize import least_squares, minimize_scalar
from scipy.spatial import cKDTree
from scipy.stats import chi2

import phase14_des_forensics_and_bao_core as prior
p, t = prior.p, prior.t
RESULT = p.ROOT / 'results/phase15_dovekie_smoking_gun.json'
FIGURE = p.ROOT / 'plots/phase15_dovekie_smoking_gun.png'
NAMES = {5:'CSP', 10:'DES', 63:'CfA3S', 64:'CfA3K', 65:'CfA4p2', 66:'CfA4p3', 150:'Foundation'}
C12, C13, C14 = map(Path, ['/tmp/p12d','/tmp/p13d','/tmp/p14d'])
BOUNDS = t.keys_limits('LCDM')[1]
SEED = np.array([p.INITIAL[key] for key in p.NAMES])


HEADERS = {
    'DES': ('4396d427c1a1f064be4f9cb81669d0179bbbbaacca0b009391ab2e0aaccdbfb5',
            '4ee66262f80e43f0586a18f62be2676d00c3f864'),
    'Foundation': ('ea94aec20cc181d8972a5974d8fd01eeb81a00ebaf4ac1e5dd6dc12569799ff1',
                   '57eedbc4779d0fa5abd851efdd5b828cb1ec25d9'),
    'LOWZ': ('ffac027fdab606fe5a0a34cd42abd22d749e70edf62b9e22f777315900aa3e4f',
             '4b7a02a7783cbcba9ffd5bb64e32322f8be964fe'),
}


def attach_observed_positions(rows, sources):
    """Join observed transient positions by release group and exact SNID, retaining HD order."""
    from astropy.io import fits
    for group,(digest,blob_id) in HEADERS.items():
        directory=f'DES-SN5YR_{group}'
        filename=f'{directory}_HEAD.FITS.gz'
        url=f'https://raw.githubusercontent.com/des-science/DES-SN5YR/{prior.REV}/0_DATA/{directory}/{filename}'
        path=C14/filename
        if path.exists():
            content=path.read_bytes()
        else:
            with urlopen(url,timeout=60) as response:
                content=response.read()
        if hashlib.sha256(content).hexdigest()!=digest:
            raise ValueError(f'Incorrect SHA-256 for {filename}')
        if hashlib.sha1(f'blob {len(content)}\0'.encode()+content).hexdigest()!=blob_id:
            raise ValueError(f'Incorrect Git blob for {filename}')
        if not path.exists():
            path.write_bytes(content)
        sources[filename]=dict(url=url,sha256=digest,git_blob=blob_id,commit=prior.REV)
        with fits.open(path) as archive:
            data=archive[1].data
            keys=defaultdict(list)
            for index,snid in enumerate(data['SNID']):
                keys[str(snid).strip()].append(index)
            ra,dec,z=(data[k] for k in ['RA','DEC','REDSHIFT_HELIO'])
            for row in rows:
                if {10:'DES',150:'Foundation'}.get(int(row['IDSURVEY']),'LOWZ')!=group:
                    continue
                indices=keys[row['CID']]
                if len(indices)!=1:
                    raise ValueError(f"Ambiguous or absent header for {row['CID']}")
                i=indices[0]
                if not (0<=ra[i]<360 and -90<=dec[i]<=90 and abs(float(z[i])-float(row['zHEL']))<.000006):
                    raise ValueError(f"Invalid header match for {row['CID']}")
                row.update(RA=float(ra[i]),DEC=float(dec[i]),header=filename,header_row=i,header_zHEL=float(z[i]))


def inputs():
    sources = {}
    core = ['sn_data','sn_cov','bao_mean','bao_cov','primary_chains','lens_data','lens_cov','lens_fid']
    core += [f'{key}{i}' for i in range(1,10) for key in ['window','response']]
    core += [f'growth_{tracer}{suffix}' for tracer in ['LRG','QSO'] for suffix in ['', '_covtot']]
    for cache, manifest, keys in [(C12,p.SOURCES,core), (C13,t.SOURCES,['DES-SN5YR_HD.csv']),
        (C14,prior.SOURCES,['DES-Dovekie_HD.csv','DES-Dovekie_Metadata.csv','STAT+SYS.npz','oldmeta','README.md'])]:
        for key in keys:
            with (cache/key).open('rb') as file:
                actual=hashlib.file_digest(file,'sha256').hexdigest()
            if actual!=manifest[key]['sha256']:raise ValueError(f'Input hash mismatch for {key}')
            sources[key]=manifest[key]
    cats=prior.read_catalogs(C14,C13,C12)
    metadata={prior.row_key(r):r for r in prior.snana(C14/'DES-Dovekie_Metadata.csv')}
    for row in cats['Dovekie']:
        meta=metadata[prior.row_key(row)]
        row.update({k:meta[k] for k in ['x1','c','mB','biasCor_mu']})
    attach_observed_positions(cats['Dovekie'],sources)
    pp=t.TrialSky(C12)
    sky=prior.dovekie(C14,pp)
    pp.ids=np.array([int(r['IDSURVEY']) for r in cats['Pantheon+']])
    return sources,{'Dovekie':sky,'Pantheon+':pp},cats


def subset(sky,mask):
    sub=copy(sky)
    cov=sky.sn_chol@sky.sn_chol.T
    sub.sn_chol=cholesky(cov[np.ix_(mask,mask)],lower=True)
    for key in ['mb','zhel','nz','ids']:
        setattr(sub,key,getattr(sky,key)[mask])
    sub.ones=t.white(sub.sn_chol,np.ones(len(sub.mb)))
    return sub


class Regression:
    """Profile arbitrary linear SN responses and refit the four shared LCDM parameters."""
    def __init__(self,sky):
        self.sky=sky
        self.raw=lru_cache(maxsize=100)(self._raw)

    def _raw(self,params):
        blocks,nuisance,_=t.evaluation(self.sky,'LCDM',np.array(params))
        sn=blocks.pop('SN')-self.sky.ones*nuisance['SN_intercept_mag']
        return sn,np.concatenate(list(blocks.values()))

    def fit(self,columns=None,start=None,uncertainty=True):
        columns={} if columns is None else columns
        names=['intercept',*columns]
        factors=np.column_stack([self.sky.ones,*[t.white(self.sky.sn_chol,np.asarray(c,dtype=float)) for c in columns.values()]])
        q,r=np.linalg.qr(factors,mode='reduced')
        if np.min(np.abs(np.diag(r)))<1e-8:raise ValueError(f'Unidentified columns {names}')
        def residual(x):
            sn,other=self.raw(tuple(x))
            return np.r_[sn-q@(q.T@sn),other]
        opt=least_squares(residual,SEED if start is None else start,bounds=BOUNDS,x_scale='jac',ftol=2e-10,xtol=1e-10)
        sn,other=self.raw(tuple(opt.x))
        beta=solve_triangular(r,-q.T@sn)
        npar=len(opt.x)+len(beta)
        value=float(opt.fun@opt.fun)
        record=dict(chi2=value,AIC=value+2*npar,k=npar,cosmology=opt.x.tolist(),
                    coefficients=dict(zip(names,beta.tolist())),n=len(opt.fun))
        if uncertainty:
            # Joint local Fisher matrix for the cosmology, linear responses and intercept.
            jac=[]
            for i in range(4):
                dx=1e-5*max(abs(opt.x[i]),.02)
                xp=opt.x.copy();xm=opt.x.copy();xp[i]+=dx;xm[i]-=dx
                fp=np.concatenate(self.raw(tuple(xp)));fm=np.concatenate(self.raw(tuple(xm)))
                jac.append((fp-fm)/(2*dx))
            linear=np.vstack([factors,np.zeros((len(other),len(beta)))])
            design=np.column_stack([*jac,linear])
            cov=np.linalg.inv(design.T@design)[4:,4:]
            record.update(coefficient_order=names,covariance=cov.tolist(),se=dict(zip(names,np.sqrt(np.diag(cov)).tolist())))
        return record


def compare(row,reference,df):
    gain=reference['chi2']-row['chi2']
    return dict(gain_chi2=float(gain),extra_df=df,nominal_p=float(chi2.sf(max(gain,0),df)),
                delta_AIC=row['AIC']-reference['AIC'])


def survey_tests(sky):
    model=Regression(sky);is_anchor=sky.ids!=10
    baseline=model.fit();common=model.fit({'anchor':is_anchor},baseline['cosmology'])
    ids=sorted(set(sky.ids)-{10})
    separate=model.fit({NAMES[i]:sky.ids==i for i in ids},common['cosmology'])
    deletions={}
    for i in ids:
        sub=subset(sky,sky.ids!=i);fit=Regression(sub)
        base=fit.fit(start=baseline['cosmology'])
        step=fit.fit({'anchor':sub.ids!=10},common['cosmology'])
        deletions[NAMES[i]]=dict(n_removed=int(sum(sky.ids==i)),fit=step,comparison=compare(step,base,1))
    return dict(counts={NAMES[i]:int(sum(sky.ids==i)) for i in [10,*ids]},
                baseline=baseline,common=common,separate=separate,
                homogeneity=compare(separate,common,len(ids)-1),leave_out=deletions)


def fit_radial_hubble(reg,z,start):
    """Integrate a localized reciprocal-H perturbation along the light path for SN distances."""
    grid=np.linspace(0.,max(z),max(1501,int(max(z)*3000)+1))
    width=.015
    def optimize(center,fast_only=False,free_center=False):
        def residual(theta):
            x=theta[:4];amp=theta[4];zc=theta[5] if free_center else center
            # Baseline E² on the Phase 12 scale-factor grid including radiation and neutrinos.
            e2=p.background('LCDM',x,reg.sky.rad,reg.sky.nu0)[1]
            inv=1/np.sqrt(np.interp(-np.log1p(grid),p.NGRID,e2))
            taper=(1-np.tanh((grid-zc)/width))/(1+np.tanh(zc/width))
            integ=lambda v:np.interp(z,grid,cumulative_trapezoid(v,grid,initial=0))
            frac=integ(taper*inv)/integ(inv)
            delta=5/np.log(10)*np.log1p(np.expm1(amp*np.log(10)/5)*frac)
            sn,ext=reg.raw(tuple(x));sn=sn+t.white(reg.sky.sn_chol,delta)
            ones=reg.sky.ones
            return np.r_[sn-ones*(sn@ones)/(ones@ones),ext]
        seed=[*start,-.005 if fast_only else .025];lower=[*BOUNDS[0],-.4];upper=[*BOUNDS[1],0. if fast_only else .4]
        if free_center:seed+=[center];lower+=[.05];upper+=[.12]
        opt=least_squares(residual,seed,bounds=(lower,upper),x_scale='jac',ftol=1e-10,xtol=1e-10)
        value=float(opt.fun@opt.fun);amp=opt.x[4]
        return dict(chi2=value,AIC=value+2*(len(seed)+1),center=float(opt.x[-1] if free_center else center),
                    local_magnitude=float(amp),local_H_fraction=float(np.expm1(-amp*np.log(10)/5)),
                    cosmology=opt.x[:4].tolist())
    gridfits=[optimize(v) for v in [.05,.065,.085,.10,.12]]
    best=min([optimize(r['center'],free_center=True) for r in gridfits],key=lambda r:r['chi2'])
    restricted=min([optimize(v,True,True) for v in [.05,.085,.12]],key=lambda r:r['chi2'])
    return dict(width=width,fixed_centers=gridfits,free_center=best,local_expansion_faster=restricted,
        scope='Smooth spherically symmetric low-z SN distance template, (1/H)/(1/H_LCDM)=1+[10^(A/5)-1]q(z). q is a tanh taper normalized to one today. Exterior BAO/CMB/growth retain their Phase 14 predictions. A void-like enhanced local expansion requires A<=0. A self-consistent inhomogeneous metric, density and peculiar velocities would require additional assumptions.')


def geographical_overlap(sky,anchor,reg,start):
    z=np.expm1(-sky.nz)
    low=max(min(z[anchor]),min(z[~anchor]));hi=min(max(z[anchor]),max(z[~anchor]))
    sel=(z>=low)&(z<=hi)
    result=dict(redshift_range=[low,hi],counts=[int(sum(anchor&sel)),int(sum(~anchor&sel))])
    if min(result['counts'])>=1:
        sub=subset(sky,sel);local=Regression(sub)
        a=anchor[sel];logz=np.log1p(z[sel]);centered=logz-np.mean(logz)
        null=local.fit({'redshift_slope':centered},start)
        fit=local.fit({'redshift_slope':centered,'anchor':a},start)
        result.update(marginal_strip_fit=fit,comparison=compare(fit,null,1))
    return result


def radial_tests(name,sky):
    reg=Regression(sky);z=np.expm1(-sky.nz)
    # Use the source decimal zHD to make threshold ties reproducible.
    z=np.round(z,8)
    base=reg.fit();start=base['cosmology']
    camera=sky.ids!=10
    set_anchor=np.isin(sky.ids,list(set(NAMES)-{10}))
    hard=reg.fit({'anchor':camera},start)
    pivot=reg.fit({'inner':z<.1},start)
    edges=np.r_[.05,np.unique(z[(z>=.05)&(z<.20)]),.20]
    cuts=np.unique(np.r_[.05,(edges[:-1]+edges[1:])/2,.20,.10])
    fits=[];seen={}
    for cut in cuts:
        inner=z<cut;key=inner.tobytes()
        if key not in seen:
            fit=reg.fit({'inner':inner},start,False)
            seen[key]=len(fits)
            fits.append(dict(z_cut=float(cut),n_inner=int(sum(inner)),chi2=fit['chi2'],step_mag=fit['coefficients']['inner'],
                             equivalent_cut_interval=[float(max(z[inner])),float(min(z[~inner]))]))
    best=min(fits,key=lambda r:r['chi2'])
    bestfit=reg.fit({'inner':z<best['z_cut']},start)
    bestfit.update(cut=best['z_cut'],AIC_counting_cut=bestfit['AIC']+2,
        trials=len(fits),bonferroni_p_upper=min(1.,len(fits)*chi2.sf(base['chi2']-bestfit['chi2'],1)))
    both=reg.fit({'camera':camera,'redshift':z<.10},start)
    overlap=geographical_overlap(sky,camera,reg,start)
    radial=fit_radial_hubble(reg,z,start)
    out=dict(baseline=base,camera_non_DES=hard,redshift_010=pivot,both_at_010=both,
             overlap=overlap,scan=fits,best_scanned_step=bestfit,smooth_Hubble=radial,
             contingency_at_010=dict(anchor_below=int(sum(camera&(z<.10))),anchor_above=int(sum(camera&(z>=.10))),
                                     DES_below=int(sum(~camera&(z<.10))),DES_above=int(sum(~camera&(z>=.10)))))
    if name=='Pantheon+':
        out['same_six_low_z_surveys_vs_remainder']=reg.fit({'anchor':set_anchor},start)
    return out


def split_tests(sky,rows):
    reg=Regression(sky);a=(sky.ids!=10).astype(float);out={}
    for label,col,cut in [('host_mass','HOST_LOGMASS',10),('color','c',0),('stretch','x1',0)]:
        v=np.array([float(r[col]) for r in rows]);assert np.all(v>-90)
        g=(v>=cut).astype(float)
        common=reg.fit({'anchor':a,'group':g})
        fit=reg.fit({'anchor':a,'group':g,'interaction':a*g},common['cosmology'])
        beta=fit['coefficients'];cov=np.array(fit['covariance'])
        out[label]=dict(cut=cut,counts=[[int(sum((a==i)&(g==j))) for j in (0,1)] for i in (0,1)],
            common_with_group=common,interaction_fit=fit,interaction_test=compare(fit,common,1),
            lower_group_step_mag=beta['anchor'],lower_group_se=fit['se']['anchor'],
            upper_group_step_mag=beta['anchor']+beta['interaction'],
            upper_group_se=float(np.sqrt(cov[1,1]+cov[3,3]+2*cov[1,3])))
    return out


def unit(ra,dec):
    ra,dec=np.radians([ra,dec])
    return np.array([np.cos(dec)*np.cos(ra),np.cos(dec)*np.sin(ra),np.sin(dec)])


def position(row):
    for ra,dec,source in [('RA','DEC','transient'),('HOST_RA','HOST_DEC','host')]:
        if ra in row and 0<=float(row[ra])<360 and -90<=float(row[dec])<=90:
            return unit(float(row[ra]),float(row[dec])),source
    return None,None


def cross_identify(cats):
    pp,ds=cats['Pantheon+'],cats['Dovekie']
    byname=defaultdict(list)
    for j,r in enumerate(pp):byname[r['CID'].casefold()].append(j)
    pp_pos=np.array([position(r)[0] for r in pp])
    tree=cKDTree(pp_pos);matches=[];rejected=[];used=set()
    coordinates={}
    for i,row in enumerate(ds):
        pos,source=position(row)
        if pos is not None:coordinates[i]=(pos,source)
        named=byname[row['CID'].casefold()]
        near=[] if pos is None else tree.query_ball_point(pos,2*np.sin(np.radians(2/3600)/2))
        candidates=[]
        for j in sorted(set(named+near)):
            other=pp[j];dz=abs(float(other['zHEL'])-float(row['zHEL']))
            dt=abs(float(other['PKMJD'])-float(row['PKMJD']))
            sep=None if pos is None else float(np.degrees(2*np.arcsin(min(1,np.linalg.norm(pos-pp_pos[j])/2)))*3600)
            same_name=j in named
            # A host centroid can differ from the transient position. Rounded sky positions in
            # Pantheon+ allow a few arcsec even for the same source.
            if dz>.001 or dt>(7 if same_name else 2) or (same_name and sep is not None and sep>15):
                rejected.append(dict(CID=row['CID'],Pantheon_CID=other['CID'],same_CID=same_name,dz=dz,dt_days=dt,arcsec=sep))
                continue
            same_survey=row['IDSURVEY']==other['IDSURVEY']
            key=(not same_name,not same_survey,dt,dz,j)
            candidates.append((key,j,dict(same_CID=same_name,same_survey=same_survey,delta_zHEL=dz,
                        delta_peak_days=dt,arcsec=sep,position_kind=source)))
        if not candidates:continue
        # Distinct names that match by sky alone would be ambiguous; flag and omit.
        if not any(c[2]['same_CID'] for c in candidates) and len({pp[c[1]]['CID'].casefold() for c in candidates})>1:
            rejected.append(dict(CID=row['CID'],reason='multiple position/date matches'));continue
        _,j,evidence=min(candidates)
        if j in used:raise ValueError(f'Duplicate Pantheon+ observation {j}')
        used.add(j)
        if pos is None:coordinates[i]=(pp_pos[j],'Pantheon+ same-event position')
        matches.append(dict(i=i,j=j,CID=row['CID'],Pantheon_CID=pp[j]['CID'],survey=int(row['IDSURVEY']),
                            Pantheon_survey=int(pp[j]['IDSURVEY']),**evidence))
    return matches,rejected,coordinates


def sky_candidate_audit(cats,matches):
    """List every geometric candidate before applying identity and redshift tests."""
    pp=cats['Pantheon+'];ds=cats['Dovekie']
    pp_unit=np.array([position(r)[0] for r in pp])
    tree=cKDTree(pp_unit)
    selected={(r['i'],r['j']) for r in matches}
    selected_events={i for i,_ in selected}
    candidates=[];discrepant=[]
    for i,d in enumerate(ds):
        point=position(d)[0]
        for j in sorted(tree.query_ball_point(point,2*np.sin(np.radians(2/3600)/2))):
            other=pp[j]
            sep=float(np.degrees(2*np.arcsin(np.linalg.norm(point-pp_unit[j])/2))*3600)
            z_difference=abs(float(d['zHEL'])-float(other['zHEL']))
            dt=abs(float(d['PKMJD'])-float(other['PKMJD']))
            same=d['CID'].casefold()==other['CID'].casefold()
            row=dict(i=i,j=j,CID=d['CID'],Pantheon_CID=other['CID'],arcsec=sep,
                     delta_peak_days=dt,delta_zHEL=z_difference,same_CID=same,
                     same_survey=d['IDSURVEY']==other['IDSURVEY'],position_kind='transient',
                     survey=int(d['IDSURVEY']),Pantheon_survey=int(other['IDSURVEY']))
            candidates.append(dict(**row,selected_for_distance_comparison=(i,j) in selected))
            if same and dt<=2 and z_difference>.001 and i not in selected_events:
                discrepant.append(row)
    return candidates,discrepant


def standardized_components(rows,release):
    # Recover coefficients to rounding precision from the archived columns themselves.
    col=lambda name:np.array([float(r[name]) for r in rows])
    des=release=='Dovekie'
    peak=col('mB');stretch=col('x1');color=col('c')
    host=(col('HOST_LOGMASS')>=10).astype(float)
    bias=col('biasCor_mu' if des else 'biasCor_m_b')
    target=col('MU' if des else 'MU_SH0ES')
    design=np.column_stack([np.ones(len(rows)),stretch,color,host])
    def solve(bias_sign):
        coef=np.linalg.lstsq(design,target-peak-bias_sign*bias,rcond=None)[0]
        return coef,target-peak-design@coef-bias_sign*bias
    coef,residual=solve(-1)
    rms=lambda v:float(np.sqrt(np.mean(v**2)))
    details=dict(intercept=coef[0],stretch_slope=coef[1],color_slope=coef[2],mass_step=coef[3],
                 rms_mag=rms(residual),opposite_bias_sign_rms_mag=rms(solve(1)[1]))
    components=dict(peak_magnitude=peak,stretch_standardization=coef[1]*stretch,
                    color_standardization=coef[2]*color,host_step=coef[3]*host,
                    subtracted_catalog_bias=-bias,remaining_and_intercept=target-peak-coef[1]*stretch-coef[2]*color-coef[3]*host+bias)
    return details,components


def paired_analysis(skies,cats,matches):
    ds,pp=skies['Dovekie'],skies['Pantheon+']
    ref=np.array([.142,.68,.0224,.81])
    # Only differences in the model distance between each pair enter the paired contrast.
    p0=pp.predictions('LCDM',ref)[2];d0=ds.predictions('LCDM',ref)[2]
    covariance=lambda s:s.sn_chol@s.sn_chol.T
    covd,covp=covariance(ds),covariance(pp)
    details_D,stage_D=standardized_components(cats['Dovekie'],'Dovekie')
    details_P,stage_P=standardized_components(cats['Pantheon+'],'Pantheon+')
    rows=[]
    for match in matches:
        i,j=match['i'],match['j']
        a,b=cats['Dovekie'][i],cats['Pantheon+'][j]
        raw=float(a['MU'])-float(b['MU_SH0ES'])
        rows.append(dict(**match,z_D=float(a['zHD']),z_P=float(b['zHD']),
                         delta_mu_mag=raw,delta_standardized_mag=raw-(d0[i]-p0[j])))
    def analyze(selected):
        i=np.array([r['i'] for r in selected]);j=np.array([r['j'] for r in selected])
        low=np.array([r['z_D']<.1 for r in selected])
        if not any(low) or all(low):raise ValueError('Missing paired comparison group')
        delta=np.array([r['delta_standardized_mag'] for r in selected])
        raw=np.array([r['delta_mu_mag'] for r in selected])
        cd=covd[np.ix_(i,i)];cp=covp[np.ix_(j,j)]
        group=np.column_stack([np.ones(len(i)),low])
        def weights(share):
            effective=cd/share+cp/(1.-share)
            ch=cholesky(effective,lower=True)
            return prior.design_fit(ch,low,delta)[1]
        def variance(w):
            return (np.sqrt(w@cd@w)+np.sqrt(w@cp@w))**2
        opt=minimize_scalar(lambda s:variance(weights(s)),bounds=(.001,.999),method='bounded')
        uniform=low/sum(low)-(~low)/sum(~low)
        def describe(w):
            sd=np.sqrt(w@cd@w);sp=np.sqrt(w@cp@w)
            assert np.allclose(w@group,[0,1],atol=1e-9)
            parts={k:float(w@(stage_D[k][i]-stage_P[k][j])) for k in stage_D}
            assert abs(sum(parts.values())-w@raw)<1e-10
            return dict(standardization_decomposition_mag=parts,
                        raw_minus_bias_contribution_mag=float(w@raw-parts['subtracted_catalog_bias']),
                        contrast_raw_mag=float(w@raw),contrast_z_adjusted_mag=float(w@delta),
                        sd_D=sd,sd_P=sp,sd_possible_range=[abs(sd-sp),sd+sp],
                        worst_case_abs_z=abs(w@delta)/(sd+sp),
                        D_matched_residual_contrast_mag=float(w@(ds.mb[i]-d0[i])),
                        P_matched_residual_contrast_mag=float(w@(pp.mb[j]-p0[j])))
        return dict(n_low=int(sum(low)),n_high=int(sum(~low)),
                    raw_means_low_high=[float(raw[low].mean()),float(raw[~low].mean())],
                    raw_medians_low_high=[float(np.median(raw[low])),float(np.median(raw[~low]))],
                    equal_weight=describe(uniform),minimax_weight=describe(weights(opt.x)),
                    minimax_covariance_share=float(opt.x))
    return dict(considered_rows=rows,all=analyze(rows),
        standardization_replay=dict(Dovekie=details_D,Pantheon_plus=details_P,
            method='For each release regress the published distances plus the archived bias correction minus peak magnitude on an intercept, x1, c and the host-mass indicator. Dovekie documents the subtraction sign. Both catalog distance equations reproduce to rounding precision. Multiplying the difference in each term by identical matched-event contrast weights gives an additive accounting. The bias columns are outputs of survey-specific standardization/selection models and can contain different physics and calibration ingredients. Equalizing them is a bookkeeping counterfactual; physical changes to these models would require retraining and regenerating the covariance.'),
        strict_same_name_and_survey=analyze([r for r in rows if r['same_CID'] and r['same_survey']]),
        method='One row per event, exact CID or unambiguous close coordinates plus peak date and redshift. Prefer matching survey and smallest epoch difference. D minus P; report low minus high so arbitrary magnitude offsets cancel. Common cosmology corrects small differences in fitted redshifts. The cross-release covariance is unpublished. For any fixed contrast, its SD lies between |sd_D-sd_P| and sd_D+sd_P. Minimax weights minimize the upper variance using only the two marginal covariances and an intercept constraint. Paired differences isolate catalog-dependent shifts; a common physical distance effect cancels, and may coexist with those shifts.')


def matched_bias_swap(skies,cats,matches):
    """Change only the published bias column on the same events and with the same covariance."""
    result={}
    for name,index,other_index,bcol,other_col in [('Dovekie','i','j','biasCor_mu','biasCor_m_b'),
            ('Pantheon+','j','i','biasCor_m_b','biasCor_mu')]:
        other='Pantheon+' if name=='Dovekie' else 'Dovekie'
        matched=sorted(matches,key=lambda r:r[index])
        idx=[r[index] for r in matched]
        sub=subset(skies[name],np.isin(np.arange(len(cats[name])),idx))
        low=np.array([float(cats['Dovekie'][r['i']]['zHD'])<.1 for r in matched])
        own=np.array([float(cats[name][r[index]][bcol]) for r in matched])
        replace=np.array([float(cats[other][r[other_index]][other_col]) for r in matched])
        fits={}
        for variant,shift in [('published',np.zeros_like(own)),('swapped_bias_column',own-replace)]:
            mod=copy(sub);mod.mb=sub.mb+shift
            reg=Regression(mod);null=reg.fit()
            step=reg.fit({'inner':low},null['cosmology'])
            fits[variant]=dict(step=step,baseline=null,comparison=compare(step,null,1))
        result[name]=fits
    return dict(fits=result,scope='Same matched events in each fit with cuts defined by Dovekie redshift. Replace only the subtracted bias column, hold weights and all other published corrections fixed, then refit LCDM, the intercept and the step. Diagnostic sensitivity for the common sample; neither swapped catalog is a self-consistent recalibration.')


def dipole_analysis(sky,rows,coordinates):
    z=np.array([float(r['zHD']) for r in rows]);want=z<.10
    idx=np.array([i for i in np.flatnonzero(want) if i in coordinates])
    mask=np.isin(np.arange(len(z)),idx)
    sub=subset(sky,mask);reg=Regression(sub)
    nvec=np.array([coordinates[i][0] for i in idx])
    xyz=dict(zip(['X','Y','Z'],nvec.T))
    result={}
    for name,terms in [('monopole',{}),('survey_and_z',{'log1pz':np.log1p(z[idx])-np.mean(np.log1p(z[idx])),
                **{f'survey_{s}':sub.ids==s for s in np.unique(sub.ids)[1:]}})]:
        null=reg.fit(terms)
        fit=reg.fit({**terms,**xyz},null['cosmology'])
        axis=np.array([fit['coefficients'][k] for k in xyz]);amp=np.linalg.norm(axis)
        ra=np.degrees(np.arctan2(axis[1],axis[0]))%360
        dec=np.degrees(np.arcsin(axis[2]/amp))
        result[name]=dict(fit=fit,baseline=null,amplitude_mag=amp,RA_deg=ra,Dec_deg=dec,
                          test=compare(fit,null,3))
    return dict(n=int(sum(mask)),total_low_z=int(sum(want)),
                missing=[rows[i]['CID'] for i in np.flatnonzero(want&~mask)],
                coordinate_sources=dict(Counter(coordinates[i][1] for i in idx)),
                results=result,method='Marginal covariance of zHD<0.1 rows with sky positions. Constant magnitude dipole d dot n, equatorial sky, direction towards fainter residuals. Joint three-component null with nominal 3-dof p, conditional on Gaussian covariance. Also refit survey intercepts and a redshift slope. Direction is poorly determined at low significance; this observable is not a velocity in km/s.')


def missing_direction_bound(sky,rows,coordinates):
    """Profile an outer bound on the dipole gain over all missing unit directions."""
    mask=np.array([float(r['zHD'])<.1 for r in rows]);idx=np.flatnonzero(mask)
    known=np.array([i in coordinates for i in idx])
    if known.all():return None
    full=subset(sky,mask);observed=subset(full,known)
    u=np.zeros((len(idx),3))
    for j,i in enumerate(idx):
        if known[j]:u[j]=coordinates[i][0]
    def fit_box(sample,design,lo,hi):
        factors=t.white(sample.sn_chol,design)
        reg=Regression(sample)
        def fun(x):
            sn,other=reg.raw(tuple(x[:4]))
            return np.r_[sn+factors@x[4:],other]
        x=np.r_[SEED,np.clip(np.zeros(len(lo)),lo,hi)]
        opt=least_squares(fun,x,bounds=(np.r_[BOUNDS[0],lo],np.r_[BOUNDS[1],hi]),
                          x_scale='jac',ftol=1e-11,xtol=1e-11)
        return float(opt.fun@opt.fun)
    # If ||d||<=A each missing row can shift by at most A. Above A, at least
    # one Cartesian component has magnitude >= A/sqrt(3); drop all missing rows.
    bound=.075
    missing=np.eye(len(idx))[:,~known]
    av=np.column_stack([np.ones(len(idx)),u,missing])
    lo=np.r_[np.full(4,-np.inf),np.full(missing.shape[1],-bound)]
    small=fit_box(full,av,lo,-lo)
    tails=[]
    for j in range(3):
        for sign in (-1,1):
            lo=np.full(4,-np.inf);hi=-lo
            if sign==1:lo[j+1]=bound/np.sqrt(3)
            else:hi[j+1]=-bound/np.sqrt(3)
            tails.append(fit_box(observed,av[known,:4],lo,hi))
    base=Regression(full).fit()['chi2'];gain=base-min(small,*tails)
    return dict(split_amplitude_mag=bound,small_relaxed_chi2=small,large_component_relaxed_chi2=tails,
                full_null_chi2=base,upper_profile_gain=gain,lower_nominal_p=chi2.sf(max(0,gain),3),
                method='For amplitude <= A, allow independent offsets up to A on missing rows and arbitrary measured-row dipole. For amplitude > A, one signed Cartesian component exceeds A/sqrt(3); profile each of the six half-spaces with the missing rows discarded. Every possible sky assignment lies in the union. The minimum numerical profile over these relaxed models bounds the full-sample chi-square from below.')


def identity_and_dipoles(skies,cats):
    matches,rejected,coords=cross_identify(cats)
    paired=paired_analysis(skies,cats,matches)
    paired['rejects']=rejected
    candidates,discrepant=sky_candidate_audit(cats,matches)
    extended=matches+discrepant
    assert len({r['i'] for r in extended})==len({r['j'] for r in extended})==len(extended)
    paired['including_redshift_discrepant_objects']=dict(n=len(extended),extra=discrepant,
        sensitivity=paired_analysis(skies,cats,extended)['all'],
        method='Include additional same-CID objects with separation <=2 arcsec and peak dates within 2 days even when the two heliocentric redshifts disagree. The main distance comparison retains the pre-specified redshift cut.')
    paired['matched_bias_swap']=matched_bias_swap(skies,cats,matches)
    maps={'Dovekie':coords,'Pantheon+':{i:position(r) for i,r in enumerate(cats['Pantheon+'])}}
    dipoles={n:dipole_analysis(sky,cats[n],maps[n]) for n,sky in skies.items()}
    # Cross-check the two directions on identical explosions and on the same redshift window.
    pp=cats['Pantheon+']; ds=cats['Dovekie']
    for name,col in [('Pantheon+','j'),('Dovekie','i')]:
        ids={r[col] for r in matches if max(float(pp[r['j']]['zHD']),float(ds[r['i']]['zHD']))<.1}
        mask=np.isin(np.arange(len(cats[name])),list(ids))
        small_sky=subset(skies[name],mask)
        rr=[cats[name][i] for i in np.flatnonzero(mask)]
        cc={j:maps[name][i] for j,i in enumerate(np.flatnonzero(mask))}
        dipoles[name]['identical_low_z_objects']=dipole_analysis(small_sky,rr,cc)
    lower=min(float(r['zHD']) for r in ds)
    mask=np.array([lower<=float(r['zHD'])<.1 for r in pp])
    rr=[pp[i] for i in np.flatnonzero(mask)]
    dipoles['Pantheon+']['DES_redshift_window']=dipole_analysis(subset(skies['Pantheon+'],mask),rr,{j:position(r) for j,r in enumerate(rr)})
    # Reconstruct the earlier available-coordinate analysis on its original inputs.
    old_rows=[{k:v for k,v in row.items() if k not in ('RA','DEC')} for row in ds]
    old_pairs,_,old_coords=cross_identify({**cats,'Dovekie':old_rows})
    old=dipole_analysis(skies['Dovekie'],ds,old_coords)
    old['bounded_unknown_directions']=missing_direction_bound(skies['Dovekie'],ds,old_coords)
    dipoles['Dovekie']['previous_coordinate_subset']=old
    old_ids={(r['i'],r['j']) for r in old_pairs}
    new_ids={(r['i'],r['j']) for r in matches}
    paired['position_audit']=dict(coverage=len(coords),n_D=len(ds),n_P=len(pp),new_pairs=sorted(new_ids-old_ids),
        lost_pairs=sorted(old_ids-new_ids),matched=len(new_ids),unmatched_D=len(ds)-len(new_ids),
        all_geometric_candidates=candidates,n_D_within_two_arcsec=len({r['i'] for r in candidates}),
        n_pairs_within_two_arcsec=len(candidates),
        lookup='All released Dovekie transient positions tested against all Pantheon+ rows above zHD=0.01. Exact CID candidates require <=15 arcsec, <=7 days and |delta zHEL|<=0.001. Positional alias candidates require <=2 arcsec, <=2 days and the same redshift tolerance. Coordinates in equatorial degrees. FITS header_row is zero-based in HDU 1.',
        coordinates=[dict(CID=r['CID'],survey=int(r['IDSURVEY']),RA_deg=r['RA'],Dec_deg=r['DEC'],
                    header=r['header'],header_row=r['header_row'],header_zHEL=r['header_zHEL']) for r in ds])
    return paired,dipoles


def collect():
    sources,skies,cats=inputs()
    survey=survey_tests(skies['Dovekie'])
    radial={name:radial_tests(name,sky) for name,sky in skies.items()}
    pairs,dipoles=identity_and_dipoles(skies,cats)
    split=split_tests(skies['Dovekie'],cats['Dovekie'])
    return dict(schema='phase15.2',sources=sources,subsurveys=survey,
                radial=radial,paired=pairs,host_lightcurve_interactions=split,dipoles=dipoles,
                assumptions=dict(data='Official release inputs only, SHA-256 checked before reading. Source Hubble diagram order determines the covariance order. Dovekie inverse total covariance includes statistical noise. Pantheon+ uses its full STAT+SYS covariance and zHD>0.01.',
                    likelihood='Flat LCDM with a free SN intercept, four cosmological parameters refitted at each comparison, and identical Phase 14 BAO, compressed CMB, lensing and growth blocks. Cross-block covariance fixed to zero. All deletions and low-z subsets use their marginal covariance. Reported linear coefficient errors use the joint local Fisher matrix.',
                    scan='Each distinct membership in [0.05,0.20] is profiled. A fitted breakpoint is counted as a second parameter for nominal AIC; breakpoint selection is nonregular under the zero-amplitude null. Bonferroni gives a conservative family-wise p upper bound. Smooth Hubble taper center in [0.05,0.12], fixed width 0.015. Restricted fits at zero amplitude have an unidentified center.',
                    survey='The literal non-DES label in Pantheon+ includes high-redshift surveys. The six Dovekie anchor-survey IDs are also tested separately in Pantheon+. All host/color/stretch splits include a group main effect plus anchor-by-group interaction; the reported p-values are individual unadjusted tests.',
                    equality='Homogeneity test compares a shared offset to six independently fitted offsets. Small survey counts limit its power. Effect sizes on matched catalogs cannot by themselves identify the responsible pipeline, or exclude a physical component common to both.'))


def plot(data):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.ticker import MaxNLocator
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False})
    fig,axes=plt.subplots(2,2,figsize=(11.6,8.3))
    fig.subplots_adjust(left=.13,right=.97,bottom=.11,top=.86,hspace=.52,wspace=.37)
    ink='#17354b';teal='#0a7778';rust='#ad513c';gray='#677b87'
    fig.text(.055,.956,'Where does the nearby supernova offset come from?',fontsize=21,color=ink,weight='bold')
    fig.text(.055,.912,'Survey offsets, redshift profiles, repeated explosions and sky direction',fontsize=12,color=gray)
    a,b,c,d=axes.ravel()
    for ax,title in zip(axes.ravel(),['Six independent nearby survey offsets','Fit gain as the redshift cut moves',
                                      'Two catalogs observing the same explosions','Low-redshift sky dipole']):
        ax.set_title(title,loc='left',fontsize=13,pad=10,weight='bold',color=ink)
    s=data['subsurveys'];r=s['separate'];common=s['common']
    a.axvspan(1e3*(common['coefficients']['anchor']-common['se']['anchor']),
              1e3*(common['coefficients']['anchor']+common['se']['anchor']),alpha=.12,color=teal)
    a.axvline(1e3*common['coefficients']['anchor'],color=teal,ls='--',lw=1)
    names=list(r['coefficients'])[1:]
    for i,n in enumerate(names):
        a.errorbar(r['coefficients'][n]*1e3,i,xerr=r['se'][n]*1e3,fmt='o',color=ink,capsize=3)
    a.set(yticks=range(len(names)),yticklabels=[f"{n}  ({s['counts'][n]})" for n in names],
          xlabel='Offset relative to DES (mmag), local 1σ errors')
    a.axvline(0,color=gray,lw=.7);a.invert_yaxis()
    for n,col in [('Dovekie',teal),('Pantheon+',rust)]:
        q=data['radial'][n];null=q['baseline']['chi2'];series=q['scan']
        b.step([x['z_cut'] for x in series],[null-x['chi2'] for x in series],where='mid',c=col,label=n,lw=1.6)
        b.axhline(null-q['camera_non_DES']['chi2'],c=col,ls='--',lw=1)
    b.set(xlabel='Boundary redshift',ylabel='χ² gain over flat ΛCDM',xlim=(.05,.20),ylim=(0,None))
    b.legend(frameon=False,fontsize=9,loc='upper right')
    b.text(.98,.04,'Dashed lines: DES vs other surveys',ha='right',transform=b.transAxes,color=gray,fontsize=8)
    matched=data['paired']['all'];paired=matched['equal_weight']
    parts=paired['standardization_decomposition_mag']
    peak=parts['peak_magnitude'];bias=parts['subtracted_catalog_bias'];observed=paired['contrast_raw_mag']
    values=np.array([observed,bias,peak,observed-peak-bias])*1000
    c.barh(range(4),values,color=[ink,teal,rust,gray],height=.46)
    for i,value in enumerate(values):
        c.text(value+(1 if value>=0 else -1),i,f'{value:+.1f}',ha='left' if value>=0 else 'right',
               va='center',color=ink,fontsize=9)
    c.set(yticks=range(4),yticklabels=['Observed','Bias correction','Peak magnitude','Other terms'],
          xlabel='Low-z minus high-z catalog difference (mmag)',xlim=(-11,52),ylim=(3.8,-.8))
    c.axvline(0,c=gray,lw=.8)
    c.text(.98,.03,f"{matched['n_low']} nearby and {matched['n_high']} distant shared events",
           ha='right',transform=c.transAxes,color=gray,fontsize=8)
    for i,n in enumerate(['Dovekie','Pantheon+']):
        m=data['dipoles'][n];q=m['results']['monopole']
        d.scatter(q['test']['gain_chi2'],i,color=teal if i==0 else rust,s=52)
        paired=m['identical_low_z_objects']['results']['monopole']['test']['gain_chi2']
        d.scatter(paired,i,edgecolors=teal if i==0 else rust,facecolors='none',s=54)
    d.axvline(chi2.ppf(.95,3),lw=1,ls='--',color=gray)
    d.set(yticks=[0,1],yticklabels=['Dovekie','Pantheon+'],ylim=(-.7,1.8),xlim=(0,None),xlabel='χ² gain for three dipole components')
    d.text(.03,.90,'Filled: full low-z sample   Open: matched events',transform=d.transAxes,color=gray,fontsize=8)
    d.text(.03,.06,'Dashed line: nominal 95% threshold',transform=d.transAxes,color=gray,fontsize=8)
    d.xaxis.set_major_locator(MaxNLocator(integer=True))
    fig.text(.055,.025,'Each fit uses the released within-catalog covariance. The cross-catalog covariance of the shared explosions is unavailable.',fontsize=9,color=gray)
    fig.savefig(FIGURE,dpi=190,bbox_inches='tight',facecolor='white')
    plt.close(fig)


def equivalent(actual,expected,where='result'):
    if isinstance(expected,dict):
        if set(actual)!=set(expected):raise AssertionError(where)
        for k,v in expected.items():equivalent(actual[k],v,where+'/'+k)
    elif isinstance(expected,list):
        if len(expected)!=len(actual):raise AssertionError(where)
        for i,(a,b) in enumerate(zip(actual,expected)):equivalent(a,b,where+f'/{i}')
    elif isinstance(expected,(float,np.floating)):
        if not np.isclose(actual,expected,rtol=2e-5,atol=3e-6):raise AssertionError((where,actual,expected))
    elif actual!=expected:raise AssertionError((where,actual,expected))


def verify(data):
    equivalent(data,collect())
    prev=json.loads(prior.RESULT.read_text())
    null=data['subsurveys']['baseline']
    common=data['subsurveys']['common']
    assert abs(common['chi2']-prev['fits']['Dovekie'][t.STEP]['chi2'])<3e-6
    assert abs(null['chi2']-prev['fits']['Dovekie']['LCDM']['chi2'])<3e-6
    assert data['subsurveys']['homogeneity']['extra_df']==5
    sources,skies,cats=inputs()
    # Independent replay of nuisance normal equations directly with the published packed precision.
    sky=skies['Dovekie'];fit=data['subsurveys']['separate'];x=np.array(fit['cosmology'])
    y=sky.mb-sky.predictions('LCDM',x)[2]
    with np.load(C14/'STAT+SYS.npz') as arr:
        count=len(y);P=np.empty((count,count));upper=np.triu_indices(count)
        P[upper]=arr['cov'];P[upper[::-1]]=arr['cov']
    X=np.column_stack([np.ones(count),*[sky.ids==i for i in sorted(NAMES) if i!=10]])
    beta=np.linalg.solve(X.T@P@X,X.T@P@y)
    est=np.array([fit['coefficients'][k] for k in fit['coefficient_order']])
    np.testing.assert_allclose(beta,est,rtol=2e-7,atol=2e-8)
    for name in skies:
        q=data['radial'][name];assert q['best_scanned_step']['chi2']<=q['redshift_010']['chi2']+1e-6
        assert q['smooth_Hubble']['local_expansion_faster']['local_H_fraction']>=-1e-12
        pos=data['dipoles'][name]
        for r in pos['results'].values():
            assert abs(r['test']['nominal_p']-chi2.sf(r['test']['gain_chi2'],3))<1e-7
            assert 0<=r['RA_deg']<360 and -90<=r['Dec_deg']<=90
    full=data['dipoles']['Dovekie']
    assert full['n']==full['total_low_z']==201 and not full['missing']
    assert full['coordinate_sources']=={'transient':201}
    old=full['previous_coordinate_subset']
    assert full['results']['monopole']['test']['gain_chi2']<=old['bounded_unknown_directions']['upper_profile_gain']+1e-5
    sky_low=subset(sky,np.array([float(r['zHD'])<.1 for r in cats['Dovekie']]))
    rows_low=[r for r in cats['Dovekie'] if float(r['zHD'])<.1]
    record=full['results']['monopole']['fit']
    design=np.column_stack([np.ones(201),np.array([unit(r['RA'],r['DEC']) for r in rows_low])])
    response=sky_low.mb-sky_low.predictions('LCDM',np.array(record['cosmology']))[2]
    weighted_design=cho_solve((sky_low.sn_chol,True),design)
    coefficient=np.linalg.solve(design.T@weighted_design,weighted_design.T@response)
    np.testing.assert_allclose(coefficient,list(record['coefficients'].values()),atol=2e-8)
    audit=data['paired']['position_audit']
    # Independent all-pairs haversine calculation on the two published position tables.
    def radians(rows):
        return np.radians(np.array([[float(r['RA']),float(r['DEC'])] for r in rows])).T
    dra,ddec=radians(cats['Dovekie']);pra,pdec=radians(cats['Pantheon+'])
    circle=np.sin((ddec[:,None]-pdec)/2)**2+np.cos(ddec[:,None])*np.cos(pdec)*np.sin((dra[:,None]-pra)/2)**2
    pair_ids=set(zip(*np.where(circle<=np.sin(np.radians(2/3600)/2)**2)))
    assert pair_ids=={(r['i'],r['j']) for r in audit['all_geometric_candidates']}
    positional=data['paired']['including_redshift_discrepant_objects']
    assert positional['n']==len(data['paired']['considered_rows'])+len(positional['extra'])
    assert positional['n']==audit['n_D_within_two_arcsec']
    assert data['paired']['position_audit']['coverage']==len(cats['Dovekie'])==1820
    rows=data['paired']['considered_rows']
    assert all(r['position_kind']=='transient' and r['arcsec'] is not None for r in rows)
    for release in ['Dovekie','Pantheon_plus']:
        replay=data['paired']['standardization_replay'][release]
        assert replay['rms_mag']<.0003 and replay['opposite_bias_sign_rms_mag']>.05
    assert len(set(r['i'] for r in rows))==len(set(r['j'] for r in rows))==len(rows)
    assert data['paired']['all']['minimax_weight']['sd_possible_range'][1]<=data['paired']['all']['equal_weight']['sd_possible_range'][1]
    assert FIGURE.read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    print(f"Verified {len(sources)} pinned inputs, {len(rows)} unique pairs, both full redshift scans, survey, host, radial and dipole profiles, and packed-precision normal equations.",flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build',action='store_true')
    parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    if args.build:
        data=collect()
        plot(data)
        RESULT.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    if args.verify or not args.build:verify(json.loads(RESULT.read_text()))


if __name__=='__main__':
    main()
