"""Reproduce the DES recalibration comparison, matched-object diagnostics and supernova-free fits."""
import argparse
import csv
import hashlib
import io
import json
import re
import tarfile
import zipfile
from collections import Counter, defaultdict
from copy import copy
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from scipy.linalg import cho_solve, cholesky
from scipy.optimize import brentq, least_squares, minimize_scalar
import phase13_five_suspect_trial as t
p=t.p
RESULT=p.ROOT/'results/phase14_des_forensics_and_bao_core.json'
FIG=p.ROOT/'plots/phase14_des_forensics_and_bao_core.png'
REV='c9a4fcafc4cbd19bd750dee47fc76194a45c181f'
DES=f'https://raw.githubusercontent.com/des-science/DES-SN5YR/{REV}/4_DISTANCES_COVMAT/'
ACT='https://portal.nersc.gov/project/act/dr6.02/chains/compressed/'
PR4='https://portal.nersc.gov/cfs/cmb/planck2020/chains/Tristram23/hlpTTTEEE_lowT_lolE'
SOURCES={k:dict(url=DES+k,sha256=h) for k,h in {
'DES-Dovekie_HD.csv':'2f57019d783eaa976df80a41b0054171a2d994ee9808d715ce850c2df5720aaf',
'DES-Dovekie_Metadata.csv':'45ad71f8470eaecfe2b386699ef66b26b0717c50f445d5f32941988d32c75388',
'STAT+SYS.npz':'ffd3124b32148b1372bd95fda9299269f0352a9f8eee02d416c610e38495463b',
'DES-Dovekie-SN_Likelihood.py':'78526c0e6013619e3586a5509be504f0bc5f0461d1e55a3d5bec0154353645ff',
'README.md':'7afa1b4c11f465d90eeb0352eb4ca0721f2baa856f545e16ac24af9aa067cf7e'}.items()}
SOURCES['oldmeta']=dict(url=t.DES_URL+'DES-SN5YR_HD+MetaData.csv',sha256='80e081d13145a7ee66730b59826ed83e6414087fd1e26a5a206a196f650f02c5')
SOURCES['act.tgz']=dict(url=ACT+'lcdm/actbase-tau_lcdm_camb.tar.gz',sha256='7b4b47b25b3427763043e1005835c03b7fb17914b39c08621c44761e3165ed3e')
for model,h in {'base':'bde280a9ed3b3caf09a49b4293bf8cf2fff0bcb644d3d7efa837089b73842096','Mnu':'f2873f616ddfda1035af8a98540a7366077c6a648575f11a733e1187b9d3bca6','Ok':'1d9c7541a95d8a52ad55bd76c61b7c67f02e6ef2ee94a98d1b16d0e32156c712','Neff':'64ee475cd65b807243d6c8af3b0055800ce4dbb395889ea619cdb6bd3195d985'}.items():
    SOURCES['pr4'+model+'.tgz']=dict(url=PR4+('' if model=='base' else '_'+model)+'.tar.gz',sha256=h)


def pinned(cache):
    cache.mkdir(exist_ok=True,parents=True)
    for name,entry in SOURCES.items():
        path=cache/name
        if not path.exists():
            if 'member' in entry:
                from remotezip import RemoteZip
                with RemoteZip(entry['url']) as archive:blob=archive.read(entry['member'])
            else:blob=urlopen(entry['url'],timeout=240).read()
            if hashlib.sha256(blob).hexdigest()!=entry['sha256']: raise ValueError(entry['url'])
            path.write_bytes(blob)
        with path.open('rb') as f: actual=hashlib.file_digest(f,'sha256').hexdigest()
        if actual!=entry['sha256']: raise ValueError(path)


def snana(path):
    lines=(row.split() for row in path.read_text().splitlines() if row.strip() and not row.startswith('#'))
    header=next(lines);assert header[0]=='VARNAMES:'
    return [dict(zip(header[1:],row[1:],strict=True)) for row in lines if row[0]=='SN:']


def dovekie(cache,sky):
    sn=snana(cache/'DES-Dovekie_HD.csv')
    out=copy(sky)
    def col(k,dtype=float):return np.array([r[k] for r in sn],dtype=dtype)
    out.mb=col('MU');out.zhel=col('zHEL');out.nz=-np.log1p(col('zHD'))
    out.ids=col('IDSURVEY',int);out.anchor=out.ids!=10
    with np.load(cache/'STAT+SYS.npz') as f:
        n=int(f['nsn'][0]);prec=np.empty((n,n));upper=np.triu_indices(n)
        prec[upper]=f['cov'];prec[upper[::-1]]=f['cov']
    assert n==len(sn)==1820
    cov=cho_solve((cholesky(prec,lower=True),True),np.eye(n))
    out.sn_chol=cholesky(cov,lower=True)
    out.ones=t.white(out.sn_chol,np.ones(n))
    assert np.isclose(out.ones@out.ones,prec.sum(),rtol=1e-10)
    return out


def new_trial(sky,cache13):
    engines={fluid:t.ExchangeResponse(t.class_binary(cache13,fluid),cache13,sky) for fluid in (False,True)}
    table,alt=t.fit_suite('DES Dovekie',sky,engines[False])
    base=[table['LCDM']['parameters'][k] for k in p.NAMES]
    table[t.FLUID]=t.fit_exchange(sky,t.FLUID,engines[True],base)
    t.add_differences(table)
    seed=[table['CPL']['parameters'][k] for k in t.keys_limits(t.CPL_STEP)[0]]
    r=t.record(sky,t.CPL_STEP,t.fit_fast(sky,t.CPL_STEP,seed))
    return dict(models=table,early_R=alt,CPL_with_anchor=r)

SOURCES['act_lite.tgz']=dict(url='https://lambda.gsfc.nasa.gov/data/act/pspipe/sacc_files/dr6_data_cmbonly.tar.gz',
                              sha256='3f057c2569211ada03759530b74848b322edc3d68d66b6b8c2db0679547dbbd8')
SOURCES['actlike']=dict(url='https://raw.githubusercontent.com/ACTCollaboration/DR6-ACT-lite/627aeafb88ae5ad1aa66b406bea2d65cfa66a27d/act_dr6_cmbonly/act_dr6_cmbonly.py',
                         sha256='b1614ff2f69697376212eec857bcde7a94a91d18bd8ab476d118c66fa6d6c964')
SPECTRAL_NAMES=['h','omega_b','omega_c','n_s','ln1e10As','tau','gain','polarization']
DEFAULT=[.68,.0224,.119,.966,3.044,.055,1.,1.]
SCALES=[.02,.0005,.004,.014,.055,.03,.03,.015]
RANGES=[(.48,.86),(.018,.027),(.085,.17),(.84,1.09),(2.55,3.65),(.01,.20),(.5,1.5),(.9,1.1)]
EXT={'LCDM':([],[],[],[]),'CPL':(['w0','wa'],[-1,0],[.22,.7],[(-2,-.2),(-3.5,1.5)]),
     'Ok':(['Omega_k'],[0],[.012],[(-.16,.16)]),'Neff':(['Neff'],[3.044],[.21],[(1.7,4.6)]),
     'Mnu':(['sum_mnu_eV'],[.06],[.12],[(0.,1.2)]),'free_rd':(['rd_scale'],[1.],[.025],[(.75,1.25)])}


class ACTLikelihood:
    """Official foreground-marginalized ACT TT/TE/EE. Uniform gains, no low-ell or tau likelihood."""
    def __init__(self,cache,sky):
        import sacc
        self.cache=cache
        with tarfile.open(cache/'act_lite.tgz') as archive:
            path=cache/'band.fits';path.write_bytes(archive.extractfile('v1.0/dr6_data_cmbonly.fits').read())
        data=sacc.Sacc.load_fits(str(path))
        groups=[];self.windows=[]
        for typ in ('cl_00','cl_0e','cl_ee'):
            a,b=data.get_tracer_combinations(typ)[0]
            ell,_,idx=data.get_ell_cl(typ,a,b,return_ind=True)
            keep=idx[(ell>=600)&(ell<=6500)]
            w=data.get_bandpower_windows(keep)
            self.windows.append((w.values.astype(int),w.weight.T.copy()))
            groups.extend(keep.tolist())
        self.chol=cholesky(np.asarray(data.covariance.covmat[np.ix_(groups,groups)],dtype=float),lower=True)
        self.obs=data.mean[groups]
        self.sky=sky

    def forward(self,model,x,fresh=False):
        import camb
        h,wb,wc,ns,amp,tau,gain,pol=x[:8]
        e=dict(zip(EXT[model][0],x[8:]))
        # Exclude model labels and nuisance gains from physics cache when the physical spectra coincide.
        phys=[h,wb,wc,ns,amp,tau,e.get('Omega_k',0.),e.get('Neff',3.044),e.get('sum_mnu_eV',.06),e.get('w0',-1.),e.get('wa',0.)]
        key=hashlib.sha256(('camspecV2'+camb.__version__+repr(list(map(float,phys)))).encode()).hexdigest()
        file=self.cache/('spectrum-'+key+'.npz')
        if fresh or not file.exists():
            cp=camb.CAMBparams()
            cp.set_cosmology(H0=100*h,ombh2=wb,omch2=wc,omk=phys[6],nnu=phys[7],mnu=phys[8],tau=tau)
            cp.InitPower.set_params(As=1e-10*np.exp(amp),ns=ns)
            cp.set_dark_energy(w=phys[9],wa=phys[10],dark_energy_model='ppf')
            cp.set_for_lmax(8550,lens_potential_accuracy=1)
            r=camb.get_results(cp)
            spectra=r.get_lensed_scalar_cls(lmax=8501,CMB_unit='muK')
            raw=np.concatenate([win@spectra[ell,i] for (ell,win),i in zip(self.windows,[0,3,1])])
            z=self.sky.bao['f0']
            dm=np.array(r.angular_diameter_distance(z))*(1+z)
            dh=p.C/np.array(r.hubble_parameter(z))
            bp=np.select([self.sky.bao['f2']=='DM_over_rs',self.sky.bao['f2']=='DH_over_rs'],[dm,dh],default=np.cbrt(z*dh*dm**2))/r.get_derived_params()['rdrag']
            np.savez(file,raw=raw,bp=bp,omegam=r.get_Omega('baryon')+r.get_Omega('cdm')+r.get_Omega('nu'))
        with np.load(file) as arr:
            n=[len(w[1]) for w in self.windows]
            cmb=arr['raw']/gain**2/np.repeat([1.,pol,pol**2],n)
            return cmb,arr['bp']/e.get('rd_scale',1.),float(arr['omegam'])

    def residual(self,model,x,bao=True,fresh=False):
        cmb,bp,om=self.forward(model,x,fresh)
        return np.r_[t.white(self.chol,cmb-self.obs),t.white(self.sky.bao_chol,bp-self.sky.bao['f1']) if bao else []]

    def fit(self,model,base=None,bao=True,ranges=None):
        keys,extra,scale,bounds=EXT[model]
        start=np.array(list(DEFAULT if base is None else base[:8])+extra)
        scales=np.array(SCALES+scale); lim=np.array((RANGES if ranges is None else ranges)+bounds)
        x=start.copy();step=.05
        residual=self.residual(model,x,bao)
        history=[]
        for iteration in range(14):
            # Actual spectral derivatives. Broad-box trust region, check each step in CAMB.
            jac=[]
            for i,s in enumerate(scales):
                dx=s*step if x[i]+s*step<lim[i,1] else -s*step
                xx=x.copy();xx[i]+=dx
                jac.append((self.residual(model,xx,bao)-residual)*s/dx)
            jac=np.array(jac).T
            lower=np.maximum((lim[:,0]-x)/scales,-2.)
            upper=np.minimum((lim[:,1]-x)/scales,2.)
            from scipy.optimize import lsq_linear
            direction=lsq_linear(jac,-residual,bounds=(lower,upper),tol=1e-10).x
            best=float(residual@residual)
            for fac in [1.,.5,.25,.125,.0625,.02]:
                trial=x+fac*direction*scales
                if model=='CPL' and trial[-2]+trial[-1]>=0: continue
                try: test=self.residual(model,trial,bao)
                except (ValueError,p.camb.CAMBError):continue
                if test@test<best:
                    x,residual=trial,test
                    break
            gain=best-float(residual@residual)
            history.append(float(residual@residual))
            if gain<.012 and iteration>=2:break
        cmb,bp,om=self.forward(model,x)
        return dict(parameters=dict(zip(SPECTRAL_NAMES+keys,x)),Omega_m=om,
                    chi2=float(residual@residual),chi2_ACT=float(sum(t.white(self.chol,cmb-self.obs)**2)),
                    chi2_BAO=float(sum(t.white(self.sky.bao_chol,bp-self.sky.bao['f1'])**2)) if bao else None,
                    n=len(residual),history=history,
                    boundary=[k for k,v,(lo,hi) in zip(SPECTRAL_NAMES+keys,x,lim) if min(abs(v-lo),abs(v-hi))<1e-5])


def read_catalogs(cache,c13,c12):
    with (c12/'sn_data').open() as f:
        cols=f.readline().split()
        pp=[dict(zip(cols,line.split(),strict=True)) for line in f if line.strip()]
    with (c13/'DES-SN5YR_HD.csv').open() as f:old=list(csv.DictReader(f))
    with (cache/'oldmeta').open() as f:om=list(csv.DictReader(f))
    new=snana(cache/'DES-Dovekie_HD.csv')
    for rows,metadata in ((old,om),(new,snana(cache/'DES-Dovekie_Metadata.csv'))):
        by={(m['CID'],m['IDSURVEY']):m for m in metadata}
        for r in rows:
            m=by[(r['CID'],r['IDSURVEY'])]
            assert abs(float(r['zHD'])-float(m['zHD']))<.00011
            for k in ('HOST_LOGMASS','HOST_RA','HOST_DEC','PKMJD'):r[k]=m[k]
            # Observable comparison uses the same arbitrary magnitude zero point after centering.
    for r in pp:r['MU']=r['MU_SH0ES']
    return {'Pantheon+':[r for r in pp if float(r['zHD'])>.01], 'Tag 1.3':old,'Dovekie':new}


def row_key(r):return r['CID'].casefold(),int(r['IDSURVEY'])


def grouped(rows,key,column):
    bins=defaultdict(list)
    for r in rows:bins[str(r[key])].append(r[column])
    return {k:dict(n=len(v),mean=float(np.mean(v)),median=float(np.median(v)),
                   sum=float(sum(v))) for k,v in sorted(bins.items())}


def bins(z,mass):
    zbin=['<0.1','0.1–0.3','0.3–0.5','0.5–0.8','>=0.8'][np.searchsorted([.1,.3,.5,.8],z,side='right')]
    mbin='unmeasured' if mass is None or mass<=0 or mass>=20 else ('<10' if mass<10 else '>=10')
    return zbin,mbin


def matched(rows1,rows2):
    lookup=defaultdict(list)
    for j,r in enumerate(rows2):lookup[row_key(r)].append(j)
    pairs=[];flags=[]
    for i,r in enumerate(rows1):
        ids=lookup[row_key(r)]
        if not ids:continue
        if len(ids)!=1:raise ValueError(f'Ambiguous ID {row_key(r)}')
        j=ids[0];dz=float(r['zHEL'])-float(rows2[j]['zHEL'])
        if abs(dz)>.001:
            flags.append(dict(CID=r['CID'],survey=int(r['IDSURVEY']),delta_zHEL=dz))
            continue
        pairs.append((i,j))
    assert len({j for _,j in pairs})==len(pairs)
    return pairs,flags


def design_fit(chol,anchor,residual,full=False):
    X=np.column_stack([np.ones(len(anchor)),anchor.astype(float)])
    px=cho_solve((chol,True),X)
    v=np.linalg.inv(X.T@px)
    weights=px@v
    beta=weights.T@residual
    if not full:return beta,weights[:,1]
    precision=cho_solve((chol,True),np.eye(len(X)))
    grad=precision@(residual-X@beta)
    denom=precision.diagonal()-np.einsum('ij,ij->i',weights,px)
    # Deletion with the marginal covariance of the retained observations.
    deleted=beta[1]-weights[:,1]*grad/denom
    return beta,weights[:,1],deleted


def anchor_forensics(skies,cats,tables):
    import itertools
    arrays={}; reports={}; pair_summaries={}
    ref=np.array([tables['Tag 1.3'][t.STEP]['parameters'][k] for k in p.NAMES])
    for name,sky in skies.items():
        rows=cats[name];x=np.array([tables[name][t.STEP]['parameters'][k] for k in p.NAMES])
        y=sky.mb-sky.predictions('LCDM',x)[2]
        beta,w,deleted=design_fit(sky.sn_chol,sky.anchor,y,True)
        assert abs(beta[1]-tables[name][t.STEP]['SN_nuisance']['low_z_shift_mag'])<1e-8
        # Center by the best common offset under the no-step model, at this cosmology.
        center=t.white(sky.sn_chol,y)@sky.ones/(sky.ones@sky.ones)
        contribution=w*(y-center)
        assert abs(sum(contribution)-beta[1])<1e-9
        detail=[]
        for i,r in enumerate(rows):
            mass=float(r['HOST_LOGMASS']);z=float(r['zHD'])
            zb,mb=bins(z,mass)
            detail.append(dict(row=i,CID=r['CID'],survey=int(r['IDSURVEY']),z=z,logmass=mass if 0<mass<20 else None,
                        zbin=zb,massbin=mb,step_contribution_mag=float(contribution[i]),
                        step_change_on_deletion_mag=float(deleted[i]-beta[1])))
        cov=sky.sn_chol@sky.sn_chol.T
        omitted={}
        for code in sorted(set(sky.ids)):
            mask=sky.ids!=code
            if len(set(sky.anchor[mask]))<2:continue
            cc=cholesky(cov[np.ix_(mask,mask)],lower=True)
            b,_=design_fit(cc,sky.anchor[mask],y[mask])
            omitted[str(code)]=float(b[1])
        reports[name]=dict(fitted_step_mag=beta[1],by_survey=grouped(detail,'survey','step_contribution_mag'),
                         step_after_survey_deletion_mag=omitted,
                         largest_deletion_changes=sorted(detail,key=lambda r:abs(r['step_change_on_deletion_mag']),reverse=True)[:12],
                         rows=detail)
        # Pantheon+ published MU_SH0ES is supplied only for common-object descriptive differences.
        arrays[name]=dict(y=sky.mb-sky.predictions('LCDM',ref)[2],cov=cov,
                          standardized=np.array([float(r['MU']) for r in rows])-sky.predictions('LCDM',ref)[2])
    for a,b in itertools.combinations(cats,2):
        pairs,flags=matched(cats[a],cats[b]);ii,jj=np.array(pairs).T
        dy=arrays[b]['standardized'][jj]-arrays[a]['standardized'][ii]
        common_des=np.array([int(cats[a][i]['IDSURVEY'])==10 for i in ii])
        zero=float(np.mean(dy[common_des]))
        rr=[]
        for i,j,d in zip(ii,jj,dy):
            left,right=cats[a][i],cats[b][j]
            z=float(right['zHD']);mass=float(right['HOST_LOGMASS']);zb,mb=bins(z,mass)
            rr.append(dict(CID=right['CID'],survey=int(right['IDSURVEY']),zbin=zb,massbin=mb,
               row_left=int(i),row_right=int(j),z_left=float(left['zHD']),z_right=z,
               logmass_left=float(left['HOST_LOGMASS']) if 0<float(left['HOST_LOGMASS'])<20 else None,
               logmass_right=mass if 0<mass<20 else None,
               delta_mu_raw=float(right['MU'])-float(left['MU']),delta_residual=float(d),
               centered_delta_mag=float(d-zero)))
        pair_summaries[a+' to '+b]=dict(common_same_survey=len(rr),flagged_z=flags,DES_mean_subtracted=zero,
                            by_survey=grouped(rr,'survey','centered_delta_mag'),by_z=grouped(rr,'zbin','centered_delta_mag'),
                            by_host=grouped(rr,'massbin','centered_delta_mag'),rows=rr)
    a,b='Tag 1.3','Dovekie'
    pairs,_=matched(cats[a],cats[b]);ii,jj=np.array(pairs).T
    Y=[arrays[a]['y'][ii],arrays[b]['y'][jj]];ww=[];full=[]
    for name,ind in [(a,ii),(b,jj)]:
        co=arrays[name]['cov'][np.ix_(ind,ind)]
        _,w=design_fit(cholesky(co,lower=True),skies[name].anchor[ind],arrays[name]['y'][ind]);ww.append(w)
        full.append(design_fit(skies[name].sn_chol,skies[name].anchor,arrays[name]['y'])[0][1])
    distances=(ww[0]+ww[1])/2*(Y[1]-Y[0])
    # Sum precision reallocations after a shared centering to fix their arbitrary per-row zero point.
    yavg=(Y[0]+Y[1])/2
    precision=(ww[1]-ww[0])*(yavg-np.mean(yavg))
    composition=(full[1]-ww[1]@Y[1])-(full[0]-ww[0]@Y[0])
    refit=(reports[b]['fitted_step_mag']-reports[a]['fitted_step_mag'])-(full[1]-full[0])
    parts=dict(revised_distances_and_redshifts=sum(distances),revised_covariance_on_overlap=sum(precision),
               sample_membership=composition,cosmology_refit=refit)
    assert np.isclose(sum(parts.values()),reports[b]['fitted_step_mag']-reports[a]['fitted_step_mag'])
    decomp_rows=[dict(CID=cats[a][i]['CID'],survey=int(cats[a][i]['IDSURVEY']),distance_term=float(dd),
                      weight_term=float(dw)) for i,dd,dw in zip(ii,distances,precision)]
    triples=set(map(row_key,cats[a]))&set(map(row_key,cats[b]))&set(map(row_key,cats['Pantheon+']))
    triple_matched=set((r['CID'].casefold(),r['survey']) for r in pair_summaries['Pantheon+ to Tag 1.3']['rows'])&set((r['CID'].casefold(),r['survey']) for r in pair_summaries['Pantheon+ to Dovekie']['rows'])
    return dict(match_rule='One matched light curve per case-insensitive CID and identical survey code, with |delta zHEL|<=0.001. Other-survey duplicates remain separate observations; no proximity-only identifications. Two DES IDs with discrepant heliocentric redshifts are flagged when applicable.',
                distance_differences='Later minus earlier. Remove difference in model distance at a common cosmology, then subtract the arithmetic mean for overlapping DES survey objects. Descriptive matched shifts have arbitrary common zero point. Cross-release covariance is unavailable, so these group means have no independent-sample errors.',
                step_influence='Weighted contributions sum to the fitted anchor offset. Single-event and whole-survey deletions use marginal subcovariances at the original fitted cosmology. They measure estimator influence, not causal attribution.',
                survey_codes={'5':'CSP','10':'DES','63':'CfA3S','64':'CfA3K','65':'CfA4p2','66':'CfA4p3','150':'Foundation'},
                releases=reports,pairs=pair_summaries,triple_same_survey_before_z_check=len(triples),
                triple_matches=len(triple_matched),anchor_change_decomposition_mag=parts,
                decomposition_reference='Tag 1.3 anchor-fit cosmology. Matched-set distance and covariance contributions average the two replacement orders. Membership is the difference of inclusion effects; final term allows cosmologies to refit.',
                distance_change_by_survey=grouped(decomp_rows,'survey','distance_term'),weight_change_by_survey=grouped(decomp_rows,'survey','weight_term'),
                paired_anchor_response=decomp_rows,additional_object_matches=physical_object_matches(cats))

GRID_URL='https://irsa.ipac.caltech.edu/data/Planck/release_3/ancillary-data/cosmoparams/COM_CosmoParams_fullGrid_R3.01.zip'
GRID_HASHES = {'pr3_omegak.paramnames': 'd38029672cb14809cc03443f8122d31030395e6766ce876e81c93a81bd0b40a7', 'pr3_omegak_1.txt': 'e4de18376fe96900831b42aaa96b8c0f399bee524c0daa049daf06e58f65025a', 'pr3_omegak_2.txt': '4747bc8825bcba17d550f417b2a579fa357cbb99236a665b425dfa835c2fda7b', 'pr3_omegak_3.txt': '16815d1dba2d047e26e0cc1e80c0a4dc222787d03dba53f709423d7cd5905bad', 'pr3_omegak_4.txt': 'f5c63a31285cfef4cdb1c67ddd3b2a66e833450eb04414e227d3e043f5487e6f', 'pr3_mnu.paramnames': '72f0d9e73a52f47c5681cd518ca290cb31f3c1163c9cca150c53bfe68e495d69', 'pr3_mnu_1.txt': 'f9968789f7de545435814ada86eff5e665e017dff50b280c27c593714d1125b5', 'pr3_mnu_2.txt': 'e9e6d98b05285156b6e2421dc1fbe2e1451daa1d79c4d60115e1f4175498fc29', 'pr3_mnu_3.txt': 'd9750f9dadd197d89b8497f61b31896dc1a6e5e0b7cbe1f13e0a616ab1ee1bc8', 'pr3_mnu_4.txt': 'e60fc7243d17aaf878a0f753ba587dbca7e10dd06ab8dea5cf485b67bf07db64', 'pr3_nnu.paramnames': '6f89d7073f052f6dbc7f96cf8fc06ee1cbba6e55429cd9da23f53ce0444c293c', 'pr3_nnu_1.txt': '29fcfa8a2fbc3461c9659ed3948849619242ad4def437b94ccb61843ce24f02f', 'pr3_nnu_2.txt': '64e40ca3992e9ff432581e6c5770f5941924f1cc422d99053b79b77d9a8d3c1a', 'pr3_nnu_3.txt': '2a798aa3a5ba1b74599a67fb75f6388dfb222f03d3f7b9b743ff78e384a8967d', 'pr3_nnu_4.txt': 'afb4479bb06ee92c5ffb42e99af4bf5eb9615cbdd4457fdcd3f940dfd5851f67'}
for name,digest in GRID_HASHES.items():
    kind=name.split('_')[1].split('.')[0]
    prefix=f'base_{kind}/plikHM_TTTEEE_lowl_lowE/base_{kind}_plikHM_TTTEEE_lowl_lowE'
    SOURCES[name]=dict(url=GRID_URL,member=prefix+name[len('pr3_'+kind):],sha256=digest)


def chain_prior(cache,c12,release,model):
    # Compare the identical extension and its nested reference using the SAME compression.
    field={'Ok':'omegak','Neff':'nnu','Mnu':'mnu'}.get(model)
    phys=['omegabh2','omegach2','theta','logA']+([field] if field else [])
    arrays=[];members=[]
    def read(name,data,columns,header=False):
        if header:
            columns=data.readline().decode().lstrip('#').split()
        mapping={'omegabh2':'ombh2','omegach2':'omch2'}
        def key(k):
            if k=='theta' and header:return 'cosmomc_theta'
            return k if k in columns else mapping.get(k,k)
        need=['weight','H0']+phys
        a=np.loadtxt(data,usecols=[columns.index(key(k)) for k in need],ndmin=2)
        a=a[round(.3*len(a)):]
        if header:a[:,4]*=100
        arrays.append(a);members.append(name)
    if release=='PR3':
        if not field:
            base='base/plikHM_TTTEEE_lowl_lowE/base_plikHM_TTTEEE_lowl_lowE'
            with zipfile.ZipFile(c12/'primary_chains') as f:
                ids=['weight','logpost']+[r.split()[0].rstrip('*') for r in f.read(base+'.paramnames').decode().splitlines() if r.strip()]
                for i in range(1,5):
                    k=base+f'_{i}.txt';read(k,io.BytesIO(f.read(k)),ids)
        else:
            prefix='pr3_'+{'Ok':'omegak','Neff':'nnu','Mnu':'mnu'}[model]
            ids=['weight','logpost']+[r.split()[0].rstrip('*') for r in (cache/(prefix+'.paramnames')).read_text().splitlines() if r.strip()]
            for i in range(1,5):
                path=cache/(prefix+f'_{i}.txt')
                with path.open('rb') as f:read(path.name,f,ids)
    else:
        path=cache/('act.tgz' if release=='ACT tau' else 'pr4'+(model if field else 'base')+'.tgz')
        with tarfile.open(path,'r|gz') as f:
            for m in f:
                if re.search(r'[._][1-4]\.txt$',m.name):read(m.name,io.BytesIO(f.extractfile(m).read()),None,True)
    assert len(arrays)==4
    rows=np.concatenate(arrays);w=rows[:,0];y=rows[:,2:]
    mean=np.average(y,axis=0,weights=w);cov=np.cov(y.T,aweights=w,ddof=0)
    # For a physical mass floor, infer the underlying untruncated normal by MLE.
    # Retain the observed linear regression and conditional covariance of other coordinates.
    truncation=None
    if model=='Mnu':
        from scipy.optimize import minimize
        from scipy.special import log_ndtr
        mass=y[:,-1];mbar=mean[-1];var=cov[-1,-1]
        def nll(z):
            mu,ls=z;return ls+log_ndtr(mu/np.exp(ls))+.5*((mbar-mu)**2+var)/np.exp(2*ls)
        out=minimize(nll,[0.,np.log(.2)],bounds=[(-4.,1.),(-5.,.5)],tol=1e-12)
        mu,ls=out.x
        slope=cov[:-1,-1]/var;conditional=cov[:-1,:-1]-var*np.outer(slope,slope)
        mean[:-1]+=slope*(mu-mbar);mean[-1]=mu;cov[-1,-1]=v=np.exp(2*ls)
        cov[:-1,-1]=cov[-1,:-1]=slope*v;cov[:-1,:-1]=conditional+v*np.outer(slope,slope)
        truncation=dict(raw_mean=mbar,raw_sd=np.sqrt(var),underlying_mean=mu,underlying_sd=np.sqrt(v),converged=bool(out.success))
    omega=(rows[:,2]+rows[:,3]+(rows[:,-1] if model=='Mnu' else .06)/93.14)/(rows[:,1]/100)**2
    average=np.average(omega,weights=w)
    return dict(mean=mean.tolist(),cov=cov.tolist(),coordinates=phys,rows=len(w),members=members,
                truncation=truncation,Omega_m_mean=average,Omega_m_sd=np.sqrt(np.average((omega-average)**2,weights=w)))


def bao_shape(sky):
    z=sky.bao['f0'];nodes,weights=np.polynomial.legendre.leggauss(48)
    def profile(om):
        fun=lambda zz:1/np.sqrt(om*(1+zz)**3+1-om)
        dm=z/2*(fun(z[:,None]*(nodes+1)/2)@weights);dh=fun(z)
        pred=np.select([sky.bao['f2']=='DM_over_rs',sky.bao['f2']=='DH_over_rs'],[dm,dh],default=np.cbrt(z*dm**2*dh))
        u=t.white(sky.bao_chol,pred);v=t.white(sky.bao_chol,sky.bao['f1'])
        amplitude=(u@v)/(u@u);r=u*amplitude-v
        return float(r@r),float(amplitude)
    opt=minimize_scalar(lambda v:profile(v)[0],bounds=(.18,.43),method='bounded',options=dict(xatol=1e-13))
    low=brentq(lambda v:profile(v)[0]-opt.fun-1,.1,opt.x)
    high=brentq(lambda v:profile(v)[0]-opt.fun-1,opt.x,.6)
    return dict(Omega_m=opt.x,interval_delta_chi2_one=[low,high],chi2=opt.fun,H0_rd_km_s=p.C/profile(opt.x)[1],
                method='Flat LCDM low-redshift dust plus Lambda. Profile the common unconstrained c/(H0 rd) against the full 13-distance covariance. Radiation negligibly small on the BAO redshift range.')


def core_forward(cache,sky,model,x,fresh=False):
    import camb
    h,wb,wc,amp=x[:4];ext=dict(zip(EXT[model][0],x[4:]))
    ok=ext.get('Omega_k',0.);neff=ext.get('Neff',3.044);mnu=ext.get('sum_mnu_eV',.06)
    w0=ext.get('w0',-1.);wa=ext.get('wa',0.)
    key=hashlib.sha256(('coreV3'+camb.__version__+repr(list(map(float,[h,wb,wc,amp,ok,neff,mnu,w0,wa])))).encode()).hexdigest()
    path=cache/('core-'+key+'.npz')
    if fresh or not path.exists():
        cp=camb.CAMBparams();cp.set_cosmology(H0=100*h,ombh2=wb,omch2=wc,omk=ok,nnu=neff,mnu=mnu,tau=.0544)
        cp.InitPower.set_params(As=1e-10*np.exp(amp),ns=.9649)
        cp.set_dark_energy(w=w0,wa=wa,dark_energy_model='ppf')
        cp.set_for_lmax(2600,lens_potential_accuracy=1)
        cp.set_matter_power(redshifts=list(sorted(sky.gz,reverse=True)),kmax=6,nonlinear=True)
        r=camb.get_results(cp)
        z=sky.bao['f0'];dm=r.angular_diameter_distance(z)*(1+z);dh=p.C/r.hubble_parameter(z)
        pars=r.get_derived_params()
        bp=np.select([sky.bao['f2']=='DM_over_rs',sky.bao['f2']=='DH_over_rs'],[dm,dh],default=np.cbrt(z*dm**2*dh))/pars['rdrag']
        lens=sky.windows@r.get_lens_potential_cls(lmax=2500)[:,0]-sky.lfid
        raw=np.r_[wb,wc,100*r.cosmomc_theta(),amp]
        import os
        tmp=path.with_name(path.stem+f'.{os.getpid()}.npz')
        np.savez(tmp,bao=bp,Y=raw,growth=r.get_fsigma8()[::-1],lens=lens)
        os.replace(tmp,path)
    with np.load(path) as f:
        y=f['Y']
        if model in ('Ok','Mnu','Neff'):y=np.r_[y,x[-1]]
        return dict(BAO=f['bao']/ext.get('rd_scale',1.),primary=y,RSD=f['growth'],lensing=f['lens'])


def compressed_fit(cache,sky,model,prior,ancillary=True,nested=False):
    ex=EXT[model]
    names=['h','omega_b','omega_c','ln1e10As']+ex[0]
    start=np.r_[[.68,.0224,.120,3.044],ex[1]]
    scales=np.r_[[.02,.00055,.005,.035],ex[2]]
    bounds=np.array([(.48,.85),(.018,.027),(.085,.17),(2.7,3.45)]+ex[3])
    chol=cholesky(prior['cov'],lower=True)
    def blocks(x,fresh=False):
        v=core_forward(cache,sky,model,x,fresh=fresh)
        out=dict(BAO=t.white(sky.bao_chol,v['BAO']-sky.bao['f1']),primary=t.white(chol,v['primary']-prior['mean']))
        if ancillary:out.update(RSD=t.white(sky.gchol,v['RSD']-sky.gdata),lensing=t.white(sky.lchol,v['lensing']-sky.lobs))
        return out
    def rs(x):return np.concatenate(list(blocks(x).values()))
    x=start.copy();history=[]
    active=np.arange(4 if nested else len(x))
    for iteration in range(10):
        r=rs(x);jac=[]
        for i in active:
            dx=.025*scales[i] if x[i]+.025*scales[i]<bounds[i,1] else -.025*scales[i]
            xx=x.copy();xx[i]+=dx
            jac.append((rs(xx)-r)*scales[i]/dx)
        from scipy.optimize import lsq_linear
        lo=np.maximum((bounds[:,0]-x)/scales,-2);hi=np.minimum((bounds[:,1]-x)/scales,2)
        step=lsq_linear(np.array(jac).T,-r,bounds=(lo[active],hi[active])).x
        new=r
        for frac in [1.,.5,.25,.1,.04]:
            xx=x.copy();xx[active]+=step*scales[active]*frac
            if model=='CPL' and sum(xx[-2:])>=0:continue
            new=rs(xx)
            if new@new<r@r:x=xx;break
            new=r
        history.append(float(new@new))
        if abs(float(new@new-r@r))<.001 and iteration>0:break
    bb={k:float(v@v) for k,v in blocks(x).items()}
    return dict(parameters=dict(zip(names,x)),chi2=sum(bb.values()),blocks=bb,history=history,
                nested_reference=nested,includes_growth_lensing=ancillary)


def cmb_trial(cache,c12,sky,release):
    result={};priors={}
    for model in ['LCDM','CPL','free_rd','Ok','Neff','Mnu']:
        if release=='ACT tau' and model in ('Ok','Neff','Mnu'):continue
        pname=model if model in ('Ok','Neff','Mnu') else 'LCDM'
        if pname not in priors:priors[pname]=chain_prior(cache,c12,release,pname)
        prior=priors[pname]
        group={}
        for anc in (True,False):
            field='with_growth_lensing' if anc else 'primary_BAO'
            v=compressed_fit(cache,sky,model,prior,anc)
            if model=='LCDM':ref=v
            elif pname=='LCDM':ref=result['LCDM'][field]
            else:ref=compressed_fit(cache,sky,model,prior,anc,True)
            group[field]=dict(**v,reference_chi2=ref['chi2'],reference_parameters=ref['parameters'],delta_chi2=v['chi2']-ref['chi2'])
        result[model]=group
        print(release,model,group['with_growth_lensing']['delta_chi2'],flush=True)
    return dict(priors=priors,models=result)


def original_core(sky,pr13):
    baseline=pr13['fits']['No SNe'];cov=sky.bao_chol@sky.bao_chol.T
    red=sky.bao['f0']
    def fit(model,mask,groups,free_ruler=False):
        r=baseline[model];keys,limits=t.keys_limits(model)
        start=np.array([r['parameters'][k] for k in keys])
        if free_ruler:
            start=np.r_[start,1.];limits=np.column_stack([limits,[.75,1.25]])
        chol=cholesky(cov[np.ix_(mask,mask)],lower=True)
        def residuals(x):
            xx=x[:-1] if free_ruler else x
            rs,_,pred=t.evaluation(sky,model,xx)
            rs['BAO']=t.white(chol,(np.array(pred['BAO'])/(x[-1] if free_ruler else 1)-sky.bao['f1'])[mask])
            return {k:rs[k] for k in groups}
        opt=least_squares(lambda x:np.concatenate(list(residuals(x).values())),start,
                         bounds=limits,x_scale='jac',ftol=1e-11,xtol=1e-10)
        blocks={k:float(v@v) for k,v in residuals(opt.x).items()}
        return dict(chi2=sum(blocks.values()),blocks=blocks,parameters=dict(zip(keys+(['rd_scale'] if free_ruler else []),opt.x)))
    rows={}
    full=['BAO','CMB_geometry','RSD','CMB_lensing'];all_z=np.ones(len(red),dtype=bool)
    selections=[('all',full,all_z),('BAO + primary',['BAO','CMB_geometry'],all_z),
                ('omit lensing',full[:-1],all_z),('omit growth',full[:2]+[full[-1]],all_z)]
    selections += [('omit z='+str(z),full,red!=z) for z in np.unique(red)]
    for name,groups,mask in selections:
        gr=fit('LCDM',mask,groups);cpl=fit('CPL',mask,groups)
        rows[name]=dict(LCDM=gr,CPL=cpl,delta_chi2=cpl['chi2']-gr['chi2'])
    rows['free_BAO_ruler']=fit('LCDM',all_z,full,True)
    rows['free_BAO_ruler']['delta_chi2']=rows['free_BAO_ruler']['chi2']-rows['all']['LCDM']['chi2']
    return rows


def physical_object_matches(cats):
    """Recover other-survey observations or named aliases only with independent identifiers."""
    from scipy.spatial import cKDTree
    def position(r):
        ra,dec=float(r.get('RA',r['HOST_RA'])),float(r.get('DEC',r['HOST_DEC']))
        if not (0<ra<360 and -90<=dec<=90):return None
        ra,dec=np.radians([ra,dec]);return [np.cos(ra)*np.cos(dec),np.sin(ra)*np.cos(dec),np.sin(dec)]
    result={}
    pp=cats['Pantheon+'];by=defaultdict(list)
    for j,r in enumerate(pp):by[r['CID'].casefold()].append(j)
    valid={j:position(r) for j,r in enumerate(pp) if position(r) is not None}
    indices=np.array(list(valid));tree=cKDTree(list(valid.values()))
    for name in ['Tag 1.3','Dovekie']:
        extra=[];conflicts=[];exact_objects=0
        for obj in cats[name]:
            js=by[obj['CID'].casefold()]
            same=[j for j in js if abs(float(pp[j]['zHEL'])-float(obj['zHEL']))<=.001]
            if same:
                exact_objects+=1
                if any(row_key(pp[j])==row_key(obj) for j in same):continue
                extra.append(dict(CID=obj['CID'],survey=int(obj['IDSURVEY']),basis='same CID, other survey, consistent zHEL',
                    Pantheon_rows=[dict(row=j,CID=pp[j]['CID'],survey=int(pp[j]['IDSURVEY']),delta_mu=float(obj['MU'])-float(pp[j]['MU'])) for j in same]))
                continue
            pos=position(obj)
            if pos is None:continue
            nearby=indices[tree.query_ball_point(pos,2*np.sin(np.radians(2/3600)/2))]
            candidates=[int(j) for j in nearby if abs(float(pp[j]['PKMJD'])-float(obj['PKMJD']))<2 and abs(float(pp[j]['zHEL'])-float(obj['zHEL']))<.001]
            if candidates:
                conflicts.append(dict(CID=obj['CID'],survey=int(obj['IDSURVEY']),candidate_CIDs=[pp[j]['CID'] for j in candidates],
                                  note='DES host and Pantheon+ transient coordinates within 2 arcsec, peak dates within 2 d and redshift consistency; no authoritative alias table, excluded from numerical contrasts.'))
        result[name]=dict(exact_CID_objects_consistent_z=exact_objects,other_survey_only=extra,coordinate_alias_candidates=conflicts)
    return result


def step_interval(sky,record):
    """One-parameter profile interval with the intercept and cosmology fitted at each step."""
    keys,limits=t.keys_limits('LCDM')
    best=np.array([record['parameters'][k] for k in keys])
    delta=record['SN_nuisance']['low_z_shift_mag']
    anchor=t.white(sky.sn_chol,sky.anchor.astype(float))
    anchor-=sky.ones*(sky.ones@anchor)/(sky.ones@sky.ones)
    def change(value):
        def residual(x):
            blocks=t.evaluation(sky,'LCDM',x)[0]
            blocks['SN']+=value*anchor
            return np.concatenate(list(blocks.values()))
        fit=least_squares(residual,best,bounds=limits,x_scale='jac',ftol=1e-11,xtol=1e-10)
        return fit.fun@fit.fun-record['chi2']-1
    return [brentq(change,delta-.05,delta),brentq(change,delta,delta+.05)]


def prepare(cache,c13,c12):
    pinned(cache)
    t.pinned_inputs(c13)
    p.load_inputs(c12)
    suites=t.suites(c13,c12)
    skies={'Pantheon+':suites['Pantheon+'],'Tag 1.3':suites['DES Y5'],
           'Dovekie':dovekie(cache,suites['Pantheon+'])}
    return skies,suites['No SNe']


def act_suite(cache,sky):
    likelihood=ACTLikelihood(cache,sky)
    fits={}
    for model in EXT:
        start=list(fits['LCDM']['parameters'].values()) if fits else None
        fits[model]=likelihood.fit(model,base=start)
    start=list(fits['LCDM']['parameters'].values())
    narrow=RANGES.copy()
    narrow[5:7]=[(.02,.11),(.97,1.03)]
    sensitivity={}
    for model in ['LCDM','CPL']:
        sensitivity[model]=likelihood.fit(model,ranges=narrow)
    return dict(models=fits,ACT_only=likelihood.fit('LCDM',start,bao=False),narrow_boxes=sensitivity)


def act_density_summary(shape,act):
    only=act['ACT_only']
    joint=act['models']['free_rd']
    cost=joint['chi2']-only['chi2']-shape['chi2']
    return dict(CMB_minus_BAO=only['Omega_m']-shape['Omega_m'],ACT_only_profile_best=only['Omega_m'],
                shared_profile_best=joint['Omega_m'],approximate_profile_cost=cost,
                nominal_sqrt_profile_cost=np.sqrt(cost),
                interpretation='Split vs shared flat-LCDM matter density, with an independent BAO ruler. Cost subtracts the ACT-only and radiation-neglected BAO-only profile minima from the joint CAMB fit. Tau hits its upper box in the direct profiles. This is an approximate one-constraint likelihood-ratio diagnostic.')


def assemble(cache,c13,c12,skies,empty,trial,chains,act):
    from scipy.stats import norm,chi2
    previous=json.loads(t.RESULT.read_text())
    tables={'Pantheon+':previous['fits']['Pantheon+'],'Tag 1.3':previous['fits']['DES Y5'],'Dovekie':trial['models']}
    cats=read_catalogs(cache,c13,c12)
    forensic=anchor_forensics(skies,cats,tables)
    strengths={}
    for name,table in tables.items():
        gain=-table['CPL']['delta']['chi2']
        strengths[name]=dict(n_lightcurves=len(skies[name].mb),n_anchor=int(sum(skies[name].anchor)),
            step_profile_interval=step_interval(skies[name],table[t.STEP]),step_nominal_sigma=np.sqrt(-table[t.STEP]['delta']['chi2']),
            CPL_wilks_2dof_p=chi2.sf(gain,2),CPL_nominal_two_sided_sigma=norm.isf(chi2.sf(gain,2)/2))
    shape=bao_shape(empty)
    width=shape['interval_delta_chi2_one'][1]-shape['Omega_m']
    tension={}
    for name,analysis in chains.items():
        primary=analysis['priors']['LCDM']
        gap=primary['Omega_m_mean']-shape['Omega_m']
        tension[name]=dict(CMB_minus_BAO=gap,approximate_sigma=gap/np.hypot(width,primary['Omega_m_sd']))
    tension['direct ACT spectra']=act_density_summary(shape,act)
    paired_cpl={'Pantheon+':previous['diagnostics']['CPL_with_profiled_anchor']['Pantheon+'],
                'Tag 1.3':previous['diagnostics']['CPL_with_profiled_anchor']['DES Y5'],
                'Dovekie':trial['CPL_with_anchor']}
    for name,row in paired_cpl.items():
        strengths[name]['CPL_delta_chi2_with_anchor_in_both_models']=row['chi2']-tables[name][t.STEP]['chi2']
    return dict(schema='des-release-and-bao-core.1',source_files=dict(phase12=p.SOURCES,phase13=t.SOURCES,phase14=SOURCES),
        previous_phase13_result_sha256=hashlib.sha256(t.RESULT.read_bytes()).hexdigest(),
        software=dict(CAMB=p.camb.__version__),methods=dict(
          distance_covariance='Tag 1.3 adds MUERR_FINAL squared to the published covariance diagonal. Dovekie supplies a packed total precision already including statistical noise. Rows in the Hubble diagram set covariance order. Profile one common intercept on all releases.',
          comparison='Each release uses the identical Phase 13 compressed PR3 primary, BAO, PR4 lensing and RSD analysis; cross-block covariance is set to zero. Compare within-release chi-square differences. For DES the step multiplies non-DES survey membership; Pantheon+ uses zHD<0.1.',
          significance='Nested-profile likelihood ratios. Step uses one extra coefficient; CPL uses two. Sigma equivalents use two-sided normal tails and nominal Wilks distributions. Overlapping releases are correlated.',
          chain_compression='Four weighted public chains per primary, first 30% of stored rows dropped separately. Gaussian in physical baryon/CDM densities, acoustic scale and log amplitude. Curvature, N_eff and neutrino mass include their own extra coordinate and nested reference in the same compression. Low-z extensions with fixed early physics reuse the baseline compression. CMB-only means refer to flat LCDM. Omega_m is reconstructed with omega_nu=sum(mnu)/93.14 eV.',
          curvature_and_mass='A primary-chain moment Gaussian approximates the primary likelihood. For the mass floor we fit a truncated-normal marginal and retain the conditional linear regression. Runs allowing zero mass are diagnostics; oscillations require a positive mass sum. A free rd scale changes only the low-redshift BAO ruler.',
          ACT='DR6 foreground-marginalized TT/TE/EE, 135 bandpowers with full window matrices and covariance, 600<=ell<=6500. No external CMB spectrum or optical-depth likelihood in the direct run. Upstream telescope calibration uses Planck. Gaussian ACT chain comparisons separately use the published Planck-derived optical-depth prior.',
          ACT_boxes='Direct spectral profiles use bounded parameters. Main tau box [0.01,0.20] and gains follow the code. Narrow sensitivity uses tau [0.02,0.11] and gain [0.97,1.03]. Boundary flags are exported. Numerical fits are local profiles.',
          Planck='PR3 Plik TTTEEE+lowT+lowE. PR4 HiLLiPoP+LoLLiPoP+lowT, the public Tristram23 chains. Plik and HiLLiPoP view the same sky. The separate CamSpec likelihood is not included. Cross-block covariances set to zero. Fits marked ancillary add eBOSS growth and nine PR4 reconstructed lensing bands with fixed spectral tilt.',
          tension='Illustrative difference in flat-LCDM Omega_m divided by quadrature combination of CMB posterior SD and upper BAO profile width; assumes independent errors. Direct foreground-marginalized ACT-only best fit reported separately.'),
        sources=dict(DES_release='https://github.com/des-science/DES-SN5YR/tree/'+REV,
                     ACT_release='https://act.princeton.edu/act-dr6-data-products',
                     ACT_analysis='https://arxiv.org/abs/2503.14452',PR4_analysis='https://arxiv.org/abs/2309.10034',
                     PR3_release=GRID_URL,PR4_chains='https://portal.nersc.gov/cfs/cmb/planck2020/chains/Tristram23/'),
        fits=tables,trial_summaries=strengths,extra_dovekie_fits={k:v for k,v in trial.items() if k!='models'},
        matched_supernovae=forensic,BAO_flat_shape=shape,primary_density_comparison=tension,
        phase13_core_ablation=original_core(empty,previous),compressed_primary_fits=chains,direct_ACT=act)


def plot(data):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.ticker import MaxNLocator
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False})
    fig,axes=plt.subplots(2,2,figsize=(11.4,8.4))
    fig.subplots_adjust(left=.14,right=.96,top=.85,bottom=.10,hspace=.55,wspace=.50)
    ink='#173348';blue='#157a80';rust='#ad5337';gray='#647581'
    fig.text(.06,.952,'What changed with the DES recalibration?',size=22,weight='bold',color=ink)
    fig.text(.06,.909,'Matched supernova distances and an independent check with the microwave sky',size=12,color=gray)
    a,b,c,d=axes.ravel()
    for ax,title in zip(axes.ravel(),['Low-redshift magnitude step','Change from tag 1.3 to Dovekie','Matter density in flat ΛCDM','Fit gain over flat ΛCDM']):
        ax.set_title(title,loc='left',fontsize=13,fontweight='bold',color=ink,pad=11)
        ax.grid(axis='x',color='#dae2e5',lw=.7);ax.set_axisbelow(True)
    labels=['Pantheon+','Tag 1.3','Dovekie']
    for i,n in enumerate(labels):
        v=data['fits'][n][t.STEP]['SN_nuisance']['low_z_shift_mag']*1000
        lo,hi=np.array(data['trial_summaries'][n]['step_profile_interval'])*1000
        a.errorbar(v,i,xerr=[[v-lo],[hi-v]],fmt='o',capsize=4,color=blue if i==2 else gray)
    a.set(yticks=range(3),yticklabels=labels,xlabel='Profiled step (mmag), Δχ² = 1',ylim=(-.6,2.6))
    a.axvline(0,color=ink,lw=.8)
    groups=data['matched_supernovae']['anchor_change_decomposition_mag']
    vals=np.array(list(groups.values()))*1000
    b.barh(np.arange(len(vals)),vals,color=[blue if x<0 else rust for x in vals],height=.52)
    b.set(yticks=range(4),yticklabels=['Distances and z','Covariance','Membership','Cosmology refit'],xlabel='Contribution to revised step (mmag)')
    b.invert_yaxis();b.axvline(0,color=ink,lw=.8)
    shape=data['BAO_flat_shape'];v=shape['Omega_m'];lo,hi=shape['interval_delta_chi2_one']
    c.errorbar(v,0,xerr=[[v-lo],[hi-v]],fmt='D',color=rust,capsize=3)
    for i,n in enumerate(['PR3','PR4','ACT tau'],1):
        q=data['compressed_primary_fits'][n]['priors']['LCDM']
        c.errorbar(q['Omega_m_mean'],i,xerr=q['Omega_m_sd'],fmt='o',capsize=3,color=blue)
    c.set(yticks=range(4),yticklabels=['DESI BAO','Planck PR3','Planck PR4','ACT + τ prior'],xlabel='Ωₘ (BAO profile interval or CMB posterior SD)',ylim=(-.6,3.6))
    models=['CPL','Ok','free_rd','Neff','Mnu'];yy=np.arange(5)
    for idx,(n,lab,color,mark) in enumerate([('PR3','PR3 approx.',gray,'o'),('PR4','PR4 approx.',blue,'s'),('ACT','ACT spectra',rust,'D')]):
        if n=='ACT':
            table=data['direct_ACT']['models'];v=[table['LCDM']['chi2']-table[m]['chi2'] for m in models]
        else:v=[-data['compressed_primary_fits'][n]['models'][m]['primary_BAO']['delta_chi2'] for m in models]
        d.scatter(v,yy+(idx-1)*.17,label=lab,c=color,marker=mark,s=24)
    d.set(yticks=yy,yticklabels=['Evolving w','Curvature','Free BAO ruler','Free Nₑff','Neutrino mass'],xlabel='−Δχ², BAO + primary CMB')
    d.invert_yaxis();d.xaxis.set_major_locator(MaxNLocator(integer=True))
    d.legend(frameon=False,fontsize=8,loc='lower right')
    fig.text(.06,.024,'DES releases share events. Planck points use chain compressions. The ACT spectra fit uses no external optical-depth likelihood.',color=gray,fontsize=9)
    fig.savefig(FIG,dpi=190,bbox_inches='tight',facecolor='white')
    plt.close(fig)


def verify(data,cache,c13,c12,skies,empty):
    manifest=dict(phase12=p.SOURCES,phase13=t.SOURCES,phase14=SOURCES)
    assert data['source_files']==manifest
    assert data['previous_phase13_result_sha256']==hashlib.sha256(t.RESULT.read_bytes()).hexdigest()
    tables=data['fits']; previous=json.loads(t.RESULT.read_text())
    assert tables['Tag 1.3']==previous['fits']['DES Y5']
    assert tables['Pantheon+']==previous['fits']['Pantheon+']
    cats=read_catalogs(cache,c13,c12)
    engines={flag:t.ExchangeResponse(t.class_binary(c13,flag),c13,empty) for flag in [False,True]}
    checks=0
    for label,sky in skies.items():
        for model,row in tables[label].items():
            keys=t.keys_limits(model)[0];x=np.array([row['parameters'][k] for k in keys])
            ratio=None
            if model in (t.VAC,t.CDM,t.FLUID):
                ratio=engines[model==t.FLUID].ratio(model,x,fresh=True)
                np.testing.assert_allclose(ratio,row['direct_CLASS_response'],rtol=3e-8)
            if model in t.SCALARS:
                assert min(t.scalar_mass_minima(sky,model,x))>=0
            replay=t.record(sky,model,x,ratio)
            np.testing.assert_allclose(list(replay['chi2_blocks'].values()),
                                       list(row['chi2_blocks'].values()),rtol=1e-9,atol=2e-7)
            np.testing.assert_allclose(row['delta']['chi2'],replay['chi2']-tables[label]['LCDM']['chi2'],atol=2e-7)
            checks+=1
        for r,mu in zip(cats[label],sky.mb,strict=True):
            assert float(r['m_b_corr'] if label=='Pantheon+' else r['MU'])==mu
        report=data['matched_supernovae']['releases'][label]
        top=report['largest_deletion_changes'][0];keep=np.arange(len(sky.mb))!=top['row']
        cov=sky.sn_chol@sky.sn_chol.T
        x=np.array([tables[label][t.STEP]['parameters'][k] for k in p.NAMES])
        resid=sky.mb-sky.predictions('LCDM',x)[2]
        b,_=design_fit(cholesky(cov[np.ix_(keep,keep)],lower=True),sky.anchor[keep],resid[keep])
        assert abs(b[1]-report['fitted_step_mag']-top['step_change_on_deletion_mag'])<2e-9
    stars=anchor_forensics(skies,cats,tables)
    def _assert_close(a,b):
        if isinstance(a,dict):
            assert set(a)==set(b)
            for k in a: _assert_close(a[k],b[k])
        elif isinstance(a,list):
            assert len(a)==len(b)
            for x,y in zip(a,b): _assert_close(x,y)
        elif isinstance(a,float) or isinstance(b,float):
            assert abs(float(a)-float(b))<=1e-12+1e-12*max(abs(float(a)),abs(float(b)))
        else:
            assert a==b
    _assert_close(stars,data['matched_supernovae'])
    np.testing.assert_allclose(sum(stars['anchor_change_decomposition_mag'].values()),
                               stars['releases']['Dovekie']['fitted_step_mag']-stars['releases']['Tag 1.3']['fitted_step_mag'],atol=1e-11)
    for label,n in zip(['Pantheon+','Tag 1.3','Dovekie'],[1590,1829,1820]):
        assert len(cats[label])==n
        expected=step_interval(skies[label],tables[label][t.STEP])
        np.testing.assert_allclose(data['trial_summaries'][label]['step_profile_interval'],expected,atol=1e-8)
    ref=data['phase13_core_ablation']['all']['delta_chi2']
    assert abs(ref-previous['fits']['No SNe']['CPL']['delta']['chi2'])<1e-6
    np.testing.assert_allclose(bao_shape(empty)['Omega_m'],data['BAO_flat_shape']['Omega_m'],atol=1e-10)
    direct=ACTLikelihood(cache,empty);act=data['direct_ACT']
    rows=[(m,r,True) for m,r in act['models'].items()]+[('LCDM',act['ACT_only'],False)]
    rows.extend((m,r,True) for m,r in act['narrow_boxes'].items())
    assert act_density_summary(data['BAO_flat_shape'],act)==data['primary_density_comparison']['direct ACT spectra']
    for model,row,bao in rows:
        pars=[row['parameters'][k] for k in SPECTRAL_NAMES+EXT[model][0]]
        r=direct.residual(model,pars,bao=bao,fresh=True)
        assert len(r)==row['n']
        np.testing.assert_allclose(r@r,row['chi2'],atol=1e-5,rtol=1e-8)
        assert np.isclose(r[:135]@r[:135],row['chi2_ACT'])
        checks+=1
    for release,entry in data['compressed_primary_fits'].items():
        for model,prior in entry['priors'].items():
            again=chain_prior(cache,c12,release,model)
            for key in ['mean','cov','Omega_m_mean','Omega_m_sd']:
                np.testing.assert_allclose(again[key],prior[key],rtol=1e-9,atol=1e-14)
            assert again['rows']==prior['rows'] and again['members']==prior['members']
        for model,profiles in entry['models'].items():
            prior=entry['priors'].get(model,entry['priors']['LCDM'])
            for profile,row in profiles.items():
                for params,chi in [(row['parameters'],row['chi2']),(row['reference_parameters'],row['reference_chi2'])]:
                    keys=['h','omega_b','omega_c','ln1e10As']
                    ext=[params.get(k,v) for k,v in zip(EXT[model][0],EXT[model][1])]
                    pred=core_forward(cache,empty,model,[params[k] for k in keys]+ext,fresh=True)
                    diffs=[t.white(empty.bao_chol,pred['BAO']-empty.bao['f1']),
                           t.white(cholesky(prior['cov'],lower=True),pred['primary']-prior['mean'])]
                    if profile=='with_growth_lensing':
                        diffs.extend([t.white(empty.gchol,pred['RSD']-empty.gdata),t.white(empty.lchol,pred['lensing']-empty.lobs)])
                    assert abs(sum(v@v for v in diffs)-chi)<1e-5,(model,profile)
                assert abs(row['chi2']-row['reference_chi2']-row['delta_chi2'])<1e-8
                checks+=1
    assert FIG.read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    print(f'Verified {checks} model/profile records, SHA-256 manifests, matched rows, exact deletion replay and figure.',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,default=Path('/tmp/p14d'))
    parser.add_argument('--phase13-cache',type=Path,default=Path('/tmp/p13d'))
    parser.add_argument('--phase12-cache',type=Path,default=Path('/tmp/p12d'))
    parser.add_argument('--build',action='store_true')
    parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    cache,c13,c12=args.cache,args.phase13_cache,args.phase12_cache
    skies,empty=prepare(cache,c13,c12)
    if args.build:
        trial=new_trial(skies['Dovekie'],c13)
        chains={r:cmb_trial(cache,c12,empty,r) for r in ('PR3','PR4','ACT tau')}
        data=assemble(cache,c13,c12,skies,empty,trial,chains,act_suite(cache,empty))
        plot(data)
        verify(data,cache,c13,c12,skies,empty)
        RESULT.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    else:
        verify(json.loads(RESULT.read_text()),cache,c13,c12,skies,empty)


if __name__=='__main__':
    main()
