"""Audit signed BBC correction contrasts on real shared SNe and fit Union distance-node likelihoods."""
import argparse
import hashlib
import itertools
import json
import math
from copy import copy
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from astropy.io import fits
from scipy.linalg import cholesky, cho_solve
from scipy.optimize import least_squares

import phase15_dovekie_smoking_gun as prev
p,t=prev.p,prev.t
RESULT=p.ROOT/'results/phase16_biascor_root_cause.json'
FIG=p.ROOT/'plots/phase16_biascor_root_cause.png'
CACHE=Path('/tmp/p16d')
FEATURES=['color','stretch','host_logmass','redshift']
# Fixed half-open bins, with a final upper edge beyond both complete catalogs.
EDGES=[0,.025,.05,.075,.1,.25,.45,.7,1.1,1.5,2.5]
ADDITIONAL_SOURCES = {'BS21.npz': {'sha256': 'c0fafb2f360e8be934b269fe5738c5041f38f2f6000da74029b3a7863fcfb3e8',
              'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/4_DISTANCES_COVMAT/SingleSYS_CovMatrix/BS21.npz'},
 'D5yr_anchors_sim.yml': {'sha256': '67bc58b650c65137c2d08c88f83e03bdcd4010e6aed7cf8cd979fd92caaf7c52',
                          'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/7_PIPPIN_FILES/D5yr_anchors_sim.yml'},
 'EFF_ZSPEC.npz': {'sha256': 'fafcb4f14ff6fdfedf94e8064262047a641be6dd85ebd93a107e384b3eb8f045',
                   'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/4_DISTANCES_COVMAT/SingleSYS_CovMatrix/EFF_ZSPEC.npz'},
 'MASSLOC.npz': {'sha256': '60f6fb0e5bb5c8f04b363cf472a6b9e671063af664c4074b30b02f0424d4fee4',
                 'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/4_DISTANCES_COVMAT/SingleSYS_CovMatrix/MASSLOC.npz'},
 'STATONLY.npz': {'sha256': 'ba596d4f035530e53bf5bf2c24359e2dc00ef6449661a30c83bdbe50ae26f6b2',
                  'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/4_DISTANCES_COVMAT/STATONLY.npz'},
 'cobaya_full_long.dataset': {'sha256': 'f114d65692615d6bc89274c9d4e755d2a522f1545c439950966cec0d71f7cc1d',
                              'url': 'https://raw.githubusercontent.com/CobayaSampler/sn_data/61d96434cafc2770928322c38e5a750e686368ae/Union3/full_long.dataset'},
 'cobaya_lcparam_full.txt': {'sha256': 'a840fe71c606bda11b869dbfcacc21c0199a5dc393f3790d10a7b58de97deae7',
                             'url': 'https://raw.githubusercontent.com/CobayaSampler/sn_data/61d96434cafc2770928322c38e5a750e686368ae/Union3/lcparam_full.txt'},
 'cobaya_mag_covmat.txt': {'sha256': '64c79abd24bf5154bc1e38ad0c031e31dd6247cdcc5ca930829698169809a146',
                           'url': 'https://raw.githubusercontent.com/CobayaSampler/sn_data/61d96434cafc2770928322c38e5a750e686368ae/Union3/mag_covmat.txt'},
 'des_1_SIMULATIONS_README.md': {'sha256': 'f9a0f2135a6c84ca65aee1320d8e47aba15c648aa981dc18a3576cf436d4ed25',
                                 'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/1_SIMULATIONS/README.md'},
 'des_4_DISTANCES_COVMAT_SingleSYS_CovMatrix_README.md': {'sha256': '7ee657e066b0ac0e96654de3d7193777adf747bce5daa260d34e3518cbd2b287',
                                                          'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/4_DISTANCES_COVMAT/SingleSYS_CovMatrix/README.md'},
 'des_7_PIPPIN_FILES_D5yr_analysis.yml': {'sha256': '9d0b533d11afa0e7e24772307fc2dc4d444713c20ca82eb35275c26a5c680754',
                                          'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/7_PIPPIN_FILES/D5yr_analysis.yml'},
 'des_7_PIPPIN_FILES_D5yr_biascor.yml': {'sha256': '465ec4241e9c1e9ae4642c72724bc6e0261b284c786cac52e11e44354fa8ab8e',
                                         'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/7_PIPPIN_FILES/D5yr_biascor.yml'},
 'des_7_PIPPIN_FILES_D5yr_sim_nominal.yml': {'sha256': 'e9bd4830bff65d8bfe57fdc92a75ddf137e6e66dbf028ac819967014612adfa6',
                                             'url': 'https://raw.githubusercontent.com/des-science/DES-SN5YR/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/7_PIPPIN_FILES/D5yr_sim_nominal.yml'},
 'pplus_config': {'sha256': '869ee1b5fdeedfdcde094e5162355322e9fe00eec5010ea2aed81ef1993050d8',
                  'url': 'https://raw.githubusercontent.com/PantheonPlusSH0ES/DataRelease/82af1443540fa9e046c317545c9b93cbbad573f8/Pantheon+_Data/7_PIPPIN/PPLUS.yml'},
 'rubin_README.md': {'sha256': 'a6e877690ca7cc406550f723b179a71ee092bf99541202d184e4a81d20729319',
                     'url': 'https://raw.githubusercontent.com/rubind/union3_release/f5c387349b68f3535fdabf0fbc4f45cd407f9084/README.md'},
 'rubin_mu_mat_union3.1_UNITY1.8_template_cosmo=2_0_mu.fits': {'sha256': 'bfebb15f64f2c39eb33fca91a6b370cfaebbe8946fcdd58c8d1019ea302482b9',
                                                               'url': 'https://raw.githubusercontent.com/rubind/union3_release/f5c387349b68f3535fdabf0fbc4f45cd407f9084/mu_mat_union3.1_UNITY1.8_template_cosmo=2_0_mu.fits'},
 'rubin_mu_mat_union3_cosmo=2_mu.fits': {'sha256': 'ef98b7dde1025ee7134f3242aaea3f1f0ed3f2b29a718458c550a8e4e24d0349',
                                         'url': 'https://raw.githubusercontent.com/rubind/union3_release/f5c387349b68f3535fdabf0fbc4f45cd407f9084/mu_mat_union3_cosmo=2_mu.fits'}}


def fetch():
    CACHE.mkdir(parents=True,exist_ok=True)
    for key,entry in ADDITIONAL_SOURCES.items():
        path=CACHE/key
        data=path.read_bytes() if path.exists() else urlopen(entry['url'],timeout=120).read()
        if hashlib.sha256(data).hexdigest()!=entry['sha256']:raise ValueError(f'Incorrect SHA-256 for {key}')
        if not path.exists():path.write_bytes(data)


def brief(values):
    values=np.asarray(values,dtype=float)
    if not len(values):return dict(n=0)
    return dict(n=len(values),mean=float(values.mean()),median=float(np.median(values)),min=float(values.min()),
                max=float(values.max()),sample_sd=float(np.std(values,ddof=1)) if len(values)>1 else None)


def inputs():
    fetch()
    src,skies,cats=prev.inputs()
    matches,_,_=prev.cross_identify(cats)
    _,conflicts=prev.sky_candidate_audit(cats,matches)
    metadata={prev.prior.row_key(r):r for r in prev.prior.snana(prev.C14/'DES-Dovekie_Metadata.csv')}
    ds=[metadata[prev.prior.row_key(r)] for r in cats['Dovekie']]
    return {**src,**ADDITIONAL_SOURCES},skies,ds,cats['Pantheon+'],matches,conflicts


def per_event(ds,pp,matches):
    rows=[]
    for match in matches:
        i,j=match['i'],match['j'];drow,prow=ds[i],pp[j]
        z=float(drow['zHD']);delta=float(drow['biasCor_mu'])-float(prow['biasCor_m_b'])
        rows.append(dict(CID=match['CID'],P_CID=match['Pantheon_CID'],survey_D=int(drow['IDSURVEY']),
              survey_P=int(prow['IDSURVEY']),i=i,j=j,z_D=z,z_P=float(prow['zHD']),
              zHEL_D=float(drow['zHEL']),zHEL_P=float(prow['zHEL']),separation_arcsec=match['arcsec'],
              delta_peak_days=match['delta_peak_days'],D_mmag=1000*float(drow['biasCor_mu']),
              P_mmag=1000*float(prow['biasCor_m_b']),D_minus_P_mmag=1000*delta,
              features_D=[float(drow[k]) for k in ['c','x1','HOST_LOGMASS','zHD']],
              features_P=[float(prow[k]) for k in ['c','x1','HOST_LOGMASS','zHD']]))
    return rows


def columns(rows):
    return {key:brief([r[key] for r in rows]) for key in ['D_mmag','P_mmag','D_minus_P_mmag']}


def split_summary(rows):
    lo=[r for r in rows if r['z_D']<.1];hi=[r for r in rows if r['z_D']>=.1]
    low=columns(lo);high=columns(hi)
    groups={prev.NAMES[k]:columns([r for r in lo if r['survey_D']==k]) for k in sorted(set(r['survey_D'] for r in lo))}
    groups['CfA4 combined']=columns([r for r in lo if r['survey_D'] in (65,66)])
    high_bins=[]
    for l,u in zip(EDGES[4:-1],EDGES[5:]):
        high_bins.append(dict(z_interval=[l,u],**columns([r for r in hi if l<=r['z_D']<u])))
    signed=high['D_minus_P_mmag']['mean']-low['D_minus_P_mmag']['mean']
    return dict(near=low,distant=high,near_by_survey=groups,distant_by_z=high_bins,
        near_minus_distant={k:low[k]['mean']-high[k]['mean'] for k in low},
        signed_distance_contribution_mmag=signed,
        contribution_by_near_survey_mmag={name:-v['D_minus_P_mmag']['n']/len(lo)*v['D_minus_P_mmag']['mean']
                                         for name,v in groups.items() if name!='CfA4 combined'})


def grid_columns(ds,pp):
    out={}
    for release,rows in [('Dovekie',ds),('Pantheon+',pp)]:
        names=[k for k in rows[0] if 'biascor' in k.lower()]
        out[release]={k:brief([float(r[k]) for r in rows]) for k in names}
    return dict(fields=out,interpretation='biasCor_mu and biasCor_m_b are aggregate subtracted corrections in magnitudes. Err is the reported correction error, COVSCALE and COVADD are uncertainty adjustments, and nevt is a simulation count. The public event tables do not supply additive stretch, color, dust, host or selection terms. Cross-catalog correlations of the simulation errors are unavailable.')


def ols(X,y):
    coef,_,rank,_=np.linalg.lstsq(X,y,rcond=None)
    if rank!=X.shape[1]:raise ValueError('Singular regression design')
    resid=y-X@coef
    proj=np.linalg.pinv(X)
    diag=np.einsum('ij,ji->i',X,proj)
    loo=resid/(1-diag)
    cov=(proj*loo**2)@proj.T
    sst=float(np.sum((y-y.mean())**2))
    return coef,dict(coef=coef.tolist(),HC3_SE=np.sqrt(np.diag(cov)).tolist(),
              R2=1-float(resid@resid)/sst,leave_one_out_R2=1-float(loo@loo)/sst,
              residual_RMS_mmag=float(np.sqrt(np.mean(resid**2))),n=len(y))


def regression(rows):
    Xd=np.array([r['features_D'] for r in rows]);Xp=np.array([r['features_P'] for r in rows])
    y=np.array([r['D_minus_P_mmag'] for r in rows]);near=Xd[:,3]<.1
    def matrices(X,mask,include_survey=False):
        ones=np.ones(sum(mask));terms=[ones]
        if include_survey:
            ids=np.array([r['survey_D'] for r in rows])[mask]
            terms.extend((ids==code).astype(float) for code in sorted(set(ids))[1:])
        return np.column_stack(terms),X[mask],y[mask]
    def stratified(X,mask,include_survey=False):
        fixed,A,v=matrices(X,mask,include_survey)
        groups=range(A.shape[1]);r2={}
        for k in range(len(groups)+1):
            for sub in itertools.combinations(groups,k):
                _,fit=ols(np.column_stack([fixed,A[:,sub]]),v);r2[frozenset(sub)]=fit['R2']
        coef,full=ols(np.column_stack([fixed,A]),v)
        full['coefficients_mmag_per_unit']=dict(zip(FEATURES,coef[-4:]))
        phi={}
        for i in groups:
            phi[FEATURES[i]]=sum(math.factorial(len(S))*math.factorial(3-len(S))/math.factorial(4)*
                                (r2[S|{i}]-r2[S]) for S in r2 if i not in S)
        full.update(Shapley_R2=phi,fixed_only_R2=r2[frozenset()],features_ranges={k:[float(min(a)),float(max(a))] for k,a in zip(FEATURES,A.T)})
        return full
    def gap(X,labels):
        # Within-stratum common-slope decomposition, invariant under shifting feature origins.
        design=np.column_stack([np.ones(len(y)),near,X])
        coef,fit=ols(design,y)
        mean_diff=X[near].mean(axis=0)-X[~near].mean(axis=0)
        contributions=-coef[2:]*mean_diff
        return dict(covariate_mix_mmag=dict(zip(labels,contributions)),remaining_group_intercept_mmag=-coef[1],
                    sum_mmag=-coef[1]+sum(contributions),group_intercept_HC3_SE=fit['HC3_SE'][1],
                    common_slopes=dict(zip(labels,coef[2:])),R2=fit['R2'])
    primary=gap(Xd,FEATURES)
    # Separate slopes, evaluated at the midpoint of group means (symmetric Oaxaca decomposition).
    slopes=[ols(np.column_stack([np.ones(sum(m)),Xd[m]]),y[m])[0] for m in (near,~near)]
    pivot=(Xd[near].mean(axis=0)+Xd[~near].mean(axis=0))/2
    sym=-.5*(slopes[0][1:]+slopes[1][1:])*(Xd[near].mean(axis=0)-Xd[~near].mean(axis=0))
    def standardized_at(point):return float((slopes[1]-slopes[0])@np.r_[1,point])
    return dict(outcome='D minus P correction in mmag. Positive contributions in gap tables refer to the subtracted low-minus-high distance contrast.',
        within_near=stratified(Xd,near),within_distant=stratified(Xd,~near),near_with_survey_intercepts=stratified(Xd,near,True),
        pooled_common_slope=primary,separate_slope_symmetric=dict(pivot=pivot.tolist(),
           covariate_mix_mmag=dict(zip(FEATURES,sym)),remaining_group_difference_mmag=standardized_at(pivot),
           sum_mmag=sum(sym)+standardized_at(pivot)),
        sensitivity=dict(without_redshift=gap(Xd[:,:3],FEATURES[:3]),Pantheon_predictors=gap(Xp,FEATURES),
            nonlinear=gap(np.column_stack([Xd,Xd[:,0]**2,Xd[:,1]**2,Xd[:,2]>=10,Xd[:,3]**2]),
            FEATURES+['color_squared','stretch_squared','mass_ge_10','redshift_squared'])),
        interpretation='HC3 errors are descriptive independent-event regression diagnostics. Shapley R² averages incremental explained variance over every covariate ordering within a stratum; it measures scatter rather than a contribution to the mean jump. Gap accounting assumes specified functional forms. Redshift support of the two strata is disjoint, and survey and membership are confounded. A fitted group intercept includes extrapolation and omitted variables and does not identify a pure BBC grid zeropoint or a dust-law change.')


def expanded_diagnostics(rows):
    # Reprocessing can move an event in the c, x1 and host coordinates used for BBC.
    D=np.array([r['features_D'] for r in rows]);P=np.array([r['features_P'] for r in rows])
    y=np.array([r['D_minus_P_mmag'] for r in rows])
    result={}
    for name,mask in [('near',D[:,3]<.1),('distant',D[:,3]>=.1)]:
        d,p_=D[mask],P[mask]
        mask_d=d[:,2]>=10;mask_p=p_[:,2]>=10
        # Joint mass/colour terms allow colour response to change across the host threshold.
        groups=[d[:,0],d[:,1],d[:,2],d[:,3],np.maximum(d[:,0],0),d[:,1]**2,mask_d,d[:,0]*mask_d,d[:,3]**2]
        models={'D_nonlinear':groups,'D_nonlinear_and_coordinate_changes':groups+
                [d[:,0]-p_[:,0],d[:,1]-p_[:,1],d[:,2]-p_[:,2],mask_d.astype(float)-mask_p.astype(float)]}
        result[name]={}
        for model,terms in models.items():
            design = np.column_stack([np.ones(len(d)), *terms])
            _, stats = ols(design, y[mask])
            result[name][model] = stats
            ordinary_mass = p_[:, 2] >= 6
            if not ordinary_mass.all() and model == 'D_nonlinear_and_coordinate_changes':
                _, sensitivity = ols(design[ordinary_mass], y[mask][ordinary_mass])
                result[name]['coordinate_changes_restrict_P_logmass_ge_6'] = sensitivity
        result[name]['terms']=['intercept','c','x1','logmass','z','positive_c','x1_squared','high_mass','c_times_high_mass','z_squared']
        result[name]['extra_terms']=['delta_c','delta_x1','delta_logmass','delta_high_mass']
        result[name]['n_host_class_changed']=int(sum(mask_d!=mask_p))
    return result


def exact_gap(ds,pp,matches):
    groups=[[],[]]
    for m in matches:
        d,p_=ds[m['i']],pp[m['j']]
        raw=Fraction(d['biasCor_mu'])-Fraction(p_['biasCor_m_b'])
        groups[int(Fraction(d['zHD'])>=Fraction(1,10))].append(1000*raw)
    near,far=[sum(vals)/len(vals) for vals in groups]
    return dict(near_D_minus_P_mmag=str(near),distant_D_minus_P_mmag=str(far),
                signed_distance_contribution_mmag=str(far-near))


def full_curve(ds,pp,rows):
    matched_d={r['i'] for r in rows};matched_p={r['j'] for r in rows}
    out=[]
    for l,u in zip(EDGES[:-1],EDGES[1:]):
        row=dict(interval=[l,u])
        for name,cat,field,indices in [('Dovekie',ds,'biasCor_mu',matched_d),('Pantheon+',pp,'biasCor_m_b',matched_p)]:
            in_bin=[(i,float(event[field])*1000) for i,event in enumerate(cat) if l<=float(event['zHD'])<u]
            row[name]=dict(all=brief([v for i,v in in_bin]),matched=brief([v for i,v in in_bin if i in indices]),
                           other=brief([v for i,v in in_bin if i not in indices]))
        row['paired']=columns([r for r in rows if l<=r['z_D']<u])
        out.append(row)
    pooled={}
    for name,cat,field in [('Dovekie',ds,'biasCor_mu'),('Pantheon+',pp,'biasCor_m_b')]:
        v=np.array([1000*float(r[field]) for r in cat]);z=np.array([float(r['zHD']) for r in cat])
        pooled[name]=dict(near=brief(v[z<.1]),distant=brief(v[z>=.1]))
    apparent=(pooled['Dovekie']['distant']['mean']-pooled['Pantheon+']['distant']['mean']
             -pooled['Dovekie']['near']['mean']+pooled['Pantheon+']['near']['mean'])
    return dict(bins=out,broad=pooled,raw_unpaired_signed_contrast_mmag=apparent,
                scope='Full samples use each catalog’s own zHD, survey mix and unweighted light curves. Only the paired means use the same objects at the same Dovekie-defined redshift. Empty bins are explicitly recorded.')


def sample_mix(ds,pp,rows):
    """Use identical redshift-bin weights to separate composition from within-bin differences."""
    curve=full_curve(ds,pp,rows)['bins']
    def standardized(side,des_only):
        bins=[b for b in curve if (b['interval'][1]<=.1)==(side=='near') and b['paired']['D_mmag']['n']]
        total=sum(b['paired']['D_mmag']['n'] for b in bins)
        values=np.zeros(2)
        for b in bins:
            l,u=b['interval'];w=b['paired']['D_mmag']['n']/total
            dmean=b['Dovekie']['all']['mean']
            ps=[1000*float(r['biasCor_m_b']) for r in pp if l<=float(r['zHD'])<u and
                (not des_only or (int(r['IDSURVEY'])==10 if side=='distant' else int(r['IDSURVEY']) in set(prev.NAMES)-{10}))]
            if not ps:return None
            values+=w*np.array([dmean,np.mean(ps)])
        return dict(D_mmag=values[0],P_mmag=values[1],D_minus_P_mmag=values[0]-values[1])
    result={}
    for label,subset in [('all_surveys',False),('P_restricted_to_anchor_surveys_or_DES',True)]:
        lo=standardized('near',subset);hi=standardized('distant',subset)
        result[label]=dict(near=lo,distant=hi,signed_distance_contribution_mmag=hi['D_minus_P_mmag']-lo['D_minus_P_mmag'] if lo and hi else None)
    return result


def projected_systematics(ds,rows):
    """Project the released single-source covariance increments on this exact matched contrast."""
    n=len(ds);weights=np.zeros(n)
    near=[r['i'] for r in rows if r['z_D']<.1];far=[r['i'] for r in rows if r['z_D']>=.1]
    weights[near]=1/len(near);weights[far]=-1/len(far)
    def variance(key):
        with np.load(CACHE/(key+'.npz')) as data:
            assert data['nsn'][0]==n
            indices=np.triu_indices(n);precision=np.empty((n,n))
            precision[indices]=data['cov'];precision[indices[::-1]]=data['cov']
        return float(weights@cho_solve((cholesky(precision,lower=True),True),weights))
    stat=variance('STATONLY')
    out={}
    for key in ['BS21','EFF_ZSPEC','MASSLOC']:
        value=variance(key)-stat
        assert value>=-1e-10
        out[key]=dict(variance_increment_mag2=value,projected_RMS_mmag=1000*math.sqrt(max(0.,value)))
    return dict(statistical_variance_mag2=stat,systematics=out,
        interpretation='Dovekie-only projection of C_stat+one minus C_stat on the arithmetic low-minus-high matched-event weights. Released weights/scalings are retained. This is an unsigned response scale for a variation within DES. It cannot give a signed causal allocation of a difference between two pipelines.')


def union_sample(path):
    mat=np.asarray(fits.getdata(path),dtype=float)
    z=mat[0,1:];mu=mat[1:,0];precision=mat[1:,1:]
    assert np.all(np.diff(z)>0) and np.allclose(precision,precision.T)
    cov=cho_solve((cholesky(precision,lower=True),True),np.eye(len(z)))
    return z,mu,cov,precision


def node_tests(sky,z,mu,cov,precision):
    union=copy(sky);union.mb=mu;union.zhel=z;union.nz=-np.log1p(z)
    union.sn_chol=cholesky(cov,lower=True);union.ones=t.white(union.sn_chol,np.ones(len(z)))
    models={}
    for name,kind,include_boundary in [('LCDM','LCDM',False),('CPL','CPL',False),
        ('LCDM_step',t.STEP,False),('CPL_step',t.CPL_STEP,False),
        ('LCDM_step_through_0.1',t.STEP,True),('CPL_step_through_0.1',t.CPL_STEP,True)]:
        union.anchor=(z<=.10000001 if include_boundary else z<.09999999)
        cpl=kind in ('CPL',t.CPL_STEP)
        starts=[np.r_[prev.SEED,w,wa] for w,wa in [(-1.,0.),(-.7,-1.)]] if cpl else [prev.SEED]
        opts=[t.record(union,kind,t.fit_fast(union,kind,x)) for x in starts]
        record=min(opts,key=lambda opt:opt['chi2'])
        record['n_offset_nodes']=int(sum(union.anchor)) if kind in (t.STEP,t.CPL_STEP) else 0
        keys=t.keys_limits(kind)[0];pars=np.array([record['parameters'][k] for k in keys])
        model_distance=union.predictions('CPL' if cpl else 'LCDM',pars)[2]
        corrected=model_distance-mu+record['SN_nuisance']['SN_intercept_mag']+record['SN_nuisance'].get('low_z_shift_mag',0)*union.anchor
        assert abs(corrected@precision@corrected-record['chi2_blocks']['SN'])<1e-7
        record['delta_chi2']=record['chi2']-models.get('LCDM',record)['chi2']
        record['delta_AIC']=record['AIC']-models.get('LCDM',record)['AIC']
        models[name]=record
    return models


def sn_only(z,mu,cov):
    # Low-z matter+DE geometry. The free common intercept absorbs H0 and the distance zero point.
    nodes,weights=np.polynomial.legendre.leggauss(64)
    zz=z[:,None]*(1+nodes)/2
    chol=cholesky(cov,lower=True);ones=t.white(chol,np.ones(len(z)))
    output={}
    for name,cpl,step in [('LCDM',False,False),('CPL',True,False),('LCDM_step',False,True),('CPL_step',True,True)]:
        X=np.column_stack([ones,t.white(chol,(z<.09999999).astype(float))]) if step else ones[:,None]
        def evaluate(x):
            om=x[0];w0,wa=x[1:] if cpl else (-1.,0.)
            de=(1+zz)**(3*(1+w0+wa))*np.exp(-3*wa*zz/(1+zz))
            dm=(1+z)*z/2*((1/np.sqrt(om*(1+zz)**3+(1-om)*de))@weights)
            raw=t.white(chol,5*np.log10(dm)-mu);beta=np.linalg.lstsq(X,-raw,rcond=None)[0]
            return raw+X@beta,beta
        start=[.3,-1,0] if cpl else [.3]
        limits=([.05,-2.5,-5],[.6,.0,2]) if cpl else ([.05],[.6])
        fit=least_squares(lambda x:evaluate(x)[0],start,bounds=limits,ftol=1e-12,xtol=1e-12)
        r,beta=evaluate(fit.x);val=float(r@r);k=len(start)+len(beta)
        output[name]=dict(chi2=val,n=len(z),k=k,AIC=val+2*k,parameters=fit.x.tolist(),nuisance=beta.tolist(),
                          active_bounds=fit.active_mask.tolist(),delta_chi2=val-output.get('LCDM',{'chi2':val})['chi2'])
    return output


def union_analysis(sky):
    result={}
    for release,file in [('Union3','rubin_mu_mat_union3_cosmo=2_mu.fits'),
                         ('Union3.1 sensitivity','rubin_mu_mat_union3.1_UNITY1.8_template_cosmo=2_0_mu.fits')]:
        z,mu,cov,precision=union_sample(CACHE/file)
        result[release]=dict(z=z.tolist(),mu=mu.tolist(),covariance=cov.tolist(),joint=node_tests(sky,z,mu,cov,precision),
                             SN_only=sn_only(z,mu,cov))
    zcmb,mb=np.loadtxt(CACHE/'cobaya_lcparam_full.txt',usecols=(1,4),unpack=True)
    cov_mirror=np.loadtxt(CACHE/'cobaya_mag_covmat.txt');n=int(cov_mirror[0]);ref=result['Union3']
    mirror=dict(max_z_diff=float(max(abs(zcmb-ref['z']))),max_mu_diff=float(max(abs(mb-ref['mu']))),
                max_cov_diff=float(np.max(abs(cov_mirror[1:].reshape(n,n)-ref['covariance']))))
    assert mirror['max_z_diff']<5.1e-7 and mirror['max_mu_diff']<5.1e-7 and mirror['max_cov_diff']<1e-12
    return dict(releases=result,cobaya_mirror=mirror,
        method='Fit original Rubin FITS node redshifts and distance moduli with the inverse covariance in its lower-right block. Cobaya independently distributes the same data rounded in text. Joint fits use the exact Phase 13 analysis choices, including a Gaussian compressed PR3 primary, 13 DR2 BAO, nine PR4 lensing bands, eBOSS growth and zero cross-block covariance. Absolute distance offset profiled. A strict z<0.1 node step affects only z=0.05. Including the z=0.1 node is reported separately. These compressed spline nodes cannot implement an individual low-z survey/camera step. Union is a separate hierarchical processing of overlapping observations. Union3.1/UNITY1.8 is a separate sensitivity run. SN-only fits assume flat dust plus smooth dark energy, with free magnitude normalization. Bounds on Omega_m, w0, wa for SN-only are [0.05,0.6], [-2.5,0], [-5,2].')


def collect():
    sources,skies,ds,pp,matches,discrepant=inputs()
    rows=per_event(ds,pp,matches);conflicts=per_event(ds,pp,discrepant)
    q=split_summary(rows)
    return dict(schema='phase16.1',sources=sources,matched_events=rows,sample=q,correction_columns=grid_columns(ds,pp),
        conflicting_redshifts=conflicts,inclusive_redshift_sensitivity=split_summary(rows+conflicts),
        exact_rationals=exact_gap(ds,pp,matches),regression=regression(rows),expanded_regressions=expanded_diagnostics(rows),full_curve=full_curve(ds,pp,rows),redshift_standardization=sample_mix(ds,pp,rows),
        Dovekie_systematic_projections=projected_systematics(ds,rows),Union=union_analysis(skies['Dovekie']),
        units='All event corrections, binned means and regression responses in millimagnitudes. Raw correction is subtracted by each catalog. Distances, fit intercepts, anchor parameters and catalog column inventories retain magnitude/native units. All contrasts use equal weights per matched event unless labeled otherwise. Distant DES sample is selected by being measured in both catalogs. Counts refer to Hubble diagram light curves for unpaired catalogs.',
        literature={'original_comparison':'https://arxiv.org/abs/2408.07175','legacy_controlled_simulations':'https://arxiv.org/abs/2501.06664',
             'harmonized_sample':'https://arxiv.org/abs/2609.05053','Dovekie_bias_projection':'https://arxiv.org/abs/2612.06929',
             'Union3':'https://arxiv.org/abs/2311.12098','Union3.1':'https://arxiv.org/abs/2601.19424'},
        identification_limit='Separate catalog corrections are observed exactly as published. Recovering the contribution of a physical dust parameter or a spectroscopic selection function requires controlled simulation changes with calibration, training, sample cuts and every other ingredient held fixed. The DES PIPPIN config lists separate low-z, Foundation and DES bias simulations. Legacy controlled results and the harmonized Unite analysis give relevant context, not a transfer of fractional attribution to Dovekie.')


def plot(data):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False})
    fig,axes=plt.subplots(2,2,figsize=(12.5,9.4))
    fig.subplots_adjust(left=.16,right=.97,bottom=.09,top=.86,hspace=.47,wspace=.47)
    navy='#20364c';teal='#007c78';orange='#b04d32';grey='#61717c'
    fig.text(.055,.955,'Where the supernova bias corrections diverge',fontsize=23,weight='bold',color=navy)
    fig.text(.055,.908,'340 repeated explosions  ·  two full catalogs  ·  an independent processing check with Union3',fontsize=12,color=grey)
    a,b,c,d=axes.ravel()
    for ax,title in zip(axes.ravel(),['Matched events, by survey and redshift','All light curves and the matched subset',
               'Accounting for the 43.24 mmag difference','Union3 likelihood sensitivity']):
        ax.set_title(title,loc='left',weight='bold',fontsize=13,color=navy,pad=12)
    q=data['sample'];groups=q['near_by_survey']
    items=[(k,groups[k]) for k in groups if 'combined' not in k]
    for row in q['distant_by_z']:
        if row['D_mmag']['n']:
            l,u=row['z_interval'];items.append((f'DES {l:.2f}–{u:.2f}',row))
    for i,(key,g) in enumerate(items):
        v=g['D_minus_P_mmag']['mean'];a.plot([0,v],[i,i],c=teal if i<6 else orange,lw=2)
        a.scatter(v,i,c=teal if i<6 else orange,s=22)
    a.axvline(0,c=grey,lw=.7);a.axhline(5.5,c='#d2dbdc',lw=.7)
    a.set(yticks=range(len(items)),yticklabels=[f"{k}  ({v['D_mmag']['n']})" for k,v in items],
          xlabel='Mean recorded correction, Dovekie − Pantheon+ (mmag)')
    a.invert_yaxis()
    bins=data['full_curve']['bins']
    for name,col in [('Dovekie',teal),('Pantheon+',orange)]:
        for sample,style in [('all','-'),('matched','--')]:
            vals=[(sum(row['interval'])/2,row[name][sample]['mean']) for row in bins if row[name][sample]['n']]
            b.plot(*zip(*vals),ls=style,marker='o' if sample=='all' else '.',ms=4,color=col,label=f'{name} {sample}')
    b.axhline(0,lw=.7,c=grey);b.axvline(.1,c='#b3bfc4',lw=.8)
    b.set(xscale='log',xlabel='Redshift bin midpoint',ylabel='Mean recorded correction (mmag)',xticks=[.025,.1,.25,.7,1.5],
          xticklabels=['.025','.1','.25','.7','1.5'])
    b.legend(loc='lower left',frameon=False,fontsize=8)
    rr=data['regression'];v=rr['pooled_common_slope'];noz=rr['sensitivity']['without_redshift']
    labels=['Color','Stretch','Host mass','Redshift','Group intercept'];yy=np.arange(5)
    def series(f):return [f['covariate_mix_mmag'].get(k,np.nan) for k in FEATURES]+[f['remaining_group_intercept_mmag']]
    c.scatter(series(v),yy-.12,color=teal,s=35,label='With redshift')
    c.scatter(series(noz),yy+.12,marker='D',color=orange,s=25,label='Without redshift')
    c.set(yticks=yy,yticklabels=labels,xlabel='Contribution under linear common slopes (mmag)',ylim=(4.6,-.6))
    c.axvline(0,color=grey,lw=.7);c.legend(frameon=False,fontsize=9,loc='upper right')
    models=data['Union']['releases']['Union3']['joint']
    rows=['LCDM_step','LCDM_step_through_0.1','CPL','CPL_step']
    gains=[-models[k]['delta_chi2'] for k in rows]
    d.barh(range(4),gains,color=[grey,grey,teal,teal],height=.5)
    for i,value in enumerate(gains):d.text(value+.25,i,f'{value:.2f}',va='center',fontsize=9,color=navy)
    d.set(yticks=range(4),yticklabels=['Step, z < 0.1','Step, z ≤ 0.1','Evolving w','Evolving w + step¹'],
          xlabel='χ² gain over flat ΛCDM, joint fit',xlim=(0,max(gains)*1.2))
    d.invert_yaxis()
    fig.text(.055,.025,'Bias corrections are subtracted from distances. Full catalogs have different selection functions.  ¹ The strict cut moves one spline node.',fontsize=9,color=grey)
    fig.savefig(FIG,dpi=185,bbox_inches='tight',facecolor='white')
    plt.close(fig)


def verify(data):
    prev.equivalent(data,collect())
    src,skies,ds,pp,matches,conflicts=inputs()
    q=data['sample'];assert len(ds)==1820 and len(pp)==1590 and len(matches)==340
    assert len(conflicts)==2 and {r['CID'] for r in conflicts}=={'1304442','1306980'}
    assert [q[k]['D_mmag']['n'] for k in ('near','distant')]==[191,149]
    assert sum(r['D_mmag']['n'] for r in q['distant_by_z'])==149
    assert abs(sum(q['contribution_by_near_survey_mmag'].values())+q['distant']['D_minus_P_mmag']['mean']-q['signed_distance_contribution_mmag'])<1e-9
    reference=json.loads(prev.RESULT.read_text())['paired']['all']['equal_weight']['standardization_decomposition_mag']['subtracted_catalog_bias']*1000
    exact=float(Fraction(data['exact_rationals']['signed_distance_contribution_mmag']))
    np.testing.assert_allclose(exact,[q['signed_distance_contribution_mmag'],reference],rtol=1e-12)
    for name in ['within_near','within_distant','near_with_survey_intercepts']:
        fit=data['regression'][name]
        assert abs(fit['fixed_only_R2']+sum(fit['Shapley_R2'].values())-fit['R2'])<1e-9
    for fit in [data['regression']['pooled_common_slope'],data['regression']['separate_slope_symmetric'],
                *data['regression']['sensitivity'].values()]:
        assert abs(fit['sum_mmag']-exact)<1e-7
    for name,target in [('Dovekie',1820),('Pantheon+',1590)]:
        bins=data['full_curve']['bins'];assert sum(b[name]['all']['n'] for b in bins)==target
        assert sum(b[name]['matched']['n'] for b in bins)==340
        assert all(b[name]['all']['n']==b[name]['matched']['n']+b[name]['other']['n'] for b in bins)
    # Independent direct precision-matrix projections of the cosmology-profiled Union3 nuisance values.
    for label,file in [('Union3','rubin_mu_mat_union3_cosmo=2_mu.fits'),('Union3.1 sensitivity','rubin_mu_mat_union3.1_UNITY1.8_template_cosmo=2_0_mu.fits')]:
        z,mu,_,precision=union_sample(CACHE/file);sky=copy(skies['Dovekie']);sky.zhel=z;sky.nz=-np.log1p(z)
        for key,row in data['Union']['releases'][label]['joint'].items():
            model='CPL' if key.startswith('CPL') else 'LCDM'
            pars=np.array([row['parameters'][k] for k in t.keys_limits(model)[0]])
            X=np.ones((len(z),1))
            if 'step' in key:
                X=np.column_stack([X,(np.arange(len(z))<row['n_offset_nodes'])])
            y=mu-sky.predictions(model,pars)[2];beta=np.linalg.solve(X.T@precision@X,X.T@precision@y)
            np.testing.assert_allclose(beta,[row['SN_nuisance']['SN_intercept_mag']]+([row['SN_nuisance']['low_z_shift_mag']] if X.shape[1]>1 else []),atol=1e-8)
            assert abs((y-X@beta)@precision@(y-X@beta)-row['chi2_blocks']['SN'])<1e-7
    assert FIG.read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    print(f'Verified {len(src)} pinned files, rational matched contrast, all survey and redshift counts, regression decompositions, Union node fits, independent precision-matrix replay and figure.',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build',action='store_true');parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    if args.build:
        data=collect();plot(data)
        RESULT.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    if args.verify or not args.build:verify(json.loads(RESULT.read_text()))


if __name__=='__main__':
    main()
