"""Replay the DESI data products and the conditional scalar–tensor expansion diagnostic."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import time
from urllib.request import urlopen

import numpy as np
from phase9_desi_chains import BASE, MG_MANIFEST, ROOT, manifest, digest, directory, fetch

RESULT=ROOT/'results/phase11_cosmic_cage.json'
FIG=ROOT/'plots/phase11_cosmic_cage.png'
PHASE9=ROOT/'results/phase9_desi_chains.json'
MG_BASE=MG_MANIFEST.rsplit('/',1)[0]+'/'


def products(cache9):
    out=[]
    for group,base in [('MG',MG_BASE),('DR2',BASE['DR2'])]:
        items,_=manifest(cache9,group)
        for name,pin in sorted(items.items()):
            mg=name.startswith('cobaya/base_mu_sigma/desi-')
            bins=name.startswith('cobaya/base_w-binned-3uniform/')
            if not (mg if group=='MG' else bins):continue
            if name.rsplit('/',1)[1] not in [*(f'chain.{i}.txt' for i in range(1,5)),
                                             'chain.updated.yaml','chain.margestats']:continue
            out.append(dict(group=group,path=name,url=base+name,sha256=pin))
    return out


def acquire(entry,cache):
    dst=cache/entry['group']/(entry['path']+'.gz')
    if dst.exists():return dst
    dst.parent.mkdir(parents=True,exist_ok=True)
    tmp=dst.with_suffix('.part')
    for attempt in range(4):
        try:
            h=hashlib.sha256()
            url=entry['url']+(f'?phase11_retry={attempt}' if attempt else '')
            with urlopen(url,timeout=100) as src,gzip.open(tmp,'wb',compresslevel=1) as out:
                while block:=src.read(1024*1024):
                    h.update(block);out.write(block)
            if h.hexdigest()!=entry['sha256']:raise ValueError('Hash mismatch at '+entry['url'])
            tmp.replace(dst)
            return dst
        except (OSError,ValueError):
            if attempt==3:raise
            time.sleep(2**attempt)


from decimal import Decimal
from itertools import combinations
from collections import defaultdict
from phase9_desi_chains import PINS


def read_segment(entry, path, columns, discard):
    opener = gzip.open if path.suffix == '.gz' else open
    hasher = hashlib.sha256()
    with opener(path, 'rb') as stream:
        header = stream.readline()
        hasher.update(header)
        names = header.decode().lstrip('#').split()
        indices = [names.index(k) for k in ['weight', *columns]]
        limit = max(indices) + 1
        numeric, weights = [], []
        for line in stream:
            hasher.update(line)
            if not line.strip() or line.startswith(b'#'):
                continue
            tokens = line.split(None, limit)
            weights.append(Decimal(tokens[indices[0]].decode()))
            numeric.append([float(tokens[k]) for k in indices[1:]])
    if hasher.hexdigest() != entry['sha256']:
        raise ValueError('Source checksum failed: ' + entry['url'])
    n = len(weights)
    skip = round(discard * n)
    assert all(w.is_finite() and w >= 0 for w in weights)
    values = np.array(numeric)
    assert np.isfinite(values).all()
    return (values[skip:], weights[skip:], dict(url=entry['url'], sha256=entry['sha256'],
            source_rows=n, burn_rows=skip, used_rows=n-skip,
            has_free_w_wa=('w' in names and 'wa' in names)))


def quant(values, weights, probs=(.05,.5,.95)):
    order = np.argsort(values)
    cum = np.cumsum(weights[order])
    return [float(values[order[np.searchsorted(cum, p*cum[-1])]]) for p in probs]


def select(mask, weights):
    total = Q(sum(weights))
    kept = Q(sum(w for w, k in zip(weights, mask) if k))
    return dict(total_rows=len(weights), kept_rows=int(sum(mask)), total_weight=str(total),
                kept_weight=str(kept), fraction=str(kept/total), percent=float(100*kept/total))


EDGES = np.array([.7, 1.4, 2.1, 10.0])


def bin_enclosure(plateaus, left, right):
    # Eq. (13). Each switch increases, including the last return to fixed w=-1.
    diff = np.diff(plateaus, axis=1)
    lo = (1 + np.tanh((left-EDGES)/.02))/2
    hi = (1 + np.tanh((right-EDGES)/.02))/2
    return (plateaus[:,0] + np.minimum(diff*lo, diff*hi).sum(axis=1),
            plateaus[:,0] + np.maximum(diff*lo, diff*hi).sum(axis=1))


def bin_nonphantom(plateaus):
    lower = np.full(len(plateaus),np.inf)
    sampled = lower.copy()
    grid = np.linspace(0,2,41)
    for left,right in zip(grid[:-1],grid[1:]):
        lo,_ = bin_enclosure(plateaus,left,right)
        lower = np.minimum(lower,lo)
        sampled = np.minimum(sampled,bin_enclosure(plateaus,left,left)[0])
    sampled = np.minimum(sampled,bin_enclosure(plateaus,2,2)[0])
    safe = lower > -1+1e-12
    fails = sampled < -1-1e-12
    return safe, ~(safe|fails)


def history_bound(om, pars, binned=False):
    """Weak-form NEC bound for dust plus the released late-time effective w history."""
    assert ((om>0)&(om<1)).all()
    best = np.zeros(len(om))
    zgrid = [0,.15,.30,.50,.65,.75,.9,1.15,1.35,1.45,1.65,1.8,2.]
    for zl,zr in combinations(zgrid,2):
        l,r = np.log1p([zl,zr])
        width = r-l
        if binned:
            wlo, whi = bin_enclosure(pars,zl,zr)
            # Eq. (13) is a convex combination of plateaus for ordered edges.
            dmin = np.exp(3*(1+pars.min(axis=1))*r)
            dmax = np.exp(3*(1+pars.max(axis=1))*l)
        else:
            w0,wa = pars.T
            wl,wr = w0+wa*zl/(1+zl),w0+wa*zr/(1+zr)
            wlo,whi = np.minimum(wl,wr),np.maximum(wl,wr)
            dmin = np.exp(3*((1+w0+wa)*r-wa*zr/(1+zr)))
            dmax = np.exp(3*((1+w0+wa)*l-wa*zl/(1+zl)))
        # On cells with whi<-1 the dark-energy density decreases into the past.
        e2lo = om*np.exp(3*l)+(1-om)*dmin
        e2hi = om*np.exp(3*r)+(1-om)*dmax
        abs_h = 1.5*np.maximum(1,np.abs(1+wlo))
        p_ratio = np.exp(l-r)*np.sqrt(e2lo/e2hi)
        source = 1.5*np.maximum(0,-1-whi)*(1-om)*dmin/e2hi
        norm = 1/width+(1+abs_h)/8+(abs_h+4.5)*width/30
        best = np.maximum(best,source*p_ratio*(width/30)/norm)
    return best


def cpl_constant_deficit(om,w0,wa):
    """Sharp constant-offset threshold P=max_z[-(1+w)rho_DE/rho_m] on [0,2]."""
    def value(t):
        w=w0-wa*np.expm1(-t)
        ratio=(1-om)/om*np.exp(3*((w0+wa)*t+wa*np.expm1(-t)))
        return -(1+w)*ratio
    limit=np.log(3)
    result=np.maximum.reduce([np.zeros(len(om)),value(0),value(limit)])
    winf=w0+wa
    discr=1-3*winf
    for sign in (-1,1):
        ws=(-1+sign*np.sqrt(np.maximum(0,discr)))/3
        a=np.divide(winf-ws,wa,out=np.ones_like(wa),where=wa!=0)
        interior=(wa!=0)&(discr>=0)&(a>=1/3)&(a<=1)
        t=-np.log(np.clip(a,1/3,1))
        result=np.maximum(result,np.where(interior,value(t),0))
    return result


def binned_constant_test(om,pars,known,possible):
    """Refine undecided rows using ranges of P=-(1+w)rho_DE/rho_m on closed cells."""
    accepted=known.copy()
    rejected=~possible
    refinements=[]
    for n in (192,768,3072,12288,49152,196608,786432):
        idx=np.flatnonzero(~(accepted|rejected))
        if not len(idx):break
        m,ws=om[idx],pars[idx]
        dt=np.log(3)/n
        loglo=np.log((1-m)/m)-1e-13
        loghi=loglo+2e-13
        high=np.zeros(len(idx));low=high.copy()
        nodes=np.linspace(0,np.log(3),n+1)
        # Each switch is monotone. Vectorize the redshift cells for sparsely populated refinements.
        switches=(1+np.tanh((np.expm1(nodes)[:,None]-EDGES)/.02))/2
        jumps=np.diff(ws,axis=1)
        for j in range(0,n,128):
            stop=min(n,j+128)
            a=switches[j:stop];b=switches[j+1:stop+1]
            wlo=ws[:,:1]+np.maximum(jumps,0)@a.T+np.minimum(jumps,0)@b.T-1e-12
            whi=ws[:,:1]+np.maximum(jumps,0)@b.T+np.minimum(jumps,0)@a.T+1e-12
            endlo=loglo[:,None]+np.cumsum(3*wlo*dt-2e-14,axis=1)
            endhi=loghi[:,None]+np.cumsum(3*whi*dt+2e-14,axis=1)
            rlo=np.exp(np.minimum(endlo,np.column_stack([loglo,endlo[:,:-1]])))
            rhi=np.exp(np.maximum(endhi,np.column_stack([loghi,endhi[:,:-1]])))
            high=np.maximum(high,np.max(np.maximum(0,-1-wlo)*rhi,axis=1))
            low=np.maximum(low,np.max(np.maximum(0,-1-whi)*rlo,axis=1))
            loglo=endlo[:,-1];loghi=endhi[:,-1]
        accepted[idx[high<.06-1e-12]]=True
        rejected[idx[low>.06+1e-12]]=True
        refinements.append(dict(cells=n,tested=len(idx),undecided=int(sum(~(accepted|rejected)))))
    return accepted,~(accepted|rejected),refinements


def min_quadratic(a,b,c,end):
    """Minimum of a*x²+b*x+c over [1,end], including a possible interior vertex."""
    vertex=np.divide(-b,2*a,out=np.ones_like(end),where=a>0)
    x=np.clip(vertex,1,end)
    return np.minimum.reduce([a+b+c,(a*end+b)*end+c,(a*x+b)*x+c])


def response_closure(mu,s,om,weights):
    """Necessary homogeneous and quasi-static conditions in the late-time DESI template."""
    b=1-om
    xmax=1+26*om
    assert ((om>0)&(om<1)).all()
    # On s<0 both kinetic defects have positive prefactors multiplying these quadratics.
    ej=min_quadratic(1.,9*b+15*s,2*s*s-3*b*s,xmax)
    es=min_quadratic(1.,9*b+6*s,2*s*s+6*b*s,xmax)
    jordan=(s<0)&(s>-1)&(ej>=0)
    stable=(s<0)&(s>-1)&(es>0)
    excess=mu-s
    force=min_quadratic(-3*s-excess,-3*s*(s-b)-excess*(9*b+6*s),
                        3*b*s*s-excess*(6*b*s+2*s*s),xmax)
    # s=0 has a static background; the division by the scalar velocity degenerates.
    # The data have no exact s=0 rows. Verify this instead of assigning such a limit.
    assert not np.any(s==0)
    return dict(stable_background=select(stable,weights),
                jordan_KX_background=select(jordan,weights),
                stable_with_force=select(stable&(excess>=0)&(force>=0),weights),
                jordan_with_force=select(stable&jordan&(excess>=0)&(force>=0),weights))


def study(parts, kind):
    values = np.concatenate([x[0] for x in parts])
    weights = [w for x in parts for w in x[1]]
    wt = np.array(weights,dtype=float)
    out = dict(segments=[x[2] for x in parts],rows=len(wt))
    if kind=='mg':
        mu,sig,om = values.T
        out.update(mu0_q05_50_95=quant(mu,wt),Sigma0_q05_50_95=quant(sig,wt),
                   means=np.average(values[:,:2],axis=0,weights=wt).tolist(),
                   template_closure=response_closure(mu,sig,om,weights),
                   conformal_force_ordering=select(mu>=sig,weights),
                   jordan_positive_scalar_response=select((sig>-1)&(mu>=sig)&(3*mu-4*sig<=1),weights))
        return out
    om = values[:,0]
    pars = values[:,1:]
    if kind=='bins':
        pars = np.column_stack((pars,-np.ones(len(pars))))
        safe, undecided = bin_nonphantom(pars)
        out['constant_F_no_phantom_z2'] = select(safe,weights)
        out['unresolved_interval_test'] = select(undecided,weights)
    else:
        w0,wa = pars.T
        out['constant_F_no_phantom_z2'] = select((w0>=-1)&(3*(1+w0)+2*wa>=0),weights)
    b = history_bound(om,pars,binned=kind=='bins')
    assert ((b>=0)&(b<1)).all()
    out['GW_excursion_lower_q05_50_95'] = quant(b,wt)
    out['lensing_excursion_lower_q05_50_95'] = quant(b*(2-b),wt)
    good,exc,frozen,margin=quadratic_witness(om,pars,kind=='bins')
    out['BBN_screened_constant_cosmological_offset'] = {
        'sufficient_fraction_at_G_ratio_0_94':select(frozen[0],weights),
        'possible_fraction_for_G_ratio_in_0_94_to_1_05':select(frozen[1],weights)}
    if kind=='cpl':
        deficit=cpl_constant_deficit(om,*pars.T)
        assert np.min(abs(deficit-.06))>1e-12
        allowed=deficit<=.06
        assert np.all(~frozen[0]|allowed) and np.all(~allowed|frozen[1])
        out['BBN_screened_constant_cosmological_offset'].update(
            sharp_CPL_fraction=select(allowed,weights),
            minimum_lensing_deficit_q05_50_95=quant(deficit,wt))
    else:
        accepted,unclear,steps=binned_constant_test(om,pars,*frozen)
        out['BBN_screened_constant_cosmological_offset'].update(
            binned_certified_pass=select(accepted,weights),binned_undecided=select(unclear,weights),
            refinement=steps)
    out['quadratic_canonical_witness'] = {
        'eligible':select(good,weights),
        **margin,
        'max_F_excursion_of_explicit_witness_q05_50_95_on_eligible':quant(exc[good],wt[good]),
        'worst_F_ratio_at_z2_among_eligible':float(1-np.max(exc[good]))}
    fj,ue=cell_pinch(om,pars,kind=='bins')
    out['cell_enclosure']=dict(jordan_F_q05_50_95=quant(fj,wt),
        jordan_lensing_q05_50_95=quant(fj/(1+fj),wt),
        jordan_siren_if_anchored_q05_50_95=quant(-np.expm1(-.5*np.log1p(fj)),wt),
        stable_U_q05_50_95=quant(ue,wt),
        stable_lensing_q05_50_95=quant(ue*(2-ue),wt))
    estimates=sine_bounds(om,pars,kind=='bins')
    for key,v in estimates.items():
        out[key+'_sine_quadrature_q05_50_95']=quant(v,wt)
    return out


def read_data(cache,cache9):
    old = json.loads(PHASE9.read_text())
    expansion,mg,bins = {},{},{}
    for name,data in old['datasets'].items():
        release,sn = name.split('_')
        parts = []
        for i,e in enumerate(data['segments'],1):
            path=fetch(cache9/release/sn/f'chain.{i}.txt',e['url'],e['sha256'])
            parts.append(read_segment(e,path,['omegam','w','wa'],.3 if release=='DR2' else 0))
        expansion[name]=study(parts,'cpl')
        new=expansion[name]['constant_F_no_phantom_z2']
        prev=data['cuts']['z2']
        assert new['kept_weight']==prev['kept_weight'] and new['total_weight']==prev['total_weight']
    grouped = defaultdict(list)
    aux=[]
    for e in products(cache9):
        path=acquire(e,cache)
        if e['path'].endswith('.txt'):
            grouped[e['group'],path.parent.name].append((e,path))
        else:
            with gzip.open(path,'rb') as stream:
                assert hashlib.file_digest(stream,'sha256').hexdigest()==e['sha256']
            aux.append(e)
    for (g,name),files in grouped.items():
        assert len(files)==4
        ismg=g=='MG'
        cols=['mu0','Sigma0','omegam'] if ismg else ['omegam',*[f'w_bin_{i}' for i in range(4)]]
        parts=[read_segment(e,path,cols,.30) for e,path in files]
        (mg if ismg else bins)[name]=study(parts,'mg' if ismg else 'bins')
    return dict(expansion=expansion,binned=bins,modified_gravity=mg,
                auxiliary_sources=aux,manifest_sha256=PINS)


def evidence():
    def probe(value,source,scope):
        return dict(measurement=value,source=source,interpretation=scope)
    return {
        'LLR':probe('dlnG/dt=(7.1 +/- 7.6)e-14 /year',
                    'https://doi.org/10.1088/1361-6382/aa8f7a',
                    'Hofmann & Müller, lunar ephemeris fit; local secular time derivative.'),
        'MESSENGER':probe('dln(G M_sun)/dt=(-6.13 +/- 1.47)e-14 /year; |dlnG/dt|<4e-14 /year',
                    'https://doi.org/10.1038/s41467-017-02558-1',
                    'Mercury ranging constrains GM; the G inference uses solar mass-loss physics.'),
        'Cassini':probe('gamma_PPN-1=(2.1 +/- 2.3)e-5','https://doi.org/10.1038/nature01997',
                    'Solar-conjunction time delay. Mapping to cosmological F requires a scalar charge, range and local environment.'),
        'Double_Pulsar':probe('Pdot_b,int=-1.247752(79)e-12; radiative decay / GR=0.999963(63)',
                    'https://doi.org/10.1103/PhysRevX.11.041050',
                    'J0737-3039A/B tests damping with component sensitivities, masses, dipole radiation and spin-down mass loss. Conditional drift estimate below.'),
        'pulsar_translation':dict(source='https://arxiv.org/abs/2612.03375',comparison='Joint J1713+0747 and J1946+2052 analysis: (-1.1 +/- 5.1)e-13 /year (68.3%).',
                    J0737_assumptions='Set dipole and all non-GR damping corrections to zero, use approximately equal sensitivities s=0.16 m_A/1.33, retain the GR mass calibration and linearize Pdot_b^G=-(2-5s)P_b Gdot/G. This is an illustrative single-system translation.',
                    J0737_center_per_year=-(.999963-1)*(-1.247782e-12/.999963)*31557600/((2-5*.16*1.3381/1.33)*.10225156248*86400),
                    J0737_sigma_per_year=.000063*(1.247782e-12/.999963)*31557600/((2-5*.16*1.3381/1.33)*.10225156248*86400)),
        'BBN':probe('G_BBN/G0=0.98 +/- 0.06 (BBN only); 0.99 +0.06/-0.05 (with baryon-density prior), 95.4%',
                    'https://arxiv.org/abs/1910.10730','Effective expansion strength at nucleosynthesis. Extrapolating a late-time function from z<=2 requires an early-history model.'),
        'helioseismology':probe('dlnG/dt=(1.25 +/- 0.30)e-13 /year','https://arxiv.org/abs/1707.01866',
                    'BiSON solar frequency ratios and calibrated solar evolution under a power-law G(t). A universal luminosity exponent of 7.3 is not an input.'),
        'Planck_PR4':probe('sigma8 Omega_m^0.25=0.599 +/- 0.016 (68%)','https://arxiv.org/abs/2206.07773',
                    'NPIPE lensing with weak priors and abundance data, base LCDM.'),
        'ACT_DR6':probe('S8=0.840 +/- 0.028 (ACT+BAO); 0.831 +/- 0.023 (ACT+Planck lensing+BAO)',
                    'https://arxiv.org/abs/2304.05203','LCDM clustering amplitude; this is not a direct measurement of Sigma(z).'),
        'DESY3_KiDS1000':probe('S8=0.790 +0.018/-0.014','https://arxiv.org/abs/2305.17173',
                    'Joint cosmic-shear reanalysis; one-dimensional marginal under the survey cosmology.'),
        'DESI_joint_paper':probe('w0waCDM: mu0=-0.24 +0.32/-0.28, Sigma0=0.006 +/- 0.043; LCDM: mu0=0.05 +/- 0.22, Sigma0=0.008 +/- 0.045',
                    'https://arxiv.org/abs/2411.12026','Phenomenological fit in the paper. The six downloaded base_mu_sigma products have fixed LCDM backgrounds.'),
        'GW170817':probe('GW luminosity distance 40 +8/-14 Mpc (90%); NGC 4993 SBF 40.7 +/- 2.4 Mpc',
                    'https://doi.org/10.1103/PhysRevLett.119.161101',
                    'Host distance as used in https://arxiv.org/abs/1811.00364. The ratio of central values is 0.983; individual marginal intervals do not give a ratio likelihood.'),
        'O3':probe('Xi0=1.2 +0.7/-0.7 (flat Xi0); 1.0 +0.4/-0.8 (flat log Xi0), MAP and 68% HDI',
                    'https://arxiv.org/abs/2203.09238','GWTC-3 dark-siren spectral fit; Xi0 is the high-redshift limit in a propagation ansatz.'),
        'O4a':probe('Xi0=1.4 +1.0/-0.4 (68.3%); 1.4 +2.8/-0.6 (90%)',
                    'https://doi.org/10.3847/2041-8213/ae69dd','Version of record, GWTC-4.0, 142 selected events. Fixed background for propagation.'),
        'screening':probe('Screening can restore the GR propagation distance when source and observer are screened.',
                    'https://arxiv.org/abs/1906.12333','Environmental endpoints must be specified before inferring a homogeneous friction integral.')
    }


def metadata():
    return dict(schema='phase11.1',probes=evidence(),
        sources=dict(DR1='https://arxiv.org/abs/2404.03002',DR2='https://arxiv.org/abs/2503.14738',
                     nonparametric='https://arxiv.org/abs/2503.14743',full_shape='https://arxiv.org/abs/2411.12026',
                     public_index='https://data.desi.lbl.gov/doc/releases/dr1/vac/full-shape-cosmo-params/',
                     DR2_search='https://data.desi.lbl.gov/doc/papers/dr2/',
                     DR1_MG_manifest=MG_MANIFEST,DR2_products=BASE['DR2']),
        selection='Eight CPL fits with the Phase 9 release-specific burn (DR1 importance products: none; DR2: first 30% per segment). Six DESI-containing DR1 base_mu_sigma fits and four DR2 uniform-bin fits, analyst burn first round(0.30*n) stored rows per segment. Counts separate by fit. No independent-experiment product of posteriors.',
        release_search='DR1 BAO and full-shape and DR2 BAO indexed manifests; official directories and Zenodo searched. Released DR2 3uniform bins found. No official DR1 binned or DR2 full-shape mu0,Sigma0 MCMC located in this search; no absence claim for other archives. Each downloaded chain carries the SHA-256 of the original text bytes.',
        MG_conventions='DESI mu(a)=1+mu0 Omega_DE(a)/Omega_DE(0) and Sigma(a)=1+Sigma0 Omega_DE(a)/Omega_DE(0). GR has mu0=Sigma0=0. The mu0>=Sigma0 ordering is a conditional quasi-static no-negative-scalar-force check with common normalization and negligible matter anisotropic stress. It does not test the background pinch.',
        binned_convention='Eq. 13 arXiv:2503.14743, four sampled plateaus and a fixed -1 high-z plateau with switches at 0.7,1.4,2.1,10 and smoothing 0.02. Interval lower estimates and point upper witnesses on 0<=z<=2; explicit numerical guard 1e-12.',
        weak_theorem=dict(
            assumptions='Flat homogeneous matter frame, minimally coupled conserved dust, positive F, scalar Einstein-frame NEC. Effective dust+CPL or binned background on [0,2], neglect radiation/neutrino pressure. Same F0 normalizes the GR reference matter density. This last calibration needs a separate local-force check in a theory with unscreened scalar charges.',
            variables='t=ln(1+z), U=sqrt(F0/F)>0, p=exp(t)H/H0, h=dlnH/dt, Om=rho_m/(3 F0 H^2).',
            equation="(p U')'+p h U >= (3/2) p Om U^3. Follows by substituting U in -2F Hdot-rho_m-Fddot+H Fdot+3 Fdot^2/(2F)>=0.",
            adjoint="U^3>=1+3(U-1). For v=U-1, (p v')'+p(h-9 Om/2)v>=-(3/2)p(1+w)Omega_DE. Multiply by q=y^2(1-y)^2 with y=(t-L)/(R-L), integrate twice; q=q'=0 at both endpoints.",
            bound="B=[(3/2)(-1-w_max) Omega_DE,min (p_min/p_max) d/30]/[1/d+(1+|h|_max)/8+(|h|_max+9/2)d/30], d=R-L. Use only strictly phantom intervals. Integral q=d/30, integral |q'|=1/8, integral |q''|=4sqrt(3)/(9d)<1/d.",
            test='Take maximum of conservative bounds over 78 intervals from the listed z grid. Quantiles are weighted float evaluations of the formula; decimal weights in cut tables are summed exactly. The integrated bound is a sufficient certificate for a necessary excursion; its value need not be sharp.',
            grid=[0,.15,.30,.50,.65,.75,.9,1.15,1.35,1.45,1.65,1.8,2.],
            predictions='sup |U-1| >= B and sup |U^2-1| >= 2B-B^2 on [0,2] for 0<=B<1. U is GW/EM distance only in the homogeneous transfer law; U^2 is lensing strength relative to today only in the conformal quasi-static regime with matching normalization.'),
        joint_survival=dict(unscreened=None,solar_system_screened=None,standardized_SN_with_evolving_G=None,
            explanation='These chains do not sample F(z), its present slope, local scalar charges, high-z extension, or progenitor luminosities. Separate CPL and base_mu_sigma posteriors share data and have different priors. A marginal cut, product of marginals, or arbitrary row pairing cannot identify these joint posteriors.',
            SNIa='Conditional on L_std proportional to M_Ch and M_Ch proportional to G_WD^(-3/2), Delta M_B=(15/4)log10(G_WD/G_WD,0), d_app/d_EM=(G_WD/G_WD,0)^(3/4). A distance residual of either sign can be exactly matched with (d_app/d_EM)^(4/3) before gravity/stellar constraints. Refit redshift-resolved SN likelihoods with the stellar response, calibration and covariance to quantify the degeneracy.',
            S8='A background H alone specifies neither the perturbation transfer function nor S8; no shared explanation of the two data sets is established.'),
        forecast=dict(unconditional_minimum_abs_Sigma_phys_minus_1=0,unconditional_minimum_abs_dGW_over_dEM_minus_1=0,
            reason='Constant F and a cosmological constant are members of the theory class. Even on a phantom history only an interval supremum follows; translating to Euclid, Rubin, Simons Observatory or LISA needs redshift/scale kernels, calibration, screening and a likelihood. No instrument-specific detection floor follows.',
            observational_test='Measure a redshift-resolved envelope on the same [0,2] interval as an independent expansion reconstruction. If its uniform upper limit is below the history-specific necessary excursion it rejects that subclass.'))


def sine_bounds(om, pars, binned):
    """Numerical replay of I7 and I5 with common quadrature nodes for every history."""
    from scipy.integrate import quad
    from numpy.polynomial.legendre import leggauss
    # Subdivide at each tanh switch, including narrow flanks, to resolve the derivative.
    breaks = np.array([.62,.68,.7,.72,.78,1.32,1.38,1.4,1.42,1.48,2.02,2.08,2.1,2.12,2.18])
    labels = ['jordan_F','einstein_U']
    answers = {k:np.zeros(len(om)) for k in labels}
    windows = [(0,2),(.15,2),(.3,2),(.45,2),(.60,2),(.7,2),(.85,2),
               (.05,.7),(.5,1.45),(.75,1.95),(1.3,2)]
    nodes,weights=leggauss(16)
    for zl,zr in windows:
        l,r=np.log1p([zl,zr])
        cuts=np.log1p([zl,*breaks[(breaks>zl)&(breaks<zr)],zr]) if binned else np.linspace(l,r,4)
        t=np.concatenate([(a+b)/2+nodes*(b-a)/2 for a,b in zip(cuts[:-1],cuts[1:])])
        wt=np.concatenate([weights*(b-a)/2 for a,b in zip(cuts[:-1],cuts[1:])])
        z=np.expm1(t)
        angle=np.pi*(t-l)/(r-l)
        q=np.sin(angle)**2
        qp=np.pi*np.sin(2*angle)/(r-l)
        qpp=2*(np.pi/(r-l))**2*np.cos(2*angle)
        if binned:
            switches=(1+np.tanh((z[:,None]-EDGES)/.02))/2
            dswitch=(1+z[:,None])*2*switches*(1-switches)/.02
            integrated=np.array([[quad(lambda s:(1+np.tanh((np.expm1(s)-e)/.02))/2,0,v,
                                  points=[np.log1p(e)] if e<np.expm1(v) else [],epsabs=3e-13)[0]
                                  for e in EDGES] for v in t])
        for start in range(0,len(om),512):
            idx=slice(start,start+512)
            m=om[idx,None]
            if binned:
                w0=pars[idx,:1]
                steps=np.diff(pars[idx],axis=1)
                w=w0+steps@switches.T
                dw=steps@dswitch.T
                log_de=3*((1+w0)*t+steps@integrated.T)
            else:
                w0=pars[idx,:1]
                wa=pars[idx,1:2]
                w=w0+wa*(-np.expm1(-t))
                dw=wa*np.exp(-t)
                log_de=3*((1+w0+wa)*t+wa*np.expm1(-t))
            de=(1-m)*np.exp(log_de)
            od=de/(de+m*np.exp(3*t))
            h=1.5*(1+w*od)
            dh=1.5*(dw*od+3*w*w*od*(1-od))
            num=-3*np.sum((1+w)*od*q*wt,axis=1)
            core=qpp-(1+h)*qp-dh*q
            jden=np.sum(abs(core-2*h*q)*wt,axis=1)
            eden=np.sum(abs(core+(h-4.5*(1-od))*q)*wt,axis=1)
            for key,val in [('jordan_F',num/jden),('einstein_U',num/(2*eden))]:
                answers[key][idx]=np.maximum(answers[key][idx],val)
    return answers


def canonical_extension(om,pars,binned,steps):
    """RK4 canonical reconstruction at fixed positive 2X/(F_ref H^2)=10^-3."""
    hstep=np.log(3)/steps
    kinetic=.001
    state=np.zeros((5,len(om)))
    state[0]=1
    minimum=state[0].copy()
    lo_w=pars[:,0]
    differences=np.diff(pars,axis=1) if binned else None
    def deriv(t,state):
        f,ft,logde,_,_=state
        z=np.expm1(t)
        if binned:
            switches=(1+np.tanh((z-EDGES)/.02))/2
            w=lo_w+np.sum(differences*switches,axis=1)
        else:
            w=lo_w+pars[:,1]*(-np.expm1(-t))
        matter=om*np.exp(3*t)
        e2=matter+(1-om)*np.exp(logde)
        od=1-matter/e2
        h=1.5*(1+w*od)
        return np.array([ft,2*h*f-(1+h)*ft-3*(1-od)-kinetic,
                         3*(1+w),np.exp(t)/np.sqrt(e2),np.exp(t)/np.sqrt(matter+1-om)])
    for i in range(steps):
        t=i*hstep
        k1=deriv(t,state)
        k2=deriv(t+hstep/2,state+hstep*k1/2)
        k3=deriv(t+hstep/2,state+hstep*k2/2)
        k4=deriv(t+hstep,state+hstep*k3)
        state+=hstep*(k1+2*k2+2*k3+k4)/6
        minimum=np.minimum(minimum,state[0])
    return minimum,state[0],(state[3]/state[4])**(4/3)


def conditional_models(data,cache,cache9):
    for group in ('expansion','binned'):
        binned=group=='binned'
        for key,rec in data[group].items():
            rows,weights=[],[]
            for i,e in enumerate(rec['segments'],1):
                if binned:
                    path=cache/'DR2'/'cobaya/base_w-binned-3uniform'/key/f'chain.{i}.txt.gz'
                    cols=[f'w_bin_{j}' for j in range(4)]
                else:
                    release,sn=key.split('_')
                    path=cache9/release/sn/f'chain.{i}.txt'
                    cols=['w','wa']
                part,w,_=read_segment(e,path,['H0','omegam',*cols],.3 if e['burn_rows'] else 0)
                rows.append(part);weights.extend(w)
            v=np.concatenate(rows)
            h0,om=v[:,:2].T
            pars=v[:,2:]
            if binned:pars=np.column_stack((pars,-np.ones(len(v))))
            exact_w0=bin_enclosure(pars,0,0)[0] if binned else pars[:,0]
            drift=h0*(31557600/3.0856775814913673e19)*(1-om)*(1+exact_w0)
            rec['SN_only_LCDM_mimic_local_MESSENGER']=select(abs(drift)<4e-14,weights)
            wt=np.array(weights,float)
            rec['SN_only_required_dlnG_per_year_q05_50_95']=quant(drift,wt)
            approx, refined=[],[]
            for start in range(0,len(v),4096):
                s=slice(start,start+4096)
                for n,holder in [(64,approx),(128,refined)]:
                    holder.append(canonical_extension(om[s],pars[s],binned,n))
            low=np.concatenate(approx,axis=1)
            high=np.concatenate(refined,axis=1)
            rec['canonical_reconstruction']={
                'positive_at_nodes_both_meshes':select((high[0]>0)&(low[0]>0),weights),
                'minimum_F_ratio_over_all_fine_nodes_and_rows':float(np.min(high[0])),
                'max_abs_change_F_at_z2_on_mesh_doubling':float(np.max(abs(low[1]-high[1]))),
                'F_z2_q05_50_95':quant(high[1],wt)}
            rec['SN_only_required_GWD_z2_over_today_q05_50_95']=quant(high[2],wt)


def quadratic_witness(om,pars,binned):
    """Continuous-cell sufficient certificate for f=1-A log(1+z)^2, F normalized today."""
    tgrid=np.linspace(0,np.log(3.),49)
    alpha=np.zeros(len(om))
    loglo=np.zeros(len(om))
    loghi=np.zeros(len(om))
    offset=.06/.94
    frozen_margin=np.full(len(om),np.inf)
    possible_constant=np.ones(len(om),dtype=bool)
    min_bracket=np.full(len(om),np.inf)
    for l,r in zip(tgrid[:-1],tgrid[1:]):
        if binned:
            wlo,whi=bin_enclosure(pars,np.expm1(l),np.expm1(r))
        else:
            w0,wa=pars.T
            wl,wr=w0-wa*np.expm1(-l),w0-wa*np.expm1(-r)
            wlo,whi=np.minimum(wl,wr),np.maximum(wl,wr)
        # Enlarge elementary-function interval bounds beyond double rounding.
        wlo-=1e-12;whi+=1e-12
        nextlo=loglo+3*(1+wlo)*(r-l)-1e-13
        nexthi=loghi+3*(1+whi)*(r-l)+1e-13
        delo=(1-om)*np.exp(np.minimum(loglo,nextlo))
        dehi=(1-om)*np.exp(np.maximum(loghi,nexthi))
        olo=delo/(delo+om*np.exp(3*r))
        ohi=dehi/(dehi+om*np.exp(3*l))
        hlo=1.5*(1+np.minimum(wlo*olo,wlo*ohi))
        hhi=1.5*(1+np.maximum(whi*olo,whi*ohi))
        # For constant F/F_ref=1+offset, admissible iff r+2h*offset>=0.
        # h positive throughout is needed to interpret a failure at max offset.
        rlo=3*np.minimum((1+wlo)*olo,(1+wlo)*ohi)
        frozen_margin=np.minimum(frozen_margin,rlo+2*offset*hlo-1e-11)
        rhi=3*np.maximum((1+whi)*olo,(1+whi)*ohi)
        possible_constant&=~((hlo>0)&(rhi+2*offset*hhi < -1e-11))
        tglo=min(l*(1-l),r*(1-r))
        tghi=.25 if l<.5<r else max(l*(1-l),r*(1-r))
        blo=2+2*l+2*np.minimum.reduce([hlo*tglo,hlo*tghi,hhi*tglo,hhi*tghi])-1e-11
        min_bracket=np.minimum(min_bracket,blo)
        deficiency=3*np.maximum(0,-1-wlo)*ohi+1e-11
        alpha=np.maximum(alpha,deficiency/np.maximum(1e-9,blo))
        loglo,loghi=nextlo,nexthi
    alpha+=.001
    excursion=alpha*tgrid[-1]**2
    good=(min_bracket>=1e-9)&(excursion<1-1e-10)
    w_today=bin_enclosure(pars,0,0)[0] if binned else pars[:,0]
    today=2*alpha+3*(1+w_today)*(1-om)
    # A exceeds every cell threshold by at least 0.001.
    floor=.001*min_bracket
    assert np.all(today[good]>=floor[good]-1e-12)
    margin={
        'min_2X_over_Fref_H2_on_interval_conservative':float(np.min(floor[good])),
        'min_2X_over_Fref_H2_today':float(np.min(today[good])),
        'eligible_rows_phantom_today':int(np.sum(good&(w_today < -1))),
    }
    return good,excursion,(frozen_margin>=0,possible_constant),margin


def cell_pinch(om,pars,binned):
    """Conservative numerator and adjoint-norm enclosures with an arbitrary reference F_*."""
    if len(om)>2048:
        return np.concatenate([cell_pinch(om[i:i+2048],pars[i:i+2048],binned)
                               for i in range(0,len(om),2048)],axis=1)
    tgrid=np.linspace(0,np.log(3),49)
    dt=tgrid[1]
    numerator=[]; denominators=[]
    loglo=np.zeros(len(om));loghi=loglo.copy()
    for l,r in zip(tgrid[:-1],tgrid[1:]):
        if binned:
            wlo,whi=bin_enclosure(pars,np.expm1(l),np.expm1(r))
        else:
            w0,wa=pars.T
            wl,wr=w0-wa*np.expm1(-l),w0-wa*np.expm1(-r)
            wlo,whi=np.minimum(wl,wr),np.maximum(wl,wr)
        wlo-=1e-12;whi+=1e-12
        endlo=loglo+3*(1+wlo)*dt-1e-13; endhi=loghi+3*(1+whi)*dt+1e-13
        dlo=(1-om)*np.exp(np.minimum(loglo,endlo));dhi=(1-om)*np.exp(np.maximum(loghi,endhi))
        loglo,loghi=endlo,endhi
        ml=om*np.exp(3*l);mr=om*np.exp(3*r)
        olo=dlo/(dlo+mr);ohi=dhi/(dhi+ml)
        pl=np.exp(l)*np.sqrt(ml+dlo);pr=np.exp(r)*np.sqrt(mr+dhi)
        hlo=1.5*(1+np.minimum(wlo*olo,wlo*ohi))
        hhi=1.5*(1+np.maximum(whi*olo,whi*ohi))
        H=np.maximum(abs(hlo),abs(hhi))
        numerator.append(np.minimum(-3*(1+whi)*ohi*pr,-3*(1+whi)*olo*pl))
        denominators.append([pr,pr*np.maximum(abs(1+hlo),abs(1+hhi)),
                             2*pr*H,pr*(H+4.5*(1-olo))])
    num=np.array(numerator)
    d0,d1,dj,de=np.transpose(denominators,(1,0,2))
    best=np.zeros((2,len(om)))
    for i,j in [(0,48),(5,48),(10,48),(15,48),(20,48),(25,48),(30,48),
                (0,24),(10,36),(16,40),(24,44),(32,48)]:
        width=(j-i)*dt
        y=np.arange(j-i+1)/(j-i)
        # Primitive of sin^2(pi*y) and total variations of q and q' on each cell.
        iq=width*np.diff(y/2-np.sin(2*np.pi*y)/(4*np.pi))
        def variation(fn,turns):
            return np.array([sum(abs(np.diff(fn(np.array([a,*[c for c in turns if a<c<b],b])))))
                             for a,b in zip(y[:-1],y[1:])])
        iq1=variation(lambda x:np.sin(np.pi*x)**2,[.5])
        iq2=variation(lambda x:np.pi/width*np.sin(2*np.pi*x),[.25,.75])
        total=iq@num[i:j]-1e-11
        core=iq1@d1[i:j]+iq2@d0[i:j]+1e-10
        best[0]=np.maximum(best[0],total/(core+iq@dj[i:j]))
        best[1]=np.maximum(best[1],total/(2*(core+iq@de[i:j])))
    return best


def notes():
    return dict(
        binned_constant_test='For the BBN constant-offset subclass the binned test encloses P on progressively finer redshift cells. Tabulated pass weights are exact sums for the conservative mask; undecided rows are carried explicitly.',
        exact_stability_defect="(p U_t)_t+p h U-(3/2)p Omega_m U^3 = p U^3[2X K_X+3 Fdot^2/(2F)]/(2 F_ref H^2), Omega_m=rho_m/(3 F_ref H^2), t=ln(1+z) and dot denotes cosmic time. U/F=U^3/F_ref. For K_X>=0 the defect is at least 3p U_t^2/U. Checked against I9/I10/M5 in the theory verifier.",
        witness_strictness="2X/(F_ref H^2)=3(1+w)Omega_DE+A[2+2t+2h t(1-t)] >= 0.001 min_i B_i>0. At z=0 the kinetic term equals 2A+3(1+w(0))Omega_DE(0), including rows already phantom today. This particular A yields a feasible upper bound on the minimum excursion. The lower bounds use adjoint functionals. The released bin interpolation uses tanh with width 0.02; smooth F(phi) follows on the finite interval.",
        fable_operator='theory/verify/verify_cosmic_cage.py I3,I5,I7. With t=ln(1+z), D=F/F_ref-1, L[D]=(p D_t)_t-2phD <= 3p(1+w)Omega_DE if K_X>=0. F_ref can be the Planck mass inferred by a local GR observer even if F_cos(0) differs.',
        sine_replay='Numerical sin-squared adjoint integral on eleven fixed redshift windows for the Jordan and stable Einstein inequalities. Values are quadrature estimates. For bounded analytic estimates use cell_enclosure.',
        cell_enclosure='Split t=ln(1+z) into 48 equal cells. Enclose w on each cell, enclose ln rho_DE with 3(1+w)dt, and bound matter and p by monotonic endpoint factors. Integrate sin^2, |q_t|, |q_tt| exactly by their trigonometric primitives on each cell. Triangle-bound the p-weighted adjoint norm and lower-bound the signed source. Maximize over 12 unions of cells. Analytic inequalities evaluated in floating point with small numerical cushions; no interval-arithmetic library or Lean verification of the row values.',
        quadratic='Explicit unscreened canonical witness f=F/F_ref=1-A t^2. Then L[D]/p=-A[2+2t+2h t(1-t)]. On 48 continuous cells bound the bracket below by B_i and the phantom forcing above by D_i=max(0,-3(1+w_min))*Omega_DE,max. Choose A=0.001+max_i D_i/B_i, require every B_i>0 and A ln(3)^2<1. This ensures F>0 and positive reconstructed canonical kinetic energy on [0,2]. With monotone reconstructed scalar F_phi(0)=0; present linear PPN coupling and first time derivative of G vanish. No claim about early times, laboratory finite-time drifts, strong-field scalarization, cosmological perturbation likelihoods, or WD physics.',
        canonical_ODE='Independent constructive test: evolve f_tt=2hf-(1+h)f_t-3 Omega_m-0.001 with f(0)=1,f_t(0)=0. Canonical kinetic energy 2X/(F_ref H^2)=0.001>0; reconstruct phi and V from the Friedmann equations. Test positivity on both 64 and 128 RK4 meshes. These are numerical existence diagnostics.',
        observable_cage="With N=ln(a), eps=-dlnH/dN, L[f]=f_NN-(1+eps)f_N-2eps f, D=1/Sigma_phys-1 and r=2eps-3Omega_m, the Jordan test is r-L[D] >= 0, equivalently -L[1/Sigma_phys]-3Omega_m >= 0. Converting its residue to kappa divides by 3(1+D).",
        MG_massless_identity=dict(
            assumptions="Flat dust plus a cosmological constant, 0<b=1-Omega_m0<1, regular scalar with nonzero lensing amplitude s, strictly zero effective mass, subhorizon quasi-static response, both DESI time functions reproduced exactly across an open interval. This identity tests the intersection of the phenomenological parameterization with this specific scalar model.",
            polynomial="P=(m-s) Es(x)+3s(x-b)(x+s), d=m-s. Exact equality requires P identically zero.",
            coefficients_after_leading="The x² coefficient gives d=-3s. The x coefficient then equals -15s(2b+s); the constant equals -3s²(7b+2s). With s nonzero, both vanishing requires 3b=(7b+2s)-2(2b+s)=0, contradicting b>0.",
            consequence="No exact match with s nonzero. The GR point m=s=0 satisfies the original equations. A positive posterior fraction passing the finite-mass inequality measures a necessary condition at one scale. Exact scale independence at two wavenumbers would also need a separate check on the scalar propagator.",
            counterexample_to_universal_sign="With 0<c<1 and D=-c a^4 on 0<a<=1, F>0 and L[D]=-c a^4(12-6eps)<0 in flat dust+Lambda. Canonical reconstruction yields Sigma_phys>1 with a time dependence outside the DESI template.",
            normalization="Solar-System calibration can include a fifth force. F_ref=F(0) fixes s=0 only if the tensor Planck mass itself sets the present reference. If the same light-scalar force operates in the lab and on the modeled scales with the same normalization, the corresponding constraint is physical mu(0)=1, or m=0. Screening, range and endpoint environment matter."),
        MG_closure="In the late-time flat dust+Lambda projection of each DR1 base_mu_sigma row, x=E^2 in [1,1+26 Omega_m0], b=1-Omega_m0, s=DESI Sigma0, m=DESI mu0, Sigma=1+s/x and f=F/F_ref=x/(x+s). The dimensionless Jordan kinetic energy is -3s(x-b)Ej/[2x(x+s)^3], Ej=x^2+(9b+15s)x+2s^2-3bs. Adding the mixing term replaces Ej by Es=x^2+(9b+6s)x+2s^2+6bs. Therefore s>0 fails both background conditions. For -1<s<0 test min Ej>=0 or min Es>0 respectively. At one subhorizon scale with nonnegative scalar mass squared the scalar force satisfies 0<=m-s<=-3s(x-b)(x+s)/Es. The final inequality is quadratic after multiplying through by positive Es. Test endpoints and every interior minimum. Requiring an exact match to the phenomenological time template is restrictive. Radiation, neutrino pressure, a scale-dependent mass fit and the survey likelihood in a dynamical scalar theory are outside this check. The normalization here allows s to vary. An exactly unscreened observer with F_ref=F(0) fixes s=0 and requires a restricted fit. Fractions describe the released template posterior only.",
        MG_upper='For K_X>=0 and nonnegative effective mass squared, Sigma<=mu<=4 Sigma/3 on quasi-static scales. Apply to DESI physical mu=1+mu0 and Sigma=1+Sigma0, with Sigma>0, in the released LCDM-background MG template. The same inequalities then hold at earlier z under this monotone template. This tests response amplitudes, not joint survival with expansion.',
        BBN_screened_constant='Restricted constant F_cos/F_ref with local-to-cosmological offset and G_BBN/G_local=F_ref/F_cos assumed from late times back to BBN. Use the published 95.4% population interval [0.94,1.05] as a stipulated hard cut. At its largest permitted F offset D=1/0.94-1, r+2hD>=0 on every cell is sufficient. Strict negativity throughout any cell with h>0 rules out all allowed offsets. Exact posterior weights of the two conservative masks bracket the fraction; For CPL the threshold is sharp: P=max(0,max[-(1+w)rho_DE/rho_m]); a constant Σ_phys is allowed iff 1-Σ_phys>=P. Its extrema are endpoints and real interior roots of 3w^2+2w+w0+wa=0. The BBN cut is P<=0.06. This restricted constant-offset test cannot be imposed on varying F in general.',
        SN_test='Counterfactual confined to candles. Hold the true EM background to flat LCDM at the same H0, Omega_m. To mimic the row distance D_app with L_std proportional to G_WD^(-3/2), require G_WD/G0=(D_app/D_LCDM)^(4/3). At z=0, the exact required dlnG/dt=H0 (1-Omega_m)(1+w_eff(0)). Test |dlnG/dt|<4e-14/year only if white dwarf and local G have the same derivative. Other luminosity models can change the sign, including the stretch-dependent Wright-Li analysis (https://arxiv.org/abs/1710.07018). Distances to z=2 evaluated with the fine RK4 mesh; weights summed exactly for the floating-point cut. This does not alter BAO distances or establish a fit to the SN likelihood.',
        calibration='The absolute lensing variable here is Sigma_phys=F_ref/F; DESI Sigma0 denotes its template deviation at z=0. The stable test measures U=sqrt(F_ref/F). The homogeneous GW factor is U(z)/U(0). If F_cos(0) differs from F_ref, a constant offset can cause lensing changes without any GW distance change. Endpoint screening is a further independent caveat.')


def labels(name):
    if name.startswith('DR'):
        release,sn=name.split('_')
        return release+' · '+{'pantheonplus':'Pantheon+','union3':'Union3','desy5sn':'DES Y5','noSN':'CMB'}[sn]
    if 'desy3joint' in name:return 'DES Y3 + PR3'
    if 'schoneberg' in name:return 'BBN + $n_s$ prior'
    if 'hillipop' in name:return 'HiLLiPoP + lensing'
    if 'CamSpec' in name:return 'CamSpec + lensing'
    if 'dr6-lensing' in name:return 'Plik + lensing'
    return 'Plik'


def figure(d):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,axes=plt.subplots(2,2,figsize=(11,8.6))
    axs=axes.ravel()
    color='#126a72';orange='#ad552e'
    subset=[(x.split('_')[1],v) for x,v in d['expansion'].items() if x.startswith('DR2')]
    for i,(key,row) in enumerate(subset):
        a=axs[0]
        for shift,col,rec in [(.12,color,row),(-.12,orange,next(v for k,v in d['binned'].items() if
                (key in k if key!='noSN' else all(s not in k for s in ('desy5sn','pantheonplus','union3')))))]:
            q=np.array(rec['cell_enclosure']['jordan_lensing_q05_50_95'])*100
            a.plot(q[[0,2]],[i+shift]*2,c=col,lw=2)
            a.plot(q[1],i+shift,'o',color=col,ms=5)
            axs[1].scatter(rec['constant_F_no_phantom_z2']['percent'],i+shift,c=col,s=33)
    for a in axs[:2]:
        a.set_yticks(range(4),['Pantheon+','Union3','DES Y5','CMB only']);a.invert_yaxis()
        a.set_ylim(3.5,-.5)
    axs[0].set_title('Required lensing excursion',loc='left')
    axs[0].set_xlabel('Lower bound on max |Σ(z) − 1| (%)')
    axs[1].set_title('Constant gravitational strength',loc='left')
    axs[1].set_xlabel('Weight with w(z) ≥ −1 through z = 2 (%)');axs[1].set_xscale('log')
    a=axs[2]; names=[]
    for i,(name,rec) in enumerate(d['modified_gravity'].items()):
        names.append(labels(name))
        q=rec['Sigma0_q05_50_95']
        a.plot(q[::2],[i,i],c=color,lw=2);a.plot(q[1],i,'o',color=color,ms=5)
    a.set_yticks(range(len(names)),names);a.invert_yaxis()
    a.axvline(0,color='0.4',ls='--',lw=.8);a.set_xlabel('DESI lensing deviation Σ₀');a.set_title('DR1 full-shape lensing fits',loc='left')
    a=axs[3]
    for i,rec in enumerate(d['modified_gravity'].values()):
        initial=rec['jordan_positive_scalar_response']['percent']
        final=rec['template_closure']['jordan_with_force']['percent']
        a.plot([final,initial],[i,i],color='#b2c1c3',lw=1.5)
        a.plot(initial,i,'o',mfc='white',mec=color)
        a.plot(final,i,'o',c=color)
        a.annotate(f'{final:.3g}%',(final,i),xytext=(6,-10),textcoords='offset points',fontsize=8)
    a.set_yticks(range(len(names)),names);a.set_ylim(len(names)-.25,-.6)
    a.set_xlim(left=-1.5);a.set_xlabel('Retained posterior weight (%)')
    a.set_title('Testing the DESI time template',loc='left')
    for a in axs:
        a.grid(axis='x',alpha=.2);a.spines[['top','right']].set_visible(False)
    fig.suptitle('What DESI expansion and lensing chains constrain',x=.05,ha='left',fontsize=17,fontweight='bold')
    fig.text(.05,.923,'Top panels use DR2 + CMB with the indicated supernova sample.',fontsize=10)
    axs[0].plot([],[],'o',c=color,label='CPL');axs[0].plot([],[],'o',c=orange,label='Binned w(z)')
    fig.legend(*axs[0].get_legend_handles_labels(),loc='center left',bbox_to_anchor=(.56,.927),
               ncol=2,frameon=False,fontsize=9)
    fig.text(.05,.045,'Top left shows median and 5–95% range of a necessary excursion through z = 2, assuming Kₓ ≥ 0. Bottom left shows marginal 5–95% intervals.\n'
             'Bottom right uses the DR1 dust + Λ projection. Open points apply the quasi-static amplitude bounds. Filled points also require the\n'
             'background and force equations throughout 0 ≤ z ≤ 2 for the DESI time template. Several fits share observations.',fontsize=9)
    fig.subplots_adjust(top=.85,bottom=.17,left=.16,right=.985,wspace=.64,hspace=.65)
    fig.savefig(FIG,dpi=210,facecolor='white')
    plt.close(fig)


def verify_response_polynomials():
    import sympy as sp
    x,b,s=sp.symbols('x b s')
    f=x/(x+s)
    h=3*(x-b)/(2*x)
    dt=lambda expr: 3*(x-b)*sp.diff(expr,x)
    kinetic=-dt(dt(f))-(1+h)*dt(f)+2*h*f-3*(x-b)/x
    mixing=3*dt(f)**2/(2*f)
    common=-3*s*(x-b)/(2*x*(x+s)**3)
    ej=x**2+(9*b+15*s)*x+2*s**2-3*b*s
    es=x**2+(9*b+6*s)*x+2*s**2+6*b*s
    assert sp.cancel(kinetic-common*ej)==0
    assert sp.cancel(kinetic+mixing-common*es)==0
    assert sp.cancel(dt(f)**2/(2*f*(kinetic+mixing))+3*s*(x-b)/es)==0
    d=sp.symbols('d')
    poly=sp.Poly(d*es+3*s*(x-b)*(x+s),x)
    assert poly.nth(2)==d+3*s
    assert sp.expand(poly.nth(1).subs(d,-3*s)+15*s*(2*b+s))==0
    assert sp.expand(poly.nth(0).subs(d,-3*s)+3*s**2*(7*b+2*s))==0
    assert sp.expand((7*b+2*s)-2*(2*b+s))==3*b
    # A positive-lensing solution outside the time template: D=-c a^4.
    c,a,eps=sp.symbols('c a eps')
    dn=lambda expr: a*sp.diff(expr,a)
    D=-c*a**4
    assert sp.expand(dn(dn(D))-(1+eps)*dn(D)-2*eps*D+c*a**4*(12-6*eps))==0



def verify(d):
    verify_response_polynomials()
    assert set(d['joint_survival'][k] for k in ('unscreened','solar_system_screened','standardized_SN_with_evolving_G'))=={None}
    for g,segments,nrow in [('expansion',32,467402),('binned',16,366325),('modified_gravity',24,2346011)]:
        rs=d[g].values()
        assert sum(len(r['segments']) for r in rs)==segments and sum(r['rows'] for r in rs)==nrow
        for r in rs:
            assert len({s['sha256'] for s in r['segments']})==4
            for s in r['segments']:
                assert len(s['sha256'])==64 and s['url'].startswith('https://data.desi.lbl.gov/')
                assert s['source_rows']-s['burn_rows']==s['used_rows']
            selections=[r['conformal_force_ordering']] if g=='modified_gravity' else [
                r['constant_F_no_phantom_z2'],r['SN_only_LCDM_mimic_local_MESSENGER'],
                r['quadratic_canonical_witness']['eligible']]
            for sel in selections:
                assert Q(sel['kept_weight'])/Q(sel['total_weight'])==Q(sel['fraction'])
                assert 0<=Q(sel['fraction'])<=1 and sel['total_rows']==r['rows']
            if g=='binned':assert r['unresolved_interval_test']['kept_rows']==0
            if g!='modified_gravity':
                cell=r['cell_enclosure']
                assert 0<=min(cell['jordan_F_q05_50_95'])<=max(cell['jordan_F_q05_50_95'])<1
                assert np.allclose(cell['jordan_lensing_q05_50_95'],np.array(cell['jordan_F_q05_50_95'])/(1+np.array(cell['jordan_F_q05_50_95'])))
    for row in d['modified_gravity'].values():
        cuts=row['template_closure']
        frac=lambda name: Q(cuts[name]['fraction'])
        assert frac('jordan_with_force')<=frac('stable_with_force')<=frac('stable_background')
        assert frac('jordan_with_force')<=frac('jordan_KX_background')<=frac('stable_background')
        assert frac('jordan_with_force')<=Q(row['jordan_positive_scalar_response']['fraction'])
    om=np.array([.3191]);lcdm=np.array([[-1.,0.]])
    assert not cell_pinch(om,lcdm,False).any()
    assert not history_bound(om,lcdm).any()
    assert quadratic_witness(om,lcdm,False)[0][0]
    for par in [np.array([[-.752,-.86]]),np.array([[-1.2,0.]])]:
        cell=cell_pinch(om,par,False)
        assert np.all(cell>0)
        good,exc,*frozen=quadratic_witness(om,par,False)
        assert good[0] and 0<cell[0,0]<exc[0]
    # Independent fine mesh reproduces the analytic CPL maximum on both signs of wa.
    t=np.linspace(0,np.log(3),10001)
    for w0,wa in [(-.752,-.86),(-1.4,1.3),(-1.25,0.),(-.9,.3)]:
        peak=cpl_constant_deficit(om,np.array([w0]),np.array([wa]))[0]
        w=w0-wa*np.expm1(-t)
        ratio=(1-om[0])/om[0]*np.exp(3*((w0+wa)*t+wa*np.expm1(-t)))
        sampled=max(0,np.max(-(1+w)*ratio))
        assert -1e-14<=peak-sampled<1e-7
    for row in d['binned'].values():
        frozen=row['BBN_screened_constant_cosmological_offset']
        lo=Q(frozen['sufficient_fraction_at_G_ratio_0_94']['fraction'])
        hi=Q(frozen['possible_fraction_for_G_ratio_in_0_94_to_1_05']['fraction'])
        accepted=Q(frozen['binned_certified_pass']['fraction'])
        assert Q(frozen['binned_undecided']['fraction'])==0 and lo<=accepted<=hi
    for row in [*d['expansion'].values(),*d['binned'].values()]:
        witness=row['quadratic_canonical_witness']
        assert Q(witness['eligible']['fraction'])==1
        assert witness['min_2X_over_Fref_H2_today']>=witness['min_2X_over_Fref_H2_on_interval_conservative']>0
    assert FIG.read_bytes()[:8]==b'\x89PNG\r\n\x1a\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,default=Path(os.getenv('PHASE11_CACHE','/tmp/p11d')))
    parser.add_argument('--phase9-cache',type=Path,default=Path(os.getenv('PHASE9_CACHE','/tmp/p9d')))
    parser.add_argument('--build',action='store_true',help='Fetch and hash sources, recompute JSON and plot.')
    parser.add_argument('--verify',action='store_true',help='Verify the exported counts and analytic benchmarks offline.')
    parser.add_argument('--replay',action='store_true',help='Re-read all 72 original segments, hash and compare to JSON.')
    args=parser.parse_args()
    if args.build or args.replay:
        data=read_data(args.cache,args.phase9_cache)
        conditional_models(data,args.cache,args.phase9_cache)
        data.update(metadata());data['functional_replay']=notes()
        if args.build:
            RESULT.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
            figure(data)
        if args.replay:
            baseline=json.loads(RESULT.read_text())
            def compare(a,b):
                if isinstance(a,dict):
                    assert a.keys()==b.keys()
                    for k in a:compare(a[k],b[k])
                elif isinstance(a,list):
                    assert len(a)==len(b)
                    for x,y in zip(a,b):compare(x,y)
                elif isinstance(a,float):assert np.isclose(a,b,rtol=1e-10,atol=1e-15)
                else:assert a==b
            compare(data,baseline)
    else:data=json.loads(RESULT.read_text())
    verify(data)
    print('Verified 72 DESI segments across 18 fits, exact weight totals, functional checks and figure.')


if __name__=='__main__':
    main()
