"""Replay published 4D-gravity overlays. Use --verify offline or --verify --sources to reacquire inputs."""
import argparse
import hashlib
import io
import json
import re
import subprocess
import tarfile
import tempfile
from fractions import Fraction as F
from pathlib import Path
from xml.etree import ElementTree as ET

import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
from scipy.stats import norm

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'results/phase7_real_data_overlay.json'
FIG = ROOT / 'plots/phase7_real_data_overlay.png'
GATES = ROOT / 'results/phase6_real_4d_bounds.json'
EHT = 'https://arxiv.org/abs/2311.09484'
ROT = 'https://arxiv.org/abs/2411.17893'
TIDAL = 'https://doi.org/10.5281/zenodo.17772027'
TIDAL_URL = 'https://zenodo.org/records/17772027/files/GW250114_TLN.json'
SOURCE_IDS = ['2311.09484v1', '2411.17893v1']
SPECS = [
    ('sgra_vlti','sgra_delta_vlt.pdf','blue','Sgr A* · VLTI'),
    ('sgra_keck','sgra_delta_keck.pdf','blue','Sgr A* · Keck'),
    ('m87_stars','eht_sgra_m87.pdf','green','M87* · stellar dynamics'),
    ('m87_gas','eht_sgra_m87.pdf','dashed green','M87* · gas dynamics'),
    ('quartic1','figures/Combined_posterior_quartic_1_220+221.pdf','black','Quartic 1'),
    ('quartic2','figures/Combined_posterior_quartic_2_220+221.pdf','black','Quartic 2')
]


def download(url, dest):
    subprocess.run(['curl','-fsSL','--retry','2','--max-time','180',url,'-o',str(dest)],check=True)


def limits(f):
    """Known labels of the first/last major ticks in the published figure."""
    if f.startswith('sgra'):
        return (-.8,.8),(0,5),6
    if f.startswith('m87'):
        return (-1,1),(0,6),6
    return (-80,80),(0,.02 if f=='quartic1' else .025),3.5


def read_trace(svg, key, color):
    nodes=[p for p in ET.parse(svg).getroot().iter() if p.tag.endswith('path') and p.get('stroke')]
    palette={'blue':'rgb(12.156677%, 46.665955%, 70.587158%)','green':'rgb(0%, 50%, 0%)',
             'dashed green':'rgb(0%, 50%, 0%)','black':'rgb(0%, 0%, 0%)'}
    paths=[p.get('d') for p in nodes if p.get('stroke')==palette[color] and
           bool(p.get('stroke-dasharray'))==(color=='dashed green') and len(p.get('d',''))>400]
    assert len(paths)==1
    d=paths[0]
    assert re.fullmatch(r'(?:[ML] [-.\d]+ [-.\d]+\s*)+',d), 'Expected simple vector polyline'
    raw=np.array(re.findall(r'[ML] ([-.\d]+) ([-.\d]+)',d),float)
    xt,yt,length=limits(key);xmarks=[];ymarks=[]
    for p in nodes:
        if p.get('stroke')!='rgb(0%, 0%, 0%)':continue
        m=re.fullmatch(r'M ([-.\d]+) ([-.\d]+) L ([-.\d]+) ([-.\d]+)\s*',p.get('d',''))
        if not m:continue
        x,y,a,b=map(float,m.groups())
        if x==a and y<80 and abs(abs(b-y)-length)<.015:xmarks.append(x)
        if y==b and x<80 and abs(abs(a-x)-length)<.015:ymarks.append(y)
    x0,x1=min(xmarks),max(xmarks);y0,y1=min(ymarks),max(ymarks)
    assert len(set(xmarks))==9 and len(set(ymarks)) in (5,6,7)
    xs=(raw[:,0]-x0)*(xt[1]-xt[0])/(x1-x0)+xt[0]
    ys=(raw[:,1]-y0)*(yt[1]-yt[0])/(y1-y0)+yt[0]
    assert np.all(np.diff(xs)>0) and min(ys)>-1e-6
    if key=='m87_gas':  # Matplotlib stored extra geometry outside the right clipping edge.
        xs,ys=np.r_[xs[xs<1],1.],np.r_[ys[xs<1],np.interp(1.,xs,ys)]
    return np.round(np.c_[xs,np.maximum(ys,0)],9).tolist()


def tidal_samples(path):
    blob=path.read_bytes()
    assert hashlib.md5(blob).hexdigest()=='846263a5343551b7fccda386ffb6a3e9'
    record=json.loads(blob);p=record['posterior']['content']
    q,l1,l2=(np.array(p[k]) for k in ['mass_ratio','Lambda1','Lambda2'])
    combined=(16/13)*((1+12*q)*l1+(q+12)*q**4*l2)/(1+q)**5
    assert min(l1)>0 and min(l2)>0 and np.all((q>0)&(q<=1))
    positive=combined>=0
    before=float(np.quantile(combined,.90));after=float(np.quantile(combined[positive],.90))
    counts,edges=np.histogram(combined,bins=np.r_[0,np.geomspace(.001,250,90)])
    assert counts.sum()==len(q) and round(before,1)==34.8
    return dict(source='https://arxiv.org/abs/2512.01918',release=TIDAL,
        data_product='Released equally weighted posterior rows, not nested-sampler records',
        sha256=hashlib.sha256(blob).hexdigest(),n=len(q),excluded_rows=int((~positive).sum()),
        credible_upper_90_published=34.8,before_q90=before,after_q90=after,excluded_probability=0.,
        upper_limit_change_percent=0.,hist_counts=counts.tolist(),hist_edges=edges.tolist(),
        scope='Positive component LogUniform(0.001,5000) priors already imply positive effective deformability. No measured magnetic Love number; joint electric/magnetic inequality is unconstrained.')


def collect(folder):
    folder.mkdir(parents=True,exist_ok=True)
    archives=[]
    for arxiv in SOURCE_IDS:
        path=folder/(arxiv+'.tar.gz')
        if not path.exists():download('https://arxiv.org/src/'+arxiv,path)
        archives.append(path)
    raw={}
    for key,name,color,title in SPECS:
        archive=archives[int(key.startswith('quartic'))]
        with tarfile.open(archive) as tf:
            member=tf.extractfile(name).read()
        pdf=folder/(key+'.pdf');pdf.write_bytes(member);svg=folder/(key+'.svg')
        subprocess.run(['pdftocairo','-svg',str(pdf),str(svg)],check=True)
        raw[key]=dict(label=title,archive=archive.name.removesuffix('.tar.gz'),member=name,
            sha256_pdf=hashlib.sha256(member).hexdigest(),curve=color,xy=read_trace(svg,key,color))
    chain=folder/'tidal.json'
    if not chain.exists():download(TIDAL_URL,chain)
    return raw,tidal_samples(chain)


def curve_stats(row,key):
    # Exact trapezoid areas for the nine-decimal exported vector coordinates.
    ps=[(F(str(x)),F(str(y))) for x,y in row['xy']]
    def integral(edge):
        total=F(0)
        for (x,y),(xx,yy) in zip(ps,ps[1:]):
            if x>=edge:break
            width=min(xx,edge)-x
            total+=width*y+width**2*(yy-y)/(2*(xx-x))
        return total
    area=integral(ps[-1][0]);left=integral(F(0))
    x,y=np.array(row['xy']).T
    cumulative=np.r_[0,np.cumsum(np.diff(x)*(y[:-1]+y[1:])/2)]
    def cdf(v):
        if v<=x[0]:return 0.
        if v>=x[-1]:return cumulative[-1]/float(area)
        i=np.searchsorted(x,v,side='right')-1
        return (cumulative[i]+(v-x[i])*(y[i]+np.interp(v,x,y))/2)/float(area)
    p0=float(left/area)
    assert abs(cdf(0)-p0)<1e-10
    def quantile(p):return float(brentq(lambda t:cdf(t)-p,x[0],x[-1]))
    allow_positive=key.startswith('quartic')
    disallowed=left/area if allow_positive else 1-left/area
    positive_after=quantile(p0+.90*(1-p0))
    negative_after=-quantile(.10*p0)
    abefore=float(brentq(lambda v:cdf(v)-cdf(-v)-.90,0,max(-x[0],x[-1])))
    after=positive_after if allow_positive else negative_after
    result=dict(scope='Conditional on the displayed PDF window and the stated model. Quantiles from a piecewise-linear density.',
        plot_domain=[x[0],x[-1]],displayed_integral=float(area),excluded_plot_probability=float(disallowed),
        exact_excluded_fraction_of_exported_polyline=str(disallowed),full_posterior_excluded_probability=None,
        abs_q90_before=abefore,abs_q90_after=after,abs_q90_tightening_percent=100*(1-after/abefore),
        signed_q90_before=quantile(.90),signed_q90_after=positive_after if allow_positive else quantile(.90*p0),
        plotted_equal_tail_90=[quantile(.05),quantile(.95)],
        plotted_equal_tail_95=[quantile(.025),quantile(.975)])
    if key=='m87_gas':
        # Large missing positive tail. Use the published normalized ordinate and physical delta >= -1.
        result.update(scope='Substantial positive tail is clipped at delta=1. Within-window figures are diagnostic only.',
            estimated_full_excluded_from_normalized_left_area=1-float(left))
    if not allow_positive:
        result.update(signed_shrinkage_q90_before=-quantile(.10),signed_shrinkage_q90_after=after,
            formal_linear_xi1_over_R6_q90_after=after*19683/832,
            eft_scope='delta=-(832/19683) xi1/R^6. This formal conversion exceeds the small-coupling regime at these upper limits. The probability calculation imposes only a sign cut; it does not supply a controlled EFT magnitude limit.')
    return result


def catalog():
    def mode(label,source,f,tau,method):
        return dict(label=label,source=source,f220=f,tau220=tau,method=method,credible_level=.90,
                    format='[median, lower error, upper error]',joint_wedge_excluded_probability=None)
    return dict(ringdown=[
        mode('GWTC-3','https://arxiv.org/abs/2112.06861',[.02,.03,.03],[.14,.11,.11],'pSEOBNR, multiplied common-deviation posteriors, Eq. 18'),
        mode('GWTC-4.0','https://arxiv.org/abs/2603.19019',[0,.06,.06],[.16,.16,.18],'pSEOBNR, population summary, Table I'),
        mode('GW250114','https://arxiv.org/abs/2509.08099',[.02,.02,.02],[-.01,.09,.10],'pSEOBNR full signal; network SNR 76, 14 January 2025')],
        ringdown_mapping='A single Kerr 220 fractional frequency/damping-time pair does not measure the two Schwarzschild parity frequencies. Fractional damping rate is -delta_tau/(1+delta_tau). The signed-coupling fits separately use explicit rotating-EFT waveforms.',
        length_limits=dict(source='https://arxiv.org/abs/2205.05132',events=['GW150914','GW200129'],
            cubic_km_90=38.2,quartic_km_90=51.3,scope='Separate one-parameter theory fits; authors flag marginal EFT cutoff tension for the quartic limit. These are not GW250114 measurements.'),
        signed_length_published=dict(source=ROT,credible_level=.95,table='I',cubic_km=[-32.2,34.3],
            quartic1_km=[-24.9,35.0],quartic2_km=[-27.0,38.7],prior='Uniform signed length on [-740,740] km; one operator at a time. Figure 4 joint curves are on a smaller window.',
            mapping='Sign of signed sixth-root length is the sign of the coefficient of the squared curvature invariant in the Einstein-Hilbert action. Heavy-arc inequalities require each quartic coefficient to be nonnegative.'),
        shadow_summaries=dict(source=EHT,table='3 (2022), eht-imaging plus GRMHD, 68% credible summaries',
            sgra_vlti=[-.08,-.17,.01],sgra_keck=[-.04,-.14,.05],
            m87_stellar_2019=[-.01,-.18,.16],m87_stellar_source='https://doi.org/10.3847/2041-8213/ab1141',
            m87_note='2019 dynamical-mass comparison is historical. Use the distinct shadow-deviation curve reproduced in 2022 Fig. 24 for its reweighting.',
            scope='Delta is measured relative to Schwarzschild. A causal quartic correction has delta<=0 for a nonrotating vacuum hole with small corrections and zero cubic term. Spin, inclination, environment and calibration affect an observational Kerr comparison.'),
        collider=[
            dict(label='ATLAS',source='https://arxiv.org/abs/1904.03536',year=2019,cross_section_nb=78,stat_nb=13,syst_nb=7,lumi_nb=3,significance_sigma=8.2),
            dict(label='CMS',source='https://arxiv.org/abs/2412.15413',year=2024,cross_section_nb=107,stat_nb=24,syst_nb=13,individual_significance_sigma=4.7,combined_observed_significance_sigma=6.2),
            dict(label='ATLAS + CMS external combination',source='https://arxiv.org/abs/2204.02845',year=2022,cross_section_nb=115,stat_nb=15,syst_nb=11)],
        collider_mapping='Fiducial, multi-GeV, unpolarized rates above charged-particle thresholds constrain different observables. Inferring the static indices requires an energy-dependent polarized amplitude and likelihood. The combination predates the updated CMS result.',
        pvlas=dict(source='https://arxiv.org/abs/2005.12913',year=2020,B_T=2.5,
            delta_n=12e-23,sigma_delta_n=17e-23,model='Reported uncertainty. ±1 sigma Gaussian measurement band for n_parallel-n_perp; common index shift unmeasured.',
            qed_delta_n=2.48375372648e-23,joint_cone_excluded_probability=None,
            geometry='The two nonnegative index shifts form one quadrant. Three of four quadrants are forbidden in a symmetric plotting window. A strip of either signed difference intersects this quadrant.'),
        projections=[
            dict(label='VMB@CERN',source='https://arxiv.org/abs/2005.12913',status='Design projection',field_T=9,length_m=14.3,
                 sensitivity='In principle SNR 1 in less than one day for QED in the assumed optical noise regime.'),
            dict(label='HIBEF',source='https://arxiv.org/abs/2405.18063',status='2024 Letter of Intent, conventional two-beam scenario',
                 photons_per_shot_f1=6.2e-4,photons_per_shot_f2=6.4e-5,optimal_hours_1sigma_f1=21,
                 assumptions='Lower bound on time: 1 Hz, optimal overlap and zero spatiotemporal offset; required time scales as significance squared.')])


def pvlas_sensitivity(halfwidth):
    """A disclosed prior on each index, both in units of 1e-23; analytic Gaussian integrals."""
    mu,sigma=12.,17.
    def weight(span,extent):
        # Cross-section of a square of side span on y-x=d is span-|d|.
        t=min(span,extent)
        def piece(a,b,slope):
            u,v=(a-mu)/sigma,(b-mu)/sigma
            prob=norm.cdf(v)-norm.cdf(u)
            first=mu*prob+sigma*(norm.pdf(u)-norm.pdf(v))
            return span*prob+slope*first
        return piece(-t,0,1)+piece(0,t,-1)
    sizes=[2*halfwidth,halfwidth]
    totals=[weight(s,s) for s in sizes]
    for s,total in zip(sizes,totals):
        integral=quad(lambda d:(s-abs(d))*norm.pdf(d,mu,sigma),-s,s,points=[0])[0]
        assert abs(total-integral)<1e-9
    before,after=[brentq(lambda t:weight(s,t)-.9*total,0,s) for s,total in zip(sizes,totals)]
    return dict(halfwidth_per_index=halfwidth,prior='Independent Uniform(-L,L), units of 1e-23',
        likelihood='Gaussian for PVLAS Δn with quoted mean 12 and standard deviation 17 in these units',
        prior_only_fraction_outside=.75,posterior_fraction_outside=1-totals[1]/totals[0],
        abs_delta_n_90_before=before,abs_delta_n_90_after=after,abs_90_tightening_percent=100*(1-after/before))


def assemble(raw,tidal):
    data=catalog()
    data['curves']=raw
    data['prior_impacts']={key:curve_stats(row,key) for key,row in raw.items()}
    data['tidal']=tidal
    data['conditional_theory_regions']=json.loads(GATES.read_text())['observables']['pure_even_quartic']
    data['pvlas']['assumed_prior_sensitivity']=[pvlas_sensitivity(w) for w in (20,40,80,160)]
    # The fit uses signed length ell, with xi_i = sign(ell) |ell|^6 as in
    # Maenaut et al. Eqs. (1),(2),(7). A fixed mass makes the image interpretable.
    radius=60*1.476625
    maps=data['conditional_theory_regions']
    translations={}
    for name,field in [('love','love_map'),('ringdown','QNM_even_minus_odd_Re_Im_map')]:
        m=np.array([[float(F(str(v))) for v in line] for line in maps[field]])
        rays=[]
        for i,key in enumerate(['quartic1','quartic2']):
            interval=data['prior_impacts'][key]['plotted_equal_tail_90']
            points=[(np.sign(l)*(abs(l)/radius)**6*m[:,i]).tolist() for l in interval]
            rays.append(dict(operator=key,signed_length_km_equal_tail_90=interval,observable_endpoints=points))
        translations[name]=rays
    data['reference_black_hole_projection']=dict(mass_solar=60,radius_km=radius,
        scope='Pushforward of each separate signed-coupling 90% interval from rotating GWTC-3 waveform fits onto a hypothetical 60-solar-mass Schwarzschild response. These are separate one-operator intervals. No joint two-operator posterior or direct parity measurement.',
        **translations)
    data['interpretation']=dict(curves='Digitized from original vector figures, not chain samples. Each integral refers to the displayed support. Calibrated normalized density integrals and figure identities are supplied. Positive tightening means a smaller 90% upper limit on the absolute observable.',
        raw='The released tidal posterior is the only raw chain used. The projected electric sign is redundant for that prior.',
        shadow='Conditional Schwarzschild pure-R4 sign filter on the measured deviation parameter. The removed probability is relative to each specific observational prior. It does not measure the probability that causality fails.',
        degrees_of_freedom='No inferred joint posterior for even/odd QNM splitting, electric/magnetic Love, or the two separate optical index shifts. Their excluded fractions are unidentified.',
        formal_scope='Lean theorem hypotheses apply to the idealized gravity or photon spectrum and the given response maps. Bayesian integrations are an independent numerical analysis.')
    return data


def plot(d):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,axs=plt.subplots(4,2,figsize=(12,16),layout='constrained')
    teal='#086570';blue='#365581';orange='#AE4D26';grey='#53545a';pale='#c8e3db'
    a,b,c,e,g,h,love,ring=axs.flat
    def curves(ax,keys,colors):
        for key,color in zip(keys,colors):
            row=d['curves'][key];x,y=np.array(row['xy']).T
            fraction=d['prior_impacts'][key]['excluded_plot_probability']
            ax.plot(x,y,lw=2,color=color,label=f"{row['label']}  ·  {fraction:.1%} excluded")
        ax.axvline(0,color=grey,lw=.9);ax.set_ylabel('Published posterior density')
        ax.legend(frameon=False,fontsize=8)
    a.axvspan(-.55,0,color=pale);curves(a,['sgra_vlti','sgra_keck','m87_stars'],[teal,blue,orange])
    a.set(xlim=(-.55,.70),xlabel='Fractional shadow deviation δ',title='EHT shadows · Schwarzschild quartic sign cut')
    a.legend(frameon=False,fontsize=7,loc='upper right')
    b.axvspan(0,65,color=pale);curves(b,['quartic1','quartic2'],[teal,orange])
    b.set(xlim=(-65,65),xlabel='Signed quartic length [km]',title='GWTC-3 · rotating, one-operator fits')
    for i,row in enumerate(d['ringdown']):
        for off,key,clr,lbl in [(-.12,'f220',teal,'Frequency'),(.12,'tau220',orange,'Damping time')]:
            v,lo,hi=row[key]
            c.errorbar(v,i+off,xerr=[[lo],[hi]],fmt='o',capsize=3,color=clr,label=lbl if i==0 else None)
    c.axvline(0,color=grey,lw=.8);c.set_yticks(range(3),[r['label'] for r in d['ringdown']])
    c.legend(frameon=False);c.set(xlabel='Single-mode fractional deviation · 90% credible',title='Kerr 220 measurements');c.invert_yaxis()
    t=d['tidal'];edges=np.array(t['hist_edges']);counts=np.array(t['hist_counts'])
    e.stairs(np.cumsum(counts)/sum(counts),edges,baseline=None,color=teal)
    e.axvline(t['before_q90'],c=orange,ls='--',label='90% limit 34.8');e.axhline(.9,color=grey,lw=.6)
    e.set(xscale='log',xlim=(.001,240),ylim=(0,1.04),xlabel='Effective electric tidal deformability',ylabel='Cumulative probability',
          title='GW250114 · 5,861 released posterior samples');e.legend(frameon=False)
    for ax in (g,):
        ax.axvspan(0,40,ymin=.5,ymax=1,color=pale,label='Allowed quadrant')
    # Coordinates in units of 10^-23. The measurement is a diagonal strip.
    u=np.linspace(-40,40)
    g.fill_between(u,u+12-17,u+12+17,color=blue,alpha=.17,label='PVLAS ±1σ difference')
    g.plot(u,u+12,color=blue,lw=1)
    dn=d['pvlas']['qed_delta_n']/1e-23;g.scatter([4*dn/3],[7*dn/3],color=orange,s=35,label='QED')
    g.axhline(0,color=grey,lw=.6);g.axvline(0,color=grey,lw=.6);g.set(xlim=(-40,40),ylim=(-40,40),
        xlabel=r'$(n_\perp-1)\times10^{23}$',ylabel=r'$(n_\parallel-1)\times10^{23}$',title='PVLAS · vacuum indices at 2.5 T')
    g.legend(frameon=False,fontsize=8,loc='lower right')
    for i,r in enumerate(d['collider'][:2]):
        err=np.linalg.norm([r.get(k,0) for k in ('stat_nb','syst_nb','lumi_nb')])
        h.errorbar(r['cross_section_nb'],i,xerr=err,fmt='o',capsize=5,color=[teal,orange][i])
    h.set(yticks=[0,1],yticklabels=['ATLAS 2019','CMS 2024 preprint'],ylim=(-.65,1.65),xlabel='Fiducial cross section [nb]',
        title='Light-by-light scattering · distinct PbPb selections')
    h.text(.01,.04,'Error bars combine quoted components in quadrature.',transform=h.transAxes,fontsize=8)
    h.text(.02,.94,'Optical design projections, separate observables\n'
           'VMB@CERN: QED SNR 1 in <1 day under design assumptions\n'
           'HIBEF: >21 h for 1σ at f/1 with optimal overlap, 1 Hz',
           transform=h.transAxes,va='top',fontsize=8)
    for ax,key,title,xlabel,ylabel in [
        (love,'love','Tidal response at 60 solar masses',r'$k_2^+$',r'$k_2^-$'),
        (ring,'ringdown','Ringdown split at 60 solar masses',r'$\Delta\mathrm{Re}\,\omega/\mathrm{Re}\,\omega_{GR}$',r'$\Delta\mathrm{Im}\,\omega/\mathrm{Im}\,\omega_{GR}$')]:
        rays=d['reference_black_hole_projection'][key]
        ends=np.array([r['observable_endpoints'] for r in rays])
        reach=np.max(np.abs(ends),axis=(0,1))*1.15
        cone=np.vstack(([0.,0.],100*ends[:,1,:]))
        ax.fill(*cone.T,color=pale)
        for r,color in zip(rays,[teal,orange]):
            z=np.array(r['observable_endpoints'])
            ax.plot(*z.T,'o-',c=color,lw=2,ms=4,label=r['operator'].replace('quartic','Quartic '))
        ax.axhline(0,c=grey,lw=.5);ax.axvline(0,c=grey,lw=.5)
        ax.set(xlim=(-reach[0],reach[0]),ylim=(-reach[1],reach[1]),xlabel=xlabel,ylabel=ylabel,title=title)
        ax.legend(frameon=False,fontsize=8)
    for ax in axs.flat:
        ax.spines[['right','top']].set_visible(False);ax.grid(alpha=.13);ax.set_axisbelow(True)
    fig.suptitle('What observed data can say about the 4D causality prior',fontsize=17)
    fig.supxlabel('Bottom row: separate 90% signed-length intervals from rotating GWTC-3 waveform fits, translated to a reference Schwarzschild hole. Shading is the two-operator theory region.',fontsize=9)
    fig.savefig(FIG,dpi=190);plt.close(fig)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verify',action='store_true')
    p.add_argument('--sources',action='store_true',help='Acquire the original vector figures and released tidal samples')
    p.add_argument('--cache',type=Path,help='Optional persistent download folder')
    args=p.parse_args()
    existing=json.loads(OUT.read_text()) if OUT.exists() else None
    with tempfile.TemporaryDirectory() as tmp:
        if args.sources or existing is None:
            raw,tidal=collect(args.cache or Path(tmp))
        else:
            raw,tidal=existing['curves'],existing['tidal']
        d=assemble(raw,tidal)
    for key,stats in d['prior_impacts'].items():
        assert 0<stats['excluded_plot_probability']<1
        if key!='m87_gas': assert abs(stats['displayed_integral']-1)<.012,(key,stats)
        if key.startswith('quartic'):
            published=d['signed_length_published'][key+'_km']
            assert np.max(np.abs(np.array(stats['plotted_equal_tail_95'])-published))<1.0,(key,stats)
    assert tidal['n']==sum(tidal['hist_counts']) and tidal['before_q90']==tidal['after_q90']
    assert tidal['excluded_rows']==0 and round(tidal['after_q90'],1)==34.8
    if args.verify:
        assert d==existing and FIG.stat().st_size>30000
        print('PASS: published PDFs, conditioning integrals, tidal quantiles, and figure' if args.sources
              else 'PASS: exported figure paths, conditioning integrals, tidal summary, and figure')
    else:
        plot(d);OUT.write_text(json.dumps(d,indent=2,allow_nan=False)+'\n')
        for key,s in d['prior_impacts'].items():
            print(key,round(s['excluded_plot_probability']*100,2),round(s['abs_q90_before'],4),round(s['abs_q90_after'],4))
        print('Tidal 90% from raw samples',tidal['before_q90'])

if __name__=='__main__':
    main()
