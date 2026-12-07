"""Compare five dark-energy hypotheses on the same compressed public likelihood.

--build refits, --verify replays the likelihood on the exported parameters.
The geodesic vacuum extension of CLASS is built only in the external cache.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tarfile
import tempfile
from collections import Counter
from copy import copy
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from scipy.integrate import simpson
from scipy.interpolate import CubicSpline
from scipy.linalg import cholesky, solve_triangular
from scipy.optimize import least_squares, minimize

import phase12_true_causal_sky_fit as p

RESULT = p.ROOT / 'results/phase13_five_suspect_trial.json'
FIGURE = p.ROOT / 'plots/phase13_five_suspect_trial.png'
DES_REV = 'e3493cb3b9505fc1f3f392d887364b50dae21439'
CLASS_REV = '9c8c7f6fa9db61d82859cd381b62ecfd360eb554'
DES_URL = f'https://raw.githubusercontent.com/des-science/DES-SN5YR/{DES_REV}/4_DISTANCES_COVMAT/'
DES_HASHES = {'DES-SN5YR_HD.csv': '95ab1e9f5460a056de37d2b4e28df73ce0c7fd471baba9fb37f1667f41b7901c',
              'STAT+SYS.txt.gz': '20bc94a881893235a94fc5a1b1c995f4b35bfae333996c2a0ce2696cb05381f2',
              'README.md': '51608e967635573ae40fbc61d02b3f9d8b37194b21f082b85a62d906a75fc9b2'}
SOURCES = {k: dict(url=DES_URL+k, sha256=v) for k,v in DES_HASHES.items()}
SOURCES['class.tgz'] = dict(url=f'https://codeload.github.com/lesgourg/class_public/tar.gz/{CLASS_REV}',
                            sha256='400995d9c82d76d5dd30f823a05db1557b08c460429ce3ad523fe007d9c318cc')
CDM, VAC = 'Exchange with CDM density', 'Exchange with vacuum density'
FLUID = 'DE-density coupled fluid (w=-0.95)'
FLUID_W = -.95
SCALARS = ('Screened polynomial', 'Unscreened constant kinetic')
QUINT, STEP, DRIFT = 'Nonphantom CPL', 'Anchor step', 'Linear SN drift'
CPL_STEP = 'Unrestricted CPL with anchor step'
BLOCKS = ('BAO','CMB_geometry','SN','RSD','CMB_lensing')


def pinned_inputs(cache):
    cache.mkdir(exist_ok=True, parents=True)
    for key, entry in SOURCES.items():
        path = cache / key
        if not path.exists():
            blob = urlopen(entry['url'], timeout=160).read()
            if hashlib.sha256(blob).hexdigest() != entry['sha256']:
                raise ValueError(entry['url'])
            path.write_bytes(blob)
        if hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'Hash mismatch for {path}')


def class_binary(cache, fluid=False):
    """Q = Vdot and Q^mu parallel to u_c. delta V = delta Q = 0 in CDM synchronous gauge."""
    # CLASS is run in a fresh process for each model. Read the two constants once per thread.
    helpers = """
static double vacuum_xi(void) {
  static double xi; static int initialized; if (!initialized) {xi=atof(getenv("PHASE13_XI")); initialized=1;}
  return xi;
}
static int use_cdm_density(void) {
  static int cdm; static int initialized; if (!initialized) {cdm=atoi(getenv("PHASE13_CDM")); initialized=1;}
  return cdm;
}
"""
    changes = {'background.c': [
        ('pba->Omega0_cdm * pow(pba->H0,2) / pow(a,3);',
         '''pow(pba->H0,2) / pow(a,3) * (use_cdm_density() ?
          pba->Omega0_cdm * pow(a,-vacuum_xi()) : pba->Omega0_cdm -
          vacuum_xi()/(3.+vacuum_xi())*pba->Omega0_lambda*expm1((3.+vacuum_xi())*log(a)));'''),
        ('pvecback[pba->index_bg_rho_lambda] = pba->Omega0_lambda * pow(pba->H0,2);',
         '''pvecback[pba->index_bg_rho_lambda] = pow(pba->H0,2) * (use_cdm_density() ?
           pba->Omega0_lambda - vacuum_xi()/(3.+vacuum_xi())*pba->Omega0_cdm*expm1(-(3.+vacuum_xi())*log(a)) :
           pba->Omega0_lambda*pow(a,vacuum_xi()));
           dp_dloga -= vacuum_xi() * pvecback[use_cdm_density() ? pba->index_bg_rho_cdm : pba->index_bg_rho_lambda];''')],
      'perturbations.c': [
        ('dy[pv->index_pt_delta_cdm] = -metric_continuity; /* cdm density */',
         '''dy[pv->index_pt_delta_cdm] = -metric_continuity + a_prime_over_a * vacuum_xi()
             * (use_cdm_density() ? 1. : pvecback[pba->index_bg_rho_lambda]/pvecback[pba->index_bg_rho_cdm])
             * y[pv->index_pt_delta_cdm];'''),
        ('3./4.*ppw->pv->y[ppw->pv->index_pt_delta_g]; /* cdm density */',
         '''3./4.*ppw->pv->y[ppw->pv->index_pt_delta_g] / (1.-(use_cdm_density()?vacuum_xi():0.)/2.); /* regular radiation growing mode, h proportional tau^2 */''')]}
    if fluid:
        # Gavela et al. Eqs. 4.1–4.4, their coupling is minus ours.
        # In synchronous gauge the total expansion fluctuation is (theta_T + h'/2)/3.
        changes = {'background.c': [
            ('pba->Omega0_cdm * pow(pba->H0,2) / pow(a,3);',
             """pow(pba->H0,2)/pow(a,3)*(pba->Omega0_cdm-vacuum_xi()*pba->Omega0_fld/
             (vacuum_xi()-3*pba->w0_fld)*expm1((vacuum_xi()-3*pba->w0_fld)*log(a)));"""),
            ('exp(integral_fld);','exp(integral_fld+vacuum_xi()*log(a));'),
            ('(a*dw_over_da-3*(1+w_fld)*w_fld)', '(a*dw_over_da+(vacuum_xi()-3*(1+w_fld))*w_fld)'),
            ('= -3.*(1.+pvecback[pba->index_bg_w_fld])*y', '= (vacuum_xi()-3.*(1.+pvecback[pba->index_bg_w_fld]))*y')],
            'perturbations.c':[
            ('dy[pv->index_pt_delta_cdm] = -metric_continuity; /* cdm density */',
             """double K=(ppw->rho_plus_p_theta/ppw->rho_plus_p_tot+metric_continuity)/3.;
             dy[pv->index_pt_delta_cdm] = -metric_continuity + vacuum_xi()
             *pvecback[pba->index_bg_rho_fld]/pvecback[pba->index_bg_rho_cdm]
             *(a_prime_over_a*(y[pv->index_pt_delta_cdm]-y[pv->index_pt_delta_fld])-K);"""),
            ('-9.*(1+w_fld)*(cs2-ca2)*a_prime_over_a*a_prime_over_a*y[pv->index_pt_theta_fld]/k2;',
             """-3.*(3.*(1+w_fld)-vacuum_xi())*(cs2-ca2)*a_prime_over_a*a_prime_over_a*y[pv->index_pt_theta_fld]/k2
             + vacuum_xi()*(ppw->rho_plus_p_theta/ppw->rho_plus_p_tot+metric_continuity)/3.;"""),
            ('+cs2*k2/(1.+w_fld)*y[pv->index_pt_delta_fld]',
             '+cs2*k2/(1.+w_fld)*y[pv->index_pt_delta_fld]-vacuum_xi()*(1.+cs2)*a_prime_over_a*y[pv->index_pt_theta_fld]/(1.+w_fld)'),
            ('(3*a_prime_over_a*ppw->rho_plus_p_theta_fld/k/k)',
             '((3.-vacuum_xi()/(1.+w_fld))*a_prime_over_a*ppw->rho_plus_p_theta_fld/k/k)'),
            ('- ktau_two/4.*(1.+w_fld)*(4.-3.*pba->cs2_fld)/(4.-6.*w_fld+3.*pba->cs2_fld) * ppr->curvature_ini * s2_squared;',
             'ktau_two/2.*ppr->curvature_ini*s2_squared*(1.+w_fld+2.*vacuum_xi())*initial_velocity(w_fld);'),
            ('- k*ktau_three/4.*pba->cs2_fld/(4.-6.*w_fld+3.*pba->cs2_fld) * ppr->curvature_ini * s2_squared;',
             'k*ktau_three/2.*ppr->curvature_ini*s2_squared*initial_velocity(w_fld);')]}
        helpers += """
static double initial_velocity(double w) {
  double x=vacuum_xi();
  return (-(1.+w)+x/3.)/((5.-3.*w)*(1.+w+2.*x)+3.*(1.-w)*(3.*(1.+w)-x));
}
"""
    signature = hashlib.sha256((str(changes)+helpers+CLASS_REV).encode()).hexdigest()[:12]
    root = cache / ('solver-'+signature) / ('class_public-'+CLASS_REV)
    exe = root / 'class'
    if exe.exists(): return exe
    root.parent.mkdir(exist_ok=True)
    with tarfile.open(cache/'class.tgz') as archive:
        archive.extractall(root.parent, filter='data')
    for file, pairs in changes.items():
        path = root/'source'/file
        src = '#include <stdlib.h>\n'+helpers+path.read_text()
        for before, after in pairs:
            assert src.count(before)==(2 if before=="exp(integral_fld);" else 1),(file,before)
            src=src.replace(before,after)
        path.write_text(src)
    with (root.parent/'make.log').open('w') as log:
        run=subprocess.run(['make','-j4','class'],cwd=root,stdout=log,stderr=log)
    if run.returncode: raise RuntimeError((root.parent/'make.log').read_text()[-5000:])
    return exe


def density(a, wc, v0, xi, model):
    if model == FLUID:
        exponent=xi-3*FLUID_W
        vac=v0*a**(exponent-3)
        rc=(wc-xi/exponent*v0*np.expm1(exponent*np.log(a)))/a**3
    elif model == CDM:
        rc = wc * a**(-3-xi)
        vac = v0 - xi/(3+xi)*wc*np.expm1(-(3+xi)*np.log(a))
    else:
        vac = v0 * a**xi
        rc = (wc-xi/(3+xi)*v0*np.expm1((3+xi)*np.log(a)))/a**3
    return rc, vac


def sigma8_from_power(path):
    k, power = np.loadtxt(path).T
    # Sample BAO wiggles in ln k before integrating the real-space top hat.
    logk = np.linspace(np.log(k[0]), np.log(k[-1]), 2200)
    radius_k = 8*np.exp(logk)
    window = 3*(np.sin(radius_k)-radius_k*np.cos(radius_k))/radius_k**3
    integrand = np.exp(3*logk+CubicSpline(np.log(k),np.log(power))(logk))*window**2
    return np.sqrt(simpson(integrand,x=logk)/(2*np.pi**2))


def class_summary(exe, sky, model, x, step=.003):
    """Absolute transfer predictions for As=2.1e-9, including photons and massive neutrinos."""
    wm,h,wb,_,xi=x
    wc=wm-wb-sky.nu0
    zs=np.expm1(np.log1p(sky.gz)[:,None]+np.array([-step,0,step])).ravel()
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)
        config={'h':h,'omega_cdm':wc,'omega_b':wb,'N_ncdm':1,'m_ncdm':.06,'N_ur':2.0328,
                'A_s':2.1e-9,'n_s':.9649,'tau_reio':.0544,'output':'mPk,lCl','gauge':'synchronous',
                'z_pk':','.join(str(z) for z in np.r_[0,zs]),'l_max_scalars':2500,
                'P_k_max_h/Mpc':12,'root':str(path/'sky_'),'thermodynamics_verbose':1}
        if model==FLUID:
            config.update(Omega_Lambda=0, w0_fld=FLUID_W,wa_fld=0,cs2_fld=1,use_ppf='no',output='mPk,lCl,dTk')
        ini=path/'sky.ini'
        ini.write_text(''.join(f'{k} = {v}\n' for k,v in config.items()))
        env=dict(os.environ,PHASE13_CDM=str(int(model==CDM)),PHASE13_XI=str(xi),OMP_NUM_THREADS='1')
        out=subprocess.run([str(exe),str(ini)],cwd=exe.parent,capture_output=True,text=True,env=env,check=True).stdout
        def number(marker):
            match=re.search(re.escape(marker)+r'([0-9.]+)',out)
            if not match: raise RuntimeError(out)
            return float(match[1])
        zstar=number('Thomson optical depth crosses one at z_* = ')
        theta=number('giving an angle 100*theta_* = ')/100
        rd=number('with comoving sound horizon rs = ')
        ell,cl=np.loadtxt(path/'sky_00_cl.dat').T
        potential=np.zeros(2501)
        potential[ell.astype(int)]=ell*(ell+1)*cl
        bands=sky.windows@potential
        s8=sigma8_from_power(path/'sky_00_z1_pk.dat')
        s8cb=np.array([sigma8_from_power(path/f'sky_00_z{i+2}_pk_cb.dat') for i in range(len(zs))]).reshape(-1,3)
        a=1/(1+sky.gz)
        v0=h*h-(wm-sky.nu0)-sky.rad[-1]
        rc,vac=density(a,wc,v0,xi,model)
        rate=xi*(rc if model==CDM else vac)/(rc+wb/a**3)
        # Common dust velocity: V/H = d delta_cb/dN - Q delta_cb/(H rho_cb).
        # Central log-scale-factor derivative uses independently evolved power spectra.
        rsd=(s8cb[:,0]-s8cb[:,2])/(2*step)-rate*s8cb[:,1]
        if model==FLUID:
            # A conserved baryon tracer measures the baryon velocity. Use its density
            # evolution on RSD scales and cross it with the actual cb density transfer.
            # The subhorizon continuity estimator drops metric-potential time derivatives.
            for i, redshift in enumerate(sky.gz):
                snaps=[np.loadtxt(path/f'sky_00_z{2+3*i+j}_tk.dat') for j in range(3)]
                assert np.array_equal(snaps[0][:,0],snaps[2][:,0])
                k=snaps[1][:,0]
                vel=(snaps[0][:,2]-snaps[2][:,2])/(2*step)
                cb=(wb/a[i]**3*snaps[1][:,2]+rc[i]*snaps[1][:,3])/(wb/a[i]**3+rc[i])
                logk=np.linspace(np.log(k[0]),np.log(k[-1]),2200)
                radius=8*np.exp(logk)
                win=3*(np.sin(radius)-radius*np.cos(radius))/radius**3
                prim=2.1e-9*(np.exp(logk)*h/.05)**(-.0351)
                rsd[i]=simpson(CubicSpline(np.log(k),cb*vel)(logk)*prim*win**2,x=logk)/s8cb[i,1]
        return np.r_[zstar,theta,rd,s8,rsd/s8,bands/s8**2]


class TrialSky(p.Sky):
    def blocks(self,name,x):
        if self.mb.size:
            return super().blocks(name,x)
        bp,cp,_,gp,lp=self.predictions(name,x)
        return dict(BAO=white(self.bao_chol,bp-self.bao['f1']),
                    CMB_geometry=self.prior_prec@(cp-self.prior_mean),SN=np.empty(0),
                    RSD=white(self.gchol,gp-self.gdata),CMB_lensing=white(self.lchol,lp-self.lobs)),0.


def white(chol,vector):
    return solve_triangular(chol,vector,lower=True,check_finite=False)


def suites(cache,previous):
    a=TrialSky(previous)
    table=np.genfromtxt(previous/'sn_data',names=True,usecols=(1,2),dtype=None,encoding='utf8')
    a.ids=table['IDSURVEY'][table['zHD']>.01]
    a.anchor=(-a.nz<np.log1p(.1))
    b=copy(a)
    des=np.genfromtxt(cache/'DES-SN5YR_HD.csv',names=True,delimiter=',',dtype='U40,i4,f8,f8,f8,f8,f8',encoding='utf8')
    assert len(des)==1829 and np.all(des['zHD']>0.)
    b.ids=des['IDSURVEY']
    b.anchor=b.ids!=10
    b.nz=-np.log1p(des['zHD']); b.zhel=des['zHEL']; b.mb=des['MU']
    values=np.loadtxt(cache/'STAT+SYS.txt.gz')
    assert values[0]==len(des)
    cov=values[1:].reshape(len(des),len(des))
    assert np.max(abs(cov-cov.T))<1e-10
    cov[np.diag_indices(len(des))]+=des['MUERR_FINAL']**2
    b.sn_chol=cholesky(cov,lower=True)
    b.ones=white(b.sn_chol,np.ones(len(des)))
    no=copy(a)
    no.mb=no.zhel=no.nz=no.ones=np.empty(0)
    no.ids=no.anchor=np.zeros(0,dtype=int)
    return {'Pantheon+':a,'DES Y5':b,'No SNe':no}


def geometry(sky, chi, e2, h, wm, wb, zstar, acoustic_scale, rd):
    dist=CubicSpline(p.NGRID,chi)
    z=sky.bao['f0']; n=-np.log1p(z)
    dm=dist(n); dh=p.C/(100*h)*np.exp(-.5*CubicSpline(p.NGRID,np.log(e2))(n))
    bp=np.select([sky.bao['f2']=='DM_over_rs',sky.bao['f2']=='DH_over_rs'],[dm,dh],default=np.cbrt(z*dh*dm**2))/rd
    cp=np.array([100*np.sqrt(wm)*dist(-np.log1p(zstar))/p.C,acoustic_scale,wb])
    return bp,cp,25+5*np.log10((1+sky.zhel)*dist(sky.nz))


def ide_prediction(sky, model, x, response, early_R=False):
    wm,h,wb,s8,xi=x
    a=p.A; v0=h*h-(wm-sky.nu0)-sky.rad[-1]; wc=wm-sky.nu0-wb
    rc,v=density(a,wc,v0,xi,model)
    if np.min(v)<=0 or np.min(rc)<=0: raise ValueError('Negative energy density')
    e2=(wb/a**3+rc+v+sky.rad)/h**2
    chi=p.cumulative_simpson((1/(a*np.sqrt(e2)))[::-1],dx=p.NGRID[1]-p.NGRID[0],initial=0)[::-1]*p.C/(100*h)
    ref=x[:4]
    standard='CPL' if model==FLUID else 'LCDM'
    ref=np.r_[ref,FLUID_W,0.] if model==FLUID else ref
    _,cp0,_,gp0,lp0=sky.predictions(standard,ref)
    zstar,_,rd=sky.transfer(ref[[0,2]])[0][:3]
    zstar*=response[0]
    wm_shift=wm
    if early_R:
        astar=1/(1+zstar)
        wm_shift=wb+sky.nu0+astar**3*density(astar,wc,v0,xi,model)[0]
    bp,cp,sn=geometry(sky,chi,e2,h,wm_shift,wb,zstar,cp0[1]/response[1],rd*response[2])
    logas=p.primordial_amplitude(sky,standard,ref)-2*np.log(response[3])
    return bp,cp,sn,gp0*response[4:8],(lp0+sky.lfid)*response[8:]-sky.lfid,logas


def evaluation(sky,model,x,response=None,early_R=False):
    x=np.asarray(x,dtype=float)
    if model in (CDM,VAC,FLUID):
        bp,cp,sn,gp,lp,logas=ide_prediction(sky,model,x,response,early_R)
    else:
        source='CPL' if model in (QUINT,CPL_STEP) else 'LCDM' if model in (STEP,DRIFT) else model
        if model==QUINT:
            # w(a)=w_early+w_rise*a; w_early>=-1, w_rise>=0.
            params=np.r_[x[:4],x[4]+x[5],-x[5]]
        else: params=x
        bp,cp,sn,gp,lp=sky.predictions(source,params)
        if model in SCALARS:
            gp,lp,ratio,logas=p.finite_predictions(sky,model,x)
            if np.min(ratio[p.A>=1/81])<0: raise ValueError('Tachyonic trial')
        else: logas=p.primordial_amplitude(sky,source,params)
    nuisance={}
    if len(sky.mb):
        raw=white(sky.sn_chol,sn-sky.mb)
        cols=[sky.ones]
        if model in (STEP,CPL_STEP): cols.append(white(sky.sn_chol,sky.anchor.astype(float)))
        if model==DRIFT: cols.append(white(sky.sn_chol,np.expm1(-sky.nz)))
        mat=np.column_stack(cols)
        beta=np.linalg.lstsq(mat,-raw,rcond=None)[0]
        snres=raw+mat@beta
        nuisance['SN_intercept_mag']=float(beta[0])
        if model in (STEP,DRIFT,CPL_STEP):
            key='low_z_shift_mag' if model in (STEP,CPL_STEP) else 'drift_mag_per_z'
            nuisance[key]=float(beta[1])
            nuisance['conditional_SE_fixed_cosmology']=float(np.sqrt(np.linalg.inv(mat.T@mat)[1,1]))
    else: snres=np.empty(0)
    blocks=dict(BAO=white(sky.bao_chol,bp-sky.bao['f1']),
                CMB_geometry=white(sky.primary['chol'],np.r_[cp,logas]-sky.primary['mean']),
                SN=snres,RSD=white(sky.gchol,gp-sky.gdata),CMB_lensing=white(sky.lchol,lp-sky.lobs))
    return blocks,nuisance,dict(growth=gp.tolist(),lensing=lp.tolist(),BAO=bp.tolist(),primary=np.r_[cp,logas].tolist())


def keys_limits(model):
    extra={QUINT:['w_early','w_rise'],CDM:['xi'],VAC:['xi'],FLUID:['xi'],'CPL':['w0','wa'],CPL_STEP:['w0','wa']}
    keys=p.NAMES+extra.get(model,p.EXTRA.get(model,[]))
    limits=dict(p.LIMIT,w_early=(-1.,-.3),w_rise=(0.,.65),xi=(-.04,0.) if model==CDM else (0.,.42) if model==FLUID else (-.42,.42))
    return keys,np.array([limits[k] for k in keys]).T


def fit_fast(sky,model,x0,response=None,early_R=False):
    _,bounds=keys_limits(model)
    def residual(x):
        rs,_,_=evaluation(sky,model,x,response(x) if response else None,early_R)
        return np.concatenate(list(rs.values()))
    fit=least_squares(residual,np.clip(x0,bounds[0]+1e-12,bounds[1]-1e-12),
                      bounds=bounds,x_scale='jac',ftol=1e-10,xtol=1e-10,max_nfev=120)
    if not fit.success: raise RuntimeError(fit.message)
    return fit.x


class ExchangeResponse:
    """Linear CLASS ratios around GR; store raw solves and directly replay the optimum."""
    def __init__(self,exe,cache,sky):
        self.exe=exe
        self.cache=cache
        self.sky=sky

    def direct(self,model,x,step=.003,fresh=False):
        x=np.array(x,dtype=float)
        x[3]=.81  # CLASS output is evaluated at fixed primordial amplitude.
        key=json.dumps([self.exe.parent.parent.name,'resp3',model,step,x.tolist()])
        path=self.cache / ('class-'+hashlib.sha256(key.encode()).hexdigest()+'.npy')
        if fresh or not path.exists():
            value=class_summary(self.exe,self.sky,model,x,step)
            if not np.isfinite(value).all() or min(value)<=0: raise ValueError('Invalid CLASS transfer')
            np.save(path,value)
        return np.load(path)

    def ratio(self,model,x,fresh=False,step=.003):
        if x[4]==0.: return np.ones(17)
        return self.direct(model,x,step,fresh)/self.direct(model,np.r_[x[:4],0.],step,fresh)

    def local(self,model,x,full):
        # Fit a local response per unit coupling. This preserves the exact nested GR limit.
        x=np.array(x,copy=True)
        sign=-1 if model==CDM or x[-1]<0 else 1
        if abs(x[-1])<.0005: x[-1]=sign*.0005
        def coeff(y): return np.log(self.ratio(model,y))/y[-1]
        value=coeff(x)
        jac=np.zeros((17,5))
        for i,dx in ([(0,.00035),(1,.001),(2,.00007),(4,sign*(.0005 if model==CDM else .003))]
                     if full else [(4,sign*(.003 if model==CDM else .03))]):
            y=x.copy();y[i]+=dx
            jac[:,i]=(coeff(y)-value)/dx
        return lambda y:np.exp(y[-1]*(value+jac@(y-x)))


def record(sky,model,x,response=None,early_R=False):
    rs,nu,pred=evaluation(sky,model,x,response,early_R)
    chi={k:float(v@v) for k,v in rs.items()}
    keys,_=keys_limits(model)
    n=sum(len(v) for v in rs.values())
    k=len(x)+int(len(sky.mb)>0)*(1+int(model in (STEP,DRIFT,CPL_STEP)))
    total=sum(chi.values())
    out=dict(parameters=dict(zip(keys,map(float,x))),SN_nuisance=nu,chi2_blocks=chi,chi2=total,
             n=n,k=k,AIC=total+2*k,BIC=total+k*np.log(n),H0=100*x[1],Omega_m=x[0]/x[1]**2,
             S8=x[3]*np.sqrt(x[0]/x[1]**2/.3),predictions=pred)
    if model==QUINT:
        out['parameters'].update(w0=x[4]+x[5],wa=-x[5])
    return out


def fit_exchange(sky,model,engine,base,early_R=False):
    x=np.r_[base,-.0009 if model==CDM else .012]
    history=[]
    for iteration in range(6):
        response=engine.local(model,x,full=iteration>0)
        y=fit_fast(sky,model,x,response,early_R)
        if abs(y[-1])<1e-7: y[-1]=0.
        direct=engine.ratio(model,y)
        rec=record(sky,model,y,direct,early_R)
        proxy=record(sky,model,y,response(y),early_R)
        history.append([float(y[-1]),rec['chi2'],proxy['chi2']])
        if iteration>0 and abs(rec['chi2']-history[-2][1])<.002 and abs(rec['chi2']-proxy['chi2'])<.002: break
        x=y
    rec['direct_CLASS_response']=direct.tolist()
    rec['optimizer_history_xi_direct_chi2_local_chi2']=history
    rec['local_optimizer_converged']=len(history)>1 and abs(history[-1][1]-history[-2][1])<.002 and abs(history[-1][1]-history[-1][2])<.002
    return rec


def add_differences(table):
    ref=table['LCDM']
    for r in table.values():
        r['delta']={k:r[k]-ref[k] for k in ('chi2','AIC','BIC')}
        r['delta_blocks']={k:r['chi2_blocks'][k]-ref['chi2_blocks'][k] for k in BLOCKS}


def scalar_mass_minima(sky,model,x):
    saved_grid,saved_a,saved_rad=p.NGRID,p.A,sky.rad
    spline=CubicSpline(saved_grid,np.log(saved_rad))
    minima=[]
    try:
        for factor in (1,2,4):
            p.NGRID=np.linspace(saved_grid[0],0,(len(saved_grid)-1)*factor+1)
            p.A=np.exp(p.NGRID)
            sky.rad=np.exp(spline(p.NGRID)) if factor>1 else saved_rad
            ba=p.background(model,x,sky.rad,sky.nu0)
            _,ratio=p.mass_grid(model,x,sky,ba)
            minima.append(float(min(ratio[p.A>=1/81])))
    finally:
        p.NGRID,p.A,sky.rad=saved_grid,saved_a,saved_rad
    return np.asarray(minima)


def polish_scalar(sky,model,x):
    minima=scalar_mass_minima(sky,model,x)
    if min(minima)>=0: return x,minima
    # Optimize the original likelihood with a mass constraint on all three resolutions.
    # Finite Fourier growth at unsuccessful trial points can still be evaluated with
    # the Phase 12 solver; guard the constraints separately from the objective.
    keys=p.NAMES+p.EXTRA[model]
    limits=p.LIMIT.copy()
    if model.startswith('Unscreened'): limits.update(c=(-3.,3.),d=(-12.,12.))
    bounds=np.array([limits[k] for k in keys])
    scales=(bounds[:,1]-bounds[:,0])/2
    center=x.copy()
    def xf(y): return center+scales*y
    def obj(y):
        pars=xf(y)
        try:
            bp,cp,sn,_,_=sky.predictions(model,pars)
            gp,lp,ratio,amp=p.finite_predictions(sky,model,pars)
            raw=white(sky.sn_chol,sn-sky.mb)
            raw-=sky.ones*(raw@sky.ones)/(sky.ones@sky.ones)
            blocks=[white(sky.bao_chol,bp-sky.bao['f1']),white(sky.primary['chol'],np.r_[cp,amp]-sky.primary['mean']),
                    raw,white(sky.gchol,gp-sky.gdata),white(sky.lchol,lp-sky.lobs)]
            return sum(v@v for v in blocks)
        except (ValueError,FloatingPointError):return 1e8
    def constraints(y):
        try:return np.arcsinh(scalar_mass_minima(sky,model,xf(y)))-.02
        except (ValueError,FloatingPointError):return np.full(3,-1e4)
    opt=minimize(obj,np.zeros(len(x)),method='SLSQP',bounds=(bounds-center[:,None])/scales[:,None],
                 constraints=[dict(type='ineq',fun=constraints)],options=dict(maxiter=150,eps=4e-6,ftol=1e-7))
    candidate=xf(opt.x)
    minima=scalar_mass_minima(sky,model,candidate)
    if not opt.success or min(minima)<0: raise ValueError((model,opt.message,minima))
    return candidate,minima


def fit_suite(label,sky,engine):
    initial=[p.INITIAL[k] for k in p.NAMES]
    base=fit_fast(sky,'LCDM',initial)
    table={'LCDM':record(sky,'LCDM',base)}
    for name,x0 in [(QUINT,np.r_[base,-.98,.09]),('CPL',np.r_[base,-.85,-.5]),(STEP,base),(DRIFT,base)]:
        if name in (STEP,DRIFT) and not len(sky.mb):
            table[name]={**record(sky,name,base),'identifiable':False}
        else: table[name]=record(sky,name,fit_fast(sky,name,x0))
    prior=json.loads(p.RESULT.read_text())['main']
    for name in SCALARS:
        r=p.conservative_fit(sky,name,prior[name]['parameters'])
        x=np.array(list(r['parameters'].values()))
        x,minima=polish_scalar(sky,name,x)
        table[name]=record(sky,name,x)
        table[name]['mass_minima_at_1x_2x_4x']=minima.tolist()
        table[name]['mass_audit']=p.refined_audit(sky,name,x)
        table[name]['optimizer_seed_chi2']=r['converged_seed_chi2']
    variants={}
    for name in (CDM,VAC):
        table[name]=fit_exchange(sky,name,engine,base)
        variants[name]=fit_exchange(sky,name,engine,base,early_R=True)
    add_differences(table)
    for r in variants.values(): r['delta_chi2_from_LCDM']=r['chi2']-table['LCDM']['chi2']
    print(label,{k:round(r['delta']['chi2'],3) for k,r in table.items()},flush=True)
    return table,variants


def survey_counts(sky):
    return {str(k):int(v) for k,v in sorted(Counter(sky.ids).items())}


def step_sensitivity(sky,ref):
    cut=copy(sky)
    cut.anchor=np.expm1(-sky.nz)<.1
    x=fit_fast(cut,STEP,[ref['parameters'][k] for k in p.NAMES])
    r=record(cut,STEP,x)
    r['delta_chi2_from_LCDM']=r['chi2']-ref['chi2']
    r['number_shifted']=int(sum(cut.anchor))
    return r


def describe(sky,cache):
    import csv
    with (cache/'DES-SN5YR_HD.csv').open() as stream:
        des=list(csv.DictReader(stream))
    return dict(schema='five-suspect-trial.1',sources={**p.SOURCES,**SOURCES},
        literature=dict(DES_SN5YR='https://doi.org/10.3847/2041-8213/ad6f9f',
                        anchor_test='https://arxiv.org/abs/2408.07175',
                        vacuum_equations='https://arxiv.org/abs/2210.05363',
                        vacuum_stability='https://arxiv.org/abs/1902.10694',
                        fluid_instability='https://arxiv.org/abs/0804.0232',
                        stable_fluid='https://arxiv.org/abs/1005.0295'),
        data=dict(shared='13 DESI DR2 BAO distances; 4-dimensional PR3 primary-CMB Gaussian compression; 9 PR4 lensing bands including response windows; 4 eBOSS growth measurements. Same eBOSS choice as the primary Phase 12 likelihood.',
                  suites={k:dict(SN_rows=len(s.mb),rows_by_IDSURVEY=survey_counts(s),shifted_anchor_rows=int(sum(s.anchor))) for k,s in sky.items()},
                  DES_release='Original DES 5-year release tag 1.3. The 1829-row distance CSV fixes covariance order. C=C_systematics+diag(MUERR_FINAL^2). Profile a common magnitude intercept, omitting parameter-independent Gaussian normalizations.',
                  DES_row_order=dict(CID=[row['CID'] for row in des],IDSURVEY=[int(row['IDSURVEY']) for row in des]),
                  independence='Each suite is fitted separately. SNe/cosmological probes and the two SN suites overlap. No multiplication of the suites or known independence of all probe blocks. Complete released within-block covariances; inter-block and survey-overlap covariances set to zero.'),
        model_definitions={
            'LCDM':'Flat GR, constant vacuum; four cosmological parameters plus a magnitude intercept when SNe are present.',
            QUINT:'Flat GR smooth canonical-fluid CPL backgrounds, w(a)=w_early+w_rise*a; w_early>=-1,w_rise>=0 ensure w>=-1 for all a>0. Standard smooth, subhorizon growth. Restricted trial family.',
            'CPL':'Unrestricted phenomenological w0,wa in GR, included as a reference outside the five categories. No likelihood-ratio conversion to sigma.',
            'Conformal scalar':'Positive canonical kinetic density, F>0 and reconstructed Einstein scalar mass nonnegative on tested 0<=z<=80 grid, replayed at twice the grid density. Screened polynomial: late local normalization free under an assumed screening mechanism. Unscreened constant kinetic: F(1)=Fref, F_N(1)=0. Use Phase 12 finite-mass, scale-dependent growth and lensing. No all-scale stability theorem or local screening solution is claimed.',
            CDM:'Geodesic exchange Q=Vdot=xi H rho_c, rho_c proportional to a^(-3-xi). Positive vacuum and CDM into the radiation era require xi<=0 for this constant coupling and V0,rho_c0>0. Allowing a negative early V is a different prior.',
            VAC:'Geodesic exchange Q=Vdot=xi H V, w=-1. Both signs sampled, positive V and CDM in the observed past. The transfer four-vector is parallel to CDM velocity. In the synchronous CDM frame deltaV=deltaQ=0. Regular radiation growing CDM solution, no independent vacuum velocity or sound mode. Dividing a perfect-fluid equation by 1+w at w=-1 is undefined. The fluid instability criterion cannot prove stability of an arbitrary background exchange.',
            FLUID:'Separate nonphantom perfect-fluid example w=-0.95 (fixed), rest sound speed 1, positive xi, Q_DE=xi H rho_DE. Covariant perturbed total expansion included. Gavela et al. 1005.0295 Eqs 4.1-4.4 in their sign convention xi_paper=-xi_here. Doom factor d=-xi/[3(1+w)]<=0; regular adiabatic radiation growing mode imposed. This slice does not optimize all nonphantom coupled fluids.',
            STEP:'LCDM plus fitted Delta M added to model magnitudes of IDSURVEY!=10 in DES, and zHD<0.1 in Pantheon+. The DES zHD-only definition is also fitted separately. The common intercept is profiled at every cosmology.',
            DRIFT:'LCDM plus a fitted alpha*zHD shift in model magnitudes. These empirical offsets act only on SNe at fixed cosmology. Joint refits can move the BAO contribution through ordinary cosmological parameters.'},
        method=dict(IDE='Pinned CLASS 3.4.5 synchronous Einstein-Boltzmann equations with analytic interacting backgrounds; linear photon, baryon, neutrino, CDM, metric and scalar sources evolved. Correct geodesic RSD statistic d sigma8_cb/d ln a - Q sigma8_cb/(H rho_cb). For the fluid example, correlate the conserved baryon growth with the cb density transfer on subhorizon RSD scales. The rms total matter fluctuation defines sigma8 and S8.',
            closure='Use exact linear CLASS response ratios to the zero-exchange reference at the same late-time cosmology and normalize to the Phase 12 forward model: calibrate CLASS theta*, z*, rdrag; As-to-sigma8; velocity and the nine projected phi-phi bandpowers. For fluid use uncoupled w=-0.95 as reference. Nonlinear lensing changes from interaction and the full primary spectra are not fitted. Primary R uses measured late Omega_m as in Phase 12. The alternative R uses rho_cb(a*)a*^3 and refits both vacuum models to expose transport dependence of a primary prior compressed under LCDM.',
            statistics='Gaussian profile chi2, fitted SN intercept counts as one parameter. AIC=chi2+2k, nominal BIC=chi2+k ln n counts all correlated data entries. Boundaries and selection among subfamilies limit the interpretation. No-SN step and drift have zero identifiable extra parameters. Comparisons are meaningful only within each suite.',
            numerical='Bounded numerical likelihood optima. Local interpolation accelerates exchange searches. Export directly evaluated Boltzmann responses at all optima and repeat from CLASS during verification. Marginalizing calibration histories, selection effects, foregrounds and galaxy bias would require a new full survey analysis.',
            boxes={k:{n:list(pair) for n,pair in zip(keys_limits(k)[0],keys_limits(k)[1].T)} for k in ('LCDM',QUINT,'CPL',CDM,VAC,FLUID)},
            fixed_cosmology='n_s=0.9649, neutrino mass sum 0.06 eV, flat, standard recombination. Shared Phase 12 scale-dependent scalar and GR lensing approximations. H0 in km/s/Mpc. Uncertainties of the tested model space are not represented by a single best fit.'))


def diagnostic_fits(skies, tables, engines):
    joint={}
    for label in ('Pantheon+','DES Y5'):
        sky=skies[label]
        keys,_=keys_limits(CPL_STEP)
        seed=[tables[label]['CPL']['parameters'][k] for k in keys]
        x=fit_fast(sky,CPL_STEP,seed)
        r=record(sky,CPL_STEP,x)
        r['delta_chi2_from_LCDM_with_anchor']=r['chi2']-tables[label][STEP]['chi2']
        r['delta_AIC_from_LCDM_with_anchor']=r['AIC']-tables[label][STEP]['AIC']
        joint[label]=r
    probes={}
    for model,xi in [(CDM,-.005),(VAC,.06),(FLUID,.08)]:
        engine=engines[model==FLUID]
        x=np.r_[engine.sky.fid,xi]
        full=engine.ratio(model,x)
        refined=engine.ratio(model,x,step=.0015)
        probes[model]=dict(x=x.tolist(),response=full.tolist(),
                       max_RSD_fractional_change_half_step=float(max(abs(full[4:8]/refined[4:8]-1))))
    return dict(CPL_with_profiled_anchor=joint,off_zero_CLASS_checks=probes,
      fluid_stability=dict(variables="Radiation-era homogeneous dark-energy mode in (delta_DE,theta_DE/(k² tau)), differentiated with respect to ln a, cs²=1, fixed w=-0.95.",
         trace="1-3(1-w)-2xi/(1+w) < 0",determinant="3(1-w)(2+xi/(1+w)) > 0",
         domain="0 <= xi <= 0.42, including xi=0. Both eigenvalues have negative real part; no growing homogeneous entropy solution in this limit. Exact vacuum is checked with a different covariant closure."))


def plot(data):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    suites=data['fits']
    labels=['ΛCDM','Nonphantom CPL','Conformal, screened','Conformal, anchored','Exchange ∝ CDM','Exchange ∝ vacuum','Exchange, fluid','SN anchor offset','SN magnitude drift','Unrestricted CPL']
    models=['LCDM',QUINT,*SCALARS,CDM,VAC,FLUID,STEP,DRIFT,'CPL']
    fig,axes=plt.subplots(1,3,figsize=(12.4,6.7),sharey=True)
    colors=['#267d7c','#b86141','#63738c']
    for ax,(label,table),color in zip(axes,suites.items(),colors):
        y=np.arange(len(models))
        for i,name in enumerate(models):
            d=table[name]['delta']
            if label=='No SNe' and name in (STEP,DRIFT):
                ax.text(.04,i,'No SN measurement',transform=ax.get_yaxis_transform(),fontsize=8,color='.4',va='center')
                continue
            ax.plot([d['chi2'],d['AIC']],[i,i],color=color,alpha=.56,lw=1.5)
            ax.scatter(d['chi2'],i,c=color,s=35,zorder=3)
            ax.scatter(d['AIC'],i,facecolors='white',edgecolors=color,marker='s',s=32,zorder=4)
        ax.axvline(0,lw=.85,color='#626568');ax.axhline(8.5,color='.82',lw=1)
        ax.grid(axis='x',alpha=.15);ax.set_title(label,loc='left',weight='bold',color=color)
        ax.spines[['right','top','left']].set_visible(False);ax.tick_params(axis='y',length=0)
        ax.set_xlabel('Difference from ΛCDM')
    lo=min(table[n]['delta']['chi2'] for table in suites.values() for n in models)
    hi=max(table[n]['delta']['AIC'] for table in suites.values() for n in models)
    for ax in axes:ax.set_xlim(np.floor(lo/2)*2-1,np.ceil(hi/2)*2+1)
    axes[0].set_yticks(np.arange(len(labels)),labels);axes[0].invert_yaxis()
    fig.subplots_adjust(left=.19,right=.98,top=.76,bottom=.19,wspace=.13)
    fig.text(.045,.94,'Does the dark-energy fit depend on the supernova sample?',fontsize=19,weight='bold')
    fig.text(.045,.883,'Same DESI DR2 BAO, Planck primary compression and lensing, and eBOSS growth in all three columns.',fontsize=11)
    axes[0].scatter([],[],color='#334953',s=35,label='χ²')
    axes[0].scatter([],[],facecolors='white',edgecolors='#334953',marker='s',s=32,label='AIC')
    fig.legend(*axes[0].get_legend_handles_labels(),loc='upper right',bbox_to_anchor=(.99,.87),ncol=2,frameon=False)
    fig.text(.045,.073,'Values to the left favor the trial model on the indicated criterion. Unrestricted CPL is a phenomenological comparison.\n'
             'The columns overlap in observations. The anchor offset and drift each add one fitted supernova parameter.',fontsize=9,color='.27')
    fig.savefig(FIGURE,dpi=210,facecolor='white');plt.close(fig)


def verify(data,sky,engines):
    assert data['sources']=={**p.SOURCES,**SOURCES}
    nr=0
    def check(label,name,r,s,early=False):
        nonlocal nr
        keys,_=keys_limits(name)
        x=np.array([r['parameters'][k] for k in keys])
        resp=None
        if name in (CDM,VAC,FLUID):
            engine=engines[name==FLUID]
            resp=engine.ratio(name,x,fresh=True)
            assert np.allclose(resp,r['direct_CLASS_response'],rtol=3e-8,atol=1e-10)
            if name==FLUID:
                assert x[-1]>=0 and FLUID_W>-1
            if name==CDM: assert x[-1]<=0
        if name in SCALARS:
            assert min(scalar_mass_minima(s,name,x))>=0,(label,name)
            audit=p.refined_audit(s,name,x)
            assert audit['minimum_mass_ratio_z0_80']>=0 and audit['min_F_z0_80']>0 and audit['minimum_kinetic_q_z0_80']>0
        output=record(s,name,x,resp,early)
        for k in ['chi2','AIC','BIC','S8','H0','Omega_m','n','k']:
            assert np.isclose(output[k],r[k],rtol=1e-8,atol=1e-7),(label,name,k,output[k],r[k])
        for key in BLOCKS: assert abs(output['chi2_blocks'][key]-r['chi2_blocks'][key])<2e-6
        for key,val in output['SN_nuisance'].items(): assert abs(val-r['SN_nuisance'][key])<1e-9
        if name==QUINT: assert r['parameters']['w_early']>=-1 and r['parameters']['w_rise']>=0
        nr+=1
    for label,s in sky.items():
        t=data['fits'][label]
        assert t['LCDM']['n']=={'Pantheon+':1620,'DES Y5':1859,'No SNe':30}[label]
        for name,r in t.items():
            check(label,name,r,s)
            assert abs(sum(r['delta_blocks'].values())-r['delta']['chi2'])<1e-7
            for key in ('chi2','AIC','BIC'): assert abs(r['delta'][key]-(r[key]-t['LCDM'][key]))<1e-7
        for name,r in data['recombination_density_R_sensitivity'][label].items(): check(label,name,r,s,True)
        if label=='No SNe':
            for name in (STEP,DRIFT): assert t[name]['delta']==dict(chi2=0.,AIC=0.,BIC=0.)
    cut=copy(sky['DES Y5']);cut.anchor=np.expm1(-cut.nz)<.1
    check('DES redshift cut',STEP,data['DES_redshift_anchor_sensitivity'],cut)
    assert sum(cut.anchor)==197 and sum(sky['DES Y5'].anchor)==194
    for label,r in data['diagnostics']['CPL_with_profiled_anchor'].items():
        check(label,CPL_STEP,r,sky[label])
    for model,probe in data['diagnostics']['off_zero_CLASS_checks'].items():
        x=np.array(probe['x'])
        result=engines[model==FLUID].ratio(model,x,fresh=True)
        fine=engines[model==FLUID].ratio(model,x,fresh=True,step=.0015)
        assert np.max(abs(result[4:8]/fine[4:8]-1))<.003
        assert np.allclose(result,probe['response'],rtol=3e-8)
    for xi in np.linspace(0,.42,31):
        w=FLUID_W
        mat=np.array([[-3*(1-w),-3*(1-w)*(3*(1+w)-xi)],[1/(1+w),1-2*xi/(1+w)]])
        assert np.max(np.linalg.eigvals(mat).real)<0
        assert np.isclose(np.linalg.det(mat),3*(1-w)*(2+xi/(1+w)))
    ref=json.loads(p.RESULT.read_text())['main']
    for model in ['LCDM','CPL',*SCALARS]:
        assert abs(data['fits']['Pantheon+'][model]['chi2']-ref[model]['chi2'])<.01
    assert FIGURE.read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    print(f'Verified {nr} likelihoods, input hashes, CLASS replays, scalar mass checks, nested limits and plot.',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,default=Path('/tmp/p13d'))
    parser.add_argument('--phase12-cache',type=Path,default=Path('/tmp/p12d'))
    parser.add_argument('--build',action='store_true');parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    pinned_inputs(args.cache);p.load_inputs(args.phase12_cache)
    skies=suites(args.cache,args.phase12_cache)
    engines={f:ExchangeResponse(class_binary(args.cache,f),args.cache,skies['Pantheon+']) for f in (False,True)}
    if args.build:
        d=describe(skies,args.cache)
        fits={};alt={}
        for label,sky in skies.items():
            fits[label],alt[label]=fit_suite(label,sky,engines[False])
            base=[fits[label]['LCDM']['parameters'][k] for k in p.NAMES]
            fits[label][FLUID]=fit_exchange(sky,FLUID,engines[True],base)
            add_differences(fits[label])
        d.update(fits=fits,recombination_density_R_sensitivity=alt, diagnostics=diagnostic_fits(skies,fits,engines),
                 DES_redshift_anchor_sensitivity=step_sensitivity(skies['DES Y5'],fits['DES Y5']['LCDM']))
        plot(d);verify(d,skies,engines)
        RESULT.write_text(json.dumps(d,indent=2,allow_nan=False)+'\n')
    else: verify(json.loads(RESULT.read_text()),skies,engines)


if __name__=='__main__': main()
