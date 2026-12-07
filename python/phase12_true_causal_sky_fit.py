"""Direct fit of compressed public sky likelihoods in late-time conformal scalar models.
Use --build to refit, --verify to replay the exported solutions and validate the sources.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

import camb
import h5py
import numpy as np
from numba import njit
from scipy.integrate import cumulative_simpson, simpson
from scipy.interpolate import CubicSpline, RectBivariateSpline
from scipy.linalg import block_diag, cholesky, solve_triangular
from scipy.optimize import least_squares

ROOT=Path(__file__).resolve().parents[1]
RESULT=ROOT/'results/phase12_true_causal_sky_fit.json'
FIG=ROOT/'plots/phase12_true_causal_sky_fit.png'
C=299792.458
SOURCES={'bao_cov': {'sha256': '252a143274c8a07c78694c119617d36594f6d7965d00319ca611c6ffb886e509',
             'url': 'https://raw.githubusercontent.com/CobayaSampler/bao_data/bb0c1c9009dc76d1391300e169e8df38fd1096db/desi_bao_dr2/desi_gaussian_bao_ALL_GCcomb_cov.txt'},
 'bao_mean': {'sha256': '9ac154ab583ce759c0f7eef3c978c7c70a6ead2d18774caceadf1a350a640585',
              'url': 'https://raw.githubusercontent.com/CobayaSampler/bao_data/bb0c1c9009dc76d1391300e169e8df38fd1096db/desi_bao_dr2/desi_gaussian_bao_ALL_GCcomb_mean.txt'},
 'cmb_distance_paper': {'sha256': '09effe1d0d8caa0173bf8c826a621fb3606ab884a4d2931b198212a4f47310b5',
                        'url': 'https://arxiv.org/pdf/1808.05724'},
 'dr1_shapefit_0': {'sha256': '4f836a69b4c1fe9ee9b4edb716e8467ea2c2b7666a0439fa8f3265d63de65c41',
                    'url': 'https://data.desi.lbl.gov/public/dr1/vac/dr1/full-shape-bao-clustering/v1.0/data/likelihood/likelihood_shapefit_spectrum-poles-rotated%2Bbao-recon_syst-rotation-hod-photo_BGS_BRIGHT-21.5_GCcomb_z0.1-0.4_thetacut0.05.h5'},
 'dr1_shapefit_1': {'sha256': '5bdcf7f873b6f9c5168893ea67b10ccdeb7cabb2cc2b106653a79acf85b677a2',
                    'url': 'https://data.desi.lbl.gov/public/dr1/vac/dr1/full-shape-bao-clustering/v1.0/data/likelihood/likelihood_shapefit_spectrum-poles-rotated%2Bbao-recon_syst-rotation-hod-photo_ELG_LOPnotqso_GCcomb_z1.1-1.6_thetacut0.05.h5'},
 'dr1_shapefit_2': {'sha256': 'fdad35c791e069c43058298625332c307e53827075126717d8730bda9b30d766',
                    'url': 'https://data.desi.lbl.gov/public/dr1/vac/dr1/full-shape-bao-clustering/v1.0/data/likelihood/likelihood_shapefit_spectrum-poles-rotated%2Bbao-recon_syst-rotation-hod-photo_LRG_GCcomb_z0.4-0.6_thetacut0.05.h5'},
 'dr1_shapefit_3': {'sha256': 'b8e08ca9e4de83ef8f667ce6c9e11a5bd72b9ce6fd7562b032937a5abbf4af0f',
                    'url': 'https://data.desi.lbl.gov/public/dr1/vac/dr1/full-shape-bao-clustering/v1.0/data/likelihood/likelihood_shapefit_spectrum-poles-rotated%2Bbao-recon_syst-rotation-hod-photo_LRG_GCcomb_z0.6-0.8_thetacut0.05.h5'},
 'dr1_shapefit_4': {'sha256': '297690bca6a174dd3ec17e851b0e7932126cb903e3b0f635f4ae679538ee0c12',
                    'url': 'https://data.desi.lbl.gov/public/dr1/vac/dr1/full-shape-bao-clustering/v1.0/data/likelihood/likelihood_shapefit_spectrum-poles-rotated%2Bbao-recon_syst-rotation-hod-photo_LRG_GCcomb_z0.8-1.1_thetacut0.05.h5'},
 'dr1_shapefit_5': {'sha256': 'bb76db24aa1659eedbccb794ab48a73cef26239eace8147019c737ba18ec67d7',
                    'url': 'https://data.desi.lbl.gov/public/dr1/vac/dr1/full-shape-bao-clustering/v1.0/data/likelihood/likelihood_shapefit_spectrum-poles-rotated%2Bbao-recon_syst-rotation-hod-photo_QSO_GCcomb_z0.8-2.1_thetacut0.05.h5'},
 'growth_LRG': {'sha256': 'a098ea4df320ac1c18a9404237a75ae26953e16403a20294beb1d9573be33c56',
                'url': 'https://raw.githubusercontent.com/CobayaSampler/bao_data/bb0c1c9009dc76d1391300e169e8df38fd1096db/sdss_DR16_BAOplus_LRG_FSBAO_DMDHfs8.dat'},
 'growth_LRG_covtot': {'sha256': '409cabbf4ccf6993053427f5a34d52e6557f2429c17777267459471180e72f96',
                       'url': 'https://raw.githubusercontent.com/CobayaSampler/bao_data/bb0c1c9009dc76d1391300e169e8df38fd1096db/sdss_DR16_BAOplus_LRG_FSBAO_DMDHfs8_covtot.txt'},
 'growth_QSO': {'sha256': 'cddd6cbbca7dadc910a5e8742f1f2144c066cb347b8ba03ae0bd4876fa06d8ed',
                'url': 'https://raw.githubusercontent.com/CobayaSampler/bao_data/bb0c1c9009dc76d1391300e169e8df38fd1096db/sdss_DR16_BAOplus_QSO_FSBAO_DMDHfs8.dat'},
 'growth_QSO_covtot': {'sha256': '88f844447fb546792769cdf09b4df7b7a7f77a948f02ef371f54a6f7dddb3d41',
                       'url': 'https://raw.githubusercontent.com/CobayaSampler/bao_data/bb0c1c9009dc76d1391300e169e8df38fd1096db/sdss_DR16_BAOplus_QSO_FSBAO_DMDHfs8_covtot.txt'},
 'lens_cov': {'sha256': 'f4db1c9fddda9d1c59f133ba03bc78ccdd6163b7dce5ecf5d095e2a221f73df0',
              'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_cov.dat'},
 'lens_data': {'sha256': '712ffa482d98436dd46ab2f76782a11490c177a738d3ac89670a7700394d52ed',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_bandpowers.dat'},
 'lens_definition': {'sha256': '64b318fc5445931a0d6fa718e154c8bc154cf3f3cee2fbdfd27ae23374b7c2ff',
                     'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1.dataset'},
 'lens_fid': {'sha256': 'df4fe3c9fcb34ecb681810810312a1672a2b298935b704e527f1fe8629a5f8ce',
              'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lensing_fiducial_correction.dat'},
 'lens_marginal': {'sha256': '83d2c438226bc7f4477fa27ef1512cdc92abe0e60be5ef794c11fce2e30e7f8c',
                   'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged.dataset'},
 'response1': {'sha256': 'b4a7bb7a0deca2d441a1d9c60a8c8974c0ec286347c163352bc74fe33ec101b9',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window1.dat'},
 'response2': {'sha256': '6eddca78a6470de1f2f0499f9dcb234da7c6b4ca2c96c0e9ff92c4d3d2b23284',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window2.dat'},
 'response3': {'sha256': 'da37c23165cd94448f809ecd467e398ca22c4f020e1c58ba10e61f20deaf98cf',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window3.dat'},
 'response4': {'sha256': 'c5a2df3330eb666e9e3cdab5d00b9b6a5cd63cc517a148819ad2f5b00be2f463',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window4.dat'},
 'response5': {'sha256': 'cd438d7a4cb08fc0aca6cb0ddb4583223dc798be3c0f69b72368d85fb53693ea',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window5.dat'},
 'response6': {'sha256': 'e956dd380a450f371df8e7c373cd7721586c23b4988235539b1329974fea5b28',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window6.dat'},
 'response7': {'sha256': '467a79e135af77e027b8997db2eb575c5f157bf8a2979b9e2d292fcaaeca18fe',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window7.dat'},
 'response8': {'sha256': '3d82e39fb7a304b5e5b514c2ff21ffd7fc2511c75604d5cb0444f909e3c7c4e2',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window8.dat'},
 'response9': {'sha256': '533b4bec2bd1ea8b94a6276bc0420a714c90ffa9302988746f5d0ef0e0c07f07',
               'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_CMBmarged_lens_delta_window/window9.dat'},
 'sn_cov': {'sha256': 'abf806d966485e64afdb359c87bffc0ecc00d05eff0a31ced66f247385df0fdc',
            'url': 'https://raw.githubusercontent.com/PantheonPlusSH0ES/DataRelease/82af1443540fa9e046c317545c9b93cbbad573f8/Pantheon+_Data/4_DISTANCES_AND_COVAR/Pantheon+SH0ES_STAT+SYS.cov'},
 'sn_data': {'sha256': '1cb0fc379ef066afdc2ffd1857681cc478024570d8a3eba284fb645775198cf8',
             'url': 'https://raw.githubusercontent.com/PantheonPlusSH0ES/DataRelease/82af1443540fa9e046c317545c9b93cbbad573f8/Pantheon+_Data/4_DISTANCES_AND_COVAR/Pantheon+SH0ES.dat'},
 'window1': {'sha256': '5e27206e7d336b2ff2a38501d12260c62d9d705f8ff403cef9237ea4d6c7fb3b',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window1.dat'},
 'window2': {'sha256': 'e22cb4e63d63088b2a984da6ab6bd1df973fe4ed9bb138a63450279cfa9e719e',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window2.dat'},
 'window3': {'sha256': 'b7b55672fa67cf36df47e62852a655cf587bfb75ee64bd9df201c88b71f410e1',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window3.dat'},
 'window4': {'sha256': '9b86d2b3d46ab96da338608b3a48f5b09e88b1a9bd56f92105bfe99cdccd001e',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window4.dat'},
 'window5': {'sha256': '2ce9fc4011f96e7b4705f2d9ce043cbb57ece9c654c5021b12b386c6887fec0e',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window5.dat'},
 'window6': {'sha256': 'f604cb6ec5c4bc56236c5f4a6dea15de96ebfa8ce5af4a5c58e6b19b88708f18',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window6.dat'},
 'window7': {'sha256': '2c3ce56a1d3e1609dfad1ed9d4588792407312064d007b68d11cd30bf1ff281d',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window7.dat'},
 'window8': {'sha256': '9a133818ae57cee9bbe3072cd212ac892ea373cf8f72968868da7c3a1795c79d',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window8.dat'},
 'window9': {'sha256': '0e75c66ed1cfa4b8a5e1cf760751836a546c4bfdf51896a35588c6af43885224',
             'url': 'https://raw.githubusercontent.com/carronj/planck_PR4_lensing/e08f1dc256f0c442662a708eb22e2cb488408fee/planckpr4lensing/data_pr4/pp_consext8_npipe_smicaed_TiPi_jTP_pre30T_kfilt_rdn0cov_PS1_window/window9.dat'}}

SOURCES['primary_chains'] = dict(
    url='https://irsa.ipac.caltech.edu/data/Planck/release_3/ancillary-data/cosmoparams/COM_CosmoParams_base-plikHM-TTTEEE-lowl-lowE_R3.00.zip',
    sha256='52cf6793f14e250ffc1436ce7f6fe6d92f6a066c433ec9efc66e4178f3d45a1f')


def load_inputs(cache):
    cache.mkdir(exist_ok=True,parents=True)
    def check(item):
        key,src=item
        path=cache/key
        if not path.exists():
            data=urlopen(src['url'],timeout=160).read()
            if hashlib.sha256(data).hexdigest()!=src['sha256']:raise ValueError(src['url'])
            path.write_bytes(data)
        if hashlib.sha256(path.read_bytes()).hexdigest()!=src['sha256']:raise ValueError(str(path))
    list(ThreadPoolExecutor(6).map(check,SOURCES.items()))


# The baseline expansion contains the standard neutrino transition tabulated by CAMB.
NGRID=np.linspace(-8.4,0,721)
A=np.exp(NGRID)
OMEGA=np.linspace(.123,.163,7)
BARYON=np.linspace(.0209,.0239,5)
KV=np.geomspace(1e-4,28.,600)
HREF=.6736; WREF=.143; BREF=.02237; SREF=.811
LENS_L=np.unique(np.rint(np.geomspace(2,2500,110)).astype(int))
NAMES=['omega_m_h2','h','omega_b_h2','sigma8']
EXTRA={'LCDM':[], 'CPL':['w0','wa'], 'DESI template':['mu0','Sigma0'],
       'Screened power':['c','q'], 'Screened polynomial':['c','d','q'],
       'Unscreened polynomial':['c','d','q'],
       'Unscreened constant kinetic':['c','d','q'], 'Screened constant kinetic':['c','d','q'],
       'Unscreened mixed kinetic':['c','d','eta','q'], 'Screened mixed kinetic':['c','d','eta','q']}
LIMIT={'omega_m_h2':(.124,.162),'omega_b_h2':(.021,.0238),'h':(.60,.77),'sigma8':(.64,.97),
       'w0':(-1.5,-.4),'wa':(-2.8,1.),'mu0':(-.85,1.5),'Sigma0':(-.75,1.),
       'c':(-.25,.25),'d':(-.38,.38),'q':(.0001,1.6),'eta':(0.,1.)}
INITIAL={'omega_m_h2':WREF,'h':HREF,'omega_b_h2':BREF,'sigma8':SREF,
         'w0':-.85,'wa':-.6,'mu0':0.,'Sigma0':0.,'c':-.015,'d':.03,'q':.2,'eta':.5}


def cambpars(wm,wb,h=HREF):
    p=camb.CAMBparams()
    p.set_cosmology(H0=100*h,ombh2=wb,omch2=wm-wb-.00064486657,mnu=.06,nnu=3.044,
                    omk=0,tau=.0544,TCMB=2.7255)
    p.InitPower.set_params(As=2.1e-9,ns=.9649)
    return p


def transfer_grid(cache):
    dest=cache/('phase12_transfer_v3_'+camb.__version__+'.npz')
    if not dest.exists():
        tab=np.zeros((len(OMEGA),len(BARYON),len(KV)+3))
        for i,wm in enumerate(OMEGA):
            for j,wb in enumerate(BARYON):
                p=cambpars(wm,wb)
                p.WantCls=False;p.set_matter_power(redshifts=[0],kmax=30,nonlinear=False)
                r=camb.get_results(p);d=r.get_derived_params()
                pk=r.get_matter_power_interpolator(nonlinear=False,hubble_units=False,k_hunit=False)
                tab[i,j]=np.r_[d['zstar'],d['rstar'],d['rdrag'],np.log(pk.P(0,KV))]
        p=cambpars(WREF,BREF)
        p.set_for_lmax(2800,lens_potential_accuracy=1)
        p.set_matter_power(redshifts=[0.],kmax=12,nonlinear=True)
        r=camb.get_results(p)
        cl=r.get_lens_potential_cls(lmax=2500)[:,0]
        radiation=r.get_background_densities(A,vars=['photon','neutrino','nu'])
        g=sum(radiation.values())/(3*(100/C)**2*A**4)
        nu0=r.get_Omega('nu')*HREF**2
        np.savez(dest,tab=tab,g=g,nu0=nu0,cl=cl,sigma_ref=r.get_sigma8_0())
    return np.load(dest)


@njit
def correction_grid(g,gn,f,fn,fnn,q,step,u0):
    # Integrate the dark-energy contribution alone to avoid subtracting matter-era terms.
    n=len(g);u=np.zeros(n);u[-1]=u0
    coeff=-(fnn-fn)/(f+fn/2)
    source=(-q-(fnn-fn)*g+(1-f-fn/2)*gn)/(f+fn/2)
    for i in range(n-1,0,-1):
        j=i-1
        mid=(coeff[i]+coeff[j])/2
        sm=(source[i]+source[j])/2
        k1=coeff[i]*u[i]+source[i]
        k2=mid*(u[i]-step*k1/2)+sm
        k3=mid*(u[i]-step*k2/2)+sm
        k4=coeff[j]*(u[i]-step*k3)+source[j]
        u[j]=u[i]-step*(k1+2*k2+2*k3+k4)/6
    return u,coeff*u+source


@njit
def grow(hlog,source,step,start,delta0,v0):
    delta=np.zeros(len(hlog));v=np.zeros(len(hlog))
    delta[start]=delta0;v[start]=v0
    for i in range(start,len(hlog)-1):
        j=i+1
        a=-(2+hlog[i]);b=source[i]
        am=-(2+(hlog[i]+hlog[j])/2);bm=(source[i]+source[j])/2
        d=delta[i];vv=v[i]
        k1=vv;l1=a*vv+b*d
        k2=vv+l1*step/2;l2=am*k2+bm*(d+k1*step/2)
        k3=vv+l2*step/2;l3=am*k3+bm*(d+k2*step/2)
        k4=vv+l3*step;l4=-(2+hlog[j])*k4+source[j]*(d+k3*step)
        delta[j]=d+step*(k1+2*k2+2*k3+k4)/6
        v[j]=vv+step*(l1+2*l2+2*l3+l4)/6
    return delta,v


def background(name,x,rad,nu0):
    wm,h,wb,s8=x[:4];a=A
    matter=(wm-nu0)/h**2/a**3
    g=matter+rad/h**2
    gn=-3*matter+CubicSpline(NGRID,rad)(NGRID,1)/h**2
    f=np.ones_like(a);fn=np.zeros_like(a);fnn=fn.copy();q=fn.copy()
    mu=f.copy();sig=f.copy()
    if name in ('LCDM','DESI template','CPL'):
        w0,wa=x[4:] if name=='CPL' else (-1.,0.)
        u=(1-g[-1])*a**(-3*(1+w0+wa))*np.exp(3*wa*(a-1))
        un=-3*(1+w0+wa*(1-a))*u
        if name=='DESI template':
            mu=1+x[4]/(g+u);sig=1+x[5]/(g+u)
    else:
        c=x[4];d=0 if name=='Screened power' else x[5]
        # Analytic basis and N derivatives; the anchored basis has a double zero at a=1.
        co=np.array([c+d,-d]) if 'Unscreened' not in name else np.convolve([c+d,-d],[1,-2,1])
        for j,value in enumerate(co):
            term=value*a**(4+j);f+=term;fn+=(4+j)*term;fnn+=(4+j)**2*term
        eta=x[-2] if 'mixed kinetic' in name else (0. if 'constant kinetic' in name else 1.)
        q=x[-1]*((1-eta)+eta*a**2)
        if np.min(f+fn/2)<.05 or np.min(f)<.05:raise ValueError('Degenerate background')
        u,un=correction_grid(g,gn,f,fn,fnn,q,NGRID[1]-NGRID[0],1-g[-1])
        sig=1/f
        mu=sig*(1+fn**2/(2*f*q/(g+u)+3*fn**2))
    e2=g+u
    if np.min(e2)<=0 or not np.isfinite(e2).all():raise ValueError('Invalid H')
    hlog=(gn+un)/(2*e2)
    chi=cumulative_simpson((1/(a*np.sqrt(e2)))[::-1],dx=NGRID[1]-NGRID[0],initial=0)[::-1]*C/(100*h)
    # Meszaros initial conditions at z~80; early continuation is immaterial to low-z growth ratios.
    start=np.searchsorted(a,1/81)
    eq=4.18e-5/wm
    delta,v=grow(hlog,1.5*matter/e2*mu,NGRID[1]-NGRID[0],start,a[start]+2*eq/3,a[start])
    delta[:start]=a[:start]+2*eq/3
    norm=delta[-1]
    return chi,e2,delta/norm,v/norm,mu,sig,f,fn,q,hlog


class Sky:
    def __init__(self,cache):
        tr=transfer_grid(cache)
        self.rad=tr['g'];self.nu0=float(tr['nu0'])
        self.primary=compress_planck_primary(cache)
        from scipy.interpolate import RegularGridInterpolator
        self.transfer=RegularGridInterpolator((OMEGA,BARYON),tr['tab'],method='cubic',solver=__import__('scipy.sparse.linalg',fromlist=['spsolve']).spsolve)
        self.bao=np.genfromtxt(cache/'bao_mean',dtype=None,encoding='utf-8')
        self.bao_chol=cholesky(np.loadtxt(cache/'bao_cov'),lower=True)
        sn=np.genfromtxt(cache/'sn_data',names=True,dtype=None,encoding='utf8',usecols=(2,6,8))
        ok=sn['zHD']>.01
        self.nz=-np.log1p(sn['zHD'][ok]);self.zhel=sn['zHEL'][ok];self.mb=sn['m_b_corr'][ok]
        cov=np.loadtxt(cache/'sn_cov');cov=cov[1:].reshape(int(cov[0]),-1)[np.ix_(ok,ok)]
        self.sn_chol=cholesky(cov,lower=True)
        self.ones=solve_triangular(self.sn_chol,np.ones(len(self.mb)),lower=True)
        self.prior_mean=np.array([1.750235,301.4707,.02235976])
        self.prior_prec=np.linalg.cholesky([[94392.3971,-1360.4913,1664517.2916],[-1360.4913,161.4349,3671.6180],[1664517.2916,3671.6180,79719182.5162]]).T
        data=[];covs=[]
        for src in ('LRG','QSO'):
            values=np.genfromtxt(cache/('growth_'+src),dtype=None,encoding='utf8')
            ok=values['f2']=='f_sigma8';data.extend(zip(values['f0'][ok],values['f1'][ok]))
            cv=np.atleast_2d(np.loadtxt(cache/('growth_'+src+'_covtot')))
            covs.append(cv[np.ix_(ok,ok)])
        self.gz,self.gdata=np.asarray(data).T;self.gchol=cholesky(block_diag(*covs),lower=True)
        self.lobs=np.loadtxt(cache/'lens_data')[:,4]
        self.lcov=np.loadtxt(cache/'lens_cov');self.lchol=cholesky(self.lcov,lower=True)
        self.lfid=np.loadtxt(cache/'lens_fid')[:,1]
        self.windows=np.zeros((9,2501))
        for i in range(9):
            for prefix in ('window','response'):
                ls,w=np.loadtxt(cache/(prefix+str(i+1))).T
                self.windows[i,ls.astype(int)]+=w
        self.lz=np.linspace(0.0001,7.,161)
        self.fid=np.array([WREF,HREF,BREF,float(tr['sigma_ref'])])
        ba=background('LCDM',self.fid,self.rad,self.nu0)
        th=self.transfer(self.fid[[0,2]])[0]
        self.lcal=tr['cl'][LENS_L]/self.limber(self.fid,ba,th)

    def limber(self,x,ba,th):
        wm,h,wb,s8=x[:4]
        chi,e2,D,_,_,sig,*_=ba
        chi_star=CubicSpline(NGRID,chi)(-np.log1p(th[0]))
        t=self.lz
        zkar=np.interp(-t,NGRID,chi)
        sel=zkar<chi_star
        t=t[sel];zkar=zkar[sel]
        vals=np.interp(-t,NGRID,D*sig/A)
        kernel=(1-zkar/chi_star)**2*vals**2*np.exp(t)/np.sqrt(np.interp(-t,NGRID,e2))*(C/(100*h))
        k=(LENS_L[:,None]+.5)/zkar
        pk=np.exp(np.interp(np.log(k),np.log(KV),th[3:]))
        kR=KV*8/h
        win=3*(np.sin(kR)-kR*np.cos(kR))/kR**3
        var=simpson(KV**3*np.exp(th[3:])*win**2,x=np.log(KV))/(2*np.pi**2)
        return (2/np.pi)*(1.5*wm*(100/C)**2)**2*simpson(kernel*pk,x=t,axis=1)*s8**2/var

    def predictions(self,name,x):
        wm,h,wb,s8=x[:4]
        ba=background(name,x,self.rad,self.nu0)
        chi,e2,D,V,mu,sig,*_=ba
        zstar,rs,rd,*_=th=self.transfer(x[[0,2]])[0]
        distance=CubicSpline(NGRID,chi)
        efunc=CubicSpline(NGRID,np.log(e2))
        z=self.bao['f0'];n=-np.log1p(z)
        dm=distance(n);dh=C/(100*h)*np.exp(-.5*efunc(n))
        bp=np.select([self.bao['f2']=='DM_over_rs',self.bao['f2']=='DH_over_rs'],[dm,dh],default=np.cbrt(z*dh*dm**2))/rd
        ds=distance(-np.log1p(zstar))
        cp=np.array([100*np.sqrt(wm)*ds/C,np.pi*ds/rs,wb])
        snpred=25+5*np.log10((1+self.zhel)*distance(self.nz))
        gp=s8*CubicSpline(NGRID,V)(-np.log1p(self.gz))
        cl=self.limber(x,ba,th)*self.lcal
        cls=np.interp(np.log(np.maximum(2,np.arange(2501))),np.log(LENS_L),np.log(cl))
        lp=self.windows@np.exp(cls)-self.lfid
        return bp,cp,snpred,gp,lp

    def blocks(self,name,x):
        bp,cp,sn,gp,lp=self.predictions(name,x)
        residual=solve_triangular(self.sn_chol,sn-self.mb,lower=True,check_finite=False)
        mag=-np.dot(residual,self.ones)/np.dot(self.ones,self.ones)
        return dict(BAO=solve_triangular(self.bao_chol,bp-self.bao['f1'],lower=True),
            CMB_geometry=self.prior_prec@(cp-self.prior_mean),SN=residual+mag*self.ones,
            RSD=solve_triangular(self.gchol,gp-self.gdata,lower=True),
            CMB_lensing=solve_triangular(self.lchol,lp-self.lobs,lower=True)),mag


def calibration_diagnostics(sky,name,x):
    """Compare the calibrated projection with a direct CAMB calculation in GR."""
    wm,h,wb,s8=x[:4]
    params=cambpars(wm,wb,h)
    if name=='CPL':params.set_dark_energy(w=x[4],wa=x[5],dark_energy_model='ppf')
    params.set_for_lmax(2800,lens_potential_accuracy=1)
    params.set_matter_power(redshifts=[0.],kmax=12,nonlinear=True)
    cosmo=camb.get_results(params)
    exact_lnAs=np.log(21*(s8/cosmo.get_sigma8_0())**2)
    params.InitPower.set_params(As=1e-10*np.exp(exact_lnAs),ns=.9649)
    cosmo=camb.get_results(params)
    exact=sky.windows@cosmo.get_lens_potential_cls(lmax=2500)[:,0]-sky.lfid
    predicted=sky.predictions(name,x)[-1]
    z=cosmo.get_derived_params()['zstar']
    dm=cosmo.angular_diameter_distance(z)*(1+z)
    return dict(exact_ln_1e10_As=float(exact_lnAs),compressed_ln_1e10_As=primordial_amplitude(sky,name,x),exact_CAMB_bands=exact.tolist(),projection_bands=predicted.tolist(),
        max_band_fractional_error=float(np.max(abs(predicted/exact-1))),
        chi2_exact_lens=float(np.sum(solve_triangular(sky.lchol,exact-sky.lobs,lower=True)**2)),
        chi2_projection_lens=float(np.sum(solve_triangular(sky.lchol,predicted-sky.lobs,lower=True)**2)),
        exact_R=100*np.sqrt(wm)*dm/C,exact_lA=np.pi*dm/cosmo.get_derived_params()['rstar'])


def shapefit_data(sky,cache):
    from pathlib import Path
    obs=[]
    for i in range(6):
        key='dr1_shapefit_'+str(i)
        with h5py.File(cache/key) as f:
            g=f['observable/shapefit']
            order=[k.decode() for k in g['labels_values'][()]]
            cov=f['covariance/value'][()]
            idx=order.index('df')
            obs.append(dict(source=key,z=float(g.attrs['zeff']),parameters=order,
                      values=[float(g[k+'/value'][0]) for k in order],
                      covariance=cov.tolist(),df=float(g['df/value'][0]),sigma=float(np.sqrt(cov[idx,idx]))))
    return obs


def shape_prediction(sky,name,x):
    wm,h,wb,s8=x[:4]
    th=sky.transfer(x[[0,2]])[0]
    ba=background(name,x,sky.rad,sky.nu0)
    # The pivot in inverse Mpc scales as (0.03 h_fid) r_d,fid / r_d.
    # Convert P in Mpc^3 to the ratio at matched primordial wavelength.
    kr=KV*8/h
    window=3*(np.sin(kr)-kr*np.cos(kr))/kr**3
    var=simpson(KV**3*np.exp(th[3:])*window**2,x=np.log(KV))/(2*np.pi**2)
    kd=.03*HREF*sky.shape_rd/th[2]
    ap=np.exp(np.interp(np.log(kd),np.log(KV),th[3:]))*(sky.shape_rd/th[2])**3
    return CubicSpline(NGRID,ba[3])(-np.log1p(sky.shape_z))*s8*np.sqrt(ap/var)


def add_shapefit(sky,cache):
    sky.shape_data=shapefit_data(sky,cache)
    sky.shape_z=np.array([r['z'] for r in sky.shape_data])
    sky.shape_obs=np.array([r['df'] for r in sky.shape_data])
    sky.shape_err=np.array([r['sigma'] for r in sky.shape_data])
    ref=sky.fid.copy()
    ref[0]=.02237+.12+.0006442
    ref[3]*=np.sqrt(2.083/2.1)
    sky.shape_rd=sky.transfer(ref[[0,2]])[0][2]
    sky.shape_normalization=shape_prediction(sky,'LCDM',ref)


def solve(sky,name,start=None,fixed=None,growth='eBOSS',drop=(),candles=False,amplitude=False):
    keys=NAMES+EXTRA[name]
    fixed={} if fixed is None else fixed
    idx=[i for i,k in enumerate(keys) if k not in fixed]
    base=np.array([fixed.get(k,(start or {}).get(k,INITIAL[k])) for k in keys])
    limits=LIMIT.copy()
    if 'Unscreened' in name:limits.update(c=(-3.,3.),d=(-12.,12.))
    lo,hi=np.array([limits[keys[i]] for i in idx]).T
    def evaluate(x):
        b,mag=sky.blocks(name,x)
        if candles and 'Unscreened' in name:
            ba=background(name,x,sky.rad,sky.nu0)
            gwd=CubicSpline(NGRID,ba[4])(sky.nz)/ba[4][-1]
            shift=solve_triangular(sky.sn_chol,3.75*np.log10(gwd),lower=True,check_finite=False)
            dm=-sky.ones@shift/(sky.ones@sky.ones)
            b['SN']+=shift+dm*sky.ones
            mag+=dm
        if amplitude:
            geometry=np.linalg.solve(sky.prior_prec,b['CMB_geometry'])+sky.prior_mean
            pred=np.r_[geometry,primordial_amplitude(sky,name,x)]
            b['CMB_geometry']=solve_triangular(sky.primary['chol'],pred-sky.primary['mean'],lower=True)
        if growth=='DESI':
            b['RSD']=(shape_prediction(sky,name,x)/sky.shape_normalization-sky.shape_obs)/sky.shape_err
        return {k:v for k,v in b.items() if k not in drop},mag
    def fun(y):
        x=base.copy();x[idx]=y
        try:
            blocks,_=evaluate(x)
            v=np.concatenate(list(blocks.values()))
            if np.isfinite(v).all():return v
        except (ValueError,FloatingPointError):pass
        return np.full(sum(sizes[k] for k in sizes if k not in drop),1e6)
    sizes={'BAO':len(sky.bao),'SN':len(sky.mb),'CMB_geometry':4 if amplitude else 3,'CMB_lensing':9,'RSD':4 if growth=='eBOSS' else 6}
    fit=least_squares(fun,np.clip(base[idx],lo+1e-10,hi-1e-10),bounds=(lo,hi),x_scale='jac',
                      ftol=3e-9,xtol=3e-9,gtol=3e-7,max_nfev=220)
    x=base.copy();x[idx]=fit.x
    b,mag=evaluate(x);chi={k:float(v@v) for k,v in b.items()}
    k=len(idx)+int('SN' not in drop);n=sum(v.size for v in b.values())
    return dict(parameters=dict(zip(keys,map(float,x))),M_B=float(mag),
                chi2_blocks=chi,chi2=sum(chi.values()),n=n,k=k,AIC=sum(chi.values())+2*k,
                BIC=sum(chi.values())+k*np.log(n),success=bool(fit.success),
                evaluations=int(fit.nfev),bound_parameters=[keys[j] for j,v in zip(idx,fit.active_mask) if v])


def best(sky,name,**kwargs):
    seeds=[None]
    if name.startswith(('Unscreened','Screened')):
        seeds+=[dict(c=.04,d=-.065,q=.05),dict(c=-.07,d=.12,q=.55)]
    elif name=='CPL':seeds+=[dict(w0=-.98,wa=-.03)]
    fits=[solve(sky,name,start=s,**kwargs) for s in seeds]
    r=min(fits,key=lambda v:v['chi2'])
    r['multistart_chi2']=[f['chi2'] for f in fits]
    return r


def mass_audit(name,x,sky):
    """Einstein-frame canonical scalar mass at fixed conserved Einstein-frame dust number."""
    ba=background(name,x,sky.rad,sky.nu0)
    _,e2,_,_,mu,sig,f,fn,q,hlog=ba
    wm,h=x[:2]
    g=(wm-sky.nu0)/h**2/A**3+sky.rad/h**2
    pot=(3*f*e2-3*g-.5*q+3*e2*fn)/f**2
    phin=np.sqrt(q/(f*e2)+1.5*(fn/f)**2)
    density=3*wm/h**2/(np.sqrt(f)*A)**3
    u=CubicSpline(NGRID,pot);coupling=CubicSpline(NGRID,1/np.sqrt(f))
    logvel=CubicSpline(NGRID,np.log(phin))(NGRID,1)
    m2=(u(NGRID,2)-logvel*u(NGRID,1)+density*(coupling(NGRID,2)-logvel*coupling(NGRID,1)))/phin**2
    # Restrict diagnostics to the interior, where a finite difference has nearby support.
    supported=(A>1/3)&(A<.98)
    kc=A*np.sqrt(f*np.abs(m2))*100*h/C
    return dict(min_mass_squared_over_H0_squared=float(np.min(m2[supported])),
                min_mE2_over_HE2=float(np.min((m2*f/(e2*(1+fn/(2*f))**2))[supported])),
                max_abs_compton_wavenumber_Mpc_inverse=float(np.max(kc[supported])),
                max_QS_force_enhancement=float(np.max((mu/sig-1)[supported])),
                min_F=float(np.min(f)),max_F=float(np.max(f)),
                min_kinetic_over_Fref_H0sq_z0_2=float(np.min(q[A>=1/3])))


def compress_planck_primary(cache):
    """Gaussian compression of the four Planck PR3 primary TTTEEE+lowE chain segments."""
    import io,zipfile
    root='base/plikHM_TTTEEE_lowl_lowE/base_plikHM_TTTEEE_lowl_lowE'
    with zipfile.ZipFile(cache/'primary_chains') as archive:
        raw=archive.read(root+'.paramnames')
        names=[row.split()[0].rstrip('*') for row in raw.decode().splitlines() if row.strip()]
        cols=[0]+[2+names.index(k) for k in ['H0','omegam','DAstar','thetastar','omegabh2','logA']]
        values=[];sources={}
        for i in range(1,5):
            key=root+'_'+str(i)+'.txt'
            raw=archive.read(key);sources[key]=hashlib.sha256(raw).hexdigest()
            data=np.loadtxt(io.BytesIO(raw),usecols=cols)
            values.append(data[round(.3*len(data)):])
    weight,H0,om,dmGpc,theta,wb,logA=np.concatenate(values).T
    samples=np.column_stack([H0*np.sqrt(om)*dmGpc*1000/C,100*np.pi/theta,wb,logA])
    mean=np.average(samples,weights=weight,axis=0)
    cov=np.cov(samples.T,aweights=weight,ddof=0)
    return dict(mean=mean,cov=cov,chol=cholesky(cov,lower=True),rows=len(weight),member_sha256=sources)


def primordial_amplitude(sky,name,x):
    wm,h,wb,s8=x[:4]
    th=sky.transfer(x[[0,2]])[0]
    kr=KV*8/h;window=3*(np.sin(kr)-kr*np.cos(kr))/kr**3
    var=simpson(KV**3*np.exp(th[3:])*window**2,x=np.log(KV))/(2*np.pi**2)
    gr=x[:4].copy();gr[1]=HREF
    anchor=np.searchsorted(A,1/81)
    growth_ratio=background('LCDM',gr,sky.rad,sky.nu0)[2][anchor]/background(name,x,sky.rad,sky.nu0)[2][anchor]
    return float(np.log(21*s8**2/(var*growth_ratio**2)))


def mass_grid(name,x,sky,ba):
    # Canonical Einstein scalar, dust with conserved particle number; radiation is traceless.
    _,e2,_,_,_,_,f,fn,q,_=ba
    g=(x[0]-sky.nu0)/x[1]**2/A**3+sky.rad/x[1]**2
    if 'Unscreened' in name:
        c,d=x[4:6];df=A**4*(1-A)**2*(c+d*(1-A))
    else:
        c=x[4];d=0 if name=='Screened power' else x[5];df=A**4*(c+d*(1-A))
    u,unused=correction_grid(g,-3*(x[0]-sky.nu0)/x[1]**2/A**3+CubicSpline(NGRID,sky.rad)(NGRID,1)/x[1]**2,
                              f,fn,CubicSpline(NGRID,fn)(NGRID,1),q,NGRID[1]-NGRID[0],1-g[-1])
    # Use E^2-g only where the subtraction is well conditioned; early on the smooth u solution is better.
    u=np.where(A>.03,e2-g,u)
    potential=(3*((df+fn)*g+(f+fn)*u)-q/2)/f**2
    phiN=np.sqrt(q/(f*e2)+1.5*(fn/f)**2)
    dlog=CubicSpline(NGRID,np.log(phiN))(NGRID,1)
    pot=CubicSpline(NGRID,potential)
    coupling=CubicSpline(NGRID,np.expm1(-.5*np.log1p(df)))
    rho_star=3*x[0]/x[1]**2/(A*np.sqrt(f))**3
    mass=(pot(NGRID,2)-dlog*pot(NGRID,1)+rho_star*(coupling(NGRID,2)-dlog*coupling(NGRID,1)))/phiN**2
    return mass, mass*f/(e2*(1+fn/(2*f))**2)


KFORCE=np.geomspace(1e-4,30,36)


def finite_predictions(sky,name,x,growth="eBOSS"):
    from scipy.ndimage import map_coordinates
    wm,h,wb,s8=x[:4]
    ba=background(name,x,sky.rad,sky.nu0)
    chi,e2,_,_,mu,sig,f,fn,q,hlog=ba
    mass,mratio=mass_grid(name,x,sky,ba)
    # This extension keeps the optimizer defined outside the feasible set. Any returned fit
    # must independently pass the unmodified mass test; no clipped mass enters its fitted epoch.
    kc2=(100*h/C)**2*A**2*f*np.maximum(mass,0)
    start=np.searchsorted(A,1/81)
    matter=(wm-sky.nu0)/(h**2*A**3)
    ds=[];vs=[]
    for k in KFORCE:
        muk=sig+(mu-sig)*k**2/(k*k+kc2)
        d,v=grow(hlog,1.5*matter/e2*muk,NGRID[1]-NGRID[0],start,A[start]+2*4.18e-5/(3*wm),A[start])
        d[:start]=A[:start]+2*4.18e-5/(3*wm)
        ds.append(d);vs.append(v)
    ds=np.array(ds);vs=np.array(vs)
    norm=ds[-1,-1];ds/=norm;vs/=norm
    th=sky.transfer(x[[0,2]])[0]; zstar,rs,rd=th[:3]
    ks=np.log(KV);kf=np.log(KFORCE)
    kr=KV*8/h;win=3*(np.sin(kr)-kr*np.cos(kr))/kr**3
    kernel=KV**3*np.exp(th[3:])*win**2/(2*np.pi**2)
    variance=simpson(kernel*np.interp(ks,kf,ds[:,-1])**2,x=ks)
    gp=[]
    zs=sky.gz if growth=='eBOSS' else sky.shape_z
    for z in zs:
        iz=np.interp(-np.log1p(z),NGRID,np.arange(len(A)))
        ki=(ks-kf[0])/(kf[1]-kf[0])
        coords=np.stack((ki,np.full_like(ki,iz)))
        dz=map_coordinates(ds,coords,order=1,mode='nearest')
        vz=map_coordinates(vs,coords,order=1,mode='nearest')
        density_var=simpson(kernel*dz**2,x=ks)
        if growth=='eBOSS':
            gp.append(s8*simpson(kernel*dz*vz,x=ks)/np.sqrt(variance*density_var))
        else:
            kpivot=.03*HREF*sky.shape_rd/rd
            dp=np.interp(np.log(kpivot),ks,dz)
            pp=np.exp(np.interp(np.log(kpivot),ks,th[3:]))*(sky.shape_rd/rd)**3
            gp.append(s8*dp*np.sqrt(simpson(kernel*vz**2,x=ks)/density_var*pp/variance))
    if growth=='DESI':gp=np.asarray(gp)/sky.shape_normalization
    t=sky.lz;ch=np.interp(-t,NGRID,chi);chstar=CubicSpline(NGRID,chi)(-np.log1p(zstar))
    mask=ch<chstar;t=t[mask];ch=ch[mask]
    k=(LENS_L[:,None]+.5)/ch
    iz=np.broadcast_to((-t-NGRID[0])/(NGRID[1]-NGRID[0]),k.shape)
    ki=(np.log(k)-kf[0])/(kf[1]-kf[0])
    d=map_coordinates(ds,np.array([ki,iz]),order=1,mode='nearest')
    power=np.exp(np.interp(np.log(k),ks,th[3:]))
    lens_kernel=(1-ch/chstar)**2*np.exp(t)/np.sqrt(np.interp(-t,NGRID,e2))*C/(100*h)
    lens_kernel*=np.interp(-t,NGRID,sig/A)**2
    cl=(2/np.pi)*(1.5*wm*(100/C)**2)**2*simpson(power*lens_kernel*d*d,x=t,axis=1)*s8*s8/variance*sky.lcal
    lp=sky.windows@np.exp(np.interp(np.log(np.maximum(2,np.arange(2501))),np.log(LENS_L),np.log(cl)))-sky.lfid
    gr=x[:4].copy();gr[1]=HREF
    scale=background('LCDM',gr,sky.rad,sky.nu0)[2][start]/ba[2][start]
    return np.array(gp),lp,mratio,float(np.log(21*s8*s8/(variance*scale**2)))


def conservative_fit(sky,name,initial,amplitude=True,fixed=None,growth="eBOSS",candles=False):
    from scipy.optimize import minimize
    keys=NAMES+EXTRA[name];lim=LIMIT.copy()
    if 'Unscreened' in name:lim.update(c=(-3.,3.),d=(-12.,12.))
    intervals=np.array([lim[k] for k in keys])
    # Solve in commensurate variables for constrained finite differences.
    center=intervals.mean(axis=1);scale=(intervals[:,1]-intervals[:,0])/2
    zp=(A>=1/81)
    memo={}
    def evaluate(y):
        key=tuple(y)
        if key not in memo:
            x=center+scale*y
            try:
                blocks,mag=sky.blocks(name,x)
                if candles:
                    local_mu=background(name,x,sky.rad,sky.nu0)[4]
                    gwd=CubicSpline(NGRID,local_mu)(sky.nz)/local_mu[-1]
                    shift=solve_triangular(sky.sn_chol,3.75*np.log10(gwd),lower=True,check_finite=False)
                    dm=-sky.ones@shift/(sky.ones@sky.ones)
                    blocks['SN']+=shift+dm*sky.ones;mag+=dm
                gp,lp,ratio,logas=finite_predictions(sky,name,x,growth=growth)
                if amplitude:
                    geom=np.linalg.solve(sky.prior_prec,blocks['CMB_geometry'])+sky.prior_mean
                    blocks['CMB_geometry']=solve_triangular(sky.primary['chol'],np.r_[geom,logas]-sky.primary['mean'],lower=True)
                blocks['RSD']=(solve_triangular(sky.gchol,gp-sky.gdata,lower=True) if growth=='eBOSS' else
                               (gp-sky.shape_obs)/sky.shape_err)
                blocks['CMB_lensing']=solve_triangular(sky.lchol,lp-sky.lobs,lower=True)
                chis={k:float(v@v) for k,v in blocks.items()}
                mass=ratio[zp]
                # Segmented minima enforce all grid nodes; a small positive margin absorbs optimizer tolerance.
                con=np.array([m.min() for m in np.array_split(mass,12)])
                val=sum(chis.values()); assert np.isfinite(val) and np.isfinite(con).all()
            except (ValueError,FloatingPointError,AssertionError):
                val=1e9;con=np.full(12,-1e6);chis={};mag=np.nan
            # Cache only consecutive finite-difference batches, limiting memory.
            if len(memo)>2000:memo.clear()
            memo[key]=val,con,chis,mag
        return memo[key]
    seeds=[initial.copy(),dict(initial,c=0.,d=0.,q=.12),dict(initial,c=-.02,d=-.015,q=.25)]
    if 'mixed kinetic' in name:
        seeds.extend([dict(initial,eta=0.),dict(initial,eta=.96)])
    sols=[]
    for seed in seeds:
        y=(np.array([seed[k] for k in keys])-center)/scale
        bounds=[(-1,1)]*len(keys)
        if fixed is not None:
            j=keys.index(fixed[0]);y[j]=(fixed[1]-center[j])/scale[j];bounds[j]=(y[j],y[j])
        fit=minimize(lambda v:evaluate(v)[0],y,method='SLSQP',bounds=bounds,
                     constraints=[dict(type='ineq',fun=lambda v:np.arcsinh(evaluate(v)[1])-.02)],
                     options=dict(ftol=2e-7,maxiter=190,eps=1e-6))
        chi,slack,blocks,mag=evaluate(fit.x);x=center+scale*fit.x
        if min(slack)>=0 and fit.success:
            n=len(sky.mb)+13+3+int(amplitude)+(4 if growth=='eBOSS' else 6)+9;k=len(keys)+1-int(fixed is not None)
            sols.append(dict(parameters=dict(zip(keys,x.tolist())),M_B=float(mag),chi2=chi,chi2_blocks=blocks,
                       n=n,k=k,AIC=chi+2*k,BIC=chi+k*np.log(n),success=bool(fit.success),evaluations=int(fit.nfev),
                       minimum_mass_ratio=float(min(slack)),mass_range_z=[0,80],
                       solver_message=str(fit.message)))
    if not sols:raise ValueError('No feasible mass-positive fit to '+name)
    out=min(sols,key=lambda r:r['chi2']);out['converged_seed_chi2']=[r['chi2'] for r in sols]
    return out


def refined_audit(sky,name,x):
    global NGRID,A
    original_grid,original_a,original_rad=NGRID,A,sky.rad
    try:
        NGRID=np.linspace(original_grid[0],0,2*len(original_grid)-1)
        A=np.exp(NGRID)
        sky.rad=np.exp(CubicSpline(original_grid,np.log(original_rad))(NGRID))
        ba=background(name,x,sky.rad,sky.nu0)
        chi,e2,_,_,mu,sig,f,fn,q,hlog=ba
        mass,ratio=mass_grid(name,x,sky,ba)
        n=(A>=1/81);low=A>=1/3
        # Reconstruct the independent acceleration equation by differentiating f and H.
        f_ser=CubicSpline(NGRID,f)
        matter=(x[0]-sky.nu0)/x[1]**2/A**3
        gn=-3*matter+CubicSpline(NGRID,sky.rad)(NGRID,1)/x[1]**2
        residual=e2*f_ser(NGRID,2)+e2*(hlog-1)*fn+2*f*e2*hlog-gn+q
        gp,lp,_,as_amp=finite_predictions(sky,name,x)
        return dict(nodes=len(A),minimum_mass_ratio_z0_80=float(min(ratio[n])),
                    minimum_kinetic_q_z0_80=float(min(q[n])),
                    maximum_abs_acceleration_residual_over_E2_z0_2=float(max(abs(residual[low]/e2[low]))),
                    min_F_z0_80=float(min(f[n])),max_F_z0_80=float(max(f[n])),
                    max_QS_force_mu_over_Sigma=float(max(mu[n]/sig[n])),
                    max_compton_wavenumber_Mpc_z0_2=float(max((100*x[1]/C*A*np.sqrt(f*np.abs(mass)))[low])),
                    refined_RSD=gp.tolist(),refined_lensing=lp.tolist(),refined_ln10As=as_amp)
    finally:NGRID,A,sky.rad=original_grid,original_a,original_rad


def finalize_record(sky,name,rec,finite=False,growth='eBOSS',amp=True):
    x=np.array([rec['parameters'][k] for k in NAMES+EXTRA[name]])
    bp,geom,sn,gp,lp=sky.predictions(name,x)
    if finite:gp,lp,_,lnas=finite_predictions(sky,name,x,growth)
    else:
        lnas=primordial_amplitude(sky,name,x)
        if growth=='DESI':gp=shape_prediction(sky,name,x)/sky.shape_normalization
    ba=background(name,x,sky.rad,sky.nu0)
    zs=np.array([0.,.3,.5,1.,1.5,2.]);ns=-np.log1p(zs)
    sig=CubicSpline(NGRID,ba[5])(ns);f=CubicSpline(NGRID,ba[6])(ns)
    rec.update(S8=float(x[3]*np.sqrt(x[0]/x[1]**2/.3)),
               sigma8=x[3],ln_1e10_As=lnas,predicted_BAO=bp.tolist(),predicted_growth=gp.tolist(),
               predicted_lensing_bands=lp.tolist(),predicted_geometry=geom.tolist(),
               observables=dict(z=zs.tolist(),Sigma=sig.tolist(),
                     mu_large_k=CubicSpline(NGRID,ba[4])(ns).tolist(),
                     homogeneous_siren_ratio=np.sqrt(f[0]/f).tolist() if name!='DESI template' else None))
    if amp:
        v=np.r_[geom,lnas]-sky.primary['mean']
        assert abs(float(v@np.linalg.solve(sky.primary['cov'],v))-rec['chi2_blocks']['CMB_geometry'])<1e-6
    return rec


def assemble(sky,cache):
    standard=['LCDM','CPL','DESI template']
    causal=['Screened polynomial','Unscreened constant kinetic','Screened constant kinetic','Unscreened polynomial']
    main={};high={};secondary={};other={}
    for n in standard+['Screened power']+causal:
        r=best(sky,n,amplitude=True)
        if n in standard:main[n]=finalize_record(sky,n,r)
        else:
            r['mass_diagnostic']=mass_audit(n,np.array(list(r['parameters'].values())),sky)
            high[n]=finalize_record(sky,n,r)
    for n in causal:
        r=conservative_fit(sky,n,high[n]['parameters'])
        main[n]=finalize_record(sky,n,r,finite=True)
        r['resolution_check']=refined_audit(sky,n,np.array(list(r['parameters'].values())))
    for n,parent in [('Screened mixed kinetic','Screened polynomial'),('Unscreened mixed kinetic','Unscreened constant kinetic')]:
        r=conservative_fit(sky,n,dict(main[parent]['parameters'],eta=.6))
        main[n]=finalize_record(sky,n,r,finite=True)
        r['resolution_check']=refined_audit(sky,n,np.array(list(r['parameters'].values())))
    for n in [*standard,'Screened polynomial','Unscreened constant kinetic']:
        if n in standard:r=best(sky,n,amplitude=True,growth='DESI')
        else:r=conservative_fit(sky,n,main[n]['parameters'],growth='DESI')
        secondary[n]=finalize_record(sky,n,r,finite=n not in standard,growth='DESI')
    for n in standard+['Screened polynomial','Unscreened constant kinetic']:
        if n in standard:r=best(sky,n)
        else:r=conservative_fit(sky,n,main[n]['parameters'],amplitude=False)
        other[n]=finalize_record(sky,n,r,finite=n not in standard,amp=False)
    for table in (main,secondary,other):
        baseline=table['LCDM']
        for r in table.values():
            r['difference_from_LCDM']={k:float(r[k]-baseline[k]) for k in ('chi2','AIC','BIC')}
    n='Screened polynomial';r0=main[n];profile=[]
    for c in sorted(set([-.20,-.15,-.12,-.08,-.04,-.025,-.015,-.01,0.,.025,.1,r0['parameters']['c']])):
        try:
            fit=conservative_fit(sky,n,r0['parameters'],fixed=('c',c))
            profile.append(dict(c=c,chi2=fit['chi2'],delta_chi2=fit['chi2']-r0['chi2'],
                                minimum_mass_ratio=fit['minimum_mass_ratio']))
        except ValueError:profile.append(dict(c=c,chi2=None,reason='No converged admissible optimizer result'))
    cpl_profile=[]
    for w0 in [-1.1,-1.,-.95,-.90,main['CPL']['parameters']['w0'],-.80,-.75,-.7]:
        rp=solve(sky,'CPL',start=main['CPL']['parameters'],fixed={'w0':w0},amplitude=True)
        cpl_profile.append(dict(w0=w0,chi2=rp['chi2'],delta_chi2=rp['chi2']-main['CPL']['chi2']))
    n='Unscreened polynomial'
    sn=best(sky,n,amplitude=True,candles=True)
    sn['mass_diagnostic']=mass_audit(n,np.array(list(sn['parameters'].values())),sky)
    n='Unscreened constant kinetic'
    finite_sn=conservative_fit(sky,n,main[n]['parameters'],candles=True)
    finite_sn['resolution_check']=refined_audit(sky,n,np.array(list(finite_sn['parameters'].values())))
    tests={n:calibration_diagnostics(sky,n,np.array(list(main[n]['parameters'].values()))) for n in standard[:2]}
    return dict(main=main,alternative_DESI_DR1_growth=secondary,alternative_published_distance_prior=other,
                high_k_background_only=high,screened_profile=profile,CPL_w0_profile=cpl_profile,conditional_WD_luminosity_high_k=sn,conditional_WD_luminosity_finite_mass=finite_sn,
                direct_CAMB_GR_validation=tests)


def describe(sky):
    return dict(schema='phase12.1',source_files=SOURCES,camb_version=camb.__version__,
        question='Compare explicit conformal scalar families in a common compressed likelihood. The differential cage is necessary for the Jordan kinetic condition; it does not select a unique function or a UV theory.',
        primary_data=dict(DESI_DR2_BAO=dict(source='https://arxiv.org/abs/2503.14738',measurements=[(float(z),float(v),k) for z,v,k in sky.bao],covariance=(sky.bao_chol@sky.bao_chol.T).tolist()),
            PantheonPlus=dict(source='https://arxiv.org/abs/2202.04077',rows=len(sky.mb),redshift_selection='zHD>0.01; use zHEL in the luminosity prefactor. Full submatrix of 1701x1701 STAT+SYS covariance, single uncalibrated M_B analytically profiled. Fixed standardized candle luminosity in primary fits; no SH0ES distance calibration.'),
            Planck_primary=dict(source='https://arxiv.org/abs/1807.06209',archive='primary_chains',
                variables=['R','l_A','omega_b','ln(1e10 As)'],selected_rows=sky.primary['rows'],segment_sha256=sky.primary['member_sha256'],
                mean=sky.primary['mean'].tolist(),covariance=sky.primary['cov'].tolist(),
                method='Gaussian moment compression of official PR3 TTTEEE+lowE base-LCDM chains. Drop initial round(30% of stored rows) per segment; use release weights. R=H0 sqrt(Omega_m) D_M(zstar)/c; lA=100 pi/thetastar. The perturbation response of primary spectra outside near-standard early cosmology is not refit.'),
            Planck_PR4_lensing=dict(source='https://arxiv.org/abs/2206.07773',observed_bands=sky.lobs.tolist(),covariance=sky.lcov.tolist(),
                method='Nine NPIPE lensing reconstruction bandpowers, L=8-400, CMB-marginalized covariance plus all nine PP and linear response windows and fiducial correction. Physical lensing reconstruction; independent acoustic-peak smoothing parameter A_L is not measured by this fit.'),
            eBOSS=dict(source='https://arxiv.org/abs/2007.08991',z=sky.gz.tolist(),fsigma8=sky.gdata.tolist(),
                covariance=(sky.gchol@sky.gchol.T).tolist(),method='DR16 BAOplus LRG and QSO consensus; marginal covariance submatrices of f sigma8 including LRG cross-bin covariance; no second use of the distance columns.'),
            DESI_DR1_growth_alternative=dict(source='https://data.desi.lbl.gov/doc/releases/dr1/vac/full-shape-bao-clustering/',
                measurements=sky.shape_data,method='Six original rotated-spectrum + post-reconstruction BAO ShapeFit likelihoods; use only the marginalized df entries and variances. df is f sqrt(Ap) normalized by the DESI reference, not f sigma8. Physical pivot k=0.03 h_fid r_d,fid/r_d. Replace all eBOSS growth data in this run. Uses scale dependent density and velocity windows in finite-mass models. Transfer calibration approximates cb spectra with total matter for fixed 0.06 eV neutrino.')),
        blocks='Gaussian product with complete released within-block covariances. Survey-overlap cross-covariances between DR2 BAO and eBOSS or DR1 growth, and primary geometry/PR4 lensing cross-covariances are unavailable here and set to zero. No official collaboration joint likelihood or evidence ratio is implied. BIC uses nominal dimension of the data vector, including correlated SN rows.',
        alternatives='Separate sensitivity tables: replace Planck joint compression with Chen, Huang & Wang distance-only mean and published inverse covariance, Appendix B, https://arxiv.org/abs/1808.05724; replace growth by DESI DR1; or apply a conditional WD luminosity shift 3.75 log10(mu(z)/mu(0)) under common local high-k gravity and L proportional to the Chandrasekhar mass. An anchored constant-kinetic finite-mass sensitivity and an additional anchored background-only high-k sensitivity are exported separately. Neither establishes the stellar luminosity law.',
        theory=dict(background='Flat minimally coupled cold matter and standard CAMB 0.06 eV neutrino/radiation background; F_ref chosen for early matter calibration. f=F/F_ref, N=ln a, E=H/H0, g=rho_standard/(3 F_ref H0^2). Prescribe positive q=2X/(F_ref H0^2), integrate (f+f_N/2)(E^2)_N + (f_NN-f_N) E^2 = g_N-q, with E(1)=1. Then reconstruct canonical K=X-V. This enforces the source equation including pressure instead of imposing a posterior penalty for negative kinetic energy.',
            power='Screened power: f=1+c a^4. Screened polynomial: f=1+a^4[c+d(1-a)]; anchored/unscreened multiplies the deformation by (1-a)^2, enforcing f(1)=1 and f_N(1)=0. q=q0 a^2 or q=q0 for names with constant kinetic. The mixed-kinetic extension also fits eta in q=q0[(1-eta)+eta a²], 0<=eta<=1. Free normalization assumes environmental screening for local calibration. An actual Solar-System screening mechanism has not been solved.',
            perturbations='Linear subhorizon growing mode with Sigma=1/f. With Einstein scalar normalized dvarphi/dN=sqrt(q/(f E^2)+1.5(f_N/f)^2), V_E=V_J/f^2, coupling A_c=f^-1/2, approximate m_E^2=V_E,varphivarphi + rho_dust,* A_c,varphivarphi. Finite-mass fits solve 36 k-dependent growth ODEs with mu=Sigma+(mu_infinity-Sigma) k²/(k²+a² f m_E²), using consistent H0/c units; pressureless massive neutrinos enter the trace at late times. For growth use clustered cold matter, a standard early growing-mode approximation and fixed neutrino correction. This is a quasi-static linear calculation, not a full relativistic Boltzmann solution for the scalar.',
            mass='High-k diagnostics enforce F>0 and q>0 but can have negative reconstructed mass squared. Main scalar fits also impose positive reconstructed m_E²/H_E² with margin ~0.02 on the redshift grid through z~80 and replay at double resolution. Early effects suppressed by a^4 background and GR initial conditions. Numerical mass and force conditions, without a formal proof of stability on all scales.',
            lensing='Linear Weyl potential projected with Limber kernels from CAMB transfer shapes; a fixed L-dependent calibration reproduces nonlinear CAMB fiducial C_L^phiphi. Recompute geometry, growth and Sigma for each trial. GR comparisons validate the approximation at selected GR fits. Nonlinear scalar screening, very large-scale non-quasi-static responses and correlations of CMB blocks are modeling uncertainties.',
            cosmology='Flat; fixed n_s=0.9649, N_eff=3.044, sum mnu=0.06 eV, standard recombination, free omega_m h², h, omega_b h², sigma8. CAMB grid supplies zstar, rstar, rdrag and linear transfer shapes. The fit uses sigma8 as an amplitude coordinate and predicts the correlated primordial amplitude.'),
        numerical='Model-dependent floating-point minima of the stated compressed chi-square; multistart bounded least squares and constrained SLSQP. M_B counted in every model. Namely profiled likelihoods, AIC and nominal BIC; no posterior model probabilities, look-elsewhere correction or proof of a global optimum over all F,K.',
        parameter_boxes={k:list(v) for k,v in LIMIT.items()},anchored_overrides={'c':[-3,3],'d':[-12,12]},
        selection='Discrete kinetic histories are reported separately; comparing the best of several trial families carries additional selection freedom not included in individual information criteria.')


def plot(d):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    main=d['main']
    models=['LCDM','CPL','DESI template','Screened polynomial','Unscreened constant kinetic']
    label=['ΛCDM','Evolving w','DESI time template','Free local normalization','Locally anchored']
    col=['#202e3e','#9a532e','#778188','#087c80','#7972a3']
    fig,ax=plt.subplots(2,2,figsize=(11.2,8.3))
    top=ax[0,0]; y=np.arange(5)
    for i,n in enumerate(models):
        r=main[n]['difference_from_LCDM']
        top.plot([r['chi2'],r['AIC']],[i,i],color=col[i],alpha=.65)
        top.plot(r['chi2'],i,'o',color=col[i]);top.plot(r['AIC'],i,'s',mfc='white',mec=col[i])
    top.axvline(0,color='0.6',lw=.8);top.set_yticks(y,label);top.invert_yaxis()
    top.set_xlabel('Difference from ΛCDM');top.set_title('Fit and parameter cost',loc='left')
    top.plot([],[],'o',color='#263747',label='χ²');top.plot([],[],'s',mfc='white',mec='#263747',label='AIC')
    top.legend(frameon=False,loc='upper left',bbox_to_anchor=(0,1.02),ncol=2,fontsize=8)
    a=ax[0,1]; blocks=['BAO','CMB_geometry','SN','RSD','CMB_lensing']
    for n,c,l in [(models[1],col[1],label[1]),(models[3],col[3],label[3]),(models[4],col[4],label[4])]:
        delta=[main[n]['chi2_blocks'][k]-main['LCDM']['chi2_blocks'][k] for k in blocks]
        a.plot(range(5),delta,'o-',color=c,lw=1.2,ms=4,label=l)
    a.axhline(0,color='0.65',lw=.8);a.set_xticks(range(5),['BAO','Primary\nCMB','SNe Ia','Growth','CMB\nlensing'])
    a.set_ylabel('Δχ² at the joint fit');a.set_title('Which measurements change the fit?',loc='left');a.legend(frameon=False,fontsize=8,bbox_to_anchor=(.5,-.22),loc='upper center',ncol=2)
    a=ax[1,0];z=d['primary_data']['eBOSS']['z']; obs=d['primary_data']['eBOSS']['fsigma8']
    err=np.sqrt(np.diag(d['primary_data']['eBOSS']['covariance']))
    a.errorbar(z,obs,yerr=err,fmt='o',color='#263747',label='eBOSS',capsize=3,zorder=4)
    for i in [0,1,3,4]:a.plot(z,main[models[i]]['predicted_growth'],color=col[i],lw=1.3)
    a.set_xlabel('Redshift');a.set_ylabel('f σ₈');a.set_title('Growth measurements',loc='left')
    a=ax[1,1];ells=[28,64,106,150,195,241,287,331,377]
    obs=np.array(d['primary_data']['Planck_PR4_lensing']['observed_bands']);err=np.sqrt(np.diag(d['primary_data']['Planck_PR4_lensing']['covariance']))
    ref=np.array(main['LCDM']['predicted_lensing_bands'])
    a.errorbar(ells,obs/ref,yerr=err/ref,fmt='o',color='#263747',capsize=3)
    for i in [0,1,3,4]:a.plot(ells,np.array(main[models[i]]['predicted_lensing_bands'])/ref,color=col[i],lw=1.3)
    a.set_xlabel('Lensing multipole L');a.set_ylabel('Bandpower / ΛCDM fit');a.set_title('Planck PR4 lensing reconstruction',loc='left')
    for a in ax.ravel():a.spines[['top','right']].set_visible(False);a.grid(alpha=.15)
    fig.suptitle('Fitting conformal gravity to the observed sky',x=.055,ha='left',fontweight='bold',fontsize=18)
    fig.text(.055,.922,'DESI DR2 distances  ·  Pantheon+  ·  Planck PR3 primary compression and PR4 lensing  ·  eBOSS growth',fontsize=10)
    fig.text(.055,.036,'Scalar curves use canonical fields, nonnegative reconstructed masses and scale-dependent linear growth.\n'
             'Error bars show marginal 1σ uncertainties. The fit uses each block’s covariance and assumes zero covariance between blocks.',fontsize=9)
    fig.subplots_adjust(top=.84,bottom=.155,left=.205,right=.975,wspace=.33,hspace=.62)
    fig.savefig(FIG,dpi=205,facecolor='white');plt.close(fig)


def verify(sky,d):
    assert d['source_files']==SOURCES and len(d['primary_data']['Planck_primary']['segment_sha256'])==4
    for group in ['main','alternative_DESI_DR1_growth','alternative_published_distance_prior']:
        table=d[group];gr=table['LCDM'];growth='DESI' if group=='alternative_DESI_DR1_growth' else 'eBOSS'
        for n,r in table.items():
            x=np.array([r['parameters'][k] for k in NAMES+EXTRA[n]])
            blocks,mag=sky.blocks(n,x)
            if n.startswith(('Screened','Unscreened')):
                gp,lp,ratio,lnas=finite_predictions(sky,n,x,growth=growth)
                assert np.min(ratio[A>=1/81])>=0
                blocks['CMB_lensing']=solve_triangular(sky.lchol,lp-sky.lobs,lower=True)
            else:
                gp=sky.predictions(n,x)[3] if growth=='eBOSS' else shape_prediction(sky,n,x)/sky.shape_normalization
                lnas=primordial_amplitude(sky,n,x)
            blocks['RSD']=(solve_triangular(sky.gchol,gp-sky.gdata,lower=True) if growth=='eBOSS'
                           else (gp-sky.shape_obs)/sky.shape_err)
            if group!='alternative_published_distance_prior':
                geom=sky.predictions(n,x)[1];blocks['CMB_geometry']=solve_triangular(sky.primary['chol'],np.r_[geom,lnas]-sky.primary['mean'],lower=True)
            for k,v in blocks.items():assert np.isclose(v@v,r['chi2_blocks'][k],rtol=1e-7,atol=1e-7),(group,n,k)
            assert abs(sum(r['chi2_blocks'].values())-r['chi2'])<1e-6 and r['n']==sum(v.size for v in blocks.values())
            assert abs(r['AIC']-r['chi2']-2*r['k'])<1e-6 and abs(r['BIC']-r['chi2']-r['k']*np.log(r['n']))<1e-6
            assert abs(r['difference_from_LCDM']['chi2']-(r['chi2']-gr['chi2']))<1e-8 and abs(mag-r['M_B'])<1e-8
            if 'resolution_check' in r:
                audit=r['resolution_check']
                assert audit['minimum_mass_ratio_z0_80']>=0
                assert audit['min_F_z0_80']>0 and audit['minimum_kinetic_q_z0_80']>0
                assert 1<=audit['max_QS_force_mu_over_Sigma']<=4/3+1e-12
                if n.startswith('Unscreened'):
                    ba=background(n,x,sky.rad,sky.nu0)
                    assert abs(ba[6][-1]-1)<1e-12 and abs(ba[7][-1])<1e-12
                # Numerical refinement must be small compared with the data errors.
                ref=np.array(audit['refined_lensing']); orig=np.array(r['predicted_lensing_bands'])
                assert np.max(np.abs(ref-orig)/np.sqrt(np.diag(sky.lcov)))<.12
                assert np.max(abs(np.array(audit['refined_RSD'])-r['predicted_growth'])/np.diag(sky.gchol))<.1
    for val in d['direct_CAMB_GR_validation'].values():assert val['max_band_fractional_error']<.004
    assert FIG.read_bytes()[:8]==b'\x89PNG\r\n\x1a\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--cache',type=Path,default=Path('/tmp/p12d'))
    parser.add_argument('--build',action='store_true');parser.add_argument('--verify',action='store_true')
    args=parser.parse_args();load_inputs(args.cache)
    sky=Sky(args.cache);add_shapefit(sky,args.cache)
    if args.build:
        result=describe(sky);result.update(assemble(sky,args.cache))
        plot(result);verify(sky,result)
        RESULT.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    else:verify(sky,json.loads(RESULT.read_text()))
    print('Verified pinned source bytes, Planck compression, recomputed likelihoods, information criteria, scalar mass checks, CAMB benchmarks and figure.')


if __name__=='__main__': main()
