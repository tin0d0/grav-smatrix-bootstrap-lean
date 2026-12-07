"""Spin-dependent heavy-quartic cones and conditional tests on released LVK rows.

Run --build --cache DIR to download the primary data (~1.8 GB) and rebuild.
Run --verify for offline exact algebra checks, or --replay --cache DIR for
a full source/hash/chain replay. The rational arithmetic certifies the fit map.
"""
import argparse
import gzip
import hashlib
import io
import json
import tarfile
import urllib.request
from fractions import Fraction as F
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "results/phase8_kerr_ligo.json"
CERT = ROOT / "results/phase8_kerr_lean_certs.json"
PLOT = ROOT / "plots/phase8_kerr_ligo.png"
SHA = "0afe6281bec6a6224bfd55fe4600d5966c6a7135"
BASE = f"https://raw.githubusercontent.com/pacmn91/BeyondKerrQNM/{SHA}/"
ARCHIVES = {
    "GW250114": "https://zenodo.org/api/records/17018009/files/TGR_companion_S250114ax_results.tar.gz/content",
    "GWTC3": "https://dcc.ligo.org/public/0180/P2100456/002/rin.tar.gz",
    "GWTC4": "https://dcc.ligo.org/public/0206/P2600130/001/pSEOBNR.tar.gz",
}
SPINS = list(map(F, ["0", ".3", ".5", ".68", ".8", ".9", ".93", ".95", ".99"]))
THEORIES = ["cubic_even", "cubic_odd", "quartic_1", "quartic_2", "quartic_3"]
POL = ["plus", "minus"]
VIEWS = ["split", "frequency_pair", "plus", "minus"]
X = sp.Symbol("chi")
def sha(data):
    return hashlib.sha256(data).hexdigest()


def acquire(cache, name, url):
    p = cache / name
    if not p.exists():
        p.parent.mkdir(parents=True, exist_ok=True)
        tmp = p.with_suffix(p.suffix + ".partial")
        urllib.request.urlretrieve(url, tmp)
        tmp.replace(p)
    return p


def transform(p, m, view):
    if view == "split":
        return (p[0]-m[0], p[1]-m[1])
    if view == "frequency_pair":
        return (p[0], m[0])
    return p if view == "plus" else m


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def coefficients(poly):
    return [str(i) for i in reversed(sp.Poly(poly, X).all_coeffs())]


def symbolic(seq):
    return sp.Poly.from_list(list(map(sp.Rational, reversed(seq))), gens=X).as_expr()


def formal_maps(fits):
    maps = {}
    for n in (0, 1):
        for view in VIEWS:
            rays = []
            for theory in ("quartic_1", "quartic_2"):
                responses = [[symbolic(seq) for seq in fits[f"{theory}_{p}_22{n}"]] for p in POL]
                rays.append(transform(*responses, view))
            d = sp.Poly(det(*rays), X)
            roots = d.intervals(eps=sp.Rational(1, 10**10), inf=0, sup=sp.Rational(99,100))
            maps[f"22{n}_{view}"] = dict(
                columns=[[coefficients(v) for v in r] for r in rays],
                determinant=coefficients(d.as_expr()),
                real_roots_on_formal_interval=[dict(lo=str(a), hi=str(b), multiplicity=int(k))
                                                for (a,b), k in roots])
    return maps


def evaluate(seq, spin):
    return np.polynomial.polynomial.polyval(spin, list(map(float, map(F, seq))))


def columns(m, spin):
    return [[evaluate(seq, spin) for seq in ray] for ray in m["columns"]]


def response_data(cache):
    fits, provenance, errors = {}, {}, {}
    for n in (0, 1):
        for theory in THEORIES:
            for p in POL:
                key = f"{theory}_{p}_22{n}"
                suffix = f"{p}_l2_m2_n{n}.txt"
                f = f"Fits/{theory}_{suffix}"
                t = f"QNM_shifts/{theory}_domega_{suffix}"
                for name in (f, t):
                    data = acquire(cache, name, BASE+name).read_bytes()
                    provenance[name] = sha(data)
                rows = [l.split() for l in (cache/f).read_text().splitlines() if l.strip()]
                assert [int(l[0]) for l in rows] == list(range(len(rows)))
                coeff = [[str(F(l[i])) for l in rows] for i in (1,2)]
                fits[key] = coeff
                raw = np.loadtxt(cache/t)
                errors[key] = {}
                for spin in SPINS:
                    vf = np.array([evaluate(a, float(spin)) for a in coeff])
                    matches = raw[np.isclose(raw[:,0], float(spin), atol=1e-12, rtol=0)]
                    data = dict(fitted_M_domega=vf.tolist())
                    if len(matches):
                        row, = matches
                        data.update(tabulated_M_domega=row[1:3].tolist(), signed_last_order_difference=row[3:5].tolist(),
                                    norm_fit_minus_table=float(np.linalg.norm(vf-row[1:3])))
                    errors[key][str(spin)] = data
    return fits, provenance, errors


def catalog(files):
    data = {}
    for name, (raw, _) in files.items():
        if name.endswith("dat.gz"):
            arr = np.loadtxt(gzip.GzipFile(fileobj=io.BytesIO(raw)))
            data[name] = {"samples":summary(arr), "sha256":sha(raw)}
        elif name.endswith("npz"):
            with np.load(io.BytesIO(raw), allow_pickle=False) as z:
                data[name] = {"samples":{k:summary(z[k]) for k in z.files}, "sha256":sha(raw)}
    return data


def summary(values):
    return dict(n=len(values), q05_q50_q95=np.quantile(values,[.05,.5,.95]).tolist())


GWPRE = ("TGR_companion_S250114ax_results/gw250114_pyring_results/GW250114/"
         "GW250114A_NRSur7dq4HighFCalDownloadedDataExternalCustomPSDs_")
EVENT_FILES = {
    "220": GWPRE+"TEOB_22_21_33_44_55_domega_dtau_220_domega_dtau_440_0M_weighted_posterior/Nested_sampler/posterior.dat",
    "221": GWPRE+"Kerr_221_domega_dtau_221_10M_weighted_posterior/Nested_sampler/posterior.dat",
}


H5 = "TGR_companion_S250114ax_results/gw250114_pseobnr/posterior_samples.h5"


NC = ("TGR_companion_S250114ax_results/gw250114_ringdown_results/results/220+221/"
      "start0M_stop20M_step1M_T0.6s_ds4_PSDsrate4kHz_df221_dg221_broad_40Ksamps/engine/1420878141.238965/result.nc")


def read_archives(cache):
    data, provenance = {}, {}
    for release, url in ARCHIVES.items():
        path = acquire(cache, release+".tar.gz", url)
        with path.open("rb") as h:
            digest = hashlib.file_digest(h, "sha256").hexdigest()
        provenance[release] = dict(url=url, bytes=path.stat().st_size, sha256=digest)
        if release == "GW250114":
            with path.open("rb") as h:
                assert hashlib.file_digest(h, "md5").hexdigest() == "8778398081ef5713e4c762169c9fd65c"
            provenance[release]["zenodo_md5"] = "8778398081ef5713e4c762169c9fd65c"
        with tarfile.open(path, "r|gz") as tar:
            for member in tar:
                s = member.name
                use = (s in EVENT_FILES.values() or
                       ("/S200129m/" in s and any(s.endswith(k+"_220.dat.gz") for k in ["domega","dtau"])) or
                       s in ["pSEOB/hierarchical/pSEOB/pseob_hier.npz",
                             "pSEOB/joint/joint_posterior_results/domega_220_comb.dat.gz",
                             "pSEOB/joint/joint_posterior_results/dtau_220_comb.dat.gz"] or
                       s in (H5, NC) or s.endswith("/scripts/pseob_figures.ipynb"))
                if member.isfile() and use:
                    data[s] = (tar.extractfile(member).read(),release)
    return data, provenance


def mask_for(rays, vector):
    d = det(*rays)
    return (d*det(rays[0],vector) >= 0) & (d*det(vector,rays[1]) >= 0) & (d != 0)


def cut_report(mask, df):
    before = float(np.quantile(abs(df), .9))
    after = float(np.quantile(abs(df[mask]), .9)) if mask.any() else None
    return dict(total=len(mask), kept=int(mask.sum()), outside_fraction=str(F(int((~mask).sum()),len(mask))),
                abs_delta_f_q90_before=before, abs_delta_f_q90_after=after,
                tightening_percent=None if after is None else 100*(1-after/before))


def gr_table():
    import qnm
    from scipy.interpolate import CubicSpline
    out = {}
    for n in (0,1):
        mode = qnm.modes_cache(s=-2,l=2,m=2,n=n)
        # Refine short splines against an independent midpoint grid.
        grid = np.unique(np.r_[np.arange(0, .99, .002), .99])
        values = np.array([mode(a=float(a))[0] for a in grid])
        spline = CubicSpline(grid, values)
        probes = grid[:-1:13]+.001
        err = np.max(np.abs(spline(probes)-[mode(a=float(a))[0] for a in probes]))
        assert err < 5e-6
        out[n] = (spline, float(err))
    return out


def bernstein(seq, lo, hi):
    from math import comb
    a = list(map(F, seq))
    d = len(a)-1
    q = [(hi-lo)**j * sum(a[k]*comb(k,j)*lo**(k-j) for k in range(j,d+1)) for j in range(d+1)]
    return [sum(q[j]*F(comb(i,j),comb(d,j)) for j in range(i+1)) for i in range(d+1)]


def witnesses(fits):
    # All four published real response rays are strictly negative around this event.
    out = {}
    for k in ("quartic_1", "quartic_2"):
        for p in POL:
            name = f"{k}_{p}_220"
            bs = bernstein(fits[name][0], F(1,2), F(4,5))
            assert max(bs) < 0
            out[name] = list(map(str,bs))
    return dict(spin_interval=["1/2","4/5"], component="Re(M delta omega_220)",
                claim="Both frequencies strictly decrease for any nonzero nonnegative pair of quartic couplings under the fit.",
                basis="Bernstein on t=(chi-1/2)/(3/10), ascending index", coefficients=out)


def make_cert(fits):
    return dict(schema=1, scope="Exact consequences of the rounded Cano et al. numerical response polynomials, conditional on the leading-order two-operator map. No physical remainder bound or Lean kernel result is asserted.",
                variables="u_i=xi_i/(G M_BH)^6 >=0; x=chi; all polynomial arrays ascending powers",
                maps=formal_maps(fits), frequency_sign=witnesses(fits),
                theorem={"forward":"v=A*u1+B*u2, D=det(A,B). D*det(A,v)=D^2*u2 >=0 and D*det(v,B)=D^2*u1 >=0.",
                         "reverse":"If D != 0, u1=det(v,B)/D and u2=det(A,v)/D are nonnegative precisely in these two half-planes.",
                         "D_zero":"Both zero: origin. Otherwise choose nonzero C among A,B. Require det(C,v)=0; if dot(A,B)>=0 also require dot(C,v)>=0. Opposite nonzero rays span the full line.",
                         "frequency_pair":"Both real frequency shifts are divided by the same positive GR real frequency. The cone inequalities are homogeneous."})


def prior_reference(maps, omega, spin=.68):
    """Area of the native uniform (df,dtau) rectangle for a fixed reference spin."""
    from scipy.integrate import quad
    lo,hi = -.8,2.
    # Integrate over dtau; each pair of half planes clips a horizontal line.
    def intervals(dt):
        y = omega.imag*(-dt/(1+dt))
        pieces = {}
        for p in POL:
            a,b = columns(maps["220_"+p],spin)
            d = det(a,b)
            lower, upper = lo,hi
            for l,k in ((-d*a[1]*omega.real,d*a[0]*y),(d*b[1]*omega.real,-d*b[0]*y)):
                if l > 0:
                    lower = max(lower,-k/l)
                else:
                    upper = min(upper,-k/l)
            pieces[p] = lower,upper
        widths = {p:max(0.,u-l) for p,(l,u) in pieces.items()}
        overlap = max(0.,min(v[1] for v in pieces.values()) - max(v[0] for v in pieces.values()))
        widths["either_single_branch"] = sum(widths.values())-overlap
        return widths
    area = {p:quad(lambda t:intervals(t)[p],lo,hi,points=[0],epsabs=1e-9,limit=200)[0]/(hi-lo)**2
            for p in [*POL,"either_single_branch"]}
    area["frequency_sign_only"] = -lo/(hi-lo)
    return dict(chi=spin, native_prior_rectangle=[lo,hi], inside_probabilities=area,
                scope="Geometric reference at fixed spin for the source uniform delta_f and delta_tau priors. Changes to the spin distribution, waveform, or coupling prior require separate inference.")


def measurements(files, maps, gr, cache):
    import h5py
    with h5py.File(io.BytesIO(files[H5][0]),"r") as h:
        group = h["pSEOBNRv5PHM"]
        fields = ["domega220","dtau220","domega440","dtau440","final_spin_non_evolved"]
        a = group["posterior_samples"].fields(fields)[:]
        prior_strings = {k:group["priors/analytic/"+k][0].decode() for k in ("domega220","dtau220")}
        assert all("Uniform(minimum=-0.8, maximum=2.0" in s for s in prior_strings.values())
        nr = [b.decode() for b in group["meta_data/meta_data/final_spin_NR_fits"][:]]
    main = a[(a["domega440"]<.8) & (a["dtau440"]<.8)]
    df, dt, spin = [main[k] for k in ("domega220","dtau220","final_spin_non_evolved")]
    assert np.all((spin >= .5) & (spin <= .8)) and np.all(dt > -1)
    om = gr[0][0](spin)
    vector = [om.real*df, om.imag*(-dt/(1+dt))]
    masks = {p:mask_for(columns(maps["220_"+p],spin), vector) for p in POL}
    masks["either_single_branch"] = masks["plus"] | masks["minus"]
    masks["frequency_sign_only"] = df <= 0
    assert np.all(~masks["either_single_branch"] | masks["frequency_sign_only"])
    reports = {k:cut_report(mask,df) for k,mask in masks.items()}
    h, xe, ye = np.histogram2d(*vector,bins=(84,84))
    h1, edges = np.histogram(df, bins=80)
    event = dict(member=H5, member_sha256=sha(files[H5][0]), fields=fields, nr_spin_estimators=nr,
        waveform="pSEOBNRv5PHM full signal, GR reference remnant as supplied by PESummary",
        pipeline="Keep domega440 < 0.8 and dtau440 < 0.8 exactly as in the authors' pseob_figures.ipynb; use equal-weight posterior rows.",
        available_rows=len(a), paper_prior_rows=len(main), spin=summary(spin), spin_minmax=[float(spin.min()),float(spin.max())],
        delta_f=summary(df), delta_tau=summary(dt), assumed_single_branch=reports,
        geometric_variable="M Delta Re(omega)=Re(M omega_GR)*delta_f; M Delta Im(omega)=Im(M omega_GR)*(-delta_tau/(1+delta_tau)).",
        scope="The released model fits one shifted 220 mode. Cuts condition its native posterior on a single pure EFT branch with GR reference mass and spin. The union allows either pure branch. Neither treatment fits the coherent two-branch waveform, changes to inspiral, EFT operator priors, or higher-order corrections.",
        histogram=dict(x_edges=xe.tolist(),y_edges=ye.tolist(),counts=h.astype(int).tolist()),
        frequency_histogram=dict(edges=edges.tolist(), counts=h1.tolist()),
        physical_two_parity_excluded_probability=None, physical_two_parity_q90=None)
    extra = {}
    for n, name in EVENT_FILES.items():
        raw = files[name][0]
        cols = io.BytesIO(raw).readline().decode().strip("# \n").split()
        selected = ["domega_"+n, "dtau_"+n]+(["af"] if n == "221" else [])
        vals = np.loadtxt(io.BytesIO(raw),usecols=[cols.index(k) for k in selected]).T
        extra[n] = dict(member=name,sha256=sha(raw), native_columns={k:summary(v) for k,v in zip(selected,vals)},
                        report="Released equal-row posterior.dat in the authors' weighted_posterior directory; summarizes native columns without exponentiation or new weighting.",
                        model=("TEOB post-merger, start at peak, 220 and 440 may vary" if n == "220" else
                               "pyRing start 10 M, 220 held to Kerr and 221 varied; no identification with the parity partner of 220."))
    event["reference_prior"] = prior_reference(maps,gr[0][0](.68))
    event["reference_prior"]["released_priors"] = prior_strings
    # Independent replay using the authors' tabulated spin expansion rather than their fit.
    raw_checks = {}
    for order in ("last","previous"):
        branch_masks = {}
        for p in POL:
            rr = []
            for t in ("quartic_1","quartic_2"):
                tab = np.loadtxt(cache/f"QNM_shifts/{t}_domega_{p}_l2_m2_n0.txt")
                response = tab[:,1:3].copy()
                if order == "previous":
                    response -= tab[:,3:5]
                rr.append([np.interp(spin,tab[:,0],v) for v in response.T])
            branch_masks[p] = mask_for(rr,vector)
        branch_masks["either_single_branch"] = branch_masks["plus"] | branch_masks["minus"]
        raw_checks[order] = {p:cut_report(mask,df) for p,mask in branch_masks.items()}
    event["sensitivity_to_tabulated_response"] = raw_checks
    event["sensitivity_scope"] = "Linear interpolation of the two most recent slow-rotation truncations. Spread is a sensitivity diagnostic and supplies no rigorous error bound."
    with h5py.File(io.BytesIO(files[NC][0]),"r") as h:
        post = h["posterior"]
        modes = [b"".join(row).decode() for row in post["mode"][:]]
        assert np.all(post["df"][:,:,0] == 0) and np.all(post["dg"][:,:,0] == 0)
        chi = post["chi"][:].ravel()
        ld = post["df"][:,:,1].ravel()
        lg = post["dg"][:,:,1].ravel()
    # Model fixes the fundamental to GR. A true two-operator EFT shifts both overtones.
    good = (chi >= 0) & (chi <= .8)
    w = gr[1][0](chi[good])
    df1 = np.expm1(ld[good])
    vector1 = [w.real*df1,w.imag*np.expm1(lg[good])]
    cuts = {p:mask_for(columns(maps["221_"+p],chi[good]),vector1) for p in POL}
    cuts["either_single_branch"] = cuts["plus"] | cuts["minus"]
    extra["221_ringdown_9M"] = dict(member=NC, sha256=sha(files[NC][0]), modes=modes,
        mode_convention="df=ln(f/f_GR), dg=ln(gamma/gamma_GR)=-ln(tau/tau_GR); second mode only.",
        n=len(chi), spin=summary(chi), log_frequency_shift=summary(ld), log_damping_time_shift=summary(-lg),
        selected_spin="0 <= chi <= 0.8; conservative sensitivity run using the released 9 M start. The published median and 90% interval use all spins.",
        selected_rows=int(good.sum()), assumed_single_221_branch={p:cut_report(v,df1) for p,v in cuts.items()},
        scope="The 220 mode was held at its GR frequency in this likelihood. Counts test only the overtone projection, without imposing EFT consistency on the fundamental.")
    return event,extra


def spin_table(maps, gr):
    rows = {}
    for spin in SPINS:
        name = str(spin)
        rows[name] = {}
        for n in (0,1):
            gr_value = gr[n][0](float(spin))
            for view in VIEWS:
                rays = np.array(columns(maps[f"22{n}_{view}"],float(spin)))
                if view == "frequency_pair":
                    rays /= gr_value.real
                rows[name][f"22{n}_{view}"] = rays.tolist()
            rows[name][f"22{n}_M_omega_GR"] = [float(gr_value.real),float(gr_value.imag)]
        rows[name]["accuracy"] = ("extrapolation beyond source grid" if spin > F(".95") else
                                  "high spin, no controlled error bound" if spin >= F(".8") else "numerical response, no rigorous error bound")
    return rows


def assemble(cache):
    import qnm
    fits, prov, errors = response_data(cache)
    cert = make_cert(fits)
    gr = gr_table()
    files, archives = read_archives(cache)
    native, extra = measurements(files,cert["maps"],gr,cache)
    rows = spin_table(cert["maps"],gr)
    freq = np.array(rows["0"]["220_split"]).T / np.array(rows["0"]["220_M_omega_GR"])[:,None]
    phase6 = json.loads((ROOT/"results/phase6_real_4d_bounds.json").read_text())["observables"]["pure_even_quartic"]["QNM_even_minus_odd_Re_Im_map"]
    signed = json.loads((ROOT/"results/phase7_real_data_overlay.json").read_text())["prior_impacts"]
    results = dict(schema=1, sources=dict(updated_gravitational_response="https://arxiv.org/abs/2409.04517",
        original="https://arxiv.org/abs/2307.07431", waveform="https://arxiv.org/abs/2411.17893",
        high_spin_eikonal="https://arxiv.org/abs/2509.08664", high_spin_scalar="https://arxiv.org/abs/2604.11755",
        gw250114="https://arxiv.org/abs/2509.08099", archive_provenance=archives, github_commit=SHA,
        fit_base=BASE, sha256_by_path=prov, qnm_version=qnm.__version__, qnm="https://doi.org/10.21105/joss.01683",
        posterior_cut_notebook_sha256=sha(next(raw for name,(raw,_) in files.items() if name.endswith("pseob_figures.ipynb")))),
        conventions=dict(units="G=c=1; M is the GR reference black-hole mass. Re omega_GR > 0, Im omega_GR < 0, tau=-1/Im omega.",
            action="Source Eq. (3),(4),(9) uses dual epsilon*R/2. xi1=alpha4/4, xi2=alpha4prime/4, u_i=xi_i/M^6; cubic-even source coupling=-alpha3/(6 M^4).",
            hypotheses=["linear response on the Kerr branch", "only the two parity-even quartic invariants turned on", "heavy-arc quartic positivity", "nonnegative u1 and u2"],
            columns="Outer list = quartic1, quartic2; inner = (M Delta Re,M Delta Im) in a single mode or in plus-minus split. frequency_pair=(delta f_plus,delta f_minus), fractional against common GR frequency.",
            other_couplings="Cubic-even, cubic-odd and quartic-odd pure operator results exported separately. Mixed parity-violating deformations require diagonalizing the coupled perturbations."),
        scope="Cano et al. give numerical fits, no certified spin or EFT remainder. l=m=2 raw slow-rotation convergence is reported to about 0.7-0.8. Spin 0.9 is tentative and 0.99 is formal extrapolation. The 2026 0.99 calculation concerns scalar perturbations and the arbitrary-spin gravitational eikonal limit does not supply the finite-l quartic response.",
        fit_coefficients=fits, table_diagnostics=errors, cones=rows,
        gr_spline_max_validation_error={f"22{n}":e for n,(_,e) in gr.items()},
        schwarzschild=dict(kerr_fit_fractional_split=freq.tolist(), prior_phase6=phase6,
            difference=(freq-np.array(phase6)).tolist(), comparison="Same order/sign conventions; independent rounded numerical responses differ. No exact equality assumed."),
        gw250114=native, additional_ringdown=extra, catalog_samples=catalog({k:v for k,v in files.items() if v[1]!="GW250114"}),
        catalog_scope="GWTC-3 event marginal files and catalog-wide GWTC-4 combined marginals and hierarchical hyperparameters. No row pairing of separate files, or assumed common spin for catalog events.",
        direct_EFT= {k:{a:signed[k][a] for a in ("excluded_plot_probability","abs_q90_before","abs_q90_after","full_posterior_excluded_probability")} for k in ("quartic1","quartic2")},
        direct_EFT_scope="Maenaut et al. signed one-coefficient rotating-waveform Figure 4 densities from Phase 7, displayed-window shares and |length| quantiles in km. Raw signed-EFT chains were not located. No GW250114 two-parity posterior from these figures.",
        acknowledgment="This research used data and software of the Gravitational Wave Open Science Center and the LIGO, Virgo, and KAGRA collaborations.")
    return results,cert


def plot(r,c):
    from matplotlib.colors import LogNorm
    colors = ["#007879","#a85327","#4b568e"]
    fig, ax = plt.subplots(2,2,figsize=(11.2,8.8),layout="constrained")
    spin = np.linspace(0,.99,300)
    for i,theory in enumerate(("quartic_1","quartic_2")):
        for p,ls in zip(POL,["-","--"]):
            a = r["fit_coefficients"][f"{theory}_{p}_220"][0]
            ax[0,0].plot(spin,evaluate(a,spin),ls,color=colors[i],lw=1.6,
                         label=f"Quartic {i+1}, {p}")
    ax[0,0].axvspan(.8,.99,color="0.9",zorder=-2)
    ax[0,0].axvline(.68,color="0.35",lw=.9,ls=":")
    ax[0,0].axhline(0,lw=.6,color="0.5")
    ax[0,0].set(xlabel="Remnant spin χ",ylabel="Real frequency shift per unit coupling",
                title="Fundamental frequency response",xlim=(0,.99),yscale="symlog",ylim=(-80,1))
    ax[0,0].legend(fontsize=8,loc="lower left",ncol=2)
    for col,x in zip(colors,[.0,.5,.68]):
        rr=np.array(columns(c["maps"]["220_frequency_pair"],x))
        theta=np.unwrap(np.arctan2(rr[:,1],rr[:,0]))
        ang=np.linspace(*theta,128)
        ax[0,1].fill(np.r_[0,np.cos(ang),0],np.r_[0,np.sin(ang),0],color=col,alpha=.16)
        for row in rr:
            ray=row/np.linalg.norm(row)
            ax[0,1].plot([0,ray[0]],[0,ray[1]],color=col,lw=1.3)
        ax[0,1].plot([],[],color=col,label=f"χ = {x:.2f}")
    ax[0,1].set(xlabel="Fractional frequency shift, plus branch",
                ylabel="Fractional frequency shift, minus branch",title="Parity-frequency cones · unit directions",aspect="equal")
    ax[0,1].legend(fontsize=8)
    e=r["gw250114"]
    a=ax[1,0]
    hist=e["histogram"]
    a.pcolormesh(hist["x_edges"],hist["y_edges"],np.ma.masked_equal(np.array(hist["counts"]).T,0),
                 cmap="Greys",norm=LogNorm(vmin=1),rasterized=True)
    for col,p in zip(colors,POL):
        rr=np.array(columns(c["maps"]["220_"+p],.68))
        theta=np.unwrap(np.arctan2(rr[:,1],rr[:,0]))
        ang=np.linspace(*theta,64)
        a.fill(np.r_[0,.04*np.cos(ang),0],np.r_[0,.04*np.sin(ang),0],color=col,alpha=.3,label=p+" cone")
        for ray in rr:
            v=.04*ray/np.linalg.norm(ray)
            a.plot([0,v[0]],[0,v[1]],color=col,lw=1.2)
    a.set(xlim=(-.024,.035),ylim=(-.022,.022),xlabel="M ΔRe ω₂₂₀",ylabel="M ΔIm ω₂₂₀",
          title="GW250114 · full-signal posterior")
    a.legend(fontsize=8,loc="upper right")
    a=ax[1,1]
    keys=["frequency_sign_only","either_single_branch","plus","minus"]
    rs=[e["assumed_single_branch"][k] for k in keys]
    labels=["Frequency sign","Either single parity","Plus only","Minus only"]
    ys=np.arange(4)
    for y,z,color in zip(ys,rs,["0.45",colors[2],colors[0],colors[1]]):
        a.plot([0,z["abs_delta_f_q90_after"]],[y,y],color=color,lw=3)
        a.scatter(z["abs_delta_f_q90_after"],y,color=color)
        a.text(z["abs_delta_f_q90_after"]+.0008,y,f'{z["kept"]:,} rows',va="center",fontsize=8)
    a.axvline(rs[0]["abs_delta_f_q90_before"],color="0.3",ls="--",lw=1,label="Before cut")
    a.set(yticks=ys,yticklabels=labels,xlim=(0,.037),ylim=(3.55,-.65),xlabel="90th percentile of |δf₂₂₀|",title="Conditional cuts · 17,742 event rows")
    a.legend(fontsize=8,loc="lower right")
    for a in ax.flat:
        a.spines[["top","right"]].set_visible(False)
    fig.suptitle("Kerr ringdown in a two-operator quartic theory",size=17,fontweight="bold")
    fig.supxlabel("Cano et al. numerical fits; shaded spin range ≥ 0.8 is uncertain. LVK data from Zenodo 17018009.\n"
                  "Single-parity cones are drawn at χ = 0.68. Counts use each row’s spin. The event likelihood fits one fundamental frequency.",
                  size=9)
    fig.savefig(PLOT,dpi=220,bbox_inches="tight")
    plt.close(fig)


def verify(r,c):
    assert len(r["fit_coefficients"]) == 20 and len(r["sources"]["sha256_by_path"]) == 40
    assert c == make_cert(r["fit_coefficients"])
    # Independent exact evaluation of both determinant identities.
    for m in c["maps"].values():
        for spin in SPINS:
            ev = lambda seq: sum(F(a)*spin**i for i,a in enumerate(seq))
            a,b = [[ev(s) for s in ray] for ray in m["columns"]]
            d = ev(m["determinant"])
            assert d == det(a,b)
            for u,v in ((0,0),(2,0),(0,3),(F(2,7),F(5,3))):
                z = [u*x+v*y for x,y in zip(a,b)]
                assert d*det(a,z) == d*d*v >= 0 and d*det(z,b) == d*d*u >= 0
    from math import comb
    for name, bs in c["frequency_sign"]["coefficients"].items():
        n = len(bs)-1
        assert max(map(F,bs)) < 0
        # Separate polynomial-identity check via n+1 rational interpolation nodes.
        for j in range(n+1):
            t = F(j,n)
            x = F(1,2)+t*F(3,10)
            bval=sum(F(b)*comb(n,k)*t**k*(1-t)**(n-k) for k,b in enumerate(bs))
            assert bval == sum(F(a)*x**i for i,a in enumerate(r["fit_coefficients"][name][0]))
    e = r["gw250114"]
    assert e["paper_prior_rows"] == 17742 and e["available_rows"] == 40776
    assert sum(map(sum,e["histogram"]["counts"])) == sum(e["frequency_histogram"]["counts"]) == 17742
    assert np.allclose(e["delta_f"]["q05_q50_q95"],[-.006,.0165,.0384],atol=.0001)
    assert np.allclose(e["delta_tau"]["q05_q50_q95"],[-.0958,-.0061,.0958],atol=.0001)
    assert np.allclose(r["additional_ringdown"]["221_ringdown_9M"]["log_frequency_shift"]["q05_q50_q95"],
                       [-.62,-.07,.63],atol=.006)
    for cut in e["assumed_single_branch"].values():
        assert F(cut["outside_fraction"]) == 1-F(cut["kept"],cut["total"])
    assert e["physical_two_parity_excluded_probability"] is None
    assert r["cones"]["99/100"]["accuracy"].startswith("extrapolation")
    assert np.max(np.abs(r["schwarzschild"]["difference"])) < .013
    assert len(r["catalog_samples"]) >= 5


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group(required=True)
    for arg in ["build","verify","replay"]:
        group.add_argument("--"+arg, action="store_true")
    parser.add_argument("--cache", type=Path,default=Path.home()/".cache/grav-smatrix/phase8")
    args=parser.parse_args()
    if args.build:
        r,c=assemble(args.cache)
        verify(r,c)
        for f, obj in ((RESULT,r),(CERT,c)):
            f.write_text(json.dumps(obj,indent=2,allow_nan=False)+"\n")
        plot(r,c)
    else:
        r,c=json.loads(RESULT.read_text()),json.loads(CERT.read_text())
        verify(r,c)
        assert PLOT.read_bytes().startswith(b"\x89PNG")
        if args.replay:
            r2,c2=assemble(args.cache)
            assert r==r2 and c==c2
    print("PASS: 20 fits, 8 exact cone maps, Bernstein frequency signs, empirical posterior counts and Schwarzschild normalization.")

if __name__ == "__main__":
    main()
