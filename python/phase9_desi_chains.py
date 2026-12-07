"""Count DESI Cobaya weights and GW250114 posterior rows against conditional sign constraints.

--build downloads pinned source files into --cache and writes the JSON and PNG.
--verify replays the exact sums, comparisons and artifact checks offline.
--replay also reprocesses every original chain and the released LVK HDF5.
Use --gw-h5 or --gw-archive to reuse a local copy of the verified data.
"""
import argparse
import hashlib
import io
import json
import re
import tarfile
import time
from decimal import Decimal, Inexact, localcontext
from fractions import Fraction as Q
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import urlopen

import h5py
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT/"results/phase9_desi_chains.json"
PLOT = ROOT/"plots/phase9_desi_chains.png"
DESI = "https://data.desi.lbl.gov/public/"
BASE = {"DR1":DESI+"dr1/vac/dr1/bao-cosmo-params/v1.0/",
        "DR2":DESI+"papers/y3/bao-cosmo-params/"}
PINS = {"DR1":"38b996f6f7062b84b9db6946022105cac3186d91b5c00bc552b7fed573ce6e2d",
        "DR2":"ec6614202355892f0d8b4c70934e73e215527d100faebc0ca0e5995d0b444910",
        "MG":"ddba7c506bfdddb3694932796736587a5409fc720c35d00d94c4132c4ced0485"}
MG_MANIFEST = DESI+"dr1/vac/dr1/full-shape-cosmo-params/v1.0/dr1_vac_dr1_full-shape-cosmo-params_v1.0.sha256sum"
BURN = "https://help.desi.lbl.gov/index.php?qa=190&qa_1=getdist-processing-provenance-base_w_wa-marginal-constraints&show=192"
GW_URL = "https://zenodo.org/api/records/17018009/files/TGR_companion_S250114ax_results.tar.gz/content"
GW_SHA = "18d740c816285451532892466d05de603568dc38169f18057bddf78d01eced36"
MEMBER = "TGR_companion_S250114ax_results/gw250114_pseobnr/posterior_samples.h5"
H5_SHA = "b9971bcd7d72fdd4a176483990854ae917992ad15cd793d15840dc2fe824a627"
SN = {"pantheonplus":"Pantheon+","union3":"Union3","desy5sn":"DES Y5","noSN":"CMB without supernovae"}
CUTS = {"z1":(2,1), "z2":(3,2), "all_z":(1,1)}
OLD_CUT = {"z1":"z_in_0_1","z2":"z_in_0_2","all_z":"all_z_ge_0"}


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def fetch(path,url,pin):
    if not path.exists():
        path.parent.mkdir(parents=True,exist_ok=True)
        tmp=path.with_name(path.name+".part")
        for attempt in range(5):
            try:
                with urlopen(url,timeout=120) as remote, tmp.open("wb") as out:
                    while block := remote.read(1024*1024):
                        out.write(block)
                break
            except HTTPError as err:
                if err.code not in (429,502,503,504) or attempt==4:
                    raise
                time.sleep(2**attempt)
        if digest(tmp)!=pin:
            raise ValueError(f"SHA-256 mismatch from {url}")
        tmp.replace(path)
    elif digest(path)!=pin:
        raise ValueError(f"SHA-256 mismatch in {path}")
    return path


def manifest(cache,release):
    if release=="MG":
        url=MG_MANIFEST
        path=cache/"mg.sha"
    else:
        name=f"{release.lower()}_vac_{release.lower()}_bao-cosmo-params_v1.0.sha256sum"
        url=BASE[release]+name
        path=cache/release/name
    lines=fetch(path,url,PINS[release]).read_text().splitlines()
    return {p:h for h,p in (line.split(maxsplit=1) for line in lines)},dict(url=url,sha256=PINS[release],entries=len(lines))


def directory(release,sn):
    dataset="desi-bao-all"+("" if sn=="noSN" else "_"+sn)
    hi=("planck2018-highl-plik-TTTEEE_add_planck-act-dr6-lensing" if release=="DR1" else
        "planck-NPIPE-highl-CamSpec-TTTEEE_planck-act-dr6-lensing")
    return f"cobaya/base_w_wa/{dataset}_planck2018-lowl-TT-clik_planck2018-lowl-EE-clik_{hi}/"


def percent(n):
    return {"fraction":str(n), "percent_exact":str(100*n), "percent":float(100*n)}


def chain(path,release):
    with path.open("rb") as f:
        fields=f.readline().decode().lstrip("#").split()
        iw, ix, iy = [fields.index(k) for k in ("weight","w","wa")]
        rows=[line.split(None,max(iw,ix,iy)+1) for line in f if line.strip() and not line.lstrip().startswith(b"#")]
    skip=round(.3*len(rows)) if release=="DR2" else 0
    x,y,weights=[],[],[]
    sums={key:Decimal(0) for key in CUTS}
    counts={key:0 for key in CUTS}
    strictly_cross={key:Decimal(0) for key in CUTS}
    total=Decimal(0)
    rare=[]
    for index,row in enumerate(rows[skip:],start=skip+1):
        wt,w,wa=(Decimal(row[k].decode()) for k in (iw,ix,iy))
        assert wt>=0 and wt.is_finite() and w.is_finite() and wa.is_finite()
        now=1+w
        for k,(d,n) in CUTS.items():
            end=d*now+n*wa
            if now>=0 and end>=0:
                counts[k]+=1
                sums[k]+=wt
                if k=="z2" and len(rare)<10:
                    rare.append(dict(source_data_row_1_based=index,weight=str(wt),w0=str(w),wa=str(wa),
                                     w_z2_exact=str(Q(w)+Q(2,3)*Q(wa)),w_limit_exact=str(Q(w)+Q(wa))))
            if (now<0<end) or (end<0<now):
                strictly_cross[k]+=wt
        total+=wt
        x.append(float(w)); y.append(float(wa)); weights.append(float(wt))
    # Independent float-array check detects indexing, normalization and sign mistakes.
    x,y,weights=map(np.asarray,(x,y,weights))
    for k,(d,n) in CUTS.items():
        accepted=(x>=-1)&(x+(n/d)*y>=-1)
        assert np.count_nonzero(accepted)==counts[k]
        assert np.isclose(weights[accepted].sum(),float(sums[k]),rtol=2e-13,atol=1e-19)
    return dict(z2_witness_rows_if_at_most_ten=rare if counts["z2"]<=10 else None,source_rows=len(rows),burn_rows=skip,used_rows=len(rows)-skip,weight=str(total),
                survivor_rows=counts,survivor_weights={k:str(v) for k,v in sums.items()},
                strict_crossing_weights={k:str(v) for k,v in strictly_cross.items()}), np.array([x,y,weights])


def combined(segments):
    out={}
    total=sum(Q(s["weight"]) for s in segments)
    rows=sum(s["used_rows"] for s in segments)
    for k in CUTS:
        weight=sum(Q(s["survivor_weights"][k]) for s in segments)
        c=sum(s["survivor_rows"][k] for s in segments)
        crossing=sum(Q(s["strict_crossing_weights"][k]) for s in segments)
        out[k]=dict(used_rows=rows, kept_rows=c, excluded_rows=rows-c, total_weight=str(total),
                    kept_weight=str(weight), excluded_weight=str(total-weight),
                    excluded=percent(1-weight/total), strict_crossing=percent(crossing/total),
                    per_segment_excluded_percent=[float(100*(1-Q(s["survivor_weights"][k])/Q(s["weight"]))) for s in segments])
    return out


def clip(poly,a,b,c):
    """Clip a rational polygon to a*x+b*y+c >= 0."""
    out=[]
    for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
        f=a*x+b*y+c
        g=a*u+b*v+c
        if f>=0:
            out.append((x,y))
        if (f>0>g) or (g>0>f):
            t=f/(f-g)
            out.append((x+t*(u-x),y+t*(v-y)))
    return out


def area(poly):
    return abs(sum((x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])), Q(0)))/2


def compare(old,release,sn,agg):
    snkey={"pantheonplus":"pantheon","union3":"union3","desy5sn":"desy5","noSN":""}[sn]
    key=f"desi_{release.lower()}_cmb"+("_"+snkey if snkey else "")
    previous=old[f"desi_{release.lower()}_w0wa_analysis"].get(key)
    if not previous:
        return {}
    out={}
    for k,(d,n) in CUTS.items():
        raw=Q(agg[k]["excluded"]["percent_exact"])
        gaussian=Q(str(previous["gaussian_summary_phantom_violation_percent"][OLD_CUT[k]]))
        ref=dict(phase8_gaussian_percent=str(gaussian), raw_minus_gaussian_percentage_points_exact=str(raw-gaussian))
        if release=="DR2" and sn!="noSN":
            for level in (68,95):
                poly=[tuple(Q(str(a)) for a in p) for p in old["official_contours"]["dr2_w0wa"][f"{snkey}_{level}"]]
                kept=clip(clip(poly,1,0,1),d,n,d)
                excluded=1-area(kept)/area(poly)
                # The Phase 8 export used a grid approximation to the fraction of polygon area.
                ck=f"contour_{level}_"+({"z1":"z_in_0_1","z2":"z_in_0_2","all_z":"all_z"}[k])
                ref[f"contour_{level}"]=dict(phase8_grid_percent=previous["official_vector_contour_violation_percent"].get(ck),
                    excluded_polygon_area=percent(excluded), raw_minus_area_percentage_points_exact=str(raw-100*excluded))
        out[k]=ref
    return out


def read_dataset(cache,release,sn,files,old):
    rel=directory(release,sn)
    prefix="chain.post.importance" if release=="DR1" else "chain"
    segs=[]; samples=[]
    for i in range(1,5):
        name=f"{prefix}.{i}.txt"
        url=BASE[release]+rel+name
        h=files[rel+name]
        path=fetch(cache/release/sn/name,url,h)
        result,sample=chain(path,release)
        result.update(url=url,sha256=h,bytes=path.stat().st_size)
        segs.append(result);samples.append(sample)
    agg=combined(segs)
    w,wa,wt=np.hstack(samples)
    mean=np.average([w,wa],axis=1,weights=wt)
    aux={}
    for name in (prefix+".updated.yaml",prefix+".margestats"):
        if rel+name in files:
            url=BASE[release]+rel+name
            path=fetch(cache/release/sn/name,url,files[rel+name])
            aux[name]=dict(url=url,sha256=files[rel+name])
            if name.endswith("margestats"):
                matched={row.split()[0]:float(re.match(r"[-+.\d]+",row.split()[1]).group())
                         for row in path.read_text().splitlines() if row.split() and row.split()[0] in ("w","wa")}
                assert abs(matched["w"]-mean[0])<.006 and abs(matched["wa"]-mean[1])<.012
                aux[name]["reported_centers"]=matched
    return dict(label=f"{release} · {SN[sn]}",segments=segs, auxiliary=aux,weighted_mean_w0_wa=mean.tolist(),
                cuts=agg,phase8_comparison=compare(old,release,sn,agg)),(w,wa,wt)


def gw_check(cache,h5,archive):
    if h5:
        if digest(h5)!=H5_SHA:
            raise ValueError("GW250114 HDF5 checksum mismatch")
        source=h5
    else:
        archive=fetch(archive or cache/"GW250114.tar.gz",GW_URL,GW_SHA)
        with tarfile.open(archive,"r|gz") as tar:
            for member in tar:
                if member.name==MEMBER:
                    raw=tar.extractfile(member).read()
                    break
            else:
                raise ValueError("GW250114 member missing")
        assert hashlib.sha256(raw).hexdigest()==H5_SHA
        source=io.BytesIO(raw)
    with h5py.File(source,"r") as f:
        fields=["final_spin_non_evolved","domega220","domega440","dtau440"]
        rows=f["pSEOBNRv5PHM/posterior_samples"].fields(fields)[:]
    paper=(rows["domega440"]<.8)&(rows["dtau440"]<.8)
    spin=rows["final_spin_non_evolved"][paper]
    inside=(spin>=.5)&(spin<=.8)
    df=rows["domega220"][paper][inside]
    up=int(np.count_nonzero(df>0))
    assert np.all(np.isfinite(df))
    return dict(archive_url=GW_URL,archive_sha256=GW_SHA,member=MEMBER,member_sha256=H5_SHA,
                attribution="LIGO-Virgo-KAGRA, Zenodo 17018009; equal-weight pSEOBNRv5PHM posterior rows.",
                cut="domega440 < 0.8 and dtau440 < 0.8, then 0.5 <= final_spin_non_evolved <= 0.8. domega220 is the fractional fundamental frequency deviation.",
                scope="If the observed fundamental is either single fitted eigenfrequency, positive shifts fall outside the two parity-even quartic model for both labels. The one-frequency likelihood does not resolve a coherent parity doublet. The Lean conclusion assumes the published linear response.",
                source_rows=len(rows),paper_rows=int(paper.sum()),spin_rows=int(inside.sum()),spin_minmax=[float(spin.min()),float(spin.max())],
                positive=up,negative=int((df<0).sum()),zero=int((df==0).sum()),excluded=percent(Q(up,len(df))),
                abs_delta_f_q90_before=float(np.quantile(abs(df),.9)),abs_delta_f_q90_after=float(np.quantile(abs(df[df<=0]),.9)))


def mg_audit(cache,old):
    files,meta=manifest(cache,"MG")
    models=sorted({k.split("/")[1] for k in files if k.startswith("cobaya/")})
    # Check the traced polygons themselves against the analytic half-planes;
    # their areas are not weights from the absent alpha-basis chains.
    traced={}
    for group in ("mg_lcdm","mg_w0wa"):
        for name,vertices in old["official_contours"][group].items():
            poly=[tuple(Q(str(a)) for a in p) for p in vertices]
            neg=clip(poly,-1,0,0)
            wedge=clip(neg,1,2,0)
            traced[name]=dict(min_cB_exact=str(min(p[0] for p in poly)),
                excluded_by_sign_area=percent(1-area(neg)/area(poly)),
                excluded_by_late_wedge_area=percent(1-area(wedge)/area(poly)))
    return dict(status="No public joint cB,cM posterior file located for the Ishak et al. Fig. 10/11 fits.",
                chain_weighted_sign_percent=None,chain_weighted_wedge_percent=None,
                sign="cB <= 0",late_wedge="cB <= 0 and cB+2*cM >= 0",
                assumptions="Shift-symmetric quartic Horndeski with G3X=0, positivity, exactly luminal tensor propagation, and alpha_i=c_i*Omega_DE with positive Omega_DE. Wedge further assumes the late-time gradient condition. Finite GW170817 errors alone do not establish exact luminality.",
                audit=dict(full_shape_manifest=meta,cobaya_models_in_manifest=models,
                    official_release="https://data.desi.lbl.gov/doc/releases/dr1/vac/full-shape-cosmo-params/",
                    paper_and_availability="https://arxiv.org/abs/2411.12026",
                    other_desi_mg_dataset="https://doi.org/10.5281/zenodo.19828034",
                    explanation="The full-shape manifest's modified-gravity chains fit mu0,Sigma0. The 2026 Zenodo deposit fits scale-dependent f(R). Neither provides a unique inverse transformation to cB,cM. The Ishak arXiv source contains figures and manuscript inputs. DataCite and Zenodo searches found no author chain deposit for the requested joint fits."),
                phase8_traced_polygon_geometry=traced)


def assemble(cache,h5,archive):
    old=json.loads((ROOT/"results/phase8_desi_causality.json").read_text())
    datasets={}; samples={}; sources={}
    with localcontext() as ctx:
        ctx.prec=100
        ctx.traps[Inexact]=True
        for release in BASE:
            manifest_files,sources[release]=manifest(cache,release)
            for sn in SN:
                key=release+"_"+sn
                datasets[key],samples[key]=read_dataset(cache,release,sn,manifest_files,old)
    return dict(schema=1,desi_release_manifests=sources,
        source_papers=["https://arxiv.org/abs/2404.03002","https://arxiv.org/abs/2503.14738"],
        data_selection="Official baseline flat base_w_wa, fixed neutrino mass, DESI BAO+Planck primary CMB+Planck/ACT lensing. DR1 uses Plik with postprocessed importance weights; DR2 uses CamSpec with runtime lensing. SN datasets are separate and overlapping analyses.",
        burn_source=BURN,burn_method="DR2: discard round(0.3*N) initial stored rows per segment (GetDist removeBurn). DR1: official post-importance chains already have burn-in removed. No additional thinning or discarded tail weights.",
        getdist_source="https://github.com/cmbant/getdist/blob/1.7.6/getdist/chains.py",
        test="CPL w=w0+wa*z/(1+z). For [0,1], [0,2], [0,infinity), test 1+w0>=0 and respectively 2(1+w0)+wa>=0, 3(1+w0)+2wa>=0, 1+w0+wa>=0. Endpoint equality is allowed. A history wholly below -1 fails without literally crossing the divide.",
        assumptions="Canonical quintessence or minimally coupled P(phi,X), X>=0, P_X>=0 and positive dark-energy density. The all-z result extrapolates exact CPL. Positive-energy constraints on such histories are necessary conditions; weighted posterior cuts do not constitute model selection.",
        arithmetic="Exact inequalities on the released decimal tokens. Weights retain their printed precision. Fractions are exact finite-chain weights; finite sampling and autocorrelation limit inference about the underlying posterior.",
        comparison="Phase 8 Gaussian estimates are probabilities under approximations. Its contour percentages describe geometric area. Here the published traced polygon coordinates are clipped exactly; differences from chain percentages are expressed in percentage points and compare distinct measures.",
        prior_literature="https://arxiv.org/abs/2611.12792",
        datasets=datasets,modified_gravity=mg_audit(cache,old),gw250114=gw_check(cache,h5,archive)),samples


def plot(r,samples):
    fig=plt.figure(figsize=(11.6,7.4),layout="constrained")
    gs=fig.add_gridspec(2,3,height_ratios=[1.6,1])
    for i,sn in enumerate(("pantheonplus","union3","desy5sn")):
        ax=fig.add_subplot(gs[0,i])
        x,y,wt=samples["DR2_"+sn]
        ax.hexbin(x,y,C=wt,reduce_C_function=np.sum,gridsize=48,bins="log",mincnt=1,cmap="Blues",rasterized=True)
        xx=np.linspace(-1,-.25,100)
        ax.fill_between(xx,-1.5*(1+xx),.45,color="#d37630",alpha=.18)
        ax.plot(xx,-1.5*(1+xx),color="#aa541a",lw=1.6)
        ax.plot([-1,-1],[0,.45],color="#aa541a",lw=1.6)
        ax.plot(-1,0,"+",color="black",ms=9)
        ax.set(xlim=(-1.12,-.28),ylim=(-2.2,.32),xlabel=r"$w_0$",title="DR2 + CMB + "+SN[sn])
        if i==0:ax.set_ylabel(r"$w_a$")
    a=fig.add_subplot(gs[1,:2])
    names=["pantheonplus","union3","desy5sn"]
    for offs,color,rel in [(-.11,"#266890","DR1"),(.11,"#a75020","DR2")]:
        ps=[100-float(r["datasets"][rel+"_"+s]["cuts"]["z2"]["excluded"]["percent"]) for s in names]
        a.plot(np.arange(3)+offs,ps,"o",color=color,ms=7,label=rel)
        for i,p in enumerate(ps):
            a.annotate(f"{p:.3g}%",(i+offs,p),xytext=(0,8),textcoords="offset points",ha="center",fontsize=9)
    a.set(xticks=range(3),xticklabels=[SN[k] for k in names],yscale="log",ylabel="Surviving chain weight (%)",
          title="Histories with w ≥ −1 throughout 0 ≤ z ≤ 2",xlim=(-.43,2.43))
    a.margins(y=.40);a.grid(axis="y",alpha=.25);a.legend(frameon=False,ncol=2,fontsize=8)
    g=r["gw250114"]; a=fig.add_subplot(gs[1,2])
    a.barh([0],[g["positive"]],color="#8e664e",label="Upward")
    a.barh([0],[g["negative"]],left=[g["positive"]],color="#276f89",label="Downward")
    a.set(yticks=[],ylim=(-1,1),xlabel="Released GW250114 rows",title="Kerr fundamental frequency")
    a.text(g["positive"]/2,0,f'{g["positive"]:,}',ha="center",va="center",color="white")
    a.text(g["positive"]+g["negative"]/2,.55,f'{g["negative"]:,}',ha="center",fontsize=8)
    a.legend(frameon=False,fontsize=8,loc="lower center",ncol=2)
    for a in fig.axes:a.spines[["top","right"]].set_visible(False)
    fig.suptitle("Testing the no-phantom condition on DESI’s released chains",fontsize=17,fontweight="bold")
    fig.supxlabel("Blue shows binned posterior weight. Orange marks the non-phantom region through z = 2. The black cross is ΛCDM.\n"
                  "Kerr counts assume that the measured 220 frequency follows either parity eigenmode of the linear quartic fit.",fontsize=9)
    fig.savefig(PLOT,dpi=210,bbox_inches="tight");plt.close(fig)


def verify(r):
    assert set(r["datasets"])=={release+"_"+sn for release in BASE for sn in SN}
    old=json.loads((ROOT/"results/phase8_desi_causality.json").read_text())
    for key,item in r["datasets"].items():
        release,sn=key.split("_",1)
        assert len(item["segments"])==4
        assert combined(item["segments"])==item["cuts"]
        for segment in item["segments"]:
            rare=segment["z2_witness_rows_if_at_most_ten"]
            if rare is not None:
                assert len(rare)==segment["survivor_rows"]["z2"]
                assert sum(Q(v["weight"]) for v in rare)==Q(segment["survivor_weights"]["z2"])
                for v in rare:
                    assert Q(v["w0"])>=-1 and Q(v["w_z2_exact"])==Q(v["w0"])+Q(2,3)*Q(v["wa"])>=-1

        assert compare(old,release,sn,item["cuts"])==item["phase8_comparison"]
        for s in item["segments"]:
            assert s["used_rows"]==s["source_rows"]-s["burn_rows"]
            assert s["burn_rows"]==(round(.3*s["source_rows"]) if release=="DR2" else 0)
            assert s["url"].startswith(BASE[release]+directory(release,sn))
            assert re.fullmatch("[0-9a-f]{64}",s["sha256"])
            assert Q(s["weight"])>=Q(s["survivor_weights"]["z1"])>=Q(s["survivor_weights"]["z2"])>=Q(s["survivor_weights"]["all_z"])>=0
    g=r["gw250114"]
    assert g["positive"]+g["zero"]+g["negative"]==g["spin_rows"]==g["paper_rows"]==17742
    assert g["source_rows"]==40776 and g["positive"]==15779 and g["negative"]==1963
    assert g["excluded"]==percent(Q(15779,17742))
    phase8=json.loads((ROOT/"results/phase8_kerr_ligo.json").read_text())["gw250114"]
    assert g["excluded"]["fraction"]==phase8["assumed_single_branch"]["frequency_sign_only"]["outside_fraction"]
    assert r["modified_gravity"]["chain_weighted_sign_percent"] is None
    assert r["modified_gravity"]["chain_weighted_wedge_percent"] is None


def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    for k in ("build","verify","replay"):g.add_argument("--"+k,action="store_true")
    p.add_argument("--cache",type=Path,default=Path.home()/".cache/grav-smatrix/phase9")
    p.add_argument("--gw-h5",type=Path);p.add_argument("--gw-archive",type=Path)
    a=p.parse_args()
    if a.build or a.replay:
        result,samples=assemble(a.cache,a.gw_h5,a.gw_archive)
        verify(result)
        if a.build:
            plot(result,samples)
            RESULT.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n")
        else:
            assert json.loads(RESULT.read_text())==result
    else:
        verify(json.loads(RESULT.read_text()))
    assert PLOT.read_bytes().startswith(b"\x89PNG")
    print("PASS: eight DESI combinations, 32 chain segments, exact weighted cuts and contour comparisons, and the GW250114 parity-independent sign count.")

if __name__=="__main__":
    main()
