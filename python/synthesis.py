"""Combine verified bootstrap faces with the audited Track 2 model table.

A model's plot classification is taken from its Track 2 all-level proof or
finite-pole test flag. The supplied maximal dimension is used for projection
to lower D (restriction of a positive-definite spherical kernel).
"""
import argparse
import json
import math
from fractions import Fraction as Q

import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

from extract_lean_certs import ROOT
from plot_islands import clip

STYLE={
    "Exact string scale changes":("o","#b36828"),
    "Proven satellite family":("D","#28785b"),
    "Finite-pole tests":("v","#785895"),
    "Crossing-relaxed atoms":("x","#60564d"),
    "Virasoro–Shapiro":("*","#f8ad26"),
}


def classify(model,d,relative):
    if model["model_id"]=="VS_M1":
        return "Virasoro–Shapiro"
    if model["unitarity_status"].startswith("spectral_atom"):
        return "Crossing-relaxed atoms" if relative else None
    if not (model["has_graviton_pole_8piG_eq_1"] and model["superconvergent_o_s_minus_2"]
            and model["s3_crossing_symmetric"] and (model["dimension_valid_up_to"] or 0)>=d):
        return None
    if model["family"]=="Benchmark_Rescaled":
        return "Exact string scale changes"
    if "unitary_proven" in model["unitarity_status"]:
        return "Proven satellite family"
    return "Finite-pole tests"


def plot_models(ax,models,d,yname,relative):
    xi="g2"
    for kind,(marker,color) in STYLE.items():
        points=[]
        for m in models:
            if classify(m,d,relative)!=kind:
                continue
            v=m["wilson_float"]
            norm=v["g0"] if relative else 1
            points.append([v[xi]/norm,v[yname]/norm])
        if points:
            points=np.array(points)
            ax.scatter(*points.T,s=78 if marker=="*" else 24,marker=marker,c=color,
                       edgecolors="#60401c" if marker=="*" else None,
                       linewidths=.7,zorder=8 if marker=="*" else 5,label=kind)


def walls(data,d,yi):
    pts=[]
    for c in data["ratio"][str(d)]["certificates"]:
        v=list(map(int,c["direction"]))
        if v[3-yi]==0:
            pts.append((v[0],v[yi],float(Q(c["upper"]))))
    if yi==2:
        pts.extend((2*t,-1,t*t) for t in np.linspace(0,.5,100))
    return pts


def master_plots(data,models,samples):
    out=ROOT/"plots"
    plt.rcParams.update({"font.size":9,"axes.spines.top":False,"axes.spines.right":False,
                         "axes.grid":True,"grid.alpha":.15,"axes.axisbelow":True,"savefig.dpi":230})
    fig,axes=plt.subplots(2,4,figsize=(12.6,6.1),constrained_layout=True)
    for j,d in enumerate((4,5,6,10)):
        for yi,g in ((1,"g3"),(2,"g4")):
            ax=axes[yi-1,j]
            poly=clip(walls(data,d,yi))
            ax.fill(*poly.T,color="#daeaed",edgecolor="#376d7e",lw=1.1,label="Certified outer region")
            plot_models(ax,models,d,g,True)
            if yi==1:
                ax.set_title(f"D = {d}")
            else:
                ax.set_xlabel(r"$g_2/g_0$")
            if j==0:
                ax.set_ylabel(rf"$g_{g[1]}/g_0$")
            ax.margins(.06)
    handles,labels=axes[0,0].get_legend_handles_labels()
    fig.legend(handles,labels,loc="outside lower center",ncol=3,frameon=False)
    fig.suptitle("Track 2 amplitudes inside the degree-eight crossing bounds",fontsize=15)
    fig.savefig(out/"master_ratio_islands.png"); plt.close(fig)

    fig,axes=plt.subplots(2,3,figsize=(10,6),constrained_layout=True)
    for j,d in enumerate((5,6,10)):
        unc=samples[d]["sampled_fixed_t"][-1]["walls"]
        bound=float(Q(data["gravity"][str(d)]["g0_upper"]))
        outer=clip([(x,y,bound*max(u,0)) for x,y,u in walls(data,d,1)])
        sampled=clip([(w["direction"][1],w["direction"][2],w["upper"]) for w in unc
                      if w["direction"][0]==w["direction"][3]==0 and "upper" in w])
        for i,ax in enumerate(axes[:,j]):
            ax.fill(*outer.T,facecolor="#deebed",edgecolor="#376d7e",lw=1.2,label="Certified outer region")
            ax.fill(*sampled.T,facecolor="#e1d8ea",edgecolor="#715980",lw=1.0,label="Sampled LP region")
            plot_models(ax,models,d,"g3",False)
            if i==0:
                ax.set_title(f"D = {d}")
            else:
                ax.set(xlim=(-.08,1.45),ylim=(-.12,4.1),xlabel=r"$g_2$")
            if j==0:
                ax.set_ylabel(r"$g_3$" if i==0 else r"$g_3$  (model detail)")
    handles,labels=axes[0,0].get_legend_handles_labels()
    fig.legend(handles,labels,loc="outside lower center",ncol=3,frameon=False)
    fig.suptitle("Absolute EFT coefficients at unit mass gap and gravity normalization",fontsize=14)
    fig.savefig(out/"master_absolute_islands.png"); plt.close(fig)

    fig,axes=plt.subplots(1,3,figsize=(10.4,3.65),constrained_layout=True)
    for ax,d in zip(axes,(5,6,10)):
        g=float(Q(data["gravity"][str(d)]["g0_upper"]))
        h=samples[d]["sampled_fixed_t"][-1]["walls"][0]["upper"]
        ax.plot([0,g],[3.5,3.5],c="#376d7e",lw=6,solid_capstyle="butt")
        ax.plot([0,h],[2.8,2.8],c="#83718e",lw=6,solid_capstyle="butt")
        ax.text(g,3.75,f"{g:.3f}",ha="right"); ax.text(h,3.03,f"{h:.3f}",ha="right")
        for k,kind in enumerate(("Exact string scale changes","Proven satellite family","Finite-pole tests","Virasoro–Shapiro")):
            values=[m["wilson_float"]["g0"] for m in models if classify(m,d,False)==kind]
            marker,color=STYLE[kind]
            ax.scatter(values,np.full(len(values),1.85-.49*k),label=kind,marker=marker,c=color,s=64 if k==3 else 26)
        ax.set(xlim=(-.17,g*1.05),ylim=(0,4.2),title=f"D = {d}",xlabel=r"$g_0$")
        ax.set_yticks([3.5,2.8,1.85,1.36,.87,.38],["Certified","Sampled","Other string scales","Proven satellites","Tested models","VS"] if d==5 else [""]*6)
    fig.suptitle("Gravitational upper bounds and model coefficients",fontsize=14)
    fig.savefig(out/"master_g0.png"); plt.close(fig)


def table(data,samples):
    fields=["D","g0_upper_exact","g0_upper_outward_6dp","g0_grid_estimate",
            "g3_over_g0_lower_exact","g3_over_g0_lower_outward_9dp"]
    summary=[]
    for d in (4,5,6,10):
        l=Q(data["ratio"][str(d)]["g3_over_g0_lower"][-1]["lower"])
        u=Q(data["gravity"][str(d)]["g0_upper"]) if d>=5 else None
        summary.append(dict(zip(fields,[d,str(u) if u else "",str(Q(math.ceil(u*10**6),10**6)) if u else "",
              samples[d]["sampled_fixed_t"][-1]["walls"][0]["upper"] if u else "",
              str(l),str(Q(math.floor(l*10**9),10**9))])))
    # Both exact fractions are kept in full, even for thousand-digit dual vertices.
    path=ROOT/"results/sdp_summary.json"
    path.write_text(json.dumps(dict(normalization="M=8πG=1",table=summary,
                    notes="Unrestricted flat-space D4 g0 upper is unavailable. Short fractions round outwards from the exact LP witnesses. A grid estimate has no continuum optimality guarantee."),indent=2)+"\n")
    fig,ax=plt.subplots(figsize=(8.0,3.15),constrained_layout=True)
    ax.axis("off")
    labels=["D","Certified $g_0$ upper","Sampled $g_0$ upper","Certified $g_3/g_0$ lower"]
    body=[]
    for row in summary:
        lo=float(Q(row["g3_over_g0_lower_outward_9dp"]))
        gu=row["g0_upper_outward_6dp"]
        hu=row["g0_grid_estimate"]
        body.append([str(row["D"]),f"{float(Q(gu)):.6f}" if gu else "Open",
                     f"{hu:.6f}" if hu else "—",f"{lo:.9f}"])
    grid=ax.table(cellText=body,colLabels=labels,cellLoc="center",bbox=(0,.19,1,.66),
                  colWidths=[.09,.28,.28,.35])
    for (i,j),cell in grid.get_celld().items():
        cell.set_edgecolor("#ffffff")
        cell.set_facecolor("#2e5364" if i==0 else ("#e8f0f1" if i%2 else "#f4f7f8"))
        cell.get_text().set_color("white" if i==0 else "#213846")
    ax.set_title("Absolute gravity and degree-eight crossing bounds",fontweight="normal",fontsize=14)
    ax.text(.005,.08,"Certified entries round outwards. Sampled entries are finite-grid estimates.",
            transform=ax.transAxes,color="#435967",fontsize=9)
    fig.savefig(ROOT/"plots/master_summary.png"); plt.close(fig)
    return path


def round3_bounds(previous):
    from bootstrap_round2 import verify_gravity
    from bootstrap_sdp import high_precision_vs
    from gravity_rational import optimise
    gravity={}
    for d in (5,6,10):
        options=[previous[str(d)]]
        settings=[(Q(1),12,0)] if d!=10 else [
            (Q(199,200),12,0),(Q(999,1000),10,0),(Q(9999,10000),10,0),
            (Q(9999,10000),8,0),(Q(1),10,0),(Q(199,200),10,2)]
        for a,k,aux in settings:
            q=optimise(d,a,k,moment_contact=False,absorb=True,refine=1,aux_steps=aux)
            if q:
                options.append(q)
        gravity[str(d)]=min(options,key=lambda x:Q(x["g0_upper"]))
    path=ROOT/"results/sdp_round3_gravity.json"
    path.write_text(json.dumps(dict(gravity=gravity),indent=2)+"\n")
    verify_gravity(json.loads(path.read_text())["gravity"],high_precision_vs())
    return gravity


def run():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--optimize",action="store_true",help="Repeat Round 3 gravity search.")
    arg.add_argument("--verify",action="store_true",help="Replay stored gravity witnesses before plotting.")
    args=arg.parse_args()
    synthesize(args.optimize,args.verify)


def synthesize(optimize=False,verify=False):
    dat=json.loads((ROOT/"results/lean_certificates_r2.json").read_text())
    path=ROOT/"results/sdp_round3_gravity.json"
    if optimize:
        dat["gravity"]=round3_bounds(dat["gravity"])
    elif path.exists():
        dat["gravity"]=json.loads(path.read_text())["gravity"]
        if verify:
            from bootstrap_round2 import verify_gravity
            from bootstrap_sdp import high_precision_vs
            verify_gravity(dat["gravity"],high_precision_vs())
    models=json.loads((ROOT/"results/track2_unitarity_map.json").read_text())["models"]
    samples={d:json.loads((ROOT/f"results/sdp_D{d}.json").read_text()) for d in (5,6,10)}
    mp.mp.dps=75
    for d in (4,5,6,10):
        for m in models:
            category=classify(m,d,False)
            if category is None:
                continue
            v={k:mp.mpf(x) for k,x in m["wilson_50d"].items()}
            if d>=5:
                upper=Q(dat["gravity"][str(d)]["g0_upper"])
                assert v["g0"]<mp.mpf(upper.numerator)/upper.denominator
            for c in dat["ratio"][str(d)]["certificates"]:
                upper=Q(c["upper"])
                margin=mp.mpf(upper.numerator)/upper.denominator-sum(
                    int(n)*v[k]/v["g0"] for n,k in zip(c["direction"],("g2","g3","g4")))
                assert margin>=-mp.mpf("1e-45"),(d,m["model_id"],c["direction"],margin)
    master_plots(dat,models,samples)
    print(table(dat,samples))


if __name__=="__main__":
    run()
