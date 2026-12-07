"""Plot the regenerated certificates and fixed-transfer estimates; M=8πG=1."""
import json
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from extract_lean_certs import ROOT


def scalar(value):
    return float(Fraction(value))


def clip(walls):
    """Sutherland-Hodgman clipping for a bounded intersection of halfspaces."""
    radius=2+4*max(abs(w[2]) for w in walls)
    poly=[np.array(v,float)*radius for v in ((-1,-1),(1,-1),(1,1),(-1,1))]
    for x,y,upper in walls:
        normal=np.array([x,y])
        new=[]
        for a,b in zip(poly,poly[1:]+poly[:1]):
            da,db=normal@a-upper,normal@b-upper
            if da<=0:
                new.append(a)
            if (da<=0)!=(db<=0):
                new.append(a+(b-a)*da/(da-db))
        poly=new
    assert len(poly)>=3
    return np.array(poly+[poly[0]])


def mark_models(ax,vs,i,j,normalized):
    # A convex combination of the gap-one VS model and a second trajectory
    # at gap m²=2. The positive gap-one component retains the lightest pole.
    second=vs*np.power(0.5,[3,5,6,7])
    t=np.linspace(0,1,150)[:,None]
    mixes=(1-t)*vs+t*second
    pts=mixes/mixes[:,:1] if normalized else mixes
    ax.plot(pts[:,i],pts[:,j],lw=2,color="#9d4929",label="Two VS scales, positive mixtures",zorder=4)
    ax.scatter(*pts[0,[i,j]],marker="*",s=165,facecolor="#ffb11c",edgecolor="#3c2b14",
               linewidth=.8,label="Virasoro–Shapiro",zorder=5)
    ax.scatter(*pts[-1,[i,j]],marker="o",s=34,facecolor="white",edgecolor="#9d4929",
               label="Gap-two limit",zorder=5)


def round2_figures(rows,vs,out):
    path=ROOT/"results/lean_certificates_r2.json"
    if not path.exists():
        return
    data=json.loads(path.read_text())
    model_path=ROOT/"results/track2_unitarity_map.json"
    models=json.loads(model_path.read_text())["models"] if model_path.exists() else []
    fig,axes=plt.subplots(1,2,figsize=(8.3,4.3),constrained_layout=True)
    for ax,yi in zip(axes,(1,2)):
        walls=[]
        for c in data["ratio"]["10"]["certificates"]:
            v=list(map(int,c["direction"]))
            if v[3-yi]==0:
                walls.append((v[0],v[yi],scalar(c["upper"])))
        if yi==2:
            # The exact moment arc is the envelope of these tangent halfspaces;
            # high sampling here is for plotting only.
            walls.extend((2*t,-1,t*t) for t in np.linspace(0,.5,151))
        poly=clip(walls)
        ax.fill(*poly.T,facecolor="#d6e7ed",edgecolor="#32657c",lw=1.3,label="Certified outer region")
        g=("g2","g3","g4")[yi]
        groups=[("C1_eps_1p0_D10crit","C1 deformation","D","#357254"),
                ("A2_HVS_r4_D10","Hypergeometric, tested poles","v","#795887"),
                ("D_Extremal_Spin0_Atom","Spin-zero atom, crossing relaxed","x","#755033")]
        for name,label,marker,color in groups:
            model=next((m for m in models if m["model_id"]==name),None)
            if model is not None:
                vals=model["wilson_float"]
                ax.scatter(vals["g2"]/vals["g0"],vals[g]/vals["g0"],
                           label=label,marker=marker,c=color,s=38,zorder=4)
        ax.scatter(vs[1]/vs[0],vs[yi+1]/vs[0],marker="*",s=152,color="#ffb11c",
                   edgecolor="#392e18",linewidth=.8,label="Virasoro–Shapiro",zorder=5)
        ax.set(xlabel=r"$g_2/g_0$",ylabel=rf"$g_{g[1]}/g_0$")
        ax.margins(.08)
    handles,labels=axes[0].get_legend_handles_labels()
    fig.legend(handles,labels,loc="outside lower center",ncol=3,frameon=False,fontsize=8)
    fig.suptitle("Crossing constraints through degree eight in D = 10",fontsize=14)
    fig.savefig(out/"certified_round2_islands.png"); plt.close(fig)
    fig,(ax,bx)=plt.subplots(1,2,figsize=(8.7,3.9),constrained_layout=True)
    for d,col in ((4,"#564070"),(5,"#ad5525"),(6,"#27765f"),(10,"#48638e")):
        hist=data["ratio"][str(d)]["g3_over_g0_lower"]
        ax.semilogy([v["degree"] for v in hist],[-scalar(v["lower"]) for v in hist],
                    marker="o",ms=3,color=col,label=rf"$D={d}$")
    ax.set(xlabel="Highest degree of crossing nulls",ylabel=r"Magnitude of $g_3/g_0$ lower bound",
           xticks=(1,2,3,4,5,6,7,8),title="Lower wall approaches zero")
    ax.legend(frameon=False,fontsize=8)
    dims=[5,6,10];xx=np.arange(3)
    bx.bar(xx-.16,[scalar(data["gravity"][str(d)]["g0_upper"]) for d in dims],.32,
           color="#32657c",label="Certified upper")
    bx.bar(xx+.16,[rows[d]["sampled_fixed_t"][-1]["walls"][0]["upper"] for d in dims],.32,
           color="#b5a4c2",label="Finite-grid estimate")
    bx.axhline(vs[0],ls="--",color="#955620",label="Virasoro–Shapiro")
    bx.set(xticks=xx,xticklabels=[f"D = {d}" for d in dims],ylabel=r"$g_0$ at $8\pi G=M=1$",
           title="Gravitational normalization")
    bx.legend(frameon=False,fontsize=8)
    fig.savefig(out/"round2_bound_convergence.png"); plt.close(fig)


def main():
    rows={d:json.loads((ROOT/f"results/sdp_D{d}.json").read_text()) for d in (5,6,10)}
    out=ROOT/"plots"
    out.mkdir(exist_ok=True)
    vs=np.array([float(rows[10]["benchmark"][f"g{i}"]) for i in (0,2,3,4)])
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,"axes.grid":True,
                         "grid.alpha":.18,"axes.spines.top":False,"axes.spines.right":False,
                         "figure.dpi":130,"savefig.dpi":230,"axes.axisbelow":True,
                         "axes.labelcolor":"#233448","text.color":"#233448"})
    fig,axes=plt.subplots(1,3,figsize=(11.2,3.95),constrained_layout=True)
    for ax,(pair,i,j) in zip(axes,(("g2_g3",1,2),("g2_g4",1,3),("g3_g4",2,3))):
        walls=rows[10]["certified"]["projected_walls"][pair]
        poly=clip([(x,y,scalar(h)) for x,y,h,_ in walls])
        ax.fill(*poly.T,facecolor="#d6e7ed",edgecolor="#32657c",lw=1.3,label="Certified outer region")
        mark_models(ax,vs,i,j,True)
        ids=(0,2,3,4)
        ax.set(xlabel=rf"$g_{ids[i]}/g_0$",ylabel=rf"$g_{ids[j]}/g_0$")
        ax.margins(.07)
    handles,labels=axes[0].get_legend_handles_labels()
    fig.legend(handles,labels,loc="outside lower center",ncol=4,frameon=False,fontsize=9)
    fig.suptitle("Crossing-constrained coefficient ratios in D = 10",fontsize=14)
    fig.savefig(out/"certified_ratio_islands.png"); plt.close(fig)

    fig,axes=plt.subplots(1,3,figsize=(11.2,4.1),constrained_layout=True)
    for ax,d in zip(axes,rows):
        result=rows[d]
        sampled=result["sampled_fixed_t"][-1]["walls"]
        valid=[(x["direction"][1],x["direction"][2],x["upper"]) for x in sampled
               if "upper" in x and x["direction"][0]==x["direction"][3]==0]
        poly=clip(valid)
        ax.fill(*poly.T,facecolor="#e4dfec",edgecolor="#6c5880",lw=1.4,label="Sampled LP projection")
        mark_models(ax,vs,1,2,False)
        ax.set(xlabel="$g_2$",ylabel="$g_3$",title=rf"$D={d}$")
        ax.margins(.07)
    handles,labels=axes[0].get_legend_handles_labels()
    fig.legend(handles,labels,loc="outside lower center",ncol=4,frameon=False,fontsize=9)
    fig.suptitle("Fixed-transfer estimates on a finite mass and spin grid",fontsize=14)
    fig.savefig(out/"sampled_absolute_islands.png"); plt.close(fig)

    fig,ax=plt.subplots(figsize=(6.5,4),constrained_layout=True)
    for d,color,marker in ((5,"#ad5525","s"),(6,"#27765f","D"),(10,"#48638e","o")):
        history=rows[d]["certified"]["crossing_convergence"]
        ax.plot([x["null_degree"] for x in history],
                [scalar(x["lower_g3_over_g0"]) for x in history],marker=marker,
                label=rf"$D={d}$",color=color,lw=1.6,ms=4)
    ax.set(xlabel="Highest total degree of crossing nulls",ylabel=r"Certified lower bound on $g_3/g_0$",
           title="Tightening the lower bound",xticks=range(1,5))
    ax.legend(frameon=False)
    fig.savefig(out/"certified_null_convergence.png"); plt.close(fig)
    round2_figures(rows,vs,out)
    if (ROOT/"results/lean_certificates_r2.json").exists() and (ROOT/"results/track2_unitarity_map.json").exists():
        from synthesis import synthesize
        synthesize()
    for p in sorted(out.glob("*.png")):
        print(p)


if __name__=="__main__":
    main()
