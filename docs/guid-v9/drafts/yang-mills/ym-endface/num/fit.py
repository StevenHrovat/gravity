import numpy as np,sys,glob
for f in sorted(glob.glob('d2_L*_Ks*.log')):
    rows=[l.split() for l in open(f) if not l.startswith('#')]
    if len(rows)<4: continue
    n=np.array([float(r[0]) for r in rows]); y=np.array([float(r[1]) for r in rows]); e=np.array([float(r[2]) for r in rows])
    s=np.sqrt(n)
    # fit y = -a*s - b*s^2 + c  (perimeter 4s, area s^2), weights 1/e
    A=np.vstack([s,s**2,np.ones_like(s)]).T
    W=1/np.maximum(e,1e-3)
    sol,res,rk,sv=np.linalg.lstsq(A*W[:,None],y*W,rcond=None)
    cov=np.linalg.inv((A*W[:,None]).T@(A*W[:,None]))
    err=np.sqrt(np.diag(cov))
    # pure perimeter fit  y=-a*s+c
    A2=np.vstack([s,np.ones_like(s)]).T
    sol2=np.linalg.lstsq(A2*W[:,None],y*W,rcond=None)[0]
    chi2_2=np.sum(((A2@sol2-y)*W)**2); chi2_3=np.sum(((A@sol-y)*W)**2)
    print(f"{f}: npts={len(s)} smax={int(s[-1])}  full fit: lin={sol[0]:+.4f}±{err[0]:.4f} quad(area)={sol[1]:+.4f}±{err[1]:.4f} const={sol[2]:+.3f}  chi2={chi2_3:.1f} | perim-only: slope={sol2[0]:+.4f} const={sol2[1]:+.3f} chi2={chi2_2:.1f} (dof {len(s)-2})")
