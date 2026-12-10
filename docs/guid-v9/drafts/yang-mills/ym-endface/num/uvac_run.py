import numpy as np, sys
from uvac import TwoLayer, gaps, lanczos_top
mode=sys.argv[1]
mx=3; gx,Jx=0.25,0.1
if mode=="delta":   # ordered layer 2, field sweep
    print("# ordered layer2 (Kt=1.0,Ks=0.5), eps=0.2; g_even = singlet gap of the F-even sector, g_odd = flux gap")
    for ms in (6,8,10,12):
        row=[]
        for d in (0.0,1e-3,1e-2,3e-2,0.1,0.3):
            t=TwoLayer(mx,gx,Jx,ms,0.5,0.25,0.2,d); go,ge=gaps(t); row.append(f"d={d:g}: {ge:.4f}")
        print(f"ms={ms:2d} g_odd={go:.4f} | g_even: "+"  ".join(row)); sys.stdout.flush()
if mode=="z2sym":   # project onto Z2'-symmetric sector (symmetric vacuum), delta=0
    print("# ordered layer2, eps=0.2, delta=0: gaps inside F-even & Z2'-even sector (symmetric vacuum projected)")
    for ms in (6,8,10,12):
        t=TwoLayer(mx,gx,Jx,ms,0.5,0.25,0.2,0.0); sh=(t.N1,t.N2)
        le=lanczos_top(t.mv,sh,+1,z2=+1); lo=lanczos_top(t.mv,sh,-1,z2=+1,k=1)
        print(f"ms={ms:2d}: g_odd(Z2'-even)={-np.log(lo[0]/le[0]):.4f} g_even(F-even,Z2'-even)={-np.log(le[1]/le[0]):.4f}"); sys.stdout.flush()
if mode=="crit":    # layer 2 at/near its critical point: unique vacuum, sweep K
    Kc=0.5*np.log(1+np.sqrt(2))
    eps=float(sys.argv[2]); dl=float(sys.argv[3])
    print(f"# layer2 isotropic K=Kt=Ks, Kc={Kc:.5f}; eps={eps}, delta={dl}; columns: g_odd, g_even, ms*g_even")
    for r in (0.6,0.8,0.9,1.0,1.1):
        K=r*Kc; out=[]
        for ms in (6,8,10,12,14):
            t=TwoLayer(mx,gx,Jx,ms,K/2,K/2,eps,dl); go,ge=gaps(t); out.append(f"ms={ms}: {go:.3f},{ge:.4f},{ms*ge:.3f}")
        print(f"K/Kc={r}: "+" | ".join(out)); sys.stdout.flush()
if mode=="critz2":  # critical layer 2, inside the Z2'-even sector (symmetric vacuum projected), plus small field
    Kc=0.5*np.log(1+np.sqrt(2)); eps=float(sys.argv[2])
    print(f"# layer2 at K=Kc, eps={eps}: (a) F-even & Z2'-even sector gap; (b) with field delta=0.01 (no projection)")
    for ms in (6,8,10,12,14):
        t=TwoLayer(mx,gx,Jx,ms,Kc/2,Kc/2,eps,0.0); sh=(t.N1,t.N2)
        le=lanczos_top(t.mv,sh,+1,z2=+1); ge=-np.log(le[1]/le[0])
        t2=TwoLayer(mx,gx,Jx,ms,Kc/2,Kc/2,eps,0.01); go2,ge2=gaps(t2)
        print(f"ms={ms:2d}: (a) g_even^Z2'+={ge:.4f} ms*g={ms*ge:.3f} | (b) delta=0.01: g_odd={go2:.4f} g_even={ge2:.4f} ms*g={ms*ge2:.3f}"); sys.stdout.flush()
