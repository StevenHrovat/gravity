import numpy as np, itertools, sys
def build(m,gam,J):
    N=1<<m
    idx=np.arange(N)
    bits=((idx[:,None]>>np.arange(m))&1)  # 0/1
    s=1-2*bits                              # spins +-1
    E=J*np.sum(s*np.roll(s,-1,axis=1),axis=1)
    ov=s@s.T                                 # sum_l x_l y_l
    K=np.exp(gam*2*ov+E[:,None]+E[None,:])   # phi=2*x*y for Z2 => overlap=2 sum xy; Kz=exp(gam*overlap+..)
    return K,idx,N
def run(m,gam,J,ns=(1,2,4,8),Ss=(1,2)):
    K,idx,N=build(m,gam,J)
    lam,V=np.linalg.eigh(K)
    full=N-1
    perm_all=idx^full
    out={}
    Fall=np.einsum('ik,ik->k',V,V[perm_all,:])   # <v|F|v>
    # parity sectors by sign of Fall
    ev=lam[Fall>0]; od=lam[Fall<0]
    r=od.max()/ev.max()
    degodd=np.sum(np.isclose(od,od.max(),rtol=1e-9))
    rows=[]
    for n in ns:
        Z=np.sum(lam**n); Zt=np.sum(lam**n*Fall)
        e_all=(Z-Zt)/(Z+Zt)
        row=[n,e_all]
        for s_ in Ss:
            mask=(1<<s_)-1
            Fs=np.einsum('ik,ik->k',V,V[idx^mask,:])
            Zs=np.sum(lam**n*Fs)
            row.append((Z-Zs)/(Z+Zs))
        rows.append(row)
    return r,degodd,rows
if __name__=="__main__":
    gam=float(sys.argv[1]);J=float(sys.argv[2])
    t=np.tanh(2*gam)
    print(f"gamma={gam} J={J} t=tanh(2g)={t:.4f}")
    for m in [4,6,8,10,12]:
        r,deg,rows=run(m,gam,J)
        print(f" m={m} lam_odd/lam_even={r:.5f} deg_odd_top={deg}")
        for row in rows:
            n=row[0]
            e0=np.tanh(m*np.arctanh(t**n))
            print(f"   n={n}: eflux_all={row[1]:.5f} (E=0:{e0:.5f}) eflux_S1={row[2]:.5f} eflux_S2={row[3]:.5f}  eflux_all/r^n={row[1]/r**n:.3f}")
