import numpy as np, math, itertools
L=math.log(1+math.sqrt(2)); print("log(1+sqrt2)=",L,"  gam*m <=",L/4)
u7=7**(-1/3); th=math.log((1+u7)/(1-u7)); print("d=7: u*=",u7," theta=",th," gam*m<=",th/4, " (1+sqrt2)^3=",(1+math.sqrt(2))**3)
for N in [2,4,8,16]:
    m=3*N**3; print(f"N={N} m={m}: beta_repo max (u=sqrt2-1) = {L/4/m:.3e}; beta_std=2*beta_repo -> {L/2/m:.3e}; (d=7 bound beta_repo<= {th/4/m:.3e})")
# decoupled closed form check
def decoupled_brute(m,gam,n):
    # E=0: K(x,y)=exp(2 gam sum x y); K^n row from x0=all+
    b=2*gam; T=np.array([[math.exp(b),math.exp(-b)],[math.exp(-b),math.exp(b)]])
    Tn=np.linalg.matrix_power(T,n)  # per link
    # sum over y: ratio worst at x=y: product over links
    kp,km=Tn[0,0],Tn[0,1]
    # u = max over k agreements s: ratio r=(km/kp)^(agree-disagree) ... brute force over number j of agreeing links
    best=0
    for j in range(m+1):
        a=kp**j*km**(m-j); bb=km**j*kp**(m-j)
        best=max(best,abs(a-bb)/(a+bb))
    return best
def decoupled_closed(m,gam,n):
    t=math.tanh(2*gam); return math.tanh(m*math.atanh(t**n))
for (m,gam,n) in [(8,0.1,1),(8,0.1,2),(18,0.1,3),(18,0.2,5),(40,0.15,4)]:
    print("decoupled",m,gam,n,decoupled_brute(m,gam,n),decoupled_closed(m,gam,n))
# n needed for u<=sqrt2-1 and u<=u7 in decoupled model, strong coupling gam fixed
print("\nn needed (decoupled, E=0) vs face size, fixed gam: t=tanh(2gam), need m*atanh(t^n) <= atanh(u)")
for gam in [0.1,0.2,0.4]:
    t=math.tanh(2*gam)
    for N in [2,4,8,16,32,64]:
        m=3*N**3
        for u in [math.sqrt(2)-1,u7]:
            need=math.atanh(u)/m   # atanh(t^n)<= need -> t^n <= tanh(need)
            n=math.ceil(math.log(math.tanh(need))/math.log(t))
            print(f"gam={gam} N={N:3d} m={m:7d} u={u:.3f}: n>={n}  (ln m={math.log(m):.2f}, n*ln(1/t)={n*math.log(1/t):.2f})")
