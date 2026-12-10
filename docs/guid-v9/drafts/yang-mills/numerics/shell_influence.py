"""[numerics, not proof] Influence of ONE frozen boundary link on gauge-invariant interior observables of a 4D box, vs distance.

Box with sites 0..ell in each direction (open, no periodic wrap). Links lying in a face are frozen (calm = identity), all other
links are dynamic (heat bath, SU(2) Kennedy-Pendleton, or compact U(1) von Mises). Base run: calm boundary. Perturbed run: one face link
y (direction 1 at the face x0=0, transverse centre) multiplied by the centre element -1 (SU(2)) / shifted by pi (U(1)).
Observables: plaquettes f_p = (1/2) tr U_p (SU(2)); cos and sin of theta_p (U(1)). Shift D(d) = <f>_pert - <f>_base, binned by the
sup-distance d of the plaquette's base site from y's site.
Lower bound on the shell constant: F = sum_p sign(D_p) f_p has per-link oscillation <= 6 plaquettes * 2 = 12, so
  C >= S/12,   S = sum_p |D_p|     (only plaquettes; Wilson lines from the boundary would give more).
Usage: shell_influence.py GROUP BETA ELL NSWEEPS SEED PERT(0/1) OUT.json
"""
import sys, json, time
import numpy as np

# ---------------- quaternion helpers (comps on axis 0) ----------------
def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return np.stack([a0*b0 - a1*b1 - a2*b2 - a3*b3,
                     a0*b1 + a1*b0 + a2*b3 - a3*b2,
                     a0*b2 - a1*b3 + a2*b0 + a3*b1,
                     a0*b3 + a1*b2 - a2*b1 + a3*b0])
def qconj(a): return np.stack([a[0], -a[1], -a[2], -a[3]])

def make_masks(n):
    """dyn[mu] boolean (n,n,n,n): link (s,mu) dynamic iff s_mu in 0..n-2 and s_nu in 1..n-2 for nu != mu."""
    idx = np.indices((n,)*4)
    dyn = []
    for mu in range(4):
        m = (idx[mu] <= n-2)
        for nu in range(4):
            if nu != mu: m &= (idx[nu] >= 1) & (idx[nu] <= n-2)
        dyn.append(m)
    par = [((sum(idx[nu] for nu in range(4) if nu != mu)) % 2) for mu in range(4)]
    return idx, dyn, par

def sh(x, mu, s):  # value at s + s*e_mu (roll; garbage at edges, masked out)
    return np.roll(x, -s, axis=mu+1 if x.ndim == 5 else mu)

class Box:
    def __init__(self, group, beta, ell, seed):
        self.g, self.beta, self.ell, self.n = group, beta, ell, ell+1
        self.rng = np.random.default_rng(seed)
        self.idx, self.dyn, self.par = make_masks(self.n)
        n = self.n
        if group == 'su2':
            self.U = np.zeros((4, 4, n, n, n, n)); self.U[:, 0] = 1.0
        else:
            self.U = np.zeros((4, n, n, n, n))   # angles
    # ---- SU(2) ----
    def staple_su2(self, mu):
        U = self.U; S = 0
        Um = U[mu]
        for nu in range(4):
            if nu == mu: continue
            Unu = U[nu]
            # shifts act on spatial axes 1..4 of a (4,n,n,n,n) quaternion array
            f1 = np.roll(Unu, -1, axis=mu+1)                 # U_nu(s+mu)
            f2 = qconj(np.roll(Um, -1, axis=nu+1))           # U_mu(s+nu)^
            f3 = qconj(Unu)
            fwd = qmul(qmul(f1, f2), f3)
            b1 = qconj(np.roll(np.roll(Unu, -1, axis=mu+1), 1, axis=nu+1))   # U_nu(s+mu-nu)^
            b2 = qconj(np.roll(Um, 1, axis=nu+1))                            # U_mu(s-nu)^
            b3 = np.roll(Unu, 1, axis=nu+1)                                  # U_nu(s-nu)
            bwd = qmul(qmul(b1, b2), b3)
            S = S + fwd + bwd
        return S
    def kp(self, alpha):
        a0 = np.empty_like(alpha); todo = np.ones(alpha.shape, bool)
        while todo.any():
            m = todo.sum()
            r = self.rng.random((4, m)); al = alpha[todo]
            x = -(np.log(r[0]) + np.cos(2*np.pi*r[1])**2*np.log(r[2]))/al
            ok = r[3]**2 <= 1 - x/2
            sel = np.flatnonzero(todo)[ok]
            a0[sel] = 1 - x[ok]; todo[sel] = False
        return a0
    def sweep_su2(self):
        for mu in range(4):
            for p in (0, 1):
                mask = self.dyn[mu] & (self.par[mu] == p)
                S = self.staple_su2(mu)
                W = qconj(S)[:, mask]            # (4,m)
                k = np.sqrt((W**2).sum(0)); What = W/k
                a0 = self.kp(self.beta*k)
                r = np.sqrt(np.maximum(1 - a0**2, 0))
                v = self.rng.normal(size=(3, k.size)); v /= np.linalg.norm(v, axis=0)
                X = np.vstack([a0, r*v[0], r*v[1], r*v[2]])
                self.U[mu][:, mask] = qmul(X, What)
    def or_su2(self):
        for mu in range(4):
            for p in (0, 1):
                mask = self.dyn[mu] & (self.par[mu] == p)
                S = self.staple_su2(mu); W = qconj(S)[:, mask]
                k = np.sqrt((W**2).sum(0)); What = W/k
                Uo = self.U[mu][:, mask]
                # reflection: U' = What U^ What  (keeps U.W)
                self.U[mu][:, mask] = qmul(qmul(What, qconj(Uo)), What)
    def plaq_su2(self):
        """dict mu<nu -> array of (1/2)tr U_p at base site s (valid where s_mu,s_nu <= n-2)"""
        out = {}
        U = self.U
        for mu in range(4):
            for nu in range(mu+1, 4):
                p = qmul(qmul(U[mu], np.roll(U[nu], -1, axis=mu+1)), qmul(qconj(np.roll(U[mu], -1, axis=nu+1)), qconj(U[nu])))
                out[(mu, nu)] = p[0]
        return out
    # ---- U(1) ----
    def sweep_u1(self):
        U = self.U
        for mu in range(4):
            for p in (0, 1):
                mask = self.dyn[mu] & (self.par[mu] == p)
                # staple: sum over nu of exp(i*(phase)) ; weight exp(beta cos(theta_mu + phase_p)) summed over plaquettes
                z = 0
                for nu in range(4):
                    if nu == mu: continue
                    fwd = np.roll(U[nu], -1, axis=mu) - np.roll(U[mu], -1, axis=nu) - U[nu]
                    bwd = -np.roll(np.roll(U[nu], -1, axis=mu), 1, axis=nu) - np.roll(U[mu], 1, axis=nu) + np.roll(U[nu], 1, axis=nu)
                    z = z + np.exp(1j*fwd) + np.exp(1j*bwd)
                z = z[mask]
                kappa = self.beta*np.abs(z); phi = np.angle(z)
                # density exp(kappa cos(theta + phi)) -> theta = -phi + vonmises(0,kappa)
                th = -phi + self.rng.vonmises(0.0, kappa)
                U[mu][mask] = th
    def or_u1(self):
        U = self.U
        for mu in range(4):
            for p in (0, 1):
                mask = self.dyn[mu] & (self.par[mu] == p)
                z = 0
                for nu in range(4):
                    if nu == mu: continue
                    fwd = np.roll(U[nu], -1, axis=mu) - np.roll(U[mu], -1, axis=nu) - U[nu]
                    bwd = -np.roll(np.roll(U[nu], -1, axis=mu), 1, axis=nu) - np.roll(U[mu], 1, axis=nu) + np.roll(U[nu], 1, axis=nu)
                    z = z + np.exp(1j*fwd) + np.exp(1j*bwd)
                phi = np.angle(z[mask])
                U[mu][mask] = -2*phi - U[mu][mask]
    def plaq_u1(self):
        out = {}; U = self.U
        for mu in range(4):
            for nu in range(mu+1, 4):
                out[(mu, nu)] = U[mu] + np.roll(U[nu], -1, axis=mu) - np.roll(U[mu], -1, axis=nu) - U[nu]
        return out

def main():
    group, beta, ell, nsw, seed, pert, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
    B = Box(group, beta, ell, seed); n = B.n
    y = (0, ell//2, ell//2, ell//2); ymu = 1
    assert not B.dyn[ymu][y]
    if pert:
        if group == 'su2': B.U[ymu][:, y[0], y[1], y[2], y[3]] = np.array([-1.0, 0, 0, 0])
        else: B.U[ymu][y] = np.pi
    sweep = B.sweep_su2 if group == 'su2' else B.sweep_u1
    orr = B.or_su2 if group == 'su2' else B.or_u1
    therm = max(200, nsw//10); every = 2
    # valid plaquette base sites & distance from y
    idx = B.idx
    dist = np.max(np.abs(np.stack([idx[i] - y[i] for i in range(4)])), axis=0)
    dmax = dist.max()
    # plaquettes entirely inside the box and not entirely frozen (touch some dynamic link): approximate by all with base in range;
    # frozen-only plaquettes have zero shift trivially except those containing y, which are included (they are fixed numbers).
    frozen_only = {}
    for mu in range(4):
        for nu in range(mu+1, 4):
            dyn_any = (B.dyn[mu] | np.roll(B.dyn[nu], -1, axis=mu) | np.roll(B.dyn[mu], -1, axis=nu) | B.dyn[nu])
            frozen_only[(mu, nu)] = ~dyn_any
    obs_names = ['plaq'] if group == 'su2' else ['cos', 'sin']
    acc = {o: np.zeros(dmax+1) for o in obs_names}; cnt = np.zeros(dmax+1); nm = 0
    blocks = {o: [] for o in obs_names}; cur = {o: np.zeros(dmax+1) for o in obs_names}; bl = 0
    t0 = time.time()
    for it in range(therm + nsw):
        sweep(); orr(); orr()
        if it >= therm and (it - therm) % every == 0:
            P = B.plaq_su2() if group == 'su2' else B.plaq_u1()
            vals = {o: np.zeros(dmax+1) for o in obs_names}; c = np.zeros(dmax+1)
            for (mu, nu), arr in P.items():
                valid = (idx[mu] <= n-2) & (idx[nu] <= n-2) & ~frozen_only[(mu, nu)]
                # plaquettes whose four links are all frozen are excluded (constants of the boundary, not part of the box law)
                d = dist[valid]
                if group == 'su2': fs = {'plaq': arr[valid]}
                else: fs = {'cos': np.cos(arr[valid]), 'sin': np.sin(arr[valid])}
                for o in obs_names: vals[o] += np.bincount(d, weights=fs[o], minlength=dmax+1)
                c += np.bincount(d, minlength=dmax+1)
            cnt = c; nm += 1
            for o in obs_names:
                r_ = np.where(c > 0, vals[o]/np.maximum(c, 1), 0.0)
                acc[o] += r_; cur[o] += r_
            bl += 1
            if bl == 50:
                for o in obs_names: blocks[o].append((cur[o]/bl).tolist()); cur[o] = np.zeros(dmax+1)
                bl = 0
    res = {'group': group, 'beta': beta, 'ell': ell, 'nsweeps': nsw, 'seed': seed, 'pert': pert, 'nmeas': nm, 'count': cnt.tolist(),
           'mean': {o: (acc[o]/nm).tolist() for o in obs_names}, 'blocks': blocks, 'secs': time.time()-t0}
    json.dump(res, open(out, 'w'))
    print('done', out, 'secs', round(time.time()-t0, 1))
main()
