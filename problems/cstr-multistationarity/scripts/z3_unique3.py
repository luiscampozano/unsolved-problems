"""Sharper Z3 encoding: eliminate inflows u and outflows d exactly.

With the first steady state at x = (1,...,1) (species scaling), f(x) = 0 gives u_i = d_i - (S k)_i,
and f(y) - f(x) = 0 gives d_i (y_i - 1) = N_i(y, k) := sum_rho S_{i rho} k_rho (y^{a_rho} - 1).
For each species, by the sign of y_i - 1:
- y_i != 1: d_i = N_i / (y_i - 1); need d_i > 0 and u_i > 0, i.e. N_i (y_i-1) > 0 and
  (N_i - (S k)_i (y_i - 1)) (y_i - 1) > 0;
- y_i = 1: need N_i = 0 (d_i can then be taken large, so d_i > 0 and u_i > 0 hold).
Time scaling: k_0 = 1. Sign patterns up to the symmetry p -> -p (swap the two steady states and rescale) are checked; 'unsat' for all means at
most one positive steady state for all positive parameters."""
import itertools, sys
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import classify as C

def query(net, timeout_ms=60000):
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True); K = sp.symbols(f"k0:{len(R)}", positive=True)
    env = {str(s): z3.Real(str(s)) for s in list(Y) + list(K)}
    Z = lambda e: eval(str(sp.expand(e)).replace("^", "**"), {}, env)
    N, Sk = [], []
    for i in range(n):
        Ni = 0; Si = 0
        for r, (a, b) in enumerate(R):
            ca, cb = C.counts(a, n), C.counts(b, n)
            s = cb[i] - ca[i]
            if s:
                Ni += s * K[r] * (sp.Mul(*[Y[j] ** ca[j] for j in range(n)]) - 1)
                Si += s * K[r]
        N.append(Ni); Sk.append(Si)
    base = [env[str(s)] > 0 for s in list(Y) + list(K)] + [env["k0"] == 1]
    verdicts = []
    for pat in itertools.product((-1, 0, 1), repeat=n):
        if all(p == 0 for p in pat): continue
        # swapping the two steady states and rescaling maps pattern p to -p: keep one of each pair
        if next(p for p in pat if p != 0) > 0: continue
        cons = []
        for i, p in enumerate(pat):
            yi = env[f"y{i}"]
            if p == 0:
                cons += [yi == 1, Z(N[i]) == 0]
            else:
                cons += [yi < 1] if p < 0 else [yi > 1]
                cons += [Z(N[i] * (Y[i] - 1)) > 0, Z((N[i] - Sk[i] * (Y[i] - 1)) * (Y[i] - 1)) > 0]
        s = z3.SolverFor("QF_NRA"); s.set("timeout", timeout_ms); s.add(*base, *cons)
        r = s.check(); verdicts.append(str(r))
        if r == z3.sat:
            m = s.model()
            return "multistationary", verdicts, {str(v): str(m[v]) for v in m}
    return ("unique" if all(v == "unsat" for v in verdicts) else "unknown"), verdicts, None
