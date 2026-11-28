"""For a hard sign case: the conditions on k for fixed y are C(y) k > 0, k > 0 (rows below).
By Motzkin's transposition theorem they are infeasible iff some mu >= 0, mu != 0 has mu^T C(y) <= 0.
Rows, for each species i with sign p_i = sign(y_i - 1):
  p_i * N_i > 0                       with N_i = sum_r S_ir k_r (y^a_r - 1)
  p_i * (N_i - (S k)_i (y_i - 1)) > 0  i.e. p_i * sum_r S_ir k_r (y^a_r - y_i) > 0."""
import json, sys, collections
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns

def Cmat(net, pat, y):
    n = net["n"]; R = C.directed(net)
    rows, names = [], []
    for i, p in enumerate(pat):
        S = [C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R]
        mono = [np.prod([y[j] ** C.counts(a, n)[j] for j in range(n)]) for a, b in R]
        rows.append([p * S[r] * (mono[r] - 1) for r in range(len(R))]); names.append(f"N{i}")
        rows.append([p * S[r] * (mono[r] - y[i]) for r in range(len(R))]); names.append(f"U{i}")
    return np.array(rows), names

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    z = json.load(open("catalog/z3_r3_n3.json"))
    rng = np.random.default_rng(0)
    for i in sys.argv[1:]:
        net = nets[i]
        hard = [p for p, v in zip(patterns(3), z[i]["cases"]) if v != "unsat"]
        for pat in hard:
            supp = collections.Counter(); infeas = 0; N = 400
            for _ in range(N):
                y = [float(np.exp(-rng.uniform(0, 6))) if s < 0 else float(np.exp(rng.uniform(0, 6))) for s in pat]
                A, names = Cmat(net, pat, y)
                m = A.shape[0]
                # mu >= 0, sum mu = 1, A^T mu <= 0 ; minimize number of nonzeros approx via LP vertex
                res = linprog(np.zeros(m), A_ub=A.T, b_ub=np.zeros(A.shape[1]), A_eq=np.ones((1, m)), b_eq=[1], bounds=[(0, None)] * m, method="highs")
                if res.status == 0:
                    infeas += 1; supp[tuple(names[j] for j in range(m) if res.x[j] > 1e-9)] += 1
            print(i, pat, f"certificate found at {infeas}/{N} points; supports:", supp.most_common(6), flush=True)
