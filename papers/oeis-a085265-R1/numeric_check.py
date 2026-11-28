# Checks: every n in [2, N] except 13 is s + k^2 with s squarefree, s >= 1, k >= 1.
# Reports the largest minimal k and where it occurs. Not a formal proof.
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
sf = bytearray([1]) * (N + 1)
sf[0] = 0
p = 2
while p * p <= N:
    for m in range(p * p, N + 1, p * p):
        sf[m] = 0
    p += 1
missing, worst, worst_n = [], 0, None
for n in range(1, N + 1):
    k = 1
    while k * k < n and not sf[n - k * k]:
        k += 1
    if k * k >= n:
        missing.append(n)
    elif k > worst:
        worst, worst_n = k, n
print("N =", N, "missing =", missing, "max minimal k =", worst, "at n =", worst_n)
