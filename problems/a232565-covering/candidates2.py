"""Moduli for the Actions shards: L = 384 * k * 2^a with k odd and 13-smooth, L <= LMAX."""
import sys
from sympy import primefactors
LMAX, shards, shard = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
Ls = sorted({384 * k * 2**a for k in range(1, LMAX // 384 + 1, 2) for a in range(3)
             if (k == 1 or max(primefactors(k)) <= 13) and 384 * k * 2**a <= LMAX})
print(' '.join(str(L) for i, L in enumerate(Ls) if i % shards == shard))
