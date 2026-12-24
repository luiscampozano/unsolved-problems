"""After the audit.  Second count of Table 3 by another route: all 2^26 sets one by one, without Burnside's lemma.  A set is NOT
bistable when it fits in one of the 33 maximal sets (f6_counts.py used the 162 minimal ones instead).  Needs g++.  Run from scripts/."""
import json, os, subprocess, tempfile
CX = {"0": (0, 0), "A": (1, 0), "B": (0, 1), "2A": (2, 0), "A+B": (1, 1), "2B": (0, 2)}
FL = {("0", "A"), ("0", "B"), ("A", "0"), ("B", "0")}
R = sorted((CX[a], CX[b]) for a in CX for b in CX if a != b and (a, b) not in FL); P = {r: i for i, r in enumerate(R)}
s = [P[(a[::-1], b[::-1])] for a, b in R]; mask = lambda rs: sum(1 << P[r] for r in rs); im = lambda m: sum(1 << s[i] for i in range(26) if m >> i & 1)
net = lambda t: [tuple(CX[c.strip()] for c in r.split("->")) for r in t.split(";")]
M = [mask(net(x["network"]) + [r for r in R if r[0] == (0, 0)]) for x in json.load(open("../catalog/maximal.json"))]
A = [mask([(tuple(a), tuple(b)) for a, b in n]) for n in json.load(open("../catalog/atoms16.json"))]
M, A = sorted({*M, *map(im, M)}, key=lambda m: -bin(m).count("1")), sorted({*A, *map(im, A)})
arr = lambda v: "{" + ",".join(map(str, v)) + "}"
src = f"""#include <cstdio>
#include <cstdint>
int main(){{ static const uint32_t M[]={arr(M)},A[]={arr(A)}; static const int s[]={arr(s)}; static uint32_t T[2][8192];
for(int h=0;h<2;h++)for(uint32_t v=0;v<8192;v++)for(int i=0;i<13;i++)if(v>>i&1)T[h][v]|=1u<<s[i+13*h];
long c[27][3]={{}}; for(uint32_t S=0;S<(1u<<26);S++){{ if((T[0][S&8191]|T[1][S>>13])<S)continue; int z=__builtin_popcount(S);
 bool in=false,at=false; for(uint32_t m:M)if(!(S&~m)){{in=true;break;}} for(uint32_t a:A)if((S&a)==a){{at=true;break;}} c[z][0]++; c[z][1]+=at; c[z][2]+=!in; }}
for(auto&r:c)printf("%ld %ld %ld\\n",r[0],r[1],r[2]); }}"""
with tempfile.TemporaryDirectory() as d:
    open(d + "/c.cpp", "w").write(src); subprocess.run(["g++", "-O3", "-o", d + "/c", d + "/c.cpp"], check=True)
    out = [list(map(int, l.split())) for l in subprocess.run([d + "/c"], capture_output=True, text=True, check=True).stdout.splitlines()]
c = json.load(open("../catalog/counts.json")); old = [list(t) for t in zip(c["networks"], c["multistationary"], c["bistable"])]
print("sizes 0 to 26, networks, multistationary, bistable: same as Table 3:", out == old); print("total", *map(sum, zip(*out))); raise SystemExit(out != old)
