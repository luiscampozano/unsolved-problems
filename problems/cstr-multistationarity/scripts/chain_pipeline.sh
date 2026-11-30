#!/bin/bash
# For each "<id>" in a list: chain certificate (cert_chain_kk, small leaves), Lean generation with
# per-cell lemmas, split into modules (lean_split) and module-by-module lake build from lean/.
# Usage (from problems/cstr-multistationarity): chain_pipeline.sh <classification> <certs_in.json> <prefix> <pattern-key> <ids...>
# GOOD modules stay in lean/CSTR/<prefix>_<id>*.lean; report lines go to catalog/lean_report_<prefix>.txt
set -u
src=$1; cin=$2; pre=$3; key=$4; shift 4
rep=catalog/lean_report_$pre.txt
for i in "$@"; do
  out=catalog/chain_${pre}_$i.json
  [ -f $out ] || MAXD=${MAXD:-2} timeout ${CHAIN_TMO:-2400} python3 -I scripts/cert_chain_kk.py $src $i "$key" $out ${CHAIN_LEN:-10} >> /tmp/chain_$pre.log 2>&1
  [ -f $out ] || { echo "$i CHAIN-FAIL" >> $rep; continue; }
  python3 -I - "$cin" "$i" "$key" "$out" <<'PY'
import json,sys
c=json.load(open(sys.argv[1])); c[sys.argv[2]][sys.argv[3]]=json.load(open(sys.argv[4])); json.dump({sys.argv[2]:c[sys.argv[2]]},open(f"/tmp/cert_{sys.argv[2]}.json","w"))
PY
  B=${pre}_$i
  python3 -I scripts/lean_certs.py $src /tmp/cert_$i.json /tmp/$B.lean CSTR.$B $i > /dev/null 2>&1 || { echo "$i GEN-FAIL" >> $rep; continue; }
  python3 scripts/lean_split.py /tmp/$B.lean lean/CSTR $B > /dev/null
  ok=1
  for f in $(ls lean/CSTR/${B}_l*.lean 2>/dev/null | sort -V) $(ls lean/CSTR/${B}_c*.lean 2>/dev/null | sort -V) lean/CSTR/$B.lean; do m=$(basename $f .lean)
    (cd lean && timeout 2400 lake build CSTR.$m > /tmp/bn_$m.log 2>&1) || { ok=0; echo "$i BUILD-FAIL $m $(grep -m1 -i error /tmp/bn_$m.log | cut -c1-150)" >> $rep; break; }
  done
  if [ $ok = 1 ]; then
    printf "import CSTR.$B\n#print axioms CSTR.$B.atmostone_$i\n" > /tmp/ax_$B.lean
    ax=$(cd lean && lake env lean /tmp/ax_$B.lean 2>&1 | grep "depends on axioms")
    if echo "$ax" | grep -q "\[propext, Classical.choice, Quot.sound\]"; then echo "$i GOOD $B" >> $rep; else echo "$i AXIOMS-BAD $ax" >> $rep; rm -f lean/CSTR/${B}*.lean; fi
  else rm -f lean/CSTR/${B}*.lean; fi
done
