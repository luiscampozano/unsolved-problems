#!/bin/bash
# Loop: take networks with complete certificates not yet compiled, generate Lean in batches, compile,
# record results in catalog/lean_done_<tag>.txt. Usage: lean_pipeline.sh <classification.json> <certs.json> <tag> <batch>
SRC=$1; CERTS=$2; TAG=$3; BATCH=${4:-10}
cd /home/claude/unsolved-problems/problems/cstr-multistationarity
DONE=catalog/lean_done_$TAG.txt; touch $DONE
while true; do
  IDS=$(python3 -c "
import json
d=json.load(open('$CERTS')); done=set(open('$DONE').read().split())
todo=[k for k,v in d.items() if v and all(v.values()) and k not in done]
print(' '.join(todo[:$BATCH]))")
  if [ -z "$IDS" ]; then sleep 60; continue; fi
  N=$(ls lean/CSTR/Cert${TAG}_*.lean lean/CSTR/failed_Cert${TAG}_*.lean.txt 2>/dev/null | sed -E "s/.*_([0-9]+)\..*/\1/" | sort -n | tail -1); N=$(( ${N:-0} + 1 ))
  GOOD=""
  for t in $IDS; do
    if python3 -I scripts/lean_certs.py $SRC $CERTS /tmp/one_$TAG.lean X $t > /dev/null 2>/tmp/gen_$TAG.err; then GOOD="$GOOD $t"; else echo "gen failed $t: $(tail -1 /tmp/gen_$TAG.err)"; echo $t >> catalog/lean_genfail_$TAG.txt; echo $t >> $DONE; fi
  done
  IDS=$GOOD
  if [ -z "$IDS" ]; then continue; fi
  python3 -I scripts/lean_certs.py $SRC $CERTS lean/CSTR/Cert${TAG}_$N.lean CSTR.Cert${TAG}_$N $IDS > /dev/null
  (cat lean/CSTR/Field.lean; grep -v '^import' lean/CSTR/Cert${TAG}_$N.lean; for t in $IDS; do echo "#print axioms CSTR.Cert${TAG}_$N.atmostone_$t"; done) > /tmp/p_${TAG}_$N.lean
  S=$(date +%s)
  (cd /home/claude/oma/.oma/formal-conjectures && PATH=$HOME/.elan/bin:$PATH timeout 5400 lake env lean /tmp/p_${TAG}_$N.lean > /tmp/p_${TAG}_$N.out 2>&1)
  OK=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" /tmp/p_${TAG}_$N.out); ERR=$(grep -c "error" /tmp/p_${TAG}_$N.out)
  echo "file $N ids [$IDS] ok=$OK errors=$ERR $(( $(date +%s)-S ))s"
  if [ "$ERR" = "0" ]; then echo $IDS >> $DONE; else echo $IDS >> catalog/lean_fail_$TAG.txt; echo $IDS >> $DONE; mv lean/CSTR/Cert${TAG}_$N.lean lean/CSTR/failed_Cert${TAG}_$N.lean.txt; fi
done
