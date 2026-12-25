#!/usr/bin/env python3
"""Adversarial test suite for scripts/verifica_conos.py.
Checks whether verifica_conos.py can accept fake, empty, or corrupted certificates,
or silently skip required cases.
"""
import copy
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAT = os.path.join(ROOT, "catalog")
VERIF = os.path.join(ROOT, "scripts", "verifica_conos.py")


def run_verif(jsonl_path, redes_path):
    p = subprocess.run(
        [sys.executable, VERIF, "1", jsonl_path, redes_path],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    return p.returncode, (p.stdout + p.stderr).strip().splitlines()[-3:]


def main():
    # Take one real entry from conos3.jsonl (first line)
    lines = open(os.path.join(CAT, "conos3.jsonl")).readlines()
    cid, ce = json.loads(lines[0])
    redes3 = json.load(open(os.path.join(CAT, "redes3.json")))
    print(f"Base entry from conos3.jsonl: id={cid}, {redes3[cid-1]['red']}, entries={len(ce)}")

    with tempfile.TemporaryDirectory() as td:
        def test(name, data_lines):
            fp = os.path.join(td, "t.jsonl")
            with open(fp, "w") as f:
                for obj in data_lines:
                    f.write(json.dumps(obj) + "\n")
            rc, tail = run_verif(fp, os.path.join(CAT, "redes3.json"))
            print(f"  [{name:35s}] rc={rc} | {' // '.join(tail)}")
            return rc

        # 1. Valid baseline
        test("baseline_valid", [[cid, ce]])

        # 2. Empty JSONL file (0 certificates!)
        test("empty_jsonl", [])

        # 3. Duplicate valid entry
        test("duplicate_id", [[cid, ce], [cid, ce]])

        # 4. Drop one cone entry
        test("missing_one_cone", [[cid, ce[:-1]]])

        # 5. Drop one leaf from a multi-leaf tree
        ce5 = copy.deepcopy(ce)
        dropped = False
        for item in ce5:
            if len(item[2]) > 1:
                item[2].pop()
                dropped = True
                break
        if dropped:
            test("dropped_branch_leaf", [[cid, ce5]])
        else:
            print("  [dropped_branch_leaf                ] skipped (no multi-leaf cone in entry 0)")

        # 6. Inject a fake leaf with sign q=0 (not in {1,-1}) in cubre()
        ce6 = copy.deepcopy(ce)
        ce6[0][2][0][2] = [[[[0, 0, 0], 1], 0]]
        ce6[0][2].append(["inf", [0, 1, 2, 3], [[[[0, 0, 0], 1], 0]], []])
        # Actually keep all real leaves and add a bogus leaf with q=0 at root
        ce6b = copy.deepcopy(ce)
        f_first = ce6b[0][2][0][2][0][0] if ce6b[0][2][0][2] else [[[0, 0, 0], 1]]
        ce6b[0][2].append(["bogus", [0, 1, 2, 3], [[f_first, 0]], []])
        test("bogus_leaf_q0_in_cubre", [[cid, ce6b]])

        # 7. Corrupt a leaf label "ok" -> "inf"
        ce7 = copy.deepcopy(ce)
        ce7[0][2][0][0] = "inf" if ce7[0][2][0][0] == "ok" else "ok"
        test("flip_ok_inf", [[cid, ce7]])

        # 8. Replace a planar network (id=35, has 1 inert species, actually BISTABLE!) with empty certs
        # Wait: id=35 is planar? Let's find a bistable planar network from planas3.json!
        pl = json.load(open(os.path.join(CAT, "planas3.json")))
        bist_pl_id = next(int(k) for k, v in pl.items() if v == "biestable")
        print(f"Testing bistable planar network id={bist_pl_id} ({redes3[bist_pl_id-1]['red']}) with EMPTY cert list:")
        test("bistable_planar_empty_certs", [[bist_pl_id, []]])

        # 9. Test a non-bistable network whose boundary face (l_e=1) IS feasible, check if conos3 has any face cert
        # (Already verified by design: conos3 only checks k in range(20), never face strata!)

        # 10. Check fake reaction index in deduce? Check empty M_t and f=1, q=1
        # Not trivially possible if real tree must be checked; instead test replacing leaf hypothesis with tautology
        # Wait: test a duplicated leaf in cubre()!
        ce10 = copy.deepcopy(ce)
        # pick a cone with >= 2 leaves
        for item in ce10:
            if len(item[2]) >= 2:
                item[2].append(copy.deepcopy(item[2][0]))
                break
        test("duplicate_leaf", [[cid, ce10]])


if __name__ == "__main__":
    main()
