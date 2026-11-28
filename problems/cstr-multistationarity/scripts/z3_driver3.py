"""Resumable parallel driver for z3_unique2.query.
Usage: z3_driver.py <classification.json> <out.json> <per_case_ms> <hard_cap_s> <workers> [--retry-unknown]"""
import json, sys, time, multiprocessing as mp
sys.path.insert(0, "scripts")

def work(args):
    e, ms = args
    import z3_unique3 as Z
    v, ver, m = Z.query(e, ms)
    return str(e["id"]), {"z3": v, "cases": ver, "model": m, "per_case_ms": ms}

if __name__ == "__main__":
    src, dst, ms, cap, nw = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    retry = "--retry-unknown" in sys.argv
    nets = {str(e["id"]): e for e in json.load(open(src)) if e["status"] == "undecided"}
    try: out = json.load(open(dst))
    except FileNotFoundError: out = {}
    todo = [e for i, e in nets.items() if i not in out or (retry and out[i]["z3"] not in ("unique", "multistationary"))]
    print("todo", len(todo), flush=True)
    t0 = time.time()
    with mp.Pool(nw, maxtasksperchild=1) as pool:
        res = {str(e["id"]): pool.apply_async(work, ((e, ms),)) for e in todo}
        for i, r in res.items():
            try:
                k, v = r.get(timeout=max(1, cap))
            except mp.TimeoutError:
                v = {"z3": "timeout", "cases": [], "model": None, "per_case_ms": ms}
            if i not in out or out[i]["z3"] != "unique": out[i] = v
            json.dump(out, open(dst, "w"), indent=1)
            if time.time() - t0 > float(__import__("os").environ.get("BUDGET", "540")): print("time budget reached", flush=True); pool.terminate(); break
    from collections import Counter
    print(len(out), Counter(v["z3"] for v in out.values()), flush=True)
