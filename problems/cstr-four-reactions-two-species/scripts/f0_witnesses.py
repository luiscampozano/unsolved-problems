"""F0: own exact nondegenerate witness for each of the 294 inherited networks. Output: catalog/f0_witnesses.json"""
import json, random, sys
from multiprocessing import Pool
sys.path.insert(0, "scripts")
import classify as C, numpy as np
R0 = C.rand_pt
import retry_undecided, detsign_search as D
R1 = C.rand_pt
def work(e):
    for tag, f, tries in (("small", R0, 400), ("wide", R1, 1500)):
        C.rand_pt = f; w = C.find_witness(e, random.Random(e["id"]), tries=tries)
        if w: return e["id"], {**w, "method": tag}
    return e["id"], D.search(e, np.random.default_rng(e["id"]), 40000)[0]
if __name__ == "__main__":
    es = [e for e in json.load(open("catalog/f0_classification.json")) if e["class"] == "inherited"]
    with Pool(4) as p: out = dict(p.imap_unordered(work, es))
    json.dump(dict(sorted(out.items())), open("catalog/f0_witnesses.json", "w"), indent=1)
    miss = [i for i, w in out.items() if not w]
    from collections import Counter
    print("witnesses", len(out) - len(miss), "of", len(es), "missing", miss, Counter(w["method"] for w in out.values() if w))
