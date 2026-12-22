"""F1: finish lean/CSTR/Coverage.lean (masks of the 13 minimal networks), and write lean/CSTR/All.lean: the witnesses
of W*.lean collected by mask, and the coverage theorem.  Reorders nothing by hand: every list is recomputed in Lean."""
import glob, json, re, sys
sys.path.insert(0, "scripts")
from f1_witnesses import minimal13
from f0_classify import canon, show, tup
from f0_maximal import SW
RX = sorted({tuple(sorted(p)) for p in __import__("itertools").combinations([(), (0,), (1,), (0, 0), (0, 1), (1, 1)], 2)} - {((), (0,)), ((), (1,))})
assert len(RX) == 13
mask = lambda rs: sum(1 << RX.index(tuple(r)) for r in rs)
swp = lambda r: tuple(sorted(SW(r)))

if __name__ == "__main__":
    M = sorted(minimal13(), key=lambda m: (len(m), mask(m)))
    s = "/-- The 13 minimal multistationary reversible networks (9 with two reactions, 4 with three):\n" + "\n".join(f"* `{mask(m)}`: {show(m)}" for m in M) + " -/\n"
    s += f"def minimal13 : List ℕ := {[mask(m) for m in M]}\n\n"
    s += f"/-- `swIdx` as a table. -/\ndef swTab : List ℕ := {[RX.index(swp(r)) for r in RX]}\n\ntheorem swTab_eq : swTab = (List.range 13).map swIdx := by decide +kernel\n"
    f = "lean/CSTR/Coverage.lean"; t = open(f).read()
    head = t.split("@@MIN@@")[0] if "@@MIN@@" in t else t.split("/-- The 13 minimal")[0]
    head = head.replace("2 ^ swIdx i).sum", "2 ^ swTab.getD i 0).sum")
    s, b = s.split("/-- `swIdx` as a table")
    if "swTab : " not in head:   # table before swMask
        head = head.replace("/-- The mask of the network with", "/-- `swIdx` as a table" + b + "\n/-- The mask of the network with")
    sw26 = [mask(m) for m in M] + [mask([swp(r) for r in m]) for m in M]
    tail = s + f"""/-- The 13 masks and those obtained by exchanging `A` and `B`. -/
def minimalAll : List ℕ := {sw26}

theorem minimalAll_eq : minimalAll = minimal13 ++ minimal13.map swMask := by decide +kernel

/-- `s` contains one of the 13 minimal networks, up to exchanging `A` and `B`. -/
def hasMin (s : ℕ) : Bool := minimalAll.any fun m => sub m s

/-- Representative of a network up to exchanging `A` and `B`: of `s` and `swMask s`, the one that contains the first
reaction in which they differ. -/
def rep (s : ℕ) : ℕ := if Nat.ble (rev (swMask s)) (rev s) then s else swMask s

/-- The representatives with `r` reactions that contain a minimal network. -/
def reps (r : ℕ) : List ℕ := (List.range 8192).filter fun s => Nat.beq (size s) r && hasMin s && Nat.beq (rep s) s

/-- The representatives with `r` reactions that use both species (multistationary or not). -/
def nets (r : ℕ) : List ℕ := (List.range 8192).filter fun s =>
  Nat.beq (size s) r && Nat.beq (rep s) s && (netOf s).any (fun p => p.1.getD 0 0 != 0) && (netOf s).any (fun p => p.1.getD 1 0 != 0)

end CSTR.Coverage
"""
    open(f, "w").write(head + tail)
    mk = {}
    for e in json.load(open("catalog/f1_witnesses.json")):
        if e["kind"] == "rev": mk[f"net_{e['r']}_{e['id']}"] = mask(tup(e))
    mods = {}
    for g in glob.glob("lean/CSTR/W[0-9]*.lean"): mods[g.split("/")[-1][:-5]] = re.findall(r"^theorem (net_\S+)", open(g).read(), re.M)
    key = lambda m: tuple(map(int, m[1:].split("_")))
    TOT = [0, 6, 42, 151, 370, 661, 878, 878, 661, 370, 151, 43, 8, 1]
    tot = {}
    for r in range(2, 14):
        parts = []; ws = sorted((m for m in mods if key(m)[0] == r), key=key)
        o = ["import CSTR.Coverage", *[f"import CSTR.{m}" for m in ws], "", "/-!", f"# Two species, {r} reversible reactions: the list of witnesses is complete", "",
             f"`all{r}_j` collects the witness theorems of `W{r}_j`; `reps{r}` says that no network is missing.", "-/", "", "namespace CSTR.Coverage", ""]
        for m in sorted((m for m in mods if key(m)[0] == r), key=key):
            ns = mods[m]; ms = [mk[n] for n in ns]; assert ms == sorted(ms); parts.append(f"l{m[1:]}")
            o += [f"def l{m[1:]} : List ℕ := {ms}", "", f"theorem all{m[1:]} : ∀ s ∈ l{m[1:]}, NondegMultistationary 2 (netOf s) := by", f"  unfold l{m[1:]}",
                  "  simp only [List.forall_mem_cons]", "  exact ⟨" + ", ".join(f"{m}.{n}" for n in ns) + ", fun _ h => absurd h List.not_mem_nil⟩", ""]
            tot[r] = tot.get(r, 0) + len(ns)
        o += [f"theorem reps{r} : reps {r} = {' ++ '.join(parts)} := by\n  decide +kernel", ""]
        o += [f"theorem ms{r} : ∀ s ∈ reps {r}, NondegMultistationary 2 (netOf s) := by", f"  rw [reps{r}]",
              ("  simp only [List.mem_append]\n" if len(parts) > 1 else "") + "  intro s h",
              ("  rcases h with " + ("(" * (len(parts) - 2)) + "h | h" + ") | h" * (len(parts) - 2) + "\n" if len(parts) > 1 else "") +
              "\n".join(f"  {'· ' if len(parts) > 1 else ''}exact all{p[1:]} s h" for p in parts), "",
              f"/-- {tot[r]} networks up to exchanging `A` and `B`. -/", f"theorem count{r} : (reps {r}).length = {tot[r]} := by rw [reps{r}]; decide +kernel", "",
              f"/-- There are {TOT[r]} networks on exactly two species with {r} reversible reactions. -/", f"theorem total{r} : (nets {r}).length = {TOT[r]} := by decide +kernel", "", "end CSTR.Coverage", ""]
        open(f"lean/CSTR/Size{r}.lean", "w").write("\n".join(o))
    o = [*[f"import CSTR.Size{r}" for r in range(2, 14)], "", "/-!", "# Every reversible network on two species that contains a minimal one is multistationary", "-/", "", "namespace CSTR.Coverage", ""]
    o += [
          "theorem rep_mem : ∀ s < 8192, hasMin s = true → 2 ≤ size s ∧ size s ≤ 13 ∧ rep s ∈ reps (size s) := by",
          "  have h : ∀ a < 128, ∀ b < 64, let s := 64 * a + b; hasMin s = true → 2 ≤ size s ∧ size s ≤ 13 ∧",
          "      rep s < 8192 ∧ size (rep s) = size s ∧ hasMin (rep s) = true ∧ rep (rep s) = rep s := by decide +kernel",
          "  intro s hs hm", "  have e : 64 * (s / 64) + s % 64 = s := Nat.div_add_mod s 64",
          "  have := h (s / 64) (by omega) (s % 64) (by omega)", "  simp only [e] at this", "  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this hm",
          "  refine ⟨h1, h2, ?_⟩", "  simp [reps, List.mem_filter, h3, h4, h5, h6]", "",
          "/-- **F1.** Every one of the 8192 sets of reversible reactions that contains one of the 13 minimal networks is, up to",
          "exchanging `A` and `B`, nondegenerately multistationary. -/",
          "theorem multistationary_of_hasMin (s : ℕ) (hs : s < 8192) (hm : hasMin s = true) :", "    NondegMultistationary 2 (netOf (rep s)) := by",
          "  obtain ⟨h1, h2, h3⟩ := rep_mem s hs hm", "  generalize size s = r at h1 h2 h3", "  have : " + " ∨ ".join(f"r = {r}" for r in range(2, 14)) + " := by omega", "  rcases this with " + " | ".join(["rfl"] * 12), *[f"  · exact ms{r} _ h3" for r in range(2, 14)], "", "end CSTR.Coverage", ""]
    open("lean/CSTR/All.lean", "w").write("\n".join(o))
    open("lean/CSTR.lean", "w").write("import CSTR.Nondeg\nimport CSTR.AtomsDir\nimport CSTR.Witnesses\nimport CSTR.Coverage\nimport CSTR.All\nimport CSTR.Unique8\nimport CSTR.Unique4\nimport CSTR.AllSizes\nimport CSTR.OneSpecies\nimport CSTR.Inherit\nimport CSTR.DirFamilies\nimport CSTR.DirTables\nimport CSTR.DirCover\nimport CSTR.DirWitnesses\nimport CSTR.DirAll\nimport CSTR.Jacobian\nimport CSTR.SizeTable\n")
    print("masks", len(mk), tot)
