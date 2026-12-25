import CSTR3.CaseTree

/-!
# The checker of a file of certificates (`C00_00.lean`, …)

`chkCh R s nn G nets`: `R` are the rays of the open cone, `s` the signs of `l_i - 1`, `nn` the packing size, `G` the factors that are positive in the
whole cone, `nets` the networks with their trees of cases.  Its correctness is `not_bad_of_chk` (`Bad.lean`).
-/

namespace CSTR3.KB

/-- A network of the checker: list of reactions and tree of cases. -/
structure NetD where
  rl : List ℕ
  T : Tr

def rs (rl : List ℕ) (a : ℕ) : Rx := rxi (rl.getD a 0)
def sgn (s : List ℤ) (i : ℕ) : ℤ := s.getD i 1

def sgOK (R s : List ℤ) : Bool := (List.range 3).all fun i =>
  (decide (sgn s i = 1) && ((List.range 3).all fun h => decide (0 ≤ rg R h i)) && (List.range 3).any fun h => decide (0 < rg R h i)) ||
  (decide (sgn s i = -1) && ((List.range 3).all fun h => decide (rg R h i ≤ 0)) && (List.range 3).any fun h => decide (rg R h i < 0))

def chkNet (R s : List ℤ) (nn gl : ℕ) (gT : ℕ → P3) (x : NetD) : Bool :=
  decide x.rl.Nodup && (x.rl.all fun i => Nat.blt i 84) && fN x.rl.length fun n =>
  wT (fun y => hP nn (rs x.rl) (sgn s) n (y / n) (y % n)) (fun hT =>
    wT (fun y => jP nn (rs x.rl) (y / n / 9) (y / n / 3 % 3) (y / n % 3) (y % n)) (fun jT =>
      chkTr R nn n gl (sgn s 0 * sgn s 1 * sgn s 2) hT jT gT x.T []) (18 * n) []) ((n + 6) * n) []

def chkCh (R s : List ℤ) (nn : ℕ) (G : List ℕ) (nets : List NetD) : Bool :=
  sgOK R s && (G.all fun f => dirOK R (dc f)) &&
    wT (fun i => lP nn nn (dc (G.getD i 0))) (fun gT => nets.all (chkNet R s nn G.length gT)) G.length []

/-- Bit mask of a list of reactions. -/
def netM (rl : List ℕ) : ℕ := rl.foldr (fun r m => m ||| 2 ^ r) 0

end CSTR3.KB
