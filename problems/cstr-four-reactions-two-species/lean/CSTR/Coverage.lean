import CSTR.Nondeg

/-!
# The networks on two species as bit masks

A set of reversible reactions on `A, B` is a mask `s < 2 ^ 13`: bit `i` says that reaction `i` of `pairs` is
present.  Complexes are `[number of A, number of B]`, and `pairs` lists the 13 reversible reactions between two
different complexes with at most two molecules that are not flow reactions (`0 ⇄ A`, `0 ⇄ B`).
-/

namespace CSTR.Coverage

/-- The six complexes `0, A, 2A, A + B, B, 2B`. -/
def complexes : List (List ℕ) := [[0, 0], [1, 0], [2, 0], [1, 1], [0, 1], [0, 2]]

/-- The 13 reversible non-flow reactions. -/
def pairs : List (List ℕ × List ℕ) :=
  [([0, 0], [2, 0]), ([0, 0], [1, 1]), ([0, 0], [0, 2]),
   ([1, 0], [2, 0]), ([1, 0], [1, 1]), ([1, 0], [0, 1]), ([1, 0], [0, 2]),
   ([2, 0], [1, 1]), ([2, 0], [0, 1]), ([2, 0], [0, 2]),
   ([1, 1], [0, 1]), ([1, 1], [0, 2]), ([0, 1], [0, 2])]

/-- Flow reaction `0 ⇄ A` or `0 ⇄ B`. -/
def isFlow (p : List ℕ × List ℕ) : Bool := p.1 == [0, 0] && p.2.sum == 1

/-- `pairs` is exactly the list of pairs `(y, y')`, `y` before `y'` in `complexes`, that are not flow reactions. -/
theorem pairs_complete : pairs =
    ((List.range 6).flatMap fun i => ((List.range 6).filter (i < ·)).map fun j =>
      (complexes.getD i [], complexes.getD j [])).filter fun p => !isFlow p := by decide +kernel

/-- The network of a mask: both directions of every reaction present. -/
def netOf (s : ℕ) : List (List ℕ × List ℕ) :=
  (pairs.zipIdx.filter fun p => s.testBit p.2).flatMap fun p => [(p.1.1, p.1.2), (p.1.2, p.1.1)]

/-- Exchange of `A` and `B` in a complex. -/
def sw (y : List ℕ) : List ℕ := y.reverse

/-- Position in `pairs` of reaction `i` after exchanging `A` and `B`. -/
def swIdx (i : ℕ) : ℕ :=
  let p := pairs.getD i ([], [])
  pairs.findIdx fun q => (q.1 == sw p.1 && q.2 == sw p.2) || (q.1 == sw p.2 && q.2 == sw p.1)

/-- `swIdx` as a table. -/
def swTab : List ℕ := [2, 1, 0, 12, 10, 5, 8, 11, 6, 9, 4, 7, 3]

theorem swTab_eq : swTab = (List.range 13).map swIdx := by decide +kernel

/-- `Σᵢ wᵢ · (bit i of s)`.  Written with `Nat.land` and `Nat.shiftRight` so that the kernel evaluates it quickly. -/
def wsum : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, s => Nat.add (Nat.mul (Nat.land s 1) w) (wsum ws (Nat.shiftRight s 1))

/-- The mask of the network with `A` and `B` exchanged. -/
def swMask (s : ℕ) : ℕ := wsum [4, 2, 1, 4096, 1024, 32, 256, 2048, 64, 512, 16, 128, 8] s

theorem swMask_weights : [4, 2, 1, 4096, 1024, 32, 256, 2048, 64, 512, 16, 128, 8] = swTab.map (2 ^ ·) := by decide +kernel

/-- `t` is a subset of `s`. -/
def sub (t s : ℕ) : Bool := Nat.beq (Nat.land t s) t

/-- Number of reversible reactions. -/
def size (s : ℕ) : ℕ := wsum [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] s

/-- The mask read backwards: reaction 0 weighs most. -/
def rev (s : ℕ) : ℕ := wsum [4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] s

/-- The 13 minimal multistationary reversible networks (9 with two reactions, 4 with three):
* `10`: 0 ⇄ A+B ; A ⇄ 2A
* `72`: A ⇄ 2A ; A ⇄ 2B
* `80`: A ⇄ A+B ; A ⇄ 2B
* `144`: A ⇄ A+B ; 2A ⇄ A+B
* `192`: A ⇄ 2B ; 2A ⇄ A+B
* `528`: A ⇄ A+B ; 2A ⇄ 2B
* `576`: A ⇄ 2B ; 2A ⇄ 2B
* `2064`: A ⇄ A+B ; A+B ⇄ 2B
* `2112`: A ⇄ 2B ; A+B ⇄ 2B
* `168`: A ⇄ 2A ; A ⇄ B ; 2A ⇄ A+B
* `552`: A ⇄ 2A ; A ⇄ B ; 2A ⇄ 2B
* `1048`: A ⇄ 2A ; A ⇄ A+B ; A+B ⇄ B
* `2088`: A ⇄ 2A ; A ⇄ B ; A+B ⇄ 2B -/
def minimal13 : List ℕ := [10, 72, 80, 144, 192, 528, 576, 2064, 2112, 168, 552, 1048, 2088]

/-- The 13 masks and those obtained by exchanging `A` and `B`. -/
def minimalAll : List ℕ := [10, 72, 80, 144, 192, 528, 576, 2064, 2112, 168, 552, 1048, 2088, 4098, 4352, 1280, 3072, 2304, 1536, 768, 1152, 384, 6176, 4640, 5136, 4256]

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
