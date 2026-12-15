import PriorPencil

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733
open scoped Topology Classical

namespace Cross733
noncomputable section

/-- At most two of the lines spanned by three or more points pass through x. -/
def degreeTwo (P : Finset Point) (x : Point) : Prop :=
  ∀ R : Finset Line, (∀ l ∈ R, 3 ≤ lineCount P l ∧ x ∈ l.val) → R.card ≤ 2

/-- Construction invariant, also away from the marked points. -/
def simple (P : Finset Point) : Prop := ∀ x, degreeTwo P x

def boundedLists (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Point, P.card = n ∧ (∀ x ∈ P, degreeTwo P x) ∧
    ∃ L : Finset Line, (∀ j : Line, j ∈ L ↔ 2 ≤ lineCount P j) ∧ X = lineSizeSequence P L}

def g (n : ℕ) : ℕ := (boundedLists n).ncard

def slopeCoord (a : ℝ) (x : Point) := x 1 - a * x 0

def graphLine (a b : ℝ) : AffineSubspace ℝ Point :=
  line[ℝ, (!₂[0,b] : Point), (!₂[1,a+b] : Point)]

def liftAll (M : Multiset ℕ) : Multiset ℕ := M.map Nat.succ

def height (M : Multiset ℕ) (i : ℕ) : ℕ := (M.filter (i < ·)).card

def columns (k : ℕ) (M : Multiset ℕ) : Multiset ℕ :=
  (Multiset.range k).map (height M)

def stripOne (M : Multiset ℕ) : Multiset ℕ := (M.filter (0 < ·)).map Nat.pred

def big (k : ℕ) (A : Multiset ℕ) := (columns k A).map (fun j => j + (k+2))

def small (v : ℕ) (B : Multiset ℕ) := B.map (fun j => j + v)

def bill (k v : ℕ) (A B : Multiset ℕ) := k.choose 2 + 3*k + A.sum + v * B.card

end
end Cross733
