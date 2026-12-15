import PriorSquare

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733
open scoped Topology Classical

namespace Sparse733
noncomputable section

/-- Lists with a witness in which at most e marked points can be incident
to more than two lines of size at least three. -/
def rare (n e : ℕ) : Set (List ℕ) :=
  {X | ∃ P E : Finset Point, P.card = n ∧ E ⊆ P ∧ E.card ≤ e ∧
    (∀ x ∈ P \ E, degreeTwo P x) ∧
    ∃ L : Finset Line, (∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) ∧ X = lineSizeSequence P L}

def countLists (n e : ℕ) : ℕ := (rare n e).ncard

def sparseRate (e : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (countLists n (e n)) / Real.sqrt n

def room (n d : ℕ) : ℕ := 2*n + 2*n / d

def factor (d : ℕ) : ℕ := 2304 * (d+1)^3

def cheap (P E : Finset Point) (d : ℕ) (l : Line) : Prop :=
  d * (lineCount P l - 1) ≤ (d+1)*lineCount (P \ E) l

def caps (e d b : ℕ) (i : Fin b) := dyadicAnalyticCap (factor d) e i

abbrev Bin (n e d : ℕ) := CappedDyadicMultisets n.log2 (caps e d n.log2)

def decode (p : ℕ) (a : p.Partition) := (a.parts.filter (2 ≤ ·)).map Nat.succ

def edgeLimit (d : ℕ) : ℝ :=
  Real.pi * Real.sqrt (2 / 3) * Real.sqrt (2 + 2 / (d : ℝ))

end
end Sparse733
