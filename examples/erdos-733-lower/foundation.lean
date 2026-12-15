import PriorUpper

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733
open scoped Topology Classical

namespace Lower733
noncomputable section

/-- Erdős's convention: all and only lines spanned by pairs from the point set. -/
def allLinesSequences (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Point, P.card = n ∧ ∃ L : Finset Line,
    (∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) ∧ X = lineSizeSequence P L}

/-- The horizontal line used for one block. -/
def row (t : ℝ) : AffineSubspace ℝ Point :=
  line[ℝ, (!₂[0, t] : Point), (!₂[1, t] : Point)]

/-- Full multiplicities of the lines carrying at least three points. -/
def Realizes (P : Finset Point) (M : Multiset ℕ) : Prop :=
  ∃ R : Finset Line, (∀ l : Line, l ∈ R ↔ 3 ≤ lineCount P l) ∧
    R.val.map (lineCount P) = M

/-- The normalized logarithm in the question following formula (2). -/
def rate (n : ℕ) : ℝ :=
  Real.log (allLinesSequences n).ncard / Real.sqrt n

end
end Lower733
