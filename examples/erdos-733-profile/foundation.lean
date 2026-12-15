import PriorLower
open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733
open scoped Topology Classical

namespace Profile733
noncomputable section

/-- Omit ordinary two-point lines but retain all larger sizes, with repetition. -/
def core (X : List ℕ) : Multiset ℕ :=
  Multiset.filter (3 ≤ ·) (X : Multiset ℕ)

/-- The set of compressed lists at a fixed number of points. -/
def cores (n : ℕ) : Set (Multiset ℕ) := core '' allLinesSequences n

/-- An ordered pair of distinct points cannot belong to two different lines. -/
def weight (k : ℕ) : ℕ := k * (k - 1)

def total (M : Multiset ℕ) : ℕ := (M.map weight).sum

def f (n : ℕ) : ℕ := (allLinesSequences n).ncard

end
end Profile733
