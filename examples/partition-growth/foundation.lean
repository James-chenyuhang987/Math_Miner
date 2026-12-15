import Mathlib

namespace PartitionGrowth
noncomputable section
open scoped Classical

/-- Count partitions by a multiset of positive parts, including the empty partition of 0. -/
def p (n : ℕ) : ℝ := Fintype.card n.Partition

/-- Half of the logarithmic growth constant. -/
def beta : ℝ := Real.pi / Real.sqrt 6

/-- A range-truncated term in the normalized recurrence. -/
def term (c : ℝ) (n k j : ℕ) : ℝ :=
  if k*j ≤ n then
    j * Real.exp (c * (Real.sqrt (↑(n-k*j) : ℝ) - Real.sqrt n))
  else 0

def row (c : ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), term c n k j

def mass (c : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, row c n k

/-- First moment of an unnormalized geometric series. -/
def geom (x : ℝ) : ℝ := Real.exp (-x) / (1 - Real.exp (-x))^2

def summand (x : ℝ) (j : ℕ) : ℝ := j * Real.exp (-(x*j))

end
end PartitionGrowth
