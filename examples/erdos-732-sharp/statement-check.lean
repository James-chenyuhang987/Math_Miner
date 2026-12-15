import Solution
import TargetSpec

open Finset Filter Real ErdosProblems.P732 Sharp732 PartitionGrowth
open scoped Classical Topology BigOperators

example : SharpTarget.squares := @Sharp732.square_mass
example : SharpTarget.overflow := @Sharp732.excess_mass
example : SharpTarget.packet := @Sharp732.budget
example : SharpTarget.code := @Sharp732.encoded
example : SharpTarget.product := @Sharp732.radix_count
example : SharpTarget.rawBound := @Sharp732.explicit
example : SharpTarget.interval := @Sharp732.short_interval
example : SharpTarget.plane := @Sharp732.plane_scale
example : SharpTarget.powerBound := @Sharp732.from_prime
example : SharpTarget.parameterLower := @Sharp732.linear_lower
example : SharpTarget.lower := @Sharp732.below
example : SharpTarget.upperFinite := @Sharp732.linear_upper
example : SharpTarget.upper := @Sharp732.above
example : SharpTarget.limit := @Sharp732.exact_constant

example : Sharp732.base 3 3 = 4 := by decide
example : Sharp732.base 3 4 = 1 := by decide
example : Sharp732.symbol 3 2 = 3 := by decide
example : Sharp732.symbol 3 3 = 5 := by decide
example : Sharp732.symbol 3 4 = 2 := by decide
example : Sharp732.symbol 3 6 = 6 := by decide
example : (3:ℝ) ≤ SharpTarget.F 13 := by
  simpa using (Sharp732.from_prime (n := 13) (q := 3) (by decide) (by decide))
example : ∀ᶠ n : ℕ in atTop, exp (0.49*√(n:ℝ)*log n) < SharpTarget.F n :=
  Sharp732.below (by norm_num)
example : ∀ᶠ n : ℕ in atTop, SharpTarget.F n < exp (0.51*√(n:ℝ)*log n) :=
  Sharp732.above (by norm_num)
