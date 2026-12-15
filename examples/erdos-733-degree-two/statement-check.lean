import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733
open scoped Topology Classical

example : SquareTarget.decomposition := @Square733.split_square
example : SquareTarget.area := @Square733.cost_square
example : SquareTarget.transpose := @Square733.columns_inj
example : SquareTarget.budget := @Square733.tag_mass
example : SquareTarget.recovery := @Square733.recover_tags
example : SquareTarget.dominance := @Square733.dominance
example : SquareTarget.double := @Square733.double_family
example : SquareTarget.finite := @Square733.finite_bound
example : SquareTarget.lossRate := @Square733.log_cost
example : SquareTarget.eventual := @Square733.lower_eventually
example : SquareTarget.growth := @Square733.value
example : SquareTarget.fullLower := @Square733.value_bound
example : SquareTarget.exponential := @Square733.full_growth
example : SquareTarget.strict := @Square733.improved
example : SquareTarget.nonconvergence := @Square733.full_not_pencil
example : SquareTarget.gap := @Square733.ratio_gap
example : SquareTarget.nonzero := @Square733.ratio_not_zero
example : SquareTarget.numerical := @Square733.gap_positive

example : rectangle {6,4,3,2,1} 3 {3,1,0} {2,1} := by
  exact ⟨by decide,by decide,by simp⟩

example : columns 3 {3,1,0} = {1,1,2} := by decide

example : tags 3 {3,1,0} {2,1} = {2,2,4,3,1} := by decide

example : shiftDown 2 (high 2 {0,1,3,4,4,8}) = {2,2,6} := by decide

example : loss 1 = 243 := by decide

example : allowance 1 = 42 := by decide

example : ∀ᶠ n : ℕ in atTop, Real.exp (constant * Real.sqrt n) < (f n : ℝ) :=
  full_growth improved

example {L : ℝ} (hL : Tendsto rate atTop (𝓝 L)) : 2 * Real.pi / Real.sqrt 3 ≤ L := by
  simpa only [hL.liminf_eq] using value_bound
