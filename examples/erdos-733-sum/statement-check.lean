import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733 Join733
open scoped Topology Classical

example : JoinTarget.shift := @Join733.shift_count
example : JoinTarget.apart := @Join733.translate_apart
example : JoinTarget.add := @Join733.adjoin
example : JoinTarget.unique := @Join733.unique
example : JoinTarget.cancel := @Join733.cancel
example : JoinTarget.pairs := @Join733.ordinary_count
example : JoinTarget.complete := @Join733.complete
example : JoinTarget.mass := @Join733.mass_add
example : JoinTarget.grid := @Join733.inject_grid
example : JoinTarget.transfer := @Join733.transfer
example : JoinTarget.unrestricted := @Join733.every_list
example : JoinTarget.finite := @Join733.quarter
example : JoinTarget.uniform := @Join733.quarter_eventually
example : JoinTarget.floorScale := @Join733.div_scale
example : JoinTarget.scale := @Join733.g_scale
example : JoinTarget.quarterRate := @Join733.quarter_rate
example : JoinTarget.abundant := @Join733.abundant

example : mass [2,2,4,6] 2 = 6 := by decide
example : mass [2,3,6,6,6,8] 6 = 2 := by decide
example : (Multiset.replicate (3*4) 2).card = 12 := by decide
example : f 100 ≤ (missed 400 9).ncard :=
  quarter (N:=400) (e:=9) (t:=3) (by decide) (by decide) (by norm_num)
example : f 225 ≤ (missed 900 16).ncard :=
  quarter (N:=900) (e:=16) (t:=4) (by decide) (by decide) (by norm_num)
example : ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, (e:ℝ) ≤ (1/40)*n → f (n/4) ≤ (missed n e).ncard :=
  quarter_eventually (by norm_num)
example : ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, (e:ℝ) ≤ (1/40)*n →
    Real.exp (1*Real.sqrt n) < ((missed n e).ncard : ℝ) :=
  abundant (by
    rw [lt_div_iff₀ (by positivity)]
    linarith [Real.pi_gt_three, show Real.sqrt 3 < 2 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]]) (by norm_num)
