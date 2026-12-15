import Solution
import TargetSpec

open Finset HC
open scoped Classical
open LineBox

example : LineTarget.binom := @LineBox.ratio
example : LineTarget.cost := @LineBox.cost_line
example : LineTarget.unique := @LineBox.charge_once
example : LineTarget.oneStep := @LineBox.one_step
example : LineTarget.allSteps := @LineBox.cascade

example : (7-2).choose (4-2) * 7^2 < (7:ℕ).choose 4 * 4^2 := by decide
example : (9-3).choose (9-3) * 9^3 = (9:ℕ).choose 9 * 9^3 := by decide
example : (localEdges ({{0,1},{1,2}} : Fam (Fin 3)) {0,1}).card = 1 := by decide
example : linear (univ : Finset (Fin 2))
    (fun i => if i = 0 then ({0,1} : Finset (Fin 3)) else {1,2}) := by
  unfold linear
  decide
example : ¬ linear (univ : Finset (Fin 2)) (fun _ => ({0,1} : Finset (Fin 3))) := by
  unfold linear
  decide
example : width 4096 2 32 = 65536 := by norm_num [width]
