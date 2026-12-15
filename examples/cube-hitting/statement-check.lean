import Solution
import TargetSpec

open Finset Real
open scoped Classical
open CubeHit

example : HitTarget.fixed := @CubeHit.mean_equal
example : HitTarget.monotone := @CubeHit.mean_le
example : HitTarget.second := @CubeHit.pair_mean
example : HitTarget.step := @CubeHit.increment
example : HitTarget.productBound := @CubeHit.count
example : HitTarget.exponential := @CubeHit.exp_count
example : HitTarget.boundedDegree := @CubeHit.degree_bound

example : (hits (univ : Finset (Fin 3)) (fun _ : Fin 2 => {0}) ∅).card = 8 := by decide
example : (hits (univ : Finset (Fin 3)) (fun _ : Fin 2 => ∅) univ).card = 0 := by decide
example : (hits (univ : Finset (Fin 3)) (fun _ : Fin 2 => {1}) univ).card = 4 := by decide
example : (hits (univ : Finset (Fin 3))
    (fun i : Fin 2 => if i = 0 then {0,1} else {1,2}) univ).card = 5 := by decide
example : (hits (univ : Finset (Fin 2))
    (fun i : Fin 2 => {i}) univ).card = 1 := by decide
example : ((hits (univ : Finset (Fin 3))
    (fun i : Fin 2 => if i = 0 then {0,1} else {1,2}) univ).card : ℝ) ≤
    (1 - (1/4:ℝ) / 2)^2 * 2^3 := by
  refine CubeHit.count (U:=univ) (I:=univ) (p:=1/4) (by norm_num)
    (fun _ _ => subset_univ _) ?_ ?_
  · intro i _
    let S := fun j : Fin 2 => if j = 0 then ({0,1} : Finset (Fin 3)) else {1,2}
    have a : ∀ j, (S j).card = 2 := by decide
    rw [a i]
    norm_num
  · intro i _
    let S := fun j : Fin 2 => if j = 0 then ({0,1} : Finset (Fin 3)) else {1,2}
    have a : ∀ j, near S (univ.erase j) j = {1-j} := by decide
    have b : ∀ j, (S j ∩ S (1-j)).card = 1 := by decide
    rw [a i, sum_singleton, b i]
    norm_num
