import Solution
import TargetSpec

open Finset Real Filter Erdos664BlockDesign Design664 LineBox HC CubeHit
open scoped Classical Topology
open Log664

example : NieTarget.quantity := @Log664.log_count
example : NieTarget.combined := @Log664.errors
example : NieTarget.linear := @Log664.straight
example : NieTarget.contained := @Log664.small_family
example : NieTarget.many := @Log664.light_many
example : NieTarget.degree := @Log664.tag_neighbors
example : NieTarget.one := @Log664.hit_small
example : NieTarget.all := @Log664.family_error
example : NieTarget.choice := @Log664.select
example : NieTarget.plane := @Log664.build
example : NieTarget.size := @Log664.log_interval
example : NieTarget.finite := @Log664.witness
example : NieTarget.strong := @Log664.near_full
example : NieTarget.arbitrary := @Log664.fixed
example : NieTarget.theorem12 := @Log664.nie

example : (0.6:ℝ) = 3/5 := by norm_num
example : 2^(8*2:ℕ) = (65536:ℕ) := by decide
example : planeN 2 = 7 := by decide
example : 64*65536*(2*2) = (8*2)*(16*65536:ℕ) := by decide
example : (256:ℕ)^8 + 1 ≤ 256^9 := by decide
example : (1 - 1/(3:ℝ)) > 0.6 := by norm_num
example : (1 - 1/(101:ℝ)) > 0.99 := by norm_num
example : ∀ N : ℕ, ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N < n ∧ n ≤ m ∧
    m < 2*n ∧ 0 < log (log (n:ℝ)) ∧ NieTarget.pair A ∧
    (∀ i, (0.99:ℝ) * √(n:ℝ) < (A i).card) ∧ NieTarget.force A N :=
  Log664.fixed (by norm_num)
