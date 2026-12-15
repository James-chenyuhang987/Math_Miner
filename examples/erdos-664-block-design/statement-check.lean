import Solution
import TargetSpec

open Finset Real Filter Erdos664BlockDesign Design664
open scoped Classical Topology

example : BlockTarget.missing := @Design664.miss_count
example : BlockTarget.lines := @Design664.line_error
example : BlockTarget.parameters := @Design664.cap_control
example : BlockTarget.disjoint := @Design664.samples_hit
example : BlockTarget.small := @Design664.error_small
example : BlockTarget.chosen := @Design664.chosen_points
example : BlockTarget.density := @Design664.dense_total
example : BlockTarget.finite := @Design664.prime_design
example : BlockTarget.bounded := @Design664.witness
example : BlockTarget.allC := @Design664.all_density
example : BlockTarget.fixed := @Design664.no_bound
example : BlockTarget.block := @Design664.block_design
example : BlockTarget.relax := @Design664.partial_of_balanced
example : BlockTarget.partialFixed := @Design664.no_partial_bound
example : BlockTarget.original := @Design664.erdos_664
example : BlockTarget.quantitative := @Design664.cube_bound

-- All four subsets of a one-point set with two bits. Only the empty sample misses it.
example : (badLine 1 (univ : Finset (Fin 1))).card = 1 := by decide
example : (badLine 2 (univ : Finset (Fin 1))).card = 1 := by decide
example : (badLine 2 (univ : Finset (Fin 2))).card = 31 := by decide
example : (badLine 0 (univ : Finset (Fin 2))).card = 0 := by decide
example : (badLine 2 (∅ : Finset (Fin 1))).card = 16 := by decide
example : planeN 2 = 7 := by decide
example : (1:ℝ)-1/100 = 99/100 := by norm_num
example : ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
    (∀ i, (99/100:ℝ) * √n < (A i).card) → balanced A →
    ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧ ∀ i, (B ∩ A i).card ≤ K :=
  no_bound (by norm_num)
