import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733
open scoped Topology Classical

example : FullTarget.realization := @Lower733.full_profile
example : FullTarget.finiteBoth := @Lower733.finite_both
example : FullTarget.partitions := @Lower733.partition_bound
example : FullTarget.rectangle := @Lower733.rectangle
example : FullTarget.central := @Lower733.square
example : FullTarget.positive := @Lower733.one_le
example : FullTarget.explicitLower := @Lower733.log_bound
example : FullTarget.asymptoticLower := @Lower733.exp_lower
example : FullTarget.bothVersions := @Lower733.two_sided
example : FullTarget.formulaTwo := @Lower733.original_estimate
example : FullTarget.bounds := @Lower733.envelope

example : [] ∈ allLinesSequences 0 := by
  refine ⟨∅, rfl, ∅, fun l => by simp [lineCount], ?_⟩
  simp [lineSizeSequence, lineSizeMultiset]

example (x : Point) : [] ∈ allLinesSequences 1 := by
  refine ⟨{x}, rfl, ∅, fun l => ?_, ?_⟩
  · have h := lineCount_le_card {x} l
    simp only [Finset.card_singleton] at h
    simp [show ¬ 2 ≤ lineCount {x} l by omega]
  · simp [lineSizeSequence, lineSizeMultiset]

example : 2 ≤ (allLinesSequences 3).ncard := by
  obtain ⟨X, hx, hX⟩ := full_profile (M := 0) (n := 3) (by simp) (by simp)
  obtain ⟨Y, hy, hY⟩ := full_profile (M := {3}) (n := 3) (by simp) (by simp)
  have h : X ≠ Y := by rintro rfl; rw [hX] at hY; simp at hY
  exact le_trans (show 2 ≤ ({X, Y} : Set (List ℕ)).ncard by simp [h])
    (Set.ncard_le_ncard (show ({X, Y} : Set (List ℕ)) ⊆ allLinesSequences 3 by rintro z (rfl | h); exact hx; exact (Set.mem_singleton_iff.mp h).symm ▸ hy) (finite_both 3).1)

example : ∃ X ∈ allLinesSequences 8,
    Multiset.filter (3 ≤ ·) (X : Multiset ℕ) = {4, 4} :=
  full_profile (by simp) (by simp)

example : 35 ≤ (allLinesSequences 20).ncard := by
  have h := square 20 4 (by norm_num)
  norm_num [Nat.centralBinom, Nat.choose] at h
  omega
