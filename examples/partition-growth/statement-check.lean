import Solution
import TargetSpec

open Filter Set PartitionGrowth
open scoped Topology Classical BigOperators

example : PartitionTarget.emptyPartition := @PartitionGrowth.p_zero
example : PartitionTarget.positive := @PartitionGrowth.one_le
example : PartitionTarget.deleteCopies := @PartitionGrowth.deletion
example : PartitionTarget.formulaTwo := @PartitionGrowth.nat_recurrence
example : PartitionTarget.geometricBound := @PartitionGrowth.geom_upper
example : PartitionTarget.eventualMass := @PartitionGrowth.mass_lower
example : PartitionTarget.formulaFour := @PartitionGrowth.strict_upper
example : PartitionTarget.formulaFive := @PartitionGrowth.strict_lower
example : PartitionTarget.normalized := @PartitionGrowth.log_limit
example : PartitionTarget.formulaThree := @PartitionGrowth.log_asymptotic

example : p 0 ≠ 0 := by rw [p_zero]; norm_num

example : p 1 = 1 := by
  have h := recurrence 1
  norm_num [Finset.sum_range_succ, p_zero] at h
  exact h

example : p 2 = 2 := by
  have h₁ := recurrence 1
  norm_num [Finset.sum_range_succ, p_zero] at h₁
  have h₂ := recurrence 2
  rw [show Finset.Icc 1 2 = {1, 2} from by decide] at h₂
  norm_num [Finset.sum_range_succ, p_zero, h₁] at h₂
  linarith

example (n : ℕ) : term 1 n 1 (n+1) = 0 := by simp [term]

example (n : ℕ) : term 1 n 1 n = n * Real.exp (-Real.sqrt n) := by simp [term]

example : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, B ≤ p n :=
  ⟨1, by norm_num, one_le⟩
