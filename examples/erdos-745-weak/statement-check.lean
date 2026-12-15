import Solution
import TargetSpec

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745
open scoped Topology BigOperators Classical ENNReal

example : WeakTarget.jointLaw := @Weak745.same_sequence_law
example : WeakTarget.uniqueByPrefixes := @Weak745.law_ext
example : WeakTarget.weakIffPrefixes := @Weak745.weak_iff_prefix
example : WeakTarget.existenceIff := @Weak745.existence_iff
example : WeakTarget.sameFiniteLaws := @Weak745.paired_projection
example : WeakTarget.transfer := @Weak745.transfer
example : WeakTarget.transferIff := @Weak745.transfer_iff
example : WeakTarget.oneSubsequence := @Weak745.shared_subsequence
example : WeakTarget.criticalAll := @Weak745.critical_all
example : WeakTarget.powerStatistic := @Weak745.power_limit

example (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (μ : ℕ → Law 1) (h : ∀ᶠ n in atTop, eligible 1 A (s n) (μ n)) :
    ¬ (∃! ν : Law 1, Tendsto μ atTop (𝓝 ν)) := by
  rw [existence_iff (by simp) A hA s hs μ h]
  norm_num

example {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : Law p} {ν : Law q}
    (h : ∀ k, first k μ = first k ν) (r : ℕ) : project {r} μ = project {r} ν :=
  extend_prefix h {r}

example {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Law p) :
    first 0 μ = project (∅ : Finset ℕ) μ := rfl
