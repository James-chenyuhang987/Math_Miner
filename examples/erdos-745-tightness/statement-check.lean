import Solution
import TargetSpec

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745
open scoped Topology BigOperators Classical ENNReal

example : TightTarget.coordinate := @Sequence745.path_apply
example : TightTarget.compactDomination := @Sequence745.compact_domination
example : TightTarget.commonCompact := @Sequence745.compact_both
example : TightTarget.independentClosure := @Sequence745.law_compact
example : TightTarget.fixedClosure := @Sequence745.layers_compact
example : TightTarget.tightHilbert := @Sequence745.tight_two
example : TightTarget.independentIff := @Sequence745.tight_iff
example : TightTarget.fixedIff := @Sequence745.layers_iff
example : TightTarget.escapeFixed := @Sequence745.escape_fixed
example : TightTarget.escapeIndependent := @Sequence745.escape_independent
example : TightTarget.borderlineGrowth := @Sequence745.endpoint_order
example : TightTarget.subsequenceCriterion := @Sequence745.subseq_iff
example : TightTarget.limitProfile := @Sequence745.limit_envelope
example : TightTarget.limitIndex := @Sequence745.limit_index
example : TightTarget.criticalHilbert := @Sequence745.critical_two

example (p : ℝ≥0∞) (G : SimpleGraph (Fin 0)) : path p G = 0 := by simp [path]

example (p : ℝ≥0∞) {n : ℕ} (G : SimpleGraph (Fin n)) :
    path p G n = 0 := by rw [path_apply, if_neg (lt_irrefl _)]

example {n : ℕ} (G : SimpleGraph (Fin n)) :
    path 2 G 1 = secondLargestComponentOrder G / criticalScale n ∨ n < 2 := by
  by_cases hn : 1 < n
  · left; rw [path_apply,if_pos hn]; rfl
  exact Or.inr (by omega)

example (n : ℕ) : admissible 0 n 1 := by simp [admissible]

example (k : ℕ) : band 0 (2*k) k := by
  unfold band
  push_cast
  rw [show (k:ℝ) - 2*k/2 = 0 by ring,abs_zero,zero_mul]

example (A : ℝ) (hA : 0 ≤ A) : ¬ IsTightMeasureSet (family 1 A) := by
  rw [tight_iff (by simp) A hA]
  norm_num

example (A : ℝ) (hA : 0 ≤ A) :
    letI : Fact (1 ≤ (3/2:ℝ≥0∞)) := ⟨by rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num⟩
    ¬ IsTightMeasureSet (layers (3/2) A) := by
  letI : Fact (1 ≤ (3/2:ℝ≥0∞)) := ⟨by rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num⟩
  rw [layers_iff (by finiteness) A hA]
  norm_num
