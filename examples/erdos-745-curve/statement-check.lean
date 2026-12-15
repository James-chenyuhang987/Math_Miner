import Solution
import TargetSpec

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745 Link745 Curve745
open scoped Topology Classical ENNReal

example : CurveTarget.rationalSelection := @Curve745.rational_subsequence
example : CurveTarget.rounding := @Curve745.round_error
example : CurveTarget.recover := @Curve745.round_exact
example : CurveTarget.layerGap := @Curve745.level_gap
example : CurveTarget.limitBound := @Curve745.limit_lipschitz
example : CurveTarget.extension := @Curve745.extend_grid
example : CurveTarget.lipschitz := @Curve745.line_lipschitz
example : CurveTarget.transfer := @Curve745.line_transfer
example : CurveTarget.continuousCurve := @Curve745.line_continuous
example : CurveTarget.uniformBoth := @Curve745.compact_both_models
example : CurveTarget.extraction := @Curve745.extract_lines
example : CurveTarget.universal := @Curve745.universal_lines
example : CurveTarget.criterion := @Curve745.criterion
example : CurveTarget.full := @Curve745.full_criterion
example : CurveTarget.closeLaws := @Curve745.compact_test
example : CurveTarget.equicontinuity := @Curve745.asymptotic_equicontinuity

example : count 0 0 = 0 := by
  simp [count]

example (n : ℕ) (hn : 0 < n) : count n (layerParam n 0) = 0 :=
  round_exact hn

example (n : ℕ) (hn : 0 < n) :
    count n (layerParam n (n.choose 2)) = n.choose 2 :=
  round_exact hn

example (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (h : rationalPrefixes φ) :
    ∃ ρ : ℝ → Law 2, line 2 φ ρ ∧ Continuous ρ := by
  obtain ⟨ρ,hρ,_⟩ := (criterion hφ).mpr h
  exact ⟨ρ,hρ,line_continuous (by norm_num) hφ hρ⟩

example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ rationalPrefixes φ := by
  obtain ⟨φ,hφ,h⟩ := universal_lines
  exact ⟨φ,hφ,(criterion hφ.tendsto_atTop).mp h⟩
