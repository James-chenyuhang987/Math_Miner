import Solution
import TargetSpec

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745 Link745
open scoped Topology BigOperators Classical ENNReal

example : LinkTarget.merge := @Link745.total_join
example : LinkTarget.rankChange := @Link745.rank_squared
example : LinkTarget.squareNorm := @Link745.norm_total
example : LinkTarget.signalChange := @Link745.signal_step
example : LinkTarget.layerLimit := @Link745.layer_limit
example : LinkTarget.finiteComparison := @Link745.integral_bound
example : LinkTarget.asymptoticComparison := @Link745.integral_limit
example : LinkTarget.commonLimit := @Link745.joint_limits
example : LinkTarget.jointSubsequence := @Link745.joint_subsequence
example : LinkTarget.distance := @Link745.metric_limit
example : LinkTarget.allTests := @Link745.all_integrals
example : LinkTarget.matchedDistance := @Link745.metric_actual
example : LinkTarget.subsequenceEquivalence := @Link745.subsequence_equivalence
example : LinkTarget.criticalDistance := @Link745.critical_distance
example : LinkTarget.universalPair := @Link745.universal_pair

example (G : SimpleGraph (Fin 0)) : ‖path 2 G‖^2 = 0 := by
  rw [norm_total]
  simp [total]

example {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    signal (path 2 (joined G v v)) r = signal (path 2 G) r := by
  simp [joined]

example (x : Seq 2) : signal x 0 = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  simp [signal,score,entry]

example : Tendsto (fun n ↦ levyProkhorovDist (pathLaw 2 1 n)
    (fixedLaw 2 n (n / 2))) atTop (𝓝 0) :=
  critical_distance (by norm_num)

example (n : ℕ) : 2 * (((2*n+1) / 2 : ℕ) : ℝ) - (↑(2*n+1 : ℕ) : ℝ) = -1 := by
  rw [show (2*n+1)/2=n by omega]
  push_cast
  ring
