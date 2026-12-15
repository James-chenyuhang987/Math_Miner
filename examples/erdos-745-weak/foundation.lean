import PriorTight
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Constructions.Polish.Basic
open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745
open scoped Topology BigOperators Classical ENNReal

namespace Weak745
noncomputable section

abbrev Law (p : ℝ≥0∞) [Fact (1 ≤ p)] := ProbabilityMeasure (Seq p)
abbrev Marginal (J : Finset ℕ) := ProbabilityMeasure (J → ℝ)

def project {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : Finset ℕ) (μ : Law p) : Marginal J :=
  μ.map (f := fun x : Seq p ↦ fun i : J ↦ x i)
    (Continuous.measurable (continuous_pi fun i : J ↦
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p i).continuous)).aemeasurable

def first {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (μ : Law p) : Marginal (Finset.range k) :=
  project (Finset.range k) μ

def hasFiniteLimits {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : ℕ → Law p) : Prop :=
  ∀ k, ∃ ν : Marginal (Finset.range k), Tendsto (first k ∘ μ) atTop (𝓝 ν)

end
end Weak745

namespace Weak745

def paired (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : ℝ) (n : ℕ)
    (μ : Law p) (ν : Law q) : Prop :=
  (∃ lam, admissible A n lam ∧ (μ : Measure (Seq p)) = pathLaw p lam n ∧
    (ν : Measure (Seq q)) = pathLaw q lam n) ∨
  (∃ m, m ≤ n.choose 2 ∧ band A n m ∧ (μ : Measure (Seq p)) = fixedLaw p n m ∧
    (ν : Measure (Seq q)) = fixedLaw q n m)

end Weak745
