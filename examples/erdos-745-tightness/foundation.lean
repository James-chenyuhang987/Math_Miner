import PriorRanks
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Prokhorov

open Erdos745 Fixed745 Rank745 MeasureTheory Filter Set
open scoped ENNReal Topology Classical

namespace Sequence745
noncomputable section

abbrev Seq (p : ℝ≥0∞) := lp (fun _ : ℕ ↦ ℝ) p

def path (p : ℝ≥0∞) {n : ℕ} (G : SimpleGraph (Fin n)) : Seq p :=
  ∑ i ∈ Finset.range n, lp.single p i ((Rank745.order G (i+1) : ℝ) / criticalScale n)

def weight (C : ℝ) (i : ℕ) : ℝ := C / criticalScale (i+1)
def box (p : ℝ≥0∞) (C : ℝ) : Set (Seq p) := {x | ∀ i, ‖x i‖ ≤ weight C i}

instance seqMeasurable (p : ℝ≥0∞) [Fact (1 ≤ p)] : MeasurableSpace (Seq p) := borel _
instance seqBorel (p : ℝ≥0∞) [Fact (1 ≤ p)] : BorelSpace (Seq p) := ⟨rfl⟩

def admissible (A : ℝ) (n : ℕ) (lam : ℝ) : Prop :=
  |lam - 1| ≤ A / Real.sqrt ((n:ℝ)^(2/3:ℝ))

def pathLaw (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) (n : ℕ) : Measure (Seq p) :=
  (randomGraph lam n).map (path p)

def family (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : ℝ) : Set (Measure (Seq p)) :=
  {μ | ∃ n lam, admissible A n lam ∧ μ = pathLaw p lam n}

end
end Sequence745

namespace Sequence745
noncomputable section

def fixedLaw (p : ℝ≥0∞) [Fact (1 ≤ p)] (n m : ℕ) : Measure (Seq p) :=
  ((↑(graphs n m).card : ℝ≥0∞)⁻¹) • ∑ G ∈ graphs n m, Measure.dirac (path p G)

def layers (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : ℝ) : Set (Measure (Seq p)) :=
  {μ | ∃ n m, m ≤ n.choose 2 ∧ band A n m ∧ μ = fixedLaw p n m}

end
end Sequence745

namespace Sequence745
noncomputable section

def eligible (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : ℝ) (n : ℕ) (μ : ProbabilityMeasure (Seq p)) : Prop :=
  (∃ lam, admissible A n lam ∧ (μ : Measure (Seq p)) = pathLaw p lam n) ∨
    (∃ m, m ≤ n.choose 2 ∧ band A n m ∧ (μ : Measure (Seq p)) = fixedLaw p n m)

def good (p : ℝ≥0∞) (c C : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  path p G ∈ box p C ∧
    ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (1/4)*n → c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r

def envelope (p : ℝ≥0∞) (c C : ℝ) (k : ℕ) : Set (Seq p) :=
  {x | Antitone (fun i ↦ x i) ∧ ∀ i < k, weight c i ≤ x i ∧ x i ≤ weight C i}

end
end Sequence745
