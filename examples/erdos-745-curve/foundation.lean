import PriorLink
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745 Link745
open scoped Topology Classical ENNReal

namespace Curve745
noncomputable section

def layerParam (n m : ℕ) : ℝ := (2 * (m:ℝ) - n) / criticalScale n
def edgeParam (n : ℕ) (l : ℝ) : ℝ := (l-1) * rootScale n
def count (n : ℕ) (t : ℝ) : ℕ := ⌊((n:ℝ)+t*criticalScale n)/2⌋₊

def atParam (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (t : ℝ) (μ : Law p) : Prop :=
  (∃ l, t = edgeParam n l ∧ (μ : Measure (Seq p)) = pathLaw p l n) ∨
  (∃ m, m ≤ n.choose 2 ∧ t = layerParam n m ∧ (μ : Measure (Seq p)) = fixedLaw p n m)

def independent (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (t : ℝ) : Law p :=
  ⟨pathLaw p (1+t/rootScale n) n,law_prob _ _ _⟩

def specified (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (t : ℝ) : Law p :=
  if h : count n t ≤ n.choose 2 then ⟨fixedLaw p n (count n t),layer_prob p h⟩
  else independent p n 0

def test (J : Finset ℕ) (f : (J → ℝ) → ℝ) (μ : Law 2) : ℝ :=
  ∫ x, f (fun i : J ↦ signal x i) ∂(μ : Measure (Seq 2))

def level (J : Finset ℕ) (f : (J → ℝ) → ℝ) (n m : ℕ) : ℝ :=
  ∫ x, f (fun i : J ↦ signal x i) ∂fixedLaw 2 n m

def line (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : ℕ → ℕ) (ρ : ℝ → Law p) : Prop :=
  ∀ (s : ℕ → ℕ), Tendsto s atTop atTop →
    ∀ (x : ℕ → ℝ) (t : ℝ), Tendsto x atTop (𝓝 t) →
    ∀ μ : ℕ → Law p, (∀ᶠ i in atTop, atParam p (φ (s i)) (x i) (μ i)) →
    Tendsto μ atTop (𝓝 (ρ t))

def grid (φ : ℕ → ℕ) (ρ : ℚ → Law 2) : Prop :=
  ∀ q : ℚ, Tendsto (fun i ↦ independent 2 (φ i) (q:ℝ)) atTop (𝓝 (ρ q))

end
end Curve745

namespace Curve745

def extendsGrid (ν : ℚ → Law 2) (t : ℝ) (ρ : Law 2) : Prop :=
  ∀ (q : ℚ) (J : Finset ℕ) (f : (J → ℝ) → ℝ), (∃ C : ℝ, ∀ z w, dist (f z) (f w) ≤ C) →
    ∀ {L : NNReal}, LipschitzWith L f →
    |test J f ρ - test J f (ν q)| ≤ 10 * (L:ℝ) * |t-(q:ℝ)|

end Curve745

namespace Curve745

noncomputable def coords {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Law p) : Measure (ℕ → ℝ) :=
  (μ : Measure (Seq p)).map (fun x ↦ fun i ↦ x i)

end Curve745

namespace Curve745

def allLines (φ : ℕ → ℕ) : Prop :=
  ∃ ν : ℝ → Law 2, line 2 φ ν ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 3/2 < p.toReal →
      ∃ ρ : ℝ → Law p, line p φ ρ ∧ Continuous ρ ∧ (∀ t, coords (ν t) = coords (ρ t)) ∧
        ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ t ∈ K,
            levyProkhorovDist (ρ t : Measure (Seq p)) (pathLaw p (1+t/rootScale (φ n)) (φ n)) < ε ∧
            levyProkhorovDist (ρ t : Measure (Seq p)) (fixedLaw p (φ n) (count (φ n) t)) < ε

def rationalPrefixes (φ : ℕ → ℕ) : Prop :=
  ∀ q : ℚ, hasFiniteLimits (fun i ↦ independent 2 (φ i) (q:ℝ))

end Curve745
