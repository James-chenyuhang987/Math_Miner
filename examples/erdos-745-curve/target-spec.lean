import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set
open scoped Topology ENNReal Classical unitInterval

namespace CurveTarget
noncomputable section

abbrev G (n : ℕ) := SimpleGraph (Fin n)
abbrev Space (p : ℝ≥0∞) := lp (fun _ : ℕ ↦ ℝ) p
local instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : MeasurableSpace (Space p) := borel _
local instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : BorelSpace (Space p) := ⟨rfl⟩

def scale (n : ℕ) : ℝ := (n:ℝ)^(2/3:ℝ)

def ranked {n : ℕ} (g : G n) (i : ℕ) : ℕ :=
  let sizes := (Finset.univ : Finset g.ConnectedComponent).val.map fun C ↦ C.supp.ncard
  (sizes.sort (· ≥ ·)).getD i 0

def X (p : ℝ≥0∞) {n : ℕ} (g : G n) : Space p :=
  ∑ i ∈ Finset.range n, lp.single p i ((ranked g i : ℝ) / scale n)

def binomial (l : ℝ) (n : ℕ) : Measure (G n) :=
  SimpleGraph.binomialRandom (Fin n)
    ⟨max 0 (min 1 (l/n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def layer (n m : ℕ) := Finset.univ.filter (fun g : G n ↦ g.edgeSet.ncard = m)

def B (p : ℝ≥0∞) [Fact (1 ≤ p)] (l : ℝ) (n : ℕ) : Measure (Space p) :=
  (binomial l n).map (X p)

def F (p : ℝ≥0∞) [Fact (1 ≤ p)] (n m : ℕ) : Measure (Space p) :=
  (↑(layer n m).card : ℝ≥0∞)⁻¹ • ∑ g ∈ layer n m, Measure.dirac (X p g)

abbrev Prob (p : ℝ≥0∞) [Fact (1 ≤ p)] := ProbabilityMeasure (Space p)

def marginal {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : Finset ℕ) (μ : Prob p) : ProbabilityMeasure (J → ℝ) :=
  μ.map (f := fun x : Space p ↦ fun i : J ↦ x i)
    (Continuous.measurable (continuous_pi fun i : J ↦
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p i).continuous)).aemeasurable

def jointly {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : ℕ → Prob p) : Prop :=
  ∀ k : ℕ, ∃ ν : ProbabilityMeasure (↥(Finset.range k) → ℝ),
    Tendsto (fun n ↦ marginal (Finset.range k) (μ n)) atTop (𝓝 ν)

def coords {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Prob p) : Measure (ℕ → ℝ) :=
  (μ : Measure (Space p)).map (fun x ↦ fun i ↦ x i)

def unit (n : ℕ) := Real.sqrt (scale n)
def takeEdges (n : ℕ) (t : ℝ) := ⌊((n:ℝ)+t*scale n)/2⌋₊
def parameter (n m : ℕ) := (2 * (m:ℝ) - n) / scale n

def law (n : ℕ) (t : ℝ) : Prob 2 :=
  ⟨B 2 (1+t/unit n) n,by
    have hm : Measurable (X 2 : G n → Space 2) := by
      intro s _
      rw [← SimpleGraph.measurableEmbedding_edgeSet.measurableSet_image]
      exact (Set.toFinite _).measurableSet
    unfold B binomial
    exact Measure.isProbabilityMeasure_map hm.aemeasurable⟩

def admissible (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (t : ℝ) (μ : Prob p) :=
  (∃ l, t = (l-1)*unit n ∧ (μ : Measure (Space p)) = B p l n) ∨
  (∃ m, m ≤ n.choose 2 ∧ t = parameter n m ∧ (μ : Measure (Space p)) = F p n m)

def moving (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : ℕ → ℕ) (ρ : ℝ → Prob p) :=
  ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    ∀ (x : ℕ → ℝ) (t : ℝ), Tendsto x atTop (𝓝 t) →
    ∀ μ : ℕ → Prob p, (∀ᶠ i in atTop, admissible p (φ (s i)) (x i) (μ i)) →
    Tendsto μ atTop (𝓝 (ρ t))

def onCompact (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : ℕ → ℕ) (ρ : ℝ → Prob p) :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ K,
    levyProkhorovDist (ρ t : Measure (Space p)) (B p (1+t/unit (φ i)) (φ i)) < ε ∧
    levyProkhorovDist (ρ t : Measure (Space p)) (F p (φ i) (takeEdges (φ i) t)) < ε

def simultaneous (φ : ℕ → ℕ) :=
  ∃ ν : ℝ → Prob 2, moving 2 φ ν ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 3/2 < p.toReal →
      ∃ ρ : ℝ → Prob p, moving p φ ρ ∧ Continuous ρ ∧
        (∀ t, coords (ν t) = coords (ρ t)) ∧ onCompact p φ ρ

def rationalData (φ : ℕ → ℕ) :=
  ∀ q : ℚ, jointly (fun i ↦ law (φ i) q)

def onGrid (φ : ℕ → ℕ) (ν : ℚ → Prob 2) :=
  ∀ q : ℚ, Tendsto (fun i ↦ law (φ i) q) atTop (𝓝 (ν q))

def rationalSelection : Prop :=
  ∀ s : ℕ → ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν : ℚ → Prob 2, onGrid (s ∘ ψ) ν

def rounding : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {x : ℝ}, |x| ≤ unit n →
    |parameter n (takeEdges n x) - x| ≤ 2 / scale n

def recover : Prop :=
  ∀ {n m : ℕ}, 0 < n → takeEdges n (parameter n m) = m

def obs (x : Space 2) (r : ℕ) :=
  let y := if r = 0 then 0 else x (r-1)
  let z := ‖x‖^2 + y * |y|
  z / (1+z)

def eval (J : Finset ℕ) (f : (J → ℝ) → ℝ) (μ : Measure (Space 2)) :=
  ∫ x, f (fun i : J ↦ obs x i) ∂μ

def layerGap : Prop :=
  ∀ {n m k : ℕ}, 6 ≤ n → m ≤ n → k ≤ n → ∀ (J : Finset ℕ) (f : (J → ℝ) → ℝ)
    {L : NNReal}, LipschitzWith L f →
    |eval J f (F 2 n m) - eval J f (F 2 n k)| ≤ 10*(L:ℝ)*|parameter n m - parameter n k|

def control (a b : Prob 2) (t u : ℝ) :=
  ∀ (J : Finset ℕ) (f : (J → ℝ) → ℝ), (∃ C : ℝ, ∀ z w, dist (f z) (f w) ≤ C) →
    ∀ {L : NNReal}, LipschitzWith L f →
    |eval J f a - eval J f b| ≤ 10*(L:ℝ)*|t-u|

def limitBound : Prop :=
  ∀ {s : ℕ → ℕ}, Tendsto s atTop atTop →
    ∀ {x y : ℕ → ℝ} {t u : ℝ}, Tendsto x atTop (𝓝 t) → Tendsto y atTop (𝓝 u) →
    ∀ {μ ν : ℕ → Prob 2}, (∀ᶠ i in atTop, admissible 2 (s i) (x i) (μ i)) →
    (∀ᶠ i in atTop, admissible 2 (s i) (y i) (ν i)) →
    ∀ {a b : Prob 2}, Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) → control a b t u

def extension : Prop :=
  ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {ν : ℚ → Prob 2}, onGrid φ ν →
    ∃ ρ : ℝ → Prob 2, moving 2 φ ρ

def lipschitz : Prop :=
  ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {ρ : ℝ → Prob 2}, moving 2 φ ρ →
    ∀ t u : ℝ, control (ρ t) (ρ u) t u

def transfer : Prop :=
  ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {ν : ℝ → Prob 2}, moving 2 φ ν →
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal →
      ∃ ρ : ℝ → Prob p, moving p φ ρ ∧ ∀ t, coords (ν t) = coords (ρ t)

def continuousCurve : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ⊤ →
    ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {ρ : ℝ → Prob p}, moving p φ ρ → Continuous ρ

def uniformBoth : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ⊤ →
    ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {ρ : ℝ → Prob p}, moving p φ ρ → onCompact p φ ρ

def extraction : Prop :=
  ∀ {s : ℕ → ℕ}, Tendsto s atTop atTop → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ simultaneous (s ∘ ψ)

def universal : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧ simultaneous φ

def criterion : Prop :=
  ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → (simultaneous φ ↔ rationalData φ)

def full : Prop := simultaneous id ↔ rationalData id

def closeLaws : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal →
    ∀ {K : Set ℝ}, IsCompact K → ∀ {s : ℕ → ℕ}, Tendsto s atTop atTop →
    ∀ {x y : ℕ → ℝ}, (∀ i, x i ∈ K) → Tendsto (fun i ↦ dist (x i) (y i)) atTop (𝓝 0) →
    ∀ {μ ν : ℕ → Prob p}, (∀ᶠ i in atTop, admissible p (s i) (x i) (μ i)) →
    (∀ᶠ i in atTop, admissible p (s i) (y i) (ν i)) →
    Tendsto (fun i ↦ levyProkhorovDist (μ i : Measure (Space p)) (ν i : Measure (Space p))) atTop (𝓝 0)

def equicontinuity : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ K : Set ℝ, IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K,
      ∀ y : ℝ, dist x y < δ → ∀ μ ν : Prob p, admissible p n x μ → admissible p n y ν →
      levyProkhorovDist (μ : Measure (Space p)) (ν : Measure (Space p)) < ε

end
end CurveTarget
