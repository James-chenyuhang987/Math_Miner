import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set
open scoped Topology ENNReal Classical unitInterval

namespace WeakTarget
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
def freq (n m : ℕ) (P : G n → Prop) : ℝ :=
  ((layer n m).filter P).card / ((layer n m).card : ℝ)

def inside (A : ℝ) (n : ℕ) (l : ℝ) := |l-1| ≤ A / Real.sqrt (scale n)
def near (A : ℝ) (n m : ℕ) := |(m:ℝ) - n/2| ≤ A * scale n

def B (p : ℝ≥0∞) [Fact (1 ≤ p)] (l : ℝ) (n : ℕ) : Measure (Space p) :=
  (binomial l n).map (X p)

def F (p : ℝ≥0∞) [Fact (1 ≤ p)] (n m : ℕ) : Measure (Space p) :=
  (↑(layer n m).card : ℝ≥0∞)⁻¹ • ∑ g ∈ layer n m, Measure.dirac (X p g)

def independent (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : ℝ) : Set (Measure (Space p)) :=
  {μ | ∃ n l, inside A n l ∧ μ = B p l n}

def fixed (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : ℝ) : Set (Measure (Space p)) :=
  {μ | ∃ n m, m ≤ n.choose 2 ∧ near A n m ∧ μ = F p n m}

def fromWindow (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : ℝ) (n : ℕ)
    (μ : ProbabilityMeasure (Space p)) :=
  (∃ l, inside A n l ∧ (μ : Measure (Space p)) = B p l n) ∨
    (∃ m, m ≤ n.choose 2 ∧ near A n m ∧ (μ : Measure (Space p)) = F p n m)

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

def together (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : ℝ) (n : ℕ)
    (μ : Prob p) (ν : Prob q) :=
  (∃ l, inside A n l ∧ (μ : Measure (Space p)) = B p l n ∧ (ν : Measure (Space q)) = B q l n) ∨
  (∃ m, m ≤ n.choose 2 ∧ near A n m ∧ (μ : Measure (Space p)) = F p n m ∧
    (ν : Measure (Space q)) = F q n m)

def jointLaw : Prop :=
  ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : Prob p} {ν : Prob q},
    (∀ k, marginal (Finset.range k) μ = marginal (Finset.range k) ν) → coords μ = coords ν

def uniqueByPrefixes : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ {μ ν : Prob p},
    (∀ k, marginal (Finset.range k) μ = marginal (Finset.range k) ν) → μ = ν

def weakIffPrefixes : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ A : ℝ, 0 ≤ A → ∀ s : ℕ → ℕ,
    ∀ μ : ℕ → Prob p, (∀ᶠ n in atTop, fromWindow p A (s n) (μ n)) → ∀ ν : Prob p,
      (Tendsto μ atTop (𝓝 ν) ↔ ∀ k, Tendsto (fun n ↦ marginal (Finset.range k) (μ n))
        atTop (𝓝 (marginal (Finset.range k) ν)))

def existenceIff : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ A : ℝ, 0 ≤ A → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    ∀ μ : ℕ → Prob p, (∀ᶠ n in atTop, fromWindow p A (s n) (μ n)) →
      ((∃! ν : Prob p, Tendsto μ atTop (𝓝 ν)) ↔ 3/2 < p.toReal ∧ jointly μ)

def sameFiniteLaws : Prop :=
  ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ} {n : ℕ} {μ : Prob p} {ν : Prob q},
    together p q A n μ ν → ∀ J, marginal J μ = marginal J ν

def transfer : Prop :=
  ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], 3/2 < q.toReal → ∀ {A : ℝ}, 0 ≤ A →
    ∀ {s : ℕ → ℕ} {μ : ℕ → Prob p} {ν : ℕ → Prob q},
      (∀ᶠ n in atTop, together p q A (s n) (μ n) (ν n)) → ∀ {ρ : Prob p}, Tendsto μ atTop (𝓝 ρ) →
        ∃ νlimit : Prob q, Tendsto ν atTop (𝓝 νlimit) ∧ coords ρ = coords νlimit

def transferIff : Prop :=
  ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], 3/2 < p.toReal → 3/2 < q.toReal →
    ∀ {A : ℝ}, 0 ≤ A → ∀ {s : ℕ → ℕ} {μ : ℕ → Prob p} {ν : ℕ → Prob q},
      (∀ᶠ n in atTop, together p q A (s n) (μ n) (ν n)) →
        ((∃ ρ : Prob p, Tendsto μ atTop (𝓝 ρ)) ↔ (∃ νlimit : Prob q, Tendsto ν atTop (𝓝 νlimit)))

def oneSubsequence : Prop :=
  ∀ {A : ℝ}, 0 ≤ A → ∀ {s : ℕ → ℕ}, Tendsto s atTop atTop → ∀ μ : ℕ → Prob 2,
    (∀ᶠ n in atTop, fromWindow 2 A (s n) (μ n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Prob 2, Tendsto (μ ∘ φ) atTop (𝓝 ρ) ∧
      (∀ᵐ x ∂(ρ : Measure (Space 2)), ∀ q : ℝ, 0 < q →
        ((Summable fun i ↦ ‖x i‖ ^ q) ↔ 3/2 < q)) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 3/2 < q.toReal → ∀ ν : ℕ → Prob q,
        (∀ᶠ n in atTop, together 2 q A (s n) (μ n) (ν n)) →
        ∃ νlimit : Prob q, Tendsto (ν ∘ φ) atTop (𝓝 νlimit) ∧ coords ρ = coords νlimit

def criticalAll : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : Measure (ℕ → ℝ), IsProbabilityMeasure η ∧
    ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 3/2 < q.toReal →
      ∃ ν : ℕ → Prob q, (∀ n, (ν n : Measure (Space q)) = B q 1 n) ∧
      ∃ νlimit : Prob q, Tendsto (ν ∘ φ) atTop (𝓝 νlimit) ∧ η = coords νlimit

def powerStatistic : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ A : ℝ, 0 ≤ A → ∀ s : ℕ → ℕ,
    ∀ μ : ℕ → Prob p, (∀ᶠ n in atTop, fromWindow p A (s n) (μ n)) → jointly μ →
      ∃ ρ : Prob p, Tendsto μ atTop (𝓝 ρ) ∧ ∀ f : ℝ → ℝ, Continuous f →
        (∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) →
        Tendsto (fun n ↦ ∫ x, f (∑' i, ‖x i‖ ^ p.toReal) ∂(μ n : Measure (Space p)))
          atTop (𝓝 (∫ x, f (∑' i, ‖x i‖ ^ p.toReal) ∂(ρ : Measure (Space p))))

end
end WeakTarget
