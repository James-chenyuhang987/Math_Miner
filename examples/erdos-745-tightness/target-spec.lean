import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set
open scoped Topology ENNReal Classical unitInterval

namespace TightTarget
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

def coordinate : Prop := ∀ {n : ℕ} (p : ℝ≥0∞) (g : G n) (i : ℕ),
  X p g i = if i < n then ranked g i / scale n else 0

def compactDomination : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 0 < p.toReal → ∀ w : ℕ → ℝ,
    (Summable fun i ↦ w i ^ p.toReal) → IsCompact {x : Space p | ∀ i : ℕ, ‖x i‖ ≤ w i}

def commonCompact : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ A : ℝ, 0 ≤ A → ∀ {ε : ℝ}, 0 < ε →
    ∃ K : Set (Space p), IsCompact K ∧
      (∀ n l, inside A n l → 1-ε ≤ (binomial l n).real {g | X p g ∈ K}) ∧
      (∀ n m, m ≤ n.choose 2 → near A n m → 1-ε ≤ freq n m (fun g ↦ X p g ∈ K))

def independentClosure : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ A : ℝ, 0 ≤ A →
    IsCompact (closure {μ : ProbabilityMeasure (Space p) | (μ : Measure (Space p)) ∈ independent p A})

def fixedClosure : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ A : ℝ, 0 ≤ A →
    IsCompact (closure {μ : ProbabilityMeasure (Space p) | (μ : Measure (Space p)) ∈ fixed p A})

def tightHilbert : Prop := ∀ A : ℝ, 0 ≤ A → IsTightMeasureSet (independent 2 A)

def independentIff : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ A : ℝ, 0 ≤ A →
    (IsTightMeasureSet (independent p A) ↔ 3/2 < p.toReal)

def fixedIff : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ A : ℝ, 0 ≤ A →
    (IsTightMeasureSet (fixed p A) ↔ 3/2 < p.toReal)

def escapeFixed : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 0 < p.toReal → p.toReal ≤ 3/2 →
    ∀ A : ℝ, 0 ≤ A → ∀ M ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, m ≤ n.choose 2 → near A n m → 1-ε ≤ freq n m (fun g ↦ M < ‖X p g‖)

def escapeIndependent : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 0 < p.toReal → p.toReal ≤ 3/2 →
    ∀ A : ℝ, 0 ≤ A → ∀ M ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ l, inside A n l → 1-ε ≤ (binomial l n).real {g | M < ‖X p g‖}

def borderlineGrowth : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p.toReal = 3/2 → ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε →
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ᶠ n : ℕ in atTop, ∀ μ, fromWindow p A n μ →
      1-ε ≤ (μ : Measure (Space p)).real {x | a * (1 + Real.log n) ≤ ‖x‖ ^ (3/2:ℝ) ∧
        ‖x‖ ^ (3/2:ℝ) ≤ b * (1 + Real.log n)}

def subsequenceCriterion : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ A : ℝ, 0 ≤ A → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    ∀ μ : ℕ → ProbabilityMeasure (Space p), (∀ᶠ n in atTop, fromWindow p A (s n) (μ n)) →
    ((∃ ν : ProbabilityMeasure (Space p), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν)) ↔ 3/2 < p.toReal)

def profile {p : ℝ≥0∞} (x : Space p) := Antitone (fun i ↦ x i) ∧
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ i, c / scale (i+1) ≤ x i ∧ x i ≤ C / scale (i+1)

def limitProfile : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], ∀ A : ℝ, 0 ≤ A → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    ∀ μ : ℕ → ProbabilityMeasure (Space p), (∀ᶠ n in atTop, fromWindow p A (s n) (μ n)) →
    ∀ {ν : ProbabilityMeasure (Space p)}, Tendsto μ atTop (𝓝 ν) →
      ∀ᵐ x ∂(ν : Measure (Space p)), profile x

def limitIndex : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], ∀ A : ℝ, 0 ≤ A → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    ∀ μ : ℕ → ProbabilityMeasure (Space p), (∀ᶠ n in atTop, fromWindow p A (s n) (μ n)) →
    ∀ {ν : ProbabilityMeasure (Space p)}, Tendsto μ atTop (𝓝 ν) →
      ∀ᵐ x ∂(ν : Measure (Space p)), ∀ q : ℝ, 0 < q → ((Summable fun i ↦ ‖x i‖ ^ q) ↔ 3/2 < q)

def criticalHilbert : Prop :=
  ∃ μ : ℕ → ProbabilityMeasure (Space 2), (∀ n, (μ n : Measure (Space 2)) = B 2 1 n) ∧
    ∃ ν : ProbabilityMeasure (Space 2), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧ ∀ᵐ x ∂(ν : Measure (Space 2)), profile x

end
end TightTarget
