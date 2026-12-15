import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set
open scoped Topology ENNReal Classical unitInterval

namespace LinkTarget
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

def inside (A : ℝ) (n : ℕ) (l : ℝ) := |l-1| ≤ A / Real.sqrt (scale n)
def near (A : ℝ) (n m : ℕ) := |(m:ℝ) - n/2| ≤ A * scale n

def B (p : ℝ≥0∞) [Fact (1 ≤ p)] (l : ℝ) (n : ℕ) : Measure (Space p) :=
  (binomial l n).map (X p)

def F (p : ℝ≥0∞) [Fact (1 ≤ p)] (n m : ℕ) : Measure (Space p) :=
  (↑(layer n m).card : ℝ≥0∞)⁻¹ • ∑ g ∈ layer n m, Measure.dirac (X p g)

abbrev Prob (p : ℝ≥0∞) [Fact (1 ≤ p)] := ProbabilityMeasure (Space p)

def component {n : ℕ} (g : G n) (v : Fin n) : ℕ := (g.connectedComponentMk v).supp.ncard

def total {n : ℕ} (g : G n) := ∑ i : Fin n, (component g i : ℝ)

def merge : Prop :=
  ∀ {n : ℕ} {g : G n} {u v : Fin n}, ¬g.Reachable u v →
    total (g ⊔ SimpleGraph.edge u v) = total g + 2 * component g u * component g v

def atRank {n : ℕ} (g : G n) (r : ℕ) := if r = 0 then 0 else ranked g (r-1)

def rankChange : Prop :=
  ∀ {n r : ℕ} (g : G n) (u v : Fin n),
    let a := (component g u : ℝ)
    let b := (component g v : ℝ)
    (atRank g r : ℝ)^2 - a*b ≤ (atRank (g ⊔ SimpleGraph.edge u v) r : ℝ)^2 ∧
    (atRank (g ⊔ SimpleGraph.edge u v) r : ℝ)^2 ≤ (atRank g r : ℝ)^2 + 3*a*b

def squareNorm : Prop :=
  ∀ {n : ℕ} (g : G n), ‖X 2 g‖^2 = total g / scale n ^ 2

def obs (x : Space 2) (r : ℕ) :=
  let v := if r = 0 then 0 else x (r-1)
  let z := ‖x‖^2 + v * |v|
  z / (1+z)

def signalChange : Prop :=
  ∀ {n : ℕ} (g : G n) (u v : Fin n) (r : ℕ),
    let diff := obs (X 2 (g ⊔ SimpleGraph.edge u v)) r - obs (X 2 g) r
    0 ≤ diff ∧ diff ≤ 5 * component g u * component g v * scale n ^ 2 / (scale n ^ 2 + total g)^2

abbrev E (n : ℕ) := (⊤ : G n).edgeFinset

def byEdges (n k : ℕ) (J : Finset ℕ) (f : (J → ℝ) → ℝ) : ℝ :=
  let choices := (Finset.univ : Finset (E n)).powersetCard k
  (∑ A ∈ choices, f (fun i : J ↦ obs (X 2 (SimpleGraph.fromEdgeSet
    (A.map (Function.Embedding.subtype (fun e ↦ e ∈ (⊤ : G n).edgeFinset)) : Set (Sym2 (Fin n))))) i)) /
      (choices.card : ℝ)

def layerLimit : Prop :=
  ∀ {m k : ℕ → ℕ}, (∀ᶠ n in atTop, m n ≤ n) → (∀ᶠ n in atTop, k n ≤ n) →
    Tendsto (fun n ↦ ((m n:ℝ)-k n)/scale n) atTop (𝓝 0) →
    ∀ (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal}, LipschitzWith L f →
      Tendsto (fun n ↦ byEdges n (m n) J f - byEdges n (k n) J f) atTop (𝓝 0)

def expected (l : ℝ) (n : ℕ) : ℝ := (n.choose 2 : ℕ) * max 0 (min 1 (l/n))

def gap (n m : ℕ) (l : ℝ) (J : Finset ℕ) (f : (J → ℝ) → ℝ) : ℝ :=
  (∫ x, f (fun i : J ↦ obs x i) ∂B 2 l n) - (∫ x, f (fun i : J ↦ obs x i) ∂F 2 n m)

def finiteComparison : Prop :=
  ∀ {n m : ℕ} {l : ℝ}, 6 ≤ n → 0 ≤ l → l ≤ 2 → 4*m ≤ 3*n →
    ∀ (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal}, LipschitzWith L f →
      ∀ {M : ℝ}, 0 ≤ M → (∀ x, |f x| ≤ M) →
      |gap n m l J f| ≤ (Real.sqrt n + |expected l n - m|)*((20*(L:ℝ)+8*M)/scale n)

def asymptoticComparison : Prop :=
  ∀ {A : ℝ} {l : ℕ → ℝ} {m : ℕ → ℕ},
    (∀ᶠ n in atTop, inside A n (l n) ∧ near A n (m n)) →
    Tendsto (fun n ↦ (expected (l n) n - m n)/scale n) atTop (𝓝 0) →
    ∀ (J : Finset ℕ) (f : (J → ℝ) → ℝ), (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) →
      (∃ L, LipschitzWith L f) → Tendsto (fun n ↦ gap n (m n) (l n) J f) atTop (𝓝 0)

def matchWindow (A : ℝ) (l : ℕ → ℝ) (m : ℕ → ℕ) :=
  (∀ᶠ n in atTop, inside A n (l n) ∧ m n ≤ n.choose 2 ∧ near A n (m n)) ∧
    Tendsto (fun n ↦ (expected (l n) n - m n)/scale n) atTop (𝓝 0)

def pair (p : ℝ≥0∞) [Fact (1 ≤ p)] (l : ℕ → ℝ) (m : ℕ → ℕ) (μ ν : ℕ → Prob p) :=
  ∀ᶠ n in atTop, (μ n : Measure (Space p)) = B p (l n) n ∧ (ν n : Measure (Space p)) = F p n (m n)

def commonLimit : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ⊤ → ∀ {A : ℝ}, 0 ≤ A →
    ∀ {l : ℕ → ℝ} {m : ℕ → ℕ}, matchWindow A l m → ∀ {μ ν : ℕ → Prob p}, pair p l m μ ν →
    ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {ρ nuLimit : Prob p},
    Tendsto (μ ∘ φ) atTop (𝓝 ρ) → Tendsto (ν ∘ φ) atTop (𝓝 nuLimit) → ρ = nuLimit

def jointSubsequence : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ {A : ℝ}, 0 ≤ A →
    ∀ {l : ℕ → ℝ} {m : ℕ → ℕ}, matchWindow A l m → ∀ {μ ν : ℕ → Prob p}, pair p l m μ ν →
    ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ ρ : Prob p, Tendsto (μ ∘ φ ∘ ψ) atTop (𝓝 ρ) ∧ Tendsto (ν ∘ φ ∘ ψ) atTop (𝓝 ρ)

def distance : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ {A : ℝ}, 0 ≤ A →
    ∀ {l : ℕ → ℝ} {m : ℕ → ℕ}, matchWindow A l m → ∀ {μ ν : ℕ → Prob p}, pair p l m μ ν →
    Tendsto (fun n ↦ levyProkhorovDist (μ n : Measure (Space p)) (ν n : Measure (Space p))) atTop (𝓝 0)

def allTests : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ {A : ℝ}, 0 ≤ A →
    ∀ {l : ℕ → ℝ} {m : ℕ → ℕ}, matchWindow A l m → ∀ {μ ν : ℕ → Prob p}, pair p l m μ ν →
    ∀ f : BoundedContinuousFunction (Space p) ℝ,
    Tendsto (fun n ↦ (∫ x, f x ∂(μ n : Measure (Space p))) -
      (∫ x, f x ∂(ν n : Measure (Space p)))) atTop (𝓝 0)

def useParam (l : ℕ → ℝ) (t : ℝ) := Tendsto (fun n ↦ (l n - 1)*Real.sqrt (scale n)) atTop (𝓝 t)

def useCount (m : ℕ → ℕ) (t : ℝ) := Tendsto (fun n ↦ (2*(m n:ℝ)-n)/scale n) atTop (𝓝 t)

def matchedDistance : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal →
    ∀ {l : ℕ → ℝ} {m : ℕ → ℕ} {t : ℝ}, useParam l t → useCount m t →
    Tendsto (fun n ↦ levyProkhorovDist (B p (l n) n) (F p n (m n))) atTop (𝓝 0)

def subsequenceEquivalence : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal → ∀ {A : ℝ}, 0 ≤ A →
    ∀ {l : ℕ → ℝ} {m : ℕ → ℕ}, matchWindow A l m → ∀ {μ ν : ℕ → Prob p}, pair p l m μ ν →
    ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ ρ : Prob p,
      Tendsto (μ ∘ φ) atTop (𝓝 ρ) ↔ Tendsto (ν ∘ φ) atTop (𝓝 ρ)

def criticalDistance : Prop :=
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 3/2 < p.toReal →
    Tendsto (fun n ↦ levyProkhorovDist (B p 1 n) (F p n (n/2))) atTop (𝓝 0)

def universalPair : Prop :=
  ∀ t : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : Measure (ℕ → ℝ), IsProbabilityMeasure η ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 3/2 < p.toReal → ∃ ρ : Prob p,
      η = (ρ : Measure (Space p)).map (fun x ↦ fun i ↦ x i) ∧
      ∀ (l : ℕ → ℝ) (m : ℕ → ℕ), useParam l t → useCount m t →
      ∀ μ ν : ℕ → Prob p, pair p l m μ ν →
      Tendsto (μ ∘ φ) atTop (𝓝 ρ) ∧ Tendsto (ν ∘ φ) atTop (𝓝 ρ)

end
end LinkTarget
