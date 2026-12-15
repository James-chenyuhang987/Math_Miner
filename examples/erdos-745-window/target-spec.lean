import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory
open scoped Topology Classical unitInterval

namespace WindowTarget
noncomputable section

def p (lam : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (lam/n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def prob (lam : ℝ) (n : ℕ) (P : Graph n → Prop) : ℝ :=
  (SimpleGraph.binomialRandom (Fin n) (p lam n)).real {G | P G}

def layer (n m : ℕ) := Finset.univ.filter (fun G : Graph n ↦ G.edgeSet.ncard = m)

def fixed (n m : ℕ) (P : Graph n → Prop) : ℝ :=
  ((layer n m).filter P).card / ((layer n m).card : ℝ)

def second {n : ℕ} (G : Graph n) : ℕ :=
  let orders := (Finset.univ : Finset G.ConnectedComponent).val.map (fun C ↦ C.supp.ncard)
  (orders.sort (· ≥ ·)).getD 1 0

def edgeLaw : Prop :=
  ∀ (lam : ℝ) (n m : ℕ), prob lam n (fun G ↦ G.edgeSet.ncard = m) =
    ((n.choose 2).choose m : ℕ) * ((p lam n : ℝ)^m * (1 - (p lam n : ℝ))^(n.choose 2 - m))

def conditional : Prop :=
  ∀ (lam : ℝ) (n m : ℕ) (P : Graph n → Prop),
    0 < prob lam n (fun G ↦ G.edgeSet.ncard = m) →
    prob lam n (fun G ↦ G.edgeSet.ncard = m ∧ P G) / prob lam n (fun G ↦ G.edgeSet.ncard = m) =
      fixed n m P

def mixture : Prop :=
  ∀ (lam : ℝ) (n : ℕ) (P : Graph n → Prop),
    prob lam n P = ∑ m ∈ Finset.range (n.choose 2 + 1),
      prob lam n (fun G ↦ G.edgeSet.ncard = m) * fixed n m P

def μ (lam : ℝ) (n : ℕ) : ℝ := (n.choose 2 : ℕ) * (p lam n : ℝ)

def concentration : Prop :=
  ∀ (lam : ℝ) (n : ℕ) {w : ℝ}, 0 < w →
    prob lam n (fun G ↦ w ≤ |(G.edgeSet.ncard : ℝ) - μ lam n|) ≤
      μ lam n * (1 - (p lam n : ℝ)) / w^2

def transport : Prop :=
  ∀ (lam : ℝ) (n : ℕ) {w d : ℝ}, 0 < w → 0 ≤ d →
    ∀ P : Graph n → Prop, (∀ m ∈ (Finset.range (n.choose 2 + 1)).filter
      (fun m : ℕ ↦ |(m:ℝ) - μ lam n| < w), fixed n m P ≤ d) →
      prob lam n P ≤ d + μ lam n * (1 - (p lam n : ℝ)) / w^2

def goodSlice : Prop :=
  ∀ (lam : ℝ) (n : ℕ) (indices : Finset ℕ) (P : Graph n → Prop) {δ : ℝ}, 0 < δ →
    prob lam n P / δ < prob lam n (fun G ↦ G.edgeSet.ncard ∈ indices) →
      ∃ m ∈ indices, fixed n m P < δ

def criticalVariance : Prop :=
  ∀ {n : ℕ}, 0 < n → μ 1 n * (1 - (p 1 n : ℝ)) ≤ (n : ℝ)/2

def scale (n : ℕ) : ℝ := (n:ℝ) ^ (2/3:ℝ)
def between (n : ℕ) (c C : ℝ) (k : ℕ) : Prop :=
  c * scale n ≤ (k:ℝ) ∧ (k:ℝ) ≤ C * scale n

def fixedWindow : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 → |(m:ℝ) - n/2| ≤ A * scale n →
      1 - ε ≤ fixed n m (fun G ↦ between n c C (second G))

def independentWindow : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ, |lam - 1| ≤ A / Real.sqrt (scale n) →
      1 - ε ≤ prob lam n (fun G ↦ between n c C (second G))

abbrev Arc (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Labelled (n : ℕ) := Finset (Arc n)
def adj {n : ℕ} (G : Labelled n) (u v : Fin n) : Prop :=
  ∃ e ∈ G, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)
def component {n : ℕ} (G : Labelled n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Relation.ReflTransGen (adj G) v)
def rankTwo {n : ℕ} (G : Labelled n) : ℕ :=
  let S := Finset.univ.image (component G)
  (Finset.range (n+1)).sup fun h ↦ if 2 ≤ (S.filter fun s ↦ h ≤ s.card).card then h else 0
def measureM (n m : ℕ) (P : Labelled n → Prop) : ℝ :=
  let Ω := ((Finset.univ : Finset (Arc n)).powerset).filter (fun H ↦ H.card = m)
  (Ω.filter P).card / (Ω.card : ℝ)

def sameDistribution : Prop :=
  ∀ (n m : ℕ) (P : ℕ → Prop), measureM n m (fun G ↦ P (rankTwo G)) =
    fixed n m (fun G ↦ P (second G))

def criticalSequence : Prop :=
  ∀ (M : ℕ → ℕ) (t : ℝ), (∀ᶠ n in atTop, M n ≤ n.choose 2) →
    Tendsto (fun n : ℕ ↦ (2 * (M n : ℝ) - n) / scale n) atTop (𝓝 t) →
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
      1 - ε ≤ measureM n (M n) (fun G ↦ between n c C (rankTwo G))

end
end WindowTarget
