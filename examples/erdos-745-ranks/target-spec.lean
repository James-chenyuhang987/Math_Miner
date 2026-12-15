import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory
open scoped Topology Classical unitInterval

namespace RanksTarget
noncomputable section

def p (lam : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (lam/n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def prob (lam : ℝ) (n : ℕ) (P : Graph n → Prop) : ℝ :=
  (SimpleGraph.binomialRandom (Fin n) (p lam n)).real {G | P G}

def layer (n m : ℕ) := Finset.univ.filter (fun G : Graph n ↦ G.edgeSet.ncard = m)

def fixed (n m : ℕ) (P : Graph n → Prop) : ℝ :=
  ((layer n m).filter P).card / ((layer n m).card : ℝ)

def rank {n : ℕ} (G : Graph n) (r : ℕ) : ℕ :=
  let orders := (Finset.univ : Finset G.ConnectedComponent).val.map (fun C ↦ C.supp.ncard)
  if r = 0 then 0 else (orders.sort (· ≥ ·)).getD (r-1) 0

def count {n : ℕ} (G : Graph n) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset G.ConnectedComponent).filter fun C ↦ k ≤ C.supp.ncard).card

def threshold : Prop := ∀ {n r k : ℕ} (G : Graph n), 0 < r → 0 < k →
  (k ≤ rank G r ↔ r ≤ count G k)

def antitoneRank : Prop := ∀ {n i r : ℕ} (G : Graph n), 0 < i → i ≤ r → rank G r ≤ rank G i

def countBudget : Prop := ∀ {n : ℕ} (G : Graph n), n ≤ G.edgeSet.ncard + count G 1

def between (n r : ℕ) (c C : ℝ) (k : ℕ) : Prop :=
  c * ((n:ℝ)/r)^(2/3:ℝ) ≤ k ∧ (k:ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)

def allRanks (n : ℕ) (c C : ℝ) (G : Graph n) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ n → 0 < rank G r → between n r c C (rank G r)

def scale (n : ℕ) : ℝ := (n:ℝ) ^ (2/3:ℝ)

def fixedEach : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 → |(m:ℝ) - n/2| ≤ A * scale n →
      ∀ r : ℕ, 0 < r → m + r ≤ n → 1 - ε ≤ fixed n m (fun G ↦ between n r c C (rank G r))

def fixedJoint : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 → |(m:ℝ) - n/2| ≤ A * scale n →
      1 - ε ≤ fixed n m (fun G ↦ ∀ r : ℕ, 0 < r → m + r ≤ n → between n r c C (rank G r))

def fixedProfile : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 → |(m:ℝ) - n/2| ≤ A * scale n →
      1 - ε ≤ fixed n m (allRanks n c C)

def independentEach : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ {α : ℝ}, α < 1/2 → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ, |lam - 1| ≤ A / Real.sqrt (scale n) →
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ α*n → 1 - ε ≤ prob lam n (fun G ↦ between n r c C (rank G r))

def independentJoint : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ {α : ℝ}, α < 1/2 → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ, |lam - 1| ≤ A / Real.sqrt (scale n) →
      1 - ε ≤ prob lam n (fun G ↦ ∀ r : ℕ, 0 < r → (r:ℝ) ≤ α*n → between n r c C (rank G r))

def independentProfile : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ, |lam - 1| ≤ A / Real.sqrt (scale n) →
      1 - ε ≤ prob lam n (allRanks n c C)

abbrev Arc (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Labelled (n : ℕ) := Finset (Arc n)
def adj {n : ℕ} (G : Labelled n) (u v : Fin n) : Prop :=
  ∃ e ∈ G, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)
def component {n : ℕ} (G : Labelled n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Relation.ReflTransGen (adj G) v)
def listRank {n : ℕ} (G : Labelled n) (r : ℕ) : ℕ :=
  let S := Finset.univ.image (component G)
  if r = 0 then 0 else
    (Finset.range (n+1)).sup fun h ↦ if r ≤ (S.filter fun s ↦ h ≤ s.card).card then h else 0

def measureM (n m : ℕ) (P : Labelled n → Prop) : ℝ :=
  let Ω := ((Finset.univ : Finset (Arc n)).powerset).filter (fun H ↦ H.card = m)
  (Ω.filter P).card / (Ω.card : ℝ)

def sameLaw : Prop :=
  ∀ (n m : ℕ) (P : (ℕ → ℕ) → Prop), measureM n m (fun G ↦ P (listRank G)) =
    fixed n m (fun G ↦ P (rank G))

def pairSequence : Prop :=
  ∀ (M : ℕ → ℕ) (t : ℝ), (∀ᶠ n in atTop, M n ≤ n.choose 2) →
    Tendsto (fun n : ℕ ↦ (2 * (M n : ℝ) - n) / scale n) atTop (𝓝 t) →
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
      1 - ε ≤ measureM n (M n) (fun G ↦ ∀ r : ℕ, 0 < r → M n + r ≤ n →
        between n r c C (listRank G r))

end
end RanksTarget
