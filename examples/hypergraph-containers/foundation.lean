import Mathlib

open Finset
open scoped Classical

namespace HC
noncomputable section

abbrev Fam (α : Type) := Finset (Finset α)

def a (r : ℕ) : ℝ := 1 / (4 * r)
def mass {α : Type} (p : ℝ) (H : Fam α) := ∑ E ∈ H, p ^ E.card

def free {α : Type} (H : Fam α) (I : Finset α) :=
  ∀ E ∈ H, ¬ E ⊆ I

def legal {α : Type} (U : Finset α) (H : Fam α) :=
  U.powerset.filter (free H)

def refines {α : Type} (K H : Fam α) :=
  ∀ E ∈ H, ∃ F ∈ K, F ⊆ E

def clean {α : Type} (U : Finset α) (r : ℕ) (H : Fam α) :=
  (∀ E ∈ H, E ⊆ U ∧ 0 < E.card ∧ E.card ≤ r) ∧
    ∀ E ∈ H, ∀ B ∈ H, E ⊆ B → E = B

def move {α : Type} [DecidableEq α] (H F : Fam α) :=
  H.filter (free F) ∪ F

def low {α : Type} (r : ℕ) (H : Fam α) :=
  H.filter fun E => E.card < r

def topEdges {α : Type} (H : Fam α) :=
  H.filter fun E => 2 ≤ E.card

def out {α : Type} [DecidableEq α] (U : Finset α) (H : Fam α) :=
  U.filter fun x => {x} ∉ H

def layer {α : Type} [DecidableEq α] (H : Fam α) (j : ℕ) (M : Finset α) :=
  H.filter fun E => E.card = j ∧ M ⊆ E

def tailSet {α : Type} [DecidableEq α] (H : Fam α) (t : ℕ) (L : Finset α) :=
  (layer H t L).image fun E => E \ L

def light {α : Type} [DecidableEq α] (r : ℕ) (p : ℝ) (H : Fam α) :=
  ∀ j < r, ∀ M : Finset α, 0 < M.card → M.card < j →
    mass p (layer H j M) ≤ 2 * a r * p ^ M.card

def heavy {α : Type} [DecidableEq α] (r : ℕ) (p : ℝ) (H : Fam α)
    (t : ℕ) (L : Finset α) :=
  t ≤ r ∧ 0 < L.card ∧ L.card < t ∧
    a r * p ^ L.card < mass p (layer H t L)

def best {α : Type} [DecidableEq α] (r : ℕ) (p : ℝ) (H : Fam α)
    (t : ℕ) (L : Finset α) :=
  heavy r p H t L ∧
  (∀ j < t, ∀ M : Finset α, 0 < M.card → M.card < j →
    mass p (layer H j M) ≤ a r * p ^ M.card) ∧
  (∀ M : Finset α, L.card < M.card → M.card < t →
    mass p (layer H t M) ≤ a r * p ^ M.card)

def fresh {α : Type} (H F : Fam α) (u : ℕ) :=
  F.Nonempty ∧ 0 < u ∧ ∀ B ∈ F, B.card = u ∧ ∃ E ∈ H, B ⊂ E

def certified {α : Type} [DecidableEq α] (U : Finset α) (r : ℕ) (p : ℝ)
    (H : Fam α) (C : Finset α) :=
  C ⊆ U ∧ ∃ G : Fam α, (∀ E ∈ G, E ⊆ C ∧ 2 ≤ E.card ∧ E.card ≤ r) ∧
    mass p G ≤ p * C.card ∧ ∀ E ∈ H, E ⊆ C → ∃ B ∈ G, B ⊆ E

def coding {α : Type} [DecidableEq α] (U : Finset α) (r : ℕ) (p : ℝ) (H : Fam α) :=
  ∃ d : Finset α → Finset α, ∀ I ⊆ U, free H I →
    ∃ S ⊆ I, (S.card:ℝ) + 8 * r^2 * mass p (low r H) ≤ 8 * r^2 * p * U.card ∧
      ∃ C, I ⊆ C ∧ certified U r p H C ∧ ∀ J, S ⊆ J → J ⊆ I → d J = C

end
end HC
