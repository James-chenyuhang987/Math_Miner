import Mathlib

open Finset
open scoped Classical
namespace HTarget
noncomputable section

def ind {α : Type} (H : Finset (Finset α)) (I : Finset α) : Prop :=
  ∀ E ∈ H, ¬ E ⊆ I

def cover {α : Type} (U : Finset α) (r : ℕ) (p : ℝ) (H : Finset (Finset α)) (C : Finset α) :=
  C ⊆ U ∧ ∃ G : Finset (Finset α),
    (∀ B ∈ G, B ⊆ C ∧ 2 ≤ B.card ∧ B.card ≤ r) ∧
    (∑ B ∈ G, p ^ B.card) ≤ p * C.card ∧
    ∀ E ∈ H, E ⊆ C → ∃ B ∈ G, B ⊆ E

def theoremA : Prop :=
  ∀ {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {H : Finset (Finset α)} {p : ℝ},
    1 ≤ r → 0 < p → p ≤ 1 / (8 * (r:ℝ)^2) →
    (∀ E ∈ H, E ⊆ U ∧ E.card = r) →
    ∃ (T : Finset (Finset α)) (g f : Finset α → Finset α),
      (∀ I ⊆ U, ind H I → g I ∈ T ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ T, S ⊆ U ∧ (S.card:ℝ) ≤ 8 * r^2 * p * U.card ∧ cover U r p H (f S)

def decoding : Prop :=
  ∀ {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {H : Finset (Finset α)} {p : ℝ},
    1 ≤ r → 0 < p → p ≤ 1 / (8 * (r:ℝ)^2) →
    (∀ E ∈ H, E ⊆ U ∧ E.card = r) →
    ∃ f : Finset α → Finset α, ∀ I ⊆ U, ind H I →
      ∃ S ⊆ I, (S.card : ℝ) ≤ 8 * r^2 * p * U.card ∧
        ∃ C, I ⊆ C ∧ cover U r p H C ∧ ∀ J, S ⊆ J → J ⊆ I → f J = C

def family : Prop :=
  ∀ {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {H : Finset (Finset α)} {p : ℝ},
    1 ≤ r → 0 < p → p ≤ 1 / (8 * (r:ℝ)^2) →
    (∀ E ∈ H, E ⊆ U ∧ E.card = r) →
    ∃ A : Finset (Finset α), A.card ≤ (U.card+1)^⌊8 * (r:ℝ)^2 * p * U.card⌋₊ ∧
      (∀ C ∈ A, cover U r p H C) ∧
      ∀ I ⊆ U, ind H I → ∃ C ∈ A, I ⊆ C

def small : Prop :=
  ∀ {α : Type} [DecidableEq α] (U : Finset α) (k : ℕ),
    (U.powerset.filter fun S => S.card ≤ k).card ≤ (U.card + 1)^k

def reduced {α : Type} (U : Finset α) (r : ℕ) (H : Finset (Finset α)) :=
  (∀ E ∈ H, E ⊆ U ∧ 0 < E.card ∧ E.card ≤ r) ∧
    ∀ E ∈ H, ∀ D ∈ H, E ⊆ D → E = D

def subedges {α : Type} (H F : Finset (Finset α)) (u : ℕ) :=
  F.Nonempty ∧ 0 < u ∧ ∀ B ∈ F, B.card = u ∧ ∃ E ∈ H, B ⊂ E

def decrease : Prop :=
  ∀ {α : Type} [DecidableEq α] {U : Finset α} {r u : ℕ} {H F : Finset (Finset α)},
    reduced U r H → subedges H F u →
      (U.powerset.filter (ind (H.filter (ind F) ∪ F))).card <
        (U.powerset.filter (ind H)).card

def potential : Prop :=
  ∀ {α : Type} [DecidableEq α] {p : ℝ} {U : Finset α}
    {H F : Finset (Finset α)} {r u : ℕ},
    1 ≤ r → 0 < p → reduced U r H →
    (∀ j < r, ∀ M : Finset α, 0 < M.card → M.card < j →
      (∑ E ∈ H with E.card = j ∧ M ⊆ E, p ^ E.card) ≤ 2 * (1 / (4 * (r:ℝ))) * p ^ M.card) →
    subedges H F u → u < r →
      (∑ E ∈ H with E.card < r, p ^ E.card) + (∑ B ∈ F, p ^ B.card) / 2 ≤
        ∑ E ∈ H.filter (ind F) ∪ F with E.card < r, p ^ E.card
end
end HTarget
