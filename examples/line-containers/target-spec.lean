import Mathlib

open Finset
open scoped Classical

namespace LineTarget
noncomputable section

def binom : Prop :=
  ∀ {s r t : ℕ}, r ≤ s → t ≤ r →
    (s-t).choose (r-t) * s^t ≤ s.choose r * r^t

def cost : Prop :=
  ∀ {α : Type} [DecidableEq α] {B : Finset α} {r : ℕ} {A : Finset (Finset α)}
    {h z p : ℝ}, 0 < h → 1 ≤ z → h ≤ B.card → p*h*z = r → r ≤ B.card →
    (∀ E ∈ A, E ⊆ B ∧ 1 ≤ E.card ∧ E.card ≤ r) →
    (∀ X ∈ powersetCard r B, ∃ E ∈ A, E ⊆ X) →
    (B.card:ℝ) ≤ (∑ E ∈ A, p^E.card) * h * z^r

def unique : Prop :=
  ∀ {α ι : Type} [DecidableEq α] {J : Finset ι} {L : ι → Finset α}
    {G : Finset (Finset α)} {p : ℝ}, 0 ≤ p → ∀ C : Finset α,
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (L i ∩ L j).card ≤ 1) →
    (∀ E ∈ G, 2 ≤ E.card) →
    (∑ j ∈ J, ∑ E ∈ G with E ⊆ C ∩ L j, p^E.card) ≤ ∑ E ∈ G, p^E.card

def oneStep : Prop :=
  ∀ {α ι : Type} [DecidableEq α] {q r : ℕ} {U : Finset α}
    {J : Finset ι} {L : ι → Finset α} {z : ℝ}, 1 ≤ r → 8 * (r:ℝ)^2 ≤ z →
    0 < q → 2 * (r:ℝ) * z^r ≤ q → 8*r*q < U.card → J.card ≤ 2*q^2 →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (L i ∩ L j).card ≤ 1) →
    (∀ X ⊆ U, q * X.card ≤ ∑ j ∈ J, (X ∩ L j).card) →
    ∃ A : Finset (Finset α), A.card ≤ (U.card + 1)^⌊64 * (r:ℝ)^3 * q / z⌋₊ ∧
      (∀ C ∈ A, C ⊆ U ∧ 2*C.card ≤ U.card) ∧
      ∀ I ⊆ U, (∀ j ∈ J, (I ∩ L j).card < r) → ∃ C ∈ A, I ⊆ C

def allSteps : Prop :=
  ∀ {α ι : Type} [DecidableEq α] {q r t : ℕ} {U : Finset α}
    {J : Finset ι} {L : ι → Finset α} {z : ℝ}, 1 ≤ r → 8 * (r:ℝ)^2 ≤ z →
    0 < q → 2 * (r:ℝ) * z^r ≤ q → U.card ≤ 8*r*q*2^t → J.card ≤ 2*q^2 →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (L i ∩ L j).card ≤ 1) →
    (∀ X ⊆ U, q * X.card ≤ ∑ j ∈ J, (X ∩ L j).card) →
    ∃ A : Finset (Finset α), A.card ≤ (U.card + 1)^(⌊64 * (r:ℝ)^3 * q / z⌋₊ * t) ∧
      (∀ C ∈ A, C ⊆ U ∧ C.card ≤ 8*r*q) ∧
      ∀ I ⊆ U, (∀ j ∈ J, (I ∩ L j).card < r) → ∃ C ∈ A, I ⊆ C

end
end LineTarget
