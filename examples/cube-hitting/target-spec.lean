import Mathlib

open Finset Real
open scoped Classical

namespace HitTarget
noncomputable section

def b {α : Type} (p : ℝ) (F X : Finset α) : ℝ :=
  if Disjoint X F then p * 2 ^ F.card else 0

def w {α ι : Type} (p : ℝ) (S : ι → Finset α) (I : Finset ι) (X : Finset α) :=
  ∏ j ∈ I, (1 - b p (S j) X)

def fixed : Prop :=
  ∀ {α : Type} [DecidableEq α] (p : ℝ) {U F : Finset α}, F ⊆ U →
    ∀ f : Finset α → ℝ, (∀ Y Z, Z ⊆ F → f (Y ∪ Z) = f Y) →
    ∑ X ∈ U.powerset, b p F X * f X = p * ∑ X ∈ U.powerset, f X

def monotone : Prop :=
  ∀ {α : Type} [DecidableEq α] {p : ℝ}, 0 ≤ p →
    ∀ {U F : Finset α}, F ⊆ U → ∀ {f : Finset α → ℝ}, Monotone f →
    ∑ X ∈ U.powerset, b p F X * f X ≤ p * ∑ X ∈ U.powerset, f X

def second : Prop :=
  ∀ {α : Type} [DecidableEq α] {p : ℝ}, 0 ≤ p →
    ∀ {U F G : Finset α}, F ⊆ U → G ⊆ U →
    ∀ {f : Finset α → ℝ}, Monotone f →
    ∑ X ∈ U.powerset, b p F X * b p G X * f X ≤
      p * (p * 2 ^ (F ∩ G).card) * ∑ X ∈ U.powerset, f X

def step : Prop :=
  ∀ {α ι : Type} [DecidableEq α] {p : ℝ}, 0 ≤ p →
    ∀ {U : Finset α} {S : ι → Finset α} {I : Finset ι} (i : ι), S i ⊆ U →
    (∀ j ∈ I, S j ⊆ U) → (∀ j ∈ I, p * 2 ^ (S j).card ≤ 1) →
    (∑ j ∈ I with ¬ Disjoint (S i) (S j), p * 2 ^ (S i ∩ S j).card) ≤ 1/2 →
    p / 2 * (∑ X ∈ U.powerset, w p S I X) ≤
      ∑ X ∈ U.powerset, b p (S i) X * w p S I X

def productBound : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι] {p : ℝ}, 0 ≤ p →
    ∀ {U : Finset α} {S : ι → Finset α} {I : Finset ι},
    (∀ i ∈ I, S i ⊆ U) → (∀ i ∈ I, p * 2 ^ (S i).card ≤ 1) →
    (∀ i ∈ I, (∑ j ∈ I.erase i with ¬ Disjoint (S i) (S j),
      p * 2 ^ (S i ∩ S j).card) ≤ 1/2) →
    ((U.powerset.filter fun X => ∀ j ∈ I, ¬ Disjoint X (S j)).card : ℝ) ≤
      (1 - p / 2) ^ I.card * 2 ^ U.card

def exponential : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι] {p : ℝ}, 0 ≤ p →
    ∀ {U : Finset α} {S : ι → Finset α} {I : Finset ι},
    (∀ i ∈ I, S i ⊆ U) → (∀ i ∈ I, p * 2 ^ (S i).card ≤ 1) →
    (∀ i ∈ I, (∑ j ∈ I.erase i with ¬ Disjoint (S i) (S j),
      p * 2 ^ (S i ∩ S j).card) ≤ 1/2) →
    ((U.powerset.filter fun X => ∀ j ∈ I, ¬ Disjoint X (S j)).card : ℝ) ≤
      exp (-(I.card : ℝ) * p / 2) * 2 ^ U.card

def boundedDegree : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι] {p : ℝ}, 0 ≤ p →
    ∀ {U : Finset α} {S : ι → Finset α} {I : Finset ι} {t d D : ℕ},
    (∀ i ∈ I, S i ⊆ U) → (∀ i ∈ I, (S i).card ≤ t) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ d) →
    (∀ i ∈ I, ((I.erase i).filter fun j => ¬ Disjoint (S i) (S j)).card ≤ D) →
    p * 2 ^ t ≤ 1 → D * (p * 2 ^ d) ≤ 1/2 →
    ((U.powerset.filter fun X => ∀ j ∈ I, ¬ Disjoint X (S j)).card : ℝ) ≤
      exp (-(I.card : ℝ) * p / 2) * 2 ^ U.card

end
end HitTarget
