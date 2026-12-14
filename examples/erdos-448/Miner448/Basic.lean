/-
Adapted for Math Miner, Lean 4.30.0. Apache-2.0, see LICENSE.upstream.
Finite estimates from Ali Uyar / open-math-agents (29d2466aae6d).
Module boundaries and visibility changed. Factorization and split tactics ported.
-/
/- Copyright 2025, 2026 The Formal Conjectures Authors. Apache-2.0.
Density definitions and tauPlus from formal-conjectures d9f6ffa8dd7f.
The positive integer interface (Stage4) is from SpringSense, 7222fb34e476.
Copyright (c) 2026 Jingxuan Ding, MIT license in LICENSE.upstream. -/
import Mathlib
open Filter
open scoped Topology
namespace Set
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

theorem partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : S.partialDensity A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ inter_subset_right

noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ S.partialDensity A b
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)
end Set
namespace Erdos448
def tauPlus (n : ℕ) : ℕ := (n.divisors.image (Nat.log 2)).card
end Erdos448

namespace Erdos448.Stage4

open Filter Finset Set
open scoped BigOperators Topology

noncomputable section

abbrev PosNat := {n : ℕ // 0 < n}

def divisorSet (n : PosNat) : Finset ℕ := n.1.divisors

def tau (n : PosNat) : ℕ := (divisorSet n).card

def OccupiesBin (n : PosNat) (theta : ℝ) (k : ℕ) : Prop :=
  ∃ d ∈ divisorSet n,
    theta ^ k ≤ (d : ℝ) ∧ (d : ℝ) < theta ^ (k + 1)

def occupiedBins (n : PosNat) (theta : ℝ) : Finset ℕ :=
  by
    classical
    exact if 1 < theta then
      (Finset.range (Nat.ceil (Real.log n.1 / Real.log theta) + 1)).filter
        fun k => OccupiesBin n theta k
    else ∅

def tauPlus (n : PosNat) (theta : ℝ) : ℕ :=
  (occupiedBins n theta).card

def prefixCount (A : Set ℕ) (x : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.range x).filter fun n => 0 < n ∧ n ∈ A).card

def prefixDensity (A : Set ℕ) (x : ℕ) : ℝ :=
  (prefixCount A x : ℝ) / x

def HasNaturalDensity (A : Set ℕ) (delta : ℝ) : Prop :=
  Tendsto (prefixDensity A) atTop (nhds delta)

def strictEvent (epsilon : ℝ) : Set ℕ :=
  {n | if hn : 0 < n then
      (tauPlus ⟨n, hn⟩ 2 : ℝ) < epsilon * tau ⟨n, hn⟩
    else False}

def OriginalClaim : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → HasNaturalDensity (strictEvent epsilon) 1

def NegativeAnswer : Prop := ¬ OriginalClaim

end
end Erdos448.Stage4

namespace OMA.HT448

open Erdos448 Filter Set
open scoped Topology

def Powerful (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d

def bad (t : ℝ) : Set ℕ := {m | (tauPlus m : ℝ) < t * m.divisors.card}

def squareBad (t : ℝ) : Set ℕ := {m | Squarefree m ∧ m ∈ bad t}

def energy (n : ℕ) : ℕ :=
  ∑ k ∈ n.divisors.image (Nat.log 2), ((n.divisors.filter (fun d => Nat.log 2 d = k)).card)^2

noncomputable def initialSegment (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (· ∈ A)

theorem initialSegment_card_le (A : Set ℕ) (X : ℕ) :
    (initialSegment A X).card ≤ X := by
  classical
  simpa [initialSegment] using
    (Finset.card_filter_le (Finset.Icc 1 X) (fun n => n ∈ A))

def collisionPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z => Nat.log 2 z.1 = Nat.log 2 z.2

def reducedPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z =>
    z.1.Coprime z.2 ∧ z.1*z.2 ∣ n ∧ z.1 < 2*z.2 ∧ z.2 < 2*z.1

noncomputable def reducedSum (n : ℕ) : ℝ :=
  ∑ z ∈ reducedPairs n, 1 / ((z.1*z.2).divisors.card : ℝ)

end OMA.HT448

def Miner448.low (t : ℝ) : Set ℕ :=
  {n | 0 < n ∧ (Erdos448.tauPlus n : ℝ) ≤ t * n.divisors.card}
