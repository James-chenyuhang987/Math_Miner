/- Independent restatement of Formal Conjectures, Erdős #733 and ST (1983), Theorem 4.
   Adapted from the Formal Conjectures Authors (2026), Apache-2.0. -/
import Mathlib

namespace Erdos733Target

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Line := {l : AffineSubspace ℝ Plane //
  (l : Set Plane).Nonempty ∧ Module.finrank ℝ l.direction = 1}

open Classical in
noncomputable def sizeOn (P : Finset Plane) (l : Line) : ℕ :=
  (P.filter fun p => p ∈ l.val).card

def sequences (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Plane, P.card = n ∧ ∃ L : Finset Line,
    (∀ l ∈ L, 2 ≤ sizeOn P l) ∧ X = (L.val.map (sizeOn P)).sort (· ≤ ·)}

def rich : Prop :=
  ∀ (P : Finset Plane) (k : ℕ), 2 ≤ k →
    let R := {l : Line | k ≤ sizeOn P l}
    R.Finite ∧ (k ^ 2 ≤ P.card → k ^ 3 * R.ncard ≤ 2304 * P.card ^ 2) ∧
      (P.card ≤ k ^ 2 → k * R.ncard ≤ 2304 * P.card)

def exponential : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (sequences n).Finite ∧
    ((sequences n).ncard : ℝ) ≤ Real.exp (C * Real.sqrt n)

def binary : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (sequences n).Finite ∧
    ((sequences n).ncard : ℝ) < (2 : ℝ) ^ (C * Real.sqrt n)

end Erdos733Target
