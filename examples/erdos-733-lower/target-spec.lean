/- Independent restatement of Formal Conjectures, Erdős #733 and Erdős (1981), formula (2).
   Adapted from the Formal Conjectures Authors (2026), Apache-2.0. -/
import Mathlib

namespace FullTarget

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Line := {l : AffineSubspace ℝ Plane //
  (l : Set Plane).Nonempty ∧ Module.finrank ℝ l.direction = 1}

open Classical in
noncomputable def sizeOn (P : Finset Plane) (l : Line) : ℕ :=
  (P.filter fun p => p ∈ l.val).card

def sequences (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Plane, P.card = n ∧ ∃ L : Finset Line,
    (∀ l ∈ L, 2 ≤ sizeOn P l) ∧ X = (L.val.map (sizeOn P)).sort (· ≤ ·)}

open Filter

def full (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Plane, P.card = n ∧ ∃ L : Finset Line,
    (∀ l : Line, l ∈ L ↔ 2 ≤ sizeOn P l) ∧ X = (L.val.map (sizeOn P)).sort (· ≤ ·)}

def realization : Prop :=
  ∀ {M : Multiset ℕ} {n : ℕ}, (∀ k ∈ M, 3 ≤ k) → M.sum ≤ n →
    ∃ X ∈ full n, Multiset.filter (3 ≤ ·) (X : Multiset ℕ) = M

def finiteBoth : Prop :=
  ∀ n : ℕ, (full n).Finite ∧ (sequences n).Finite ∧ (full n).ncard ≤ (sequences n).ncard

def partitions : Prop :=
  ∀ n : ℕ, Fintype.card n.Partition ≤ (n / 2 + 1) * (full n).ncard

def rectangle : Prop :=
  ∀ n r s : ℕ, r * (s + 6) ≤ 2 * n → (s + r).choose r ≤ 2 * (full n).ncard

def central : Prop :=
  ∀ n r : ℕ, r * (r + 6) ≤ 2 * n → r.centralBinom ≤ 2 * (full n).ncard

def positive : Prop :=
  ∀ n : ℕ, 1 ≤ (full n).ncard

def explicitLower : Prop :=
  ∀ {n : ℕ}, 25 ≤ n →
    Real.sqrt 2 * Real.log 4 * Real.sqrt n - (4 * Real.log 4 + Real.log n) <
      Real.log (full n).ncard

def asymptoticLower : Prop :=
  ∀ {c : ℝ}, c < Real.sqrt 2 * Real.log 4 →
    ∀ᶠ n : ℕ in atTop, Real.exp (c * Real.sqrt n) < ((full n).ncard : ℝ)

def bothVersions : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, c < Real.sqrt 2 * Real.log 4 →
    ∀ᶠ n : ℕ in atTop, (full n).Finite ∧ (sequences n).Finite ∧
      Real.exp (c * Real.sqrt n) < ((full n).ncard : ℝ) ∧
      (full n).ncard ≤ (sequences n).ncard ∧
      ((sequences n).ncard : ℝ) < Real.exp (C * Real.sqrt n)

def formulaTwo : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, (full n).Finite ∧
    Real.exp (c * Real.sqrt n) < ((full n).ncard : ℝ) ∧ ((full n).ncard : ℝ) < Real.exp (C * Real.sqrt n)

def bounds : Prop :=
  let a : ℕ → ℝ := fun n => Real.log (full n).ncard / Real.sqrt n
  ∃ C : ℝ, 0 < C ∧ Real.sqrt 2 * Real.log 4 ≤ liminf a atTop ∧
    liminf a atTop ≤ limsup a atTop ∧ limsup a atTop ≤ C

end FullTarget
