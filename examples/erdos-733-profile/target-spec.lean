/- Independent restatement of Formal Conjectures, Erdős #733 and Erdős (1981), formula (2).
   Adapted from the Formal Conjectures Authors (2026), Apache-2.0. -/
import Mathlib

namespace ProfileTarget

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

open scoped Topology

def compressed (X : List ℕ) : Multiset ℕ := Multiset.filter (3 ≤ ·) (X : Multiset ℕ)
def sizes (n : ℕ) := compressed '' full n
noncomputable def num (n : ℕ) := (full n).ncard
noncomputable def a (n : ℕ) : ℝ := Real.log (num n) / Real.sqrt n
def w (k : ℕ) := k * (k-1)
def ordered (M : Multiset ℕ) := (M.map w).sum

def pairs : Prop :=
  ∀ {n : ℕ} {X : List ℕ}, X ∈ full n → ordered (X : Multiset ℕ) = n * (n-1)

def reconstruct : Prop :=
  ∀ {n : ℕ} {X : List ℕ}, X ∈ full n → (X : Multiset ℕ) =
    compressed X + Multiset.replicate ((w n - ordered (compressed X)) / 2) 2

def noLoss : Prop :=
  ∀ n : ℕ, Set.InjOn compressed (full n)

def count : Prop :=
  ∀ n : ℕ, (sizes n).Finite ∧ (sizes n).ncard = num n

def nested : Prop := Monotone sizes

def pad : Prop :=
  ∀ {n m : ℕ}, n ≤ m → ∀ {X : List ℕ}, X ∈ full n →
    ∃ Y ∈ full m, (Y : Multiset ℕ) = (X : Multiset ℕ) + Multiset.replicate ((w m - w n) / 2) 2

def increasing : Prop := Monotone num
def strict : Prop := ∀ {n m : ℕ}, n < m → 3 ≤ m → num n < num m
def small : Prop := ∀ n : ℕ, num n = 1 ↔ n ≤ 2

def gap : Prop :=
  ∀ {s : ℕ → ℕ}, Tendsto s atTop atTop →
    Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1) →
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ n m : ℕ, s i ≤ n → n ≤ m → m ≤ s (i+1) →
      a n < a m + ε

def sampling : Prop :=
  ∀ {s : ℕ → ℕ}, StrictMono s →
    Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1) →
    ∀ c : ℝ, Tendsto a atTop (𝓝 c) ↔ Tendsto (a ∘ s) atTop (𝓝 c)

def sampleLimits : Prop :=
  ∀ {s : ℕ → ℕ}, StrictMono s →
    Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1) →
    ∀ x : ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => a (s (φ i))) atTop (𝓝 x)) ↔
      x ∈ Set.Icc (liminf a atTop) (limsup a atTop)

def powers : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ c : ℝ,
    Tendsto a atTop (𝓝 c) ↔ Tendsto (fun i : ℕ => a (i^k)) atTop (𝓝 c)

def powerLimits : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ x : ℝ,
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => a ((φ i)^k)) atTop (𝓝 x)) ↔
      x ∈ Set.Icc (liminf a atTop) (limsup a atTop)

def allLimits : Prop :=
  ∀ x : ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 x)) ↔
    x ∈ Set.Icc (liminf a atTop) (limsup a atTop)

def closedInterval : Prop :=
  ∃ u v : ℝ, Real.sqrt 2 * Real.log 4 ≤ u ∧ u ≤ v ∧
    ∀ s : ℕ → ℕ, StrictMono s → Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1) →
      ∀ x : ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => a (s (φ i))) atTop (𝓝 x)) ↔
        x ∈ Set.Icc u v

end ProfileTarget
