/- Independent restatement of Formal Conjectures, Erdős #733 and Erdős (1981), formula (2).
   Adapted from the Formal Conjectures Authors (2026), Apache-2.0. -/
import Mathlib

namespace PencilTarget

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

noncomputable section

def rich (P : Finset Plane) (M : Multiset ℕ) : Prop :=
  ∃ R : Finset Line, (∀ j : Line, j ∈ R ↔ 3 ≤ sizeOn P j) ∧ R.val.map (sizeOn P) = M

def star (P : Finset Plane) (o : Plane) : Prop :=
  ∀ l : Line, 3 ≤ sizeOn P l → o ∈ l.val

def central (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Plane, P.card = n ∧ (∃ o ∈ P, star P o) ∧
    ∃ L : Finset Line, (∀ j : Line, j ∈ L ↔ 2 ≤ sizeOn P j) ∧
      X = (L.val.map (sizeOn P)).sort (· ≤ ·)}

def compress (X : List ℕ) : Multiset ℕ := Multiset.filter (3 ≤ ·) (X : Multiset ℕ)
def shift (M : Multiset ℕ) : Multiset ℕ := (M.filter (2 ≤ ·)).map Nat.succ
def count (n : ℕ) := (full n).ncard
def a (n : ℕ) : ℝ := Real.log (count n) / Real.sqrt n
def C := Real.pi * Real.sqrt (2/3)

def construction : Prop :=
  ∀ (s : Multiset ℕ) (o : Plane), ∃ P : Finset Plane, P.card = s.sum + 1 ∧
    o ∈ P ∧ star P o ∧ rich P (shift s)

def cost : Prop :=
  ∀ {P : Finset Plane} {o : Plane} {M : Multiset ℕ}, o ∈ P → star P o → rich P M →
    (M.map Nat.pred).sum ≤ P.card - 1

def injection : Prop :=
  ∀ n : ℕ, Function.Injective (fun q : n.Partition => shift q.parts)

def realize : Prop :=
  ∀ {n : ℕ} (q : n.Partition), ∃ X ∈ central (n+1), compress X = shift q.parts

def criterion : Prop :=
  ∀ {n : ℕ} {X : List ℕ}, X ∈ full (n+1) →
    (X ∈ central (n+1) ↔ ((compress X).map Nat.pred).sum ≤ n)

def image : Prop :=
  ∀ n : ℕ, compress '' central (n+1) = Set.range (fun q : n.Partition => shift q.parts)

def exactNumber : Prop :=
  ∀ n : ℕ, (central (n+1)).Finite ∧ (central (n+1)).ncard = Fintype.card n.Partition

def lower : Prop := ∀ n : ℕ, Fintype.card n.Partition ≤ count (n+1)

def exactLimit : Prop :=
  Tendsto (fun n : ℕ => Real.log (central n).ncard / Real.sqrt n) atTop (𝓝 C)

def liminfBound : Prop := C ≤ liminf a atTop

def exponential : Prop :=
  ∀ {c : ℝ}, c < C → ∀ᶠ n : ℕ in atTop, Real.exp (c * Real.sqrt n) < (count n : ℝ)

def improved : Prop := Real.sqrt 2 * Real.log 4 < 2 ∧ 2 < C

def subsequences : Prop :=
  ∀ {x : ℝ} {φ : ℕ → ℕ}, StrictMono φ → Tendsto (a ∘ φ) atTop (𝓝 x) → C ≤ x

def ratio : Prop :=
  ∀ x : ℝ, Tendsto a atTop (𝓝 x) ↔
    Tendsto (fun n : ℕ => Real.log ((count n : ℝ) / (central n).ncard) / Real.sqrt n)
      atTop (𝓝 (x-C))

def equality : Prop :=
  Tendsto a atTop (𝓝 C) ↔
    Tendsto (fun n : ℕ => Real.log ((count n : ℝ) / (central n).ncard) / Real.sqrt n)
      atTop (𝓝 0)

end
end PencilTarget
