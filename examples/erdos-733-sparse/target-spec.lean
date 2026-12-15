/- Independent restatement based on Formal Conjectures, Erdős #733 and Erdős (1981),
   formula (2). Plane and full-list definitions adapted from the Formal Conjectures
   Authors (2026), Apache-2.0. The exceptional point bounds are project extensions. -/
import Mathlib

namespace SparseTarget
open Filter
open scoped Topology Classical
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Line := {l : AffineSubspace ℝ Plane //
  (l : Set Plane).Nonempty ∧ Module.finrank ℝ l.direction = 1}

def sizeOn (P : Finset Plane) (l : Line) := (P.filter fun x => x ∈ l.val).card

def lists (P : Finset Plane) (X : List ℕ) : Prop :=
  ∃ L : Finset Line, (∀ l : Line, l ∈ L ↔ 2 ≤ sizeOn P l) ∧
    X = (L.val.map (sizeOn P)).sort (· ≤ ·)

def full (n : ℕ) := {X | ∃ P : Finset Plane, P.card = n ∧ lists P X}

def regular (P : Finset Plane) (x : Plane) : Prop :=
  ∀ R : Finset Line, (∀ l ∈ R, 3 ≤ sizeOn P l ∧ x ∈ l.val) → R.card ≤ 2

def restricted (n : ℕ) := {X | ∃ P : Finset Plane, P.card = n ∧
  (∀ x ∈ P, regular P x) ∧ lists P X}

def family (n e : ℕ) := {X | ∃ P E : Finset Plane, P.card = n ∧ E ⊆ P ∧ E.card ≤ e ∧
    (∀ x ∈ P \ E, regular P x) ∧ lists P X}

def noExceptions : Prop := ∀ n, family n 0 = restricted n
def allExceptions : Prop := ∀ n, family n n = full n
def bounds : Prop := ∀ n e, (family n e).Finite ∧ 1 ≤ (family n e).ncard ∧
  (restricted n).ncard ≤ (family n e).ncard ∧ (family n e).ncard ≤ (full n).ncard
def exactSet : Prop := ∀ n e, family n e = {X | ∃ P : Finset Plane, P.card = n ∧
    (P.filter (fun x => ¬regular P x)).card ≤ e ∧ lists P X}

def rich : Prop := ∀ {P E : Finset Plane} {d : ℕ} {l : Line}, E ⊆ P →
  ¬d * (sizeOn P l - 1) ≤ (d+1)*sizeOn (P \ E) l →
  2 ≤ sizeOn E l ∧ sizeOn P l ≤ (d+1)*sizeOn E l

def budget : Prop := ∀ {P E : Finset Plane} {A : Finset Line} {d : ℕ}, 0 < d →
  (∀ x ∈ P \ E, regular P x) → (∀ l ∈ A, 3 ≤ sizeOn P l) →
  (∀ l ∈ A, d * (sizeOn P l - 1) ≤ (d+1)*sizeOn (P \ E) l) →
  ((A.val.map (sizeOn P)).map Nat.pred).sum ≤ 2*P.card + 2*P.card/d

def dilation : Prop := ∀ {E : Finset Plane} {R : Finset Line} {e d q : ℕ}, E.card ≤ e →
    (∀ l ∈ R, 2 ≤ sizeOn E l ∧ q ≤ (d+1)*sizeOn E l) →
    q^3*R.card ≤ 2304*(d+1)^3*e^2 ∨ q*R.card ≤ 2304*(d+1)^3*e

def D (A : ℕ) : ℝ :=
  32 * (Real.exp 1 * ((A : ℝ) + 1)) ^ (1 / 8 : ℝ) +
    16 * (A : ℝ) * (3 * Real.exp 1) ^ (1 / 4 : ℝ)

def finite : Prop := ∀ {n e d : ℕ}, 0 < d →
  ((family n e).ncard : ℝ) ≤ Fintype.card (2*n+2*n/d).Partition *
    Real.exp (D (2304 * (d+1)^3) * Real.sqrt e)

def C := 2 * Real.pi / Real.sqrt 3
def H (n e : ℕ) := Real.log (family n e).ncard / Real.sqrt n
def a (n : ℕ) := Real.log (full n).ncard / Real.sqrt n
def few (e : ℕ → ℕ) := Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 0)

def uniform : Prop := ∀ {b : ℝ}, C < b →
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, (e : ℝ) < δ*n → H n e < b
def growth : Prop := ∀ {e}, few e → Tendsto (fun n => H n (e n)) atTop (𝓝 C)
def fixed : Prop := ∀ e, Tendsto (fun n => H n e) atTop (𝓝 C)
def squareRoot : Prop := Tendsto (fun n => H n n.sqrt) atTop (𝓝 C)
def criterion : Prop := ∀ {e}, few e → (∀ᶠ n in atTop, full n ⊆ family n (e n)) →
  Tendsto a atTop (𝓝 C)

def negligible (δ c : ℝ) (n : ℕ) :=
  ((family n ⌊δ*n⌋₊).ncard : ℝ) / (full n).ncard < Real.exp (-c * Real.sqrt n)

def concentration : Prop := ∀ {b : ℝ}, C < b →
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, b ≤ a n → negligible δ c n
def alternative : Prop := ¬Tendsto a atTop (𝓝 C) ↔
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ᶠ n : ℕ in atTop, negligible δ c n

end
end SparseTarget
