/- Independent restatement based on Formal Conjectures, Erdős #733 and Erdős (1981),
   formula (2). Plane and full-list definitions adapted from the Formal Conjectures
   Authors (2026), Apache-2.0. The incidence and grid bounds are project extensions. -/
import Mathlib

namespace GridTarget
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

def d (L : Finset Line) (x : Plane) := (L.filter fun l => x ∈ l.val).card

def second : Prop := ∀ (L : Finset Line) (E : Finset Plane),
    ∑ x ∈ E, (d L x - 2)^2 ≤ L.card ^ 2
def first : Prop := ∀ (L : Finset Line) {E : Finset Plane} {t : ℕ},
    E.card ≤ t^2 → ∑ x ∈ E, (d L x - 2) ≤ t * L.card
def incidence : Prop := ∀ {P E : Finset Plane} {L : Finset Line} {t : ℕ},
    E ⊆ P → E.card ≤ t^2 → (∀ x ∈ P \ E, regular P x) →
    (∀ l ∈ L, 3 ≤ sizeOn P l) → ∑ l ∈ L, sizeOn P l ≤ 2*P.card + t*L.card

def weight (X : List ℕ) (t : ℕ) := (X.map (fun x => x-t)).sum

def test : Prop := ∀ {X : List ℕ} {n e t : ℕ},
    2 ≤ t → e ≤ t^2 → X ∈ family n e → weight X t ≤ 2*n

def grid (k : ℕ) : Finset Plane :=
  ((Finset.range k) ×ˢ (Finset.range k)).image
    (fun z => (!₂[(z.1:ℝ) + 2*z.2, z.2] : Plane))

def points : Prop := ∀ k, (grid k).card = k^2
def four : Prop := ∀ {P : Finset Plane} {k : ℕ}, P ⊆ grid k →
    ∃ L : Finset Line, L.card ≤ 6*k ∧ 4*P.card ≤ ∑ l ∈ L, sizeOn P l
def heavy : Prop := ∀ {P : Finset Plane} {L : Finset Line} {k t : ℕ}, 2 ≤ t → P ⊆ grid k →
    (∀ l : Line, l ∈ L ↔ 2 ≤ sizeOn P l) →
    4*P.card ≤ weight ((L.val.map (sizeOn P)).sort (· ≤ ·)) t + t*(6*k)
def obstruction : Prop := ∀ {n k t : ℕ}, n ≤ k^2 → 2 ≤ t → 3*k*t < n →
    ∃ X ∈ full n, 2*n < weight X t ∧ X ∉ family n (t^2)

def T (n : ℕ) := (n.sqrt-1)/3
def everyRealization : Prop := ∀ {n : ℕ}, 49 ≤ n → ∃ X ∈ full n,
    ∀ P : Finset Plane, P.card = n → ∀ L : Finset Line,
    (∀ l : Line, l ∈ L ↔ 2 ≤ sizeOn P l) → X = (L.val.map (sizeOn P)).sort (· ≤ ·) →
    T n ^ 2 < (P.filter (fun x => ¬regular P x)).card

def strict : Prop := ∀ {n e : ℕ}, 49 ≤ n → e ≤ T n ^ 2 → (family n e).ncard < (full n).ncard
def tenth : Prop := ∀ {n : ℕ}, 6400 ≤ n → (family n (n/10)).ncard < (full n).ncard
def ninth : Prop := Tendsto (fun n : ℕ => ((T n ^ 2 : ℕ) : ℝ) / n) atTop (𝓝 (1/9 : ℝ))
def uniform : Prop := ∀ {c : ℝ}, c < 1/9 → ∀ᶠ n : ℕ in atTop, ∀ e : ℕ,
    (e : ℝ) ≤ c*n → (family n e).ncard < (full n).ncard
def few (e : ℕ → ℕ) := Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 0)
def impossible : Prop := ∀ {e}, few e → ∀ᶠ n in atTop, ¬full n ⊆ family n (e n)

def remainder : Prop := ∀ n e, (family n e).ncard + (full n \ family n e).ncard = (full n).ncard

def a (n : ℕ) := Real.log (full n).ncard / Real.sqrt n
def b (e : ℕ → ℕ) (n : ℕ) :=
  max (2 * Real.pi / Real.sqrt 3) (Real.log (full n \ family n (e n)).ncard / Real.sqrt n)

def comparison : Prop := ∀ {e}, few e → Tendsto (fun n => a n - b e n) atTop (𝓝 0)
def limit : Prop := ∀ {e} {L : ℝ}, few e → (Tendsto a atTop (𝓝 L) ↔ Tendsto (b e) atTop (𝓝 L))

end
end GridTarget
