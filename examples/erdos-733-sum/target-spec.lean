/- Independent restatement based on Formal Conjectures, Erdős #733 and Erdős (1981),
   formula (2). Plane and full-list definitions adapted from the Formal Conjectures
   Authors (2026), Apache-2.0. The additional estimates are project extensions. -/
import Mathlib

namespace JoinTarget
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

def translated (v : Plane) (l : Line) : Line :=
  ⟨AffineSubspace.map (AffineEquiv.constVAdd ℝ Plane v) l.val, by
    obtain ⟨x,hx⟩ := l.property.1
    exact ⟨_,AffineSubspace.mem_map.mpr ⟨x,hx,rfl⟩⟩, by
    rw [AffineSubspace.map_direction,
      show (↑(AffineEquiv.constVAdd ℝ Plane v) : Plane →ᵃ[ℝ] Plane).linear = LinearMap.id by rfl,
      Submodule.map_id]
    exact l.property.2⟩

def shift : Prop := ∀ (v : Plane) (P : Finset Plane) (l : Line),
    sizeOn (P.image (v+·)) (translated v l) = sizeOn P l
def apart : Prop := ∀ P Q : Finset Plane, ∃ v : Plane, Disjoint P (Q.image (v+·)) ∧
    (∀ l : Line, 2 ≤ sizeOn P l → sizeOn (Q.image (v+·)) l = 0) ∧
    (∀ l : Line, 2 ≤ sizeOn (Q.image (v+·)) l → sizeOn P l = 0)

def big (X : List ℕ) := (X : Multiset ℕ).filter (3 ≤ ·)
def merges (n m : ℕ) (X Y Z : List ℕ) := Z ∈ full (n+m) ∧ big Z = big X + big Y
def add : Prop := ∀ {n m} {X Y : List ℕ}, X ∈ full n → Y ∈ full m → ∃ Z, merges n m X Y Z
def unique : Prop := ∀ {n m} {X Y Z Z' : List ℕ},
    merges n m X Y Z → merges n m X Y Z' → Z = Z'
def cancel : Prop := ∀ {n m} {X X' Y Z : List ℕ}, X ∈ full n → X' ∈ full n →
    merges n m X Y Z → merges n m X' Y Z → X = X'
def pairs : Prop := ∀ {n m} {X Y Z : List ℕ}, X ∈ full n → Y ∈ full m → merges n m X Y Z →
    (Z : Multiset ℕ).count 2 = (X : Multiset ℕ).count 2 + (Y : Multiset ℕ).count 2 + n*m
def complete : Prop := ∀ {n m} {X Y Z : List ℕ}, X ∈ full n → Y ∈ full m → merges n m X Y Z →
    (Z : Multiset ℕ) = (X : Multiset ℕ) + (Y : Multiset ℕ) + Multiset.replicate (n*m) 2
def M (X : List ℕ) (t : ℕ) := (X.map (·-t)).sum
def mass : Prop := ∀ {n m} {X Y Z : List ℕ}, X ∈ full n → Y ∈ full m → merges n m X Y Z →
    ∀ {t}, 2 ≤ t → M Z t = M X t + M Y t
def B (n e : ℕ) := (full n \ family n e).ncard
def grid : Prop := ∀ {n r k t b e : ℕ} {S : Set (List ℕ)},
    S ⊆ full n → (∀ X ∈ S, b ≤ M X t) → r ≤ k^2 → 2 ≤ t → e ≤ t^2 →
    2*(n+r) + t*(6*k) < b + 4*r → S.ncard ≤ B (n+r) e
def transfer : Prop := ∀ {n r t e : ℕ}, 2 ≤ t → e ≤ t^2 → t*(6*(r.sqrt+1)) < r →
    {X ∈ restricted n | 2*n-r ≤ M X t}.ncard ≤ B (n+r) e
def unrestricted : Prop := ∀ {n r t e : ℕ}, 2 ≤ t → e ≤ t^2 →
    2*(n+r)+t*(6*(r.sqrt+1)) < 4*r → (full n).ncard ≤ B (n+r) e
def finite : Prop := ∀ {N t e : ℕ}, 2 ≤ t → e ≤ t^2 → t*(6*(N.sqrt+1)) < N →
    (full (N/4)).ncard ≤ B N e
def uniform : Prop := ∀ {c : ℝ}, c < 1/36 → ∀ᶠ N : ℕ in atTop, ∀ e : ℕ,
    (e : ℝ) ≤ c*N → (full (N/4)).ncard ≤ B N e
def floorScale : Prop := ∀ d : ℕ, 0 < d →
    Tendsto (fun n : ℕ => ((n/d : ℕ):ℝ)/n) atTop (𝓝 (1/(d:ℝ)))
def scale : Prop := ∀ {s : ℕ → ℕ} {q : ℝ}, Tendsto s atTop atTop →
    Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 q) →
    Tendsto (fun n : ℕ => Real.log (restricted (s n)).ncard / Real.sqrt n)
      atTop (𝓝 (2*Real.pi/Real.sqrt 3 * Real.sqrt q))
def quarterRate : Prop := Tendsto (fun n : ℕ => Real.log (restricted (n/4)).ncard / Real.sqrt n)
    atTop (𝓝 (Real.pi/Real.sqrt 3))
def abundant : Prop := ∀ {a c : ℝ}, a < Real.pi / Real.sqrt 3 → c < 1/36 →
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, (e : ℝ) ≤ c*N →
      Real.exp (a * Real.sqrt N) < (B N e : ℝ)

end
end JoinTarget
