/- Independent restatement of Formal Conjectures, Erdős #733 and Erdős (1981), formula (2).
   Adapted from the Formal Conjectures Authors (2026), Apache-2.0. -/
import Mathlib

namespace SquareTarget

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

def atMostTwo (P : Finset Plane) (x : Plane) : Prop :=
  ∀ L : Finset Line, (∀ l ∈ L, 3 ≤ sizeOn P l ∧ x ∈ l.val) → L.card ≤ 2

def restricted (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Plane, P.card = n ∧ (∀ x ∈ P, atMostTwo P x) ∧
    ∃ L : Finset Line, (∀ j : Line, j ∈ L ↔ 2 ≤ sizeOn P j) ∧
      X = (L.val.map (sizeOn P)).sort (· ≤ ·)}

def ht (A : Multiset ℕ) (i : ℕ) := (A.filter (i < ·)).card
def cols (k : ℕ) (A : Multiset ℕ) := (Multiset.range k).map (ht A)
def shape (S : Multiset ℕ) (k : ℕ) (A B : Multiset ℕ) : Prop :=
  S = A.map (fun j => j+k) + B ∧ A.card = k ∧ ∀ j ∈ B, j ≤ k
def encode (n : ℕ) (A B : Multiset ℕ) :=
  (cols n A).map (fun j => 2*j) + B.map (fun j => 2*j-1)
def capacity (n k : ℕ) (S : Multiset ℕ) : Prop :=
  (∀ j ∈ S, j ≤ 2*k) ∧ 2*k^2 + S.sum ≤ 2*n ∧ S.card ≤ 2*n
def large (m : ℕ) (S : Multiset ℕ) := S.filter (m^2 ≤ ·)
def code (m k : ℕ) (M : Multiset ℕ) :
    Fin (2*m^6+1) × (Fin (m^2) → Fin (2*m^6+1)) × (Fin (2*m^2+1) → Fin (2*m^6+1)) :=
  (Fin.ofNat _ k, fun i => Fin.ofNat _ (M.count i.val),
    fun i => Fin.ofNat _ (ht (large m M) (i.val * m)))
def p (n : ℕ) := Fintype.card n.Partition
def B (m : ℕ) := 2*m^6+40*m^5
def L (m : ℕ) := (2*m^6+1)^(3*m^2+2)
def f (n : ℕ) := (full n).ncard
def h (n : ℕ) := (restricted n).ncard
def a (n : ℕ) := Real.log (f n) / Real.sqrt n
def ratio (n : ℕ) := Real.log ((f n:ℝ) / (central n).ncard) / Real.sqrt n
def C := Real.pi * Real.sqrt (2/3)

def decomposition : Prop := ∀ S : Multiset ℕ, ∃ k U V, shape S k U V
def area : Prop := ∀ {S U V : Multiset ℕ} {k : ℕ}, shape S k U V → k^2 + U.sum + V.sum = S.sum
def transpose : Prop := ∀ {k : ℕ} {M N : Multiset ℕ}, (∀ j ∈ M, j ≤ k) →
    (∀ j ∈ N, j ≤ k) → M.card = N.card → cols k M = cols k N → M=N
def budget : Prop := ∀ {N k : ℕ} {q : N.Partition} {U V : Multiset ℕ},
    shape q.parts k U V → capacity N k (encode N U V)
def recovery : Prop := ∀ {N k : ℕ} {q r : N.Partition} {U V W Z : Multiset ℕ},
    shape q.parts k U V → shape r.parts k W Z → encode N U V = encode N W Z → q = r
def dominance : Prop := ∀ {m k l : ℕ}, 0 < m → ∀ {M N : Multiset ℕ},
    capacity (m^6) k M → capacity (m^6) l N → code m k M = code m l N →
    ∀ i, ht ((large m N).map (·-m)) i ≤ ht (large m M) i
def double : Prop := ∀ {T : Type} [Fintype T] {m n k : ℕ}, 0 < m → B m ≤ n →
    ∀ M : T → Multiset ℕ, (∀ t, capacity (m^6) k (M t)) →
    (∀ t u, code m k (M t) = code m k (M u)) → Function.Injective M → (Fintype.card T)^2 ≤ h n
def finite : Prop := ∀ {m n : ℕ}, 0 < m → B m ≤ n → (p (m^6))^2 ≤ (L m)^2 * h n
def lossRate : Prop := Tendsto (fun m : ℕ => Real.log (L m) / (m:ℝ)^3) atTop (𝓝 0)
def eventual : Prop := ∀ {c : ℝ}, c < C * Real.sqrt 2 →
    ∀ᶠ n : ℕ in atTop, c < Real.log (h n) / Real.sqrt n
def growth : Prop := Tendsto (fun n : ℕ => Real.log (h n) / Real.sqrt n)
    atTop (𝓝 (2 * Real.pi / Real.sqrt 3))
def fullLower : Prop := 2 * Real.pi / Real.sqrt 3 ≤ liminf a atTop
def exponential : Prop := ∀ {c : ℝ}, c < C * Real.sqrt 2 →
    ∀ᶠ n : ℕ in atTop, Real.exp (c * Real.sqrt n) < (f n:ℝ)
def strict : Prop := C < C * Real.sqrt 2
def nonconvergence : Prop := ¬ Tendsto a atTop (𝓝 C)
def gap : Prop := C * Real.sqrt 2 - C ≤ liminf ratio atTop
def nonzero : Prop := ¬ Tendsto ratio atTop (𝓝 0)
def numerical : Prop := 1 < liminf ratio atTop

end
end SquareTarget
