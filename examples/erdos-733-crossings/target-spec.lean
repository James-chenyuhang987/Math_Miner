/- Independent restatement of Formal Conjectures, Erdős #733 and Erdős (1981), formula (2).
   Adapted from the Formal Conjectures Authors (2026), Apache-2.0. -/
import Mathlib

namespace CrossTarget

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
def profile (k v : ℕ) (A B : Multiset ℕ) :=
  B.map (fun j => j+v) + ((Multiset.range k).map (ht A)).map (fun j => j+(k+2))
def points (k v : ℕ) (A B : Multiset ℕ) := k.choose 2 + 3*k + A.sum + v*B.card

def transversal : Prop :=
  ∀ P : Finset Plane, ∃ l : Line, (l.val : Set Plane).Infinite ∧ sizeOn P l = 0 ∧
    (∀ j : Line, 2 ≤ sizeOn P j → ∃ x ∈ j.val, x ∈ l.val) ∧
    ∀ x ∈ l.val, ∀ i j : Line, 2 ≤ sizeOn P i → 2 ≤ sizeOn P j →
      x ∈ i.val → x ∈ j.val → i = j

def appendLine : Prop :=
  ∀ {P : Finset Plane} {M : Multiset ℕ}, (∀ x, atMostTwo P x) → rich P M →
    ∀ share : Bool, ∀ {k : ℕ}, (share = true → M.card ≤ k) →
      ∃ Q : Finset Plane, Q.card = P.card + k ∧ (∀ x, atMostTwo Q x) ∧
        rich Q ((if 3 ≤ k then {k} else 0) + (if share then M.map Nat.succ else M))

def configuration : Prop :=
  ∀ {k v : ℕ}, 3 ≤ v → ∀ {A B : Multiset ℕ},
    (∀ j ∈ A, j ≤ k) → (∀ j ∈ B, j ≤ k) → (∀ i, ht B i ≤ ht A i) →
    ∃ P : Finset Plane, P.card = points k v A B ∧ (∀ x, atMostTwo P x) ∧ rich P (profile k v A B)

def lists : Prop :=
  ∀ {n k v : ℕ}, 3 ≤ v → ∀ {A B : Multiset ℕ},
    (∀ j ∈ A, j ≤ k) → (∀ j ∈ B, j ≤ k) → (∀ i, ht B i ≤ ht A i) →
    points k v A B ≤ n → ∃ X ∈ restricted n, compress X = profile k v A B

def inclusion : Prop := ∀ n : ℕ,
  (restricted n).Finite ∧ 1 ≤ (restricted n).ncard ∧ (restricted n).ncard ≤ (full n).ncard

def incidences : Prop := ∀ {P : Finset Plane} {M : Multiset ℕ},
  (∀ x ∈ P, atMostTwo P x) → rich P M → M.sum ≤ 2*P.card

def budget : Prop := ∀ {n : ℕ} {X : List ℕ}, X ∈ restricted n → (compress X).sum ≤ 2*n

def compression : Prop := ∀ {n : ℕ} {X : List ℕ}, X ∈ restricted n →
  ∃ p : (2*n).Partition, p.parts.filter (3 ≤ ·) = compress X

def cap : Prop := ∀ n : ℕ, (restricted n).ncard ≤ Fintype.card (2*n).Partition

def counting : Prop :=
  ∀ {T : Type} [Fintype T] {n k v : ℕ}, 3 ≤ v → ∀ A B : T → Multiset ℕ,
    (∀ t, ∀ j ∈ A t, j ≤ k) → (∀ t, ∀ j ∈ B t, j ≤ k) →
    (∀ t i, ht (B t) i ≤ ht (A t) i) →
    (∀ t, points k v (A t) (B t) ≤ n) →
    Function.Injective (fun t => profile k v (A t) (B t)) → Fintype.card T ≤ (restricted n).ncard

def witness : Prop := ∀ m : ℕ, ∃ X ∈ restricted (m+12), compress X = {5,5,m+5} ∧ X ∉ central (m+12)
def separation : Prop := ∀ {n : ℕ}, 12 ≤ n →
    (central n).ncard < (full n).ncard ∧ Fintype.card (n-1).Partition < (full n).ncard

end
end CrossTarget
