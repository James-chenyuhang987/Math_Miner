/-
Theorem 1.2 of Jiaxi Nie, arXiv:2609.07736v1, is stated first.
The other propositions include the strengthened result and finite bounds.
The geometric vocabulary is from the locked PG source, see LICENSE.upstream.
-/
import NieSupport

open Finset Real Erdos664BlockDesign
open scoped Classical

namespace NieTarget
noncomputable section

def theorem12 : Prop :=
  ∀ N : ℕ, ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N ≤ n ∧
    (∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i) ∧
    (∀ i, (0.6:ℝ) * √(n:ℝ) < (A i).card) ∧
    ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
      ∃ i, log (n:ℝ) / (100 * log (log n)) ≤ ((B ∩ A i).card:ℝ)

def pair {n m : ℕ} (A : Fin m → Finset (Fin n)) :=
  ∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i

def force {n m : ℕ} (A : Fin m → Finset (Fin n)) (N : ℕ) :=
  ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
    ∃ i, N < (B ∩ A i).card ∧ log (n:ℝ) / (50 * log (log n)) < ((B ∩ A i).card:ℝ)

def strong : Prop :=
  ∀ {c : ℝ}, c < 1 → ∀ N : ℕ,
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N < n ∧ n ≤ m ∧ m < 2*n ∧
      0 < log (log (n:ℝ)) ∧ pair A ∧
      max c (1 - 17 / log (log (n:ℝ))) * m < n ∧
      (∀ i, max c (1 - 17 / log (log (n:ℝ))) * √(n:ℝ) < (A i).card) ∧ force A N

def arbitrary : Prop :=
  ∀ {c : ℝ}, c < 1 → ∀ N : ℕ,
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N < n ∧ n ≤ m ∧ m < 2*n ∧
      0 < log (log (n:ℝ)) ∧ pair A ∧
      (∀ i, c * √(n:ℝ) < (A i).card) ∧ force A N

def finite : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)),
    s < n ∧ n ≤ m ∧ m < 2*n ∧ (s-1)*m < s*n ∧
    0 < log (log (n:ℝ)) ∧ log (log (n:ℝ)) ≤ 17 * (s:ℝ) ∧ pair A ∧
    (∀ i, (1-1/(s:ℝ)) * √(n:ℝ) < (A i).card) ∧ force A s

def m (q : ℕ) := q^2+q+1
def size : Prop :=
  ∀ {k q n : ℕ}, 256 ≤ k → k^(24*k) ≤ q → q ≤ 2*k^(24*k) → q < n → n ≤ m q →
    0 < log (log (n:ℝ)) ∧
    log (n:ℝ) / (50 * log (log n)) ≤ k ∧ log (log (n:ℝ)) ≤ 3 * log k

def plane : Prop :=
  ∀ {q k s : ℕ}, q.Prime → 2 ≤ s → 2^(8*s) ≤ k →
    k^(24*k) ≤ q → q ≤ 2*k^(24*k) →
    ∃ (n : ℕ) (A : Fin (m q) → Finset (Fin n)), n ≤ m q ∧ (s-1)*m q < s*n ∧
      pair A ∧ (∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, k < (B ∩ A i).card) ∧
      ∀ i, (1 - 1/(s:ℝ)) * √(n:ℝ) < (A i).card

def M (q k : ℕ) := (m q+1)^(⌊64*((k+1:ℕ):ℝ)^3*q / (k:ℝ)^20⌋₊ * k^3)

def quantity : Prop :=
  ∀ {q k : ℕ}, 256 ≤ k → q ≤ 2*k^(24*k) → log (M q k:ℝ) ≤ (q:ℝ)/(k:ℝ)^8

def combined : Prop :=
  ∀ {q k : ℕ}, 256 ≤ k → k^(24*k) ≤ q → q ≤ 2*k^(24*k) →
    2 * (M q k:ℝ) * exp (-((q:ℝ)/(4*(k:ℝ)^4))) < 1

def linear : Prop :=
  ∀ {q : ℕ} [Fact q.Prime], ∀ i ∈ (univ : Finset (PG q)), ∀ j ∈ (univ : Finset (PG q)),
    i ≠ j → (linePts i ∩ linePts j).card ≤ 1

def contained : Prop :=
  ∀ {q k : ℕ} [Fact q.Prime], 256 ≤ k → k^(24*k) ≤ q → q ≤ 2*k^(24*k) →
    ∃ A : Finset (Finset (PG q)), A.card ≤ M q k ∧
      (∀ C ∈ A, C.card ≤ 16*k*q) ∧ ∀ I : Finset (PG q),
        (∀ l, (I ∩ linePts l).card ≤ k) → ∃ C ∈ A, I ⊆ C

def J {q : ℕ} [Fact q.Prime] (k : ℕ) (C : Finset (PG q)) :=
  (univ : Finset (PG q)).filter fun i => (C ∩ linePts i).card ≤ 64*k

def many : Prop :=
  ∀ {q k : ℕ} [Fact q.Prime], 256 ≤ k → ∀ C : Finset (PG q),
    C.card ≤ 16*k*q → q^2 ≤ 2 * (J k C).card

def T {q : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q)) (l : PG q) :=
  (C ∩ linePts l) ×ˢ (univ : Finset (Fin (2*s)))

def degree : Prop :=
  ∀ {q k : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q)) {i : PG q}, i ∈ J k C →
    (((J k C).erase i).filter (fun j => ¬ Disjoint (T s C i) (T s C j))).card ≤ 64*k*(q+1)

def allBits (q s : ℕ) [Fact q.Prime] := (univ : Finset (PG q × Fin (2*s)))

def fail {q : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q)) :=
  (allBits q s).powerset.filter fun X =>
    ∀ l : PG q, (X.image Prod.fst ∩ (C ∩ linePts l)).Nonempty

def one : Prop :=
  ∀ {q k s : ℕ} [Fact q.Prime], 256 ≤ k → 2^(8*s) ≤ k → k^(24*k) ≤ q →
    ∀ C : Finset (PG q), C.card ≤ 16*k*q →
      ((fail s C).card:ℝ) ≤ exp (-((q:ℝ)/(4*(k:ℝ)^4))) * 2^(allBits q s).card

def all : Prop :=
  ∀ {q k s : ℕ} [Fact q.Prime], 256 ≤ k → 2^(8*s) ≤ k →
    k^(24*k) ≤ q → q ≤ 2*k^(24*k) → ∀ {A : Finset (Finset (PG q))},
    A.card ≤ M q k → (∀ C ∈ A, C.card ≤ 16*k*q) →
    2 * (A.biUnion (fail s)).card < 2^(allBits q s).card

def choice : Prop :=
  ∀ {q k s : ℕ} [Fact q.Prime], 256 ≤ k → 2^(8*s) ≤ k →
    k^(24*k) ≤ q → q ≤ 2*k^(24*k) →
    ∃ R : Finset (PG q), (∀ l, s * (linePts l \ R).card < (linePts l).card) ∧
      ∀ B : Finset (PG q), B ⊆ R → (∀ l, (B ∩ linePts l).Nonempty) →
        ∃ l, k < (B ∩ linePts l).card

end
end NieTarget
