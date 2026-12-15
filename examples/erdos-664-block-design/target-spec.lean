/-
Independent target declarations for Erdős #664. The two conjectures are restated
from the Formal Conjectures Authors (2026), Apache-2.0, see LICENSE.upstream.
The quantitative bounds and sampling parameters are specific to this project.
-/
import NieSupport

namespace BlockTarget
open Real Finset Erdos664BlockDesign
open scoped Classical
noncomputable section

def pairwise {n m : ℕ} (A : Fin m → Finset (Fin n)) :=
  ∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i

def heavy {n m : ℕ} (A : Fin m → Finset (Fin n)) (k : ℕ) :=
  ∀ T : Finset (Fin n), (∀ i, (T ∩ A i).Nonempty) → ∃ i, k < (T ∩ A i).card

def block : Prop :=
  ¬ (∀ c : ℝ, 0 < c → ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, c * √n < (A i).card) → (∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i) →
        ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
          ∀ i, (B ∩ A i).card ≤ K)

def original : Prop :=
  ¬ ∀ c : ℝ, 0 < c → c < 1 → ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
    (∀ i, c * √n < (A i).card) → (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
      ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
        ∀ i, (B ∩ A i).card ≤ K

def fixed : Prop := ∀ {c : ℝ}, c < 1 →
  ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
    (∀ i, c * √n < (A i).card) → pairwise A →
    ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧ ∀ i, (B ∩ A i).card ≤ K

def partialFixed : Prop := ∀ {c : ℝ}, c < 1 →
  ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
    (∀ i, c * √n < (A i).card) → (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
    ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧ ∀ i, (B ∩ A i).card ≤ K

def relax : Prop := ∀ {n m : ℕ} {A : Fin m → Finset (Fin n)}, pairwise A →
  ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1

def quantitative : Prop := ∀ {c : ℝ}, c < 1 → ∀ n₀ : ℕ, ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)),
  n₀ < n ∧ n ≤ m ∧ m < 2*n ∧ pairwise A ∧ (∀ i, c * √n < (A i).card) ∧
    ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
      ∃ i, (log (n:ℝ) / 10000) ^ (1 / 3 : ℝ) < (B ∩ A i).card

def allC : Prop := ∀ {c : ℝ}, c < 1 → ∀ N : ℕ, ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)),
  N < n ∧ n ≤ m ∧ m < 2*n ∧ pairwise A ∧ (∀ i, c * √n < (A i).card) ∧
    ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
      ∃ i, N < (B ∩ A i).card ∧ log (n:ℝ) < 10000 * ((B ∩ A i).card:ℝ)^3

def bounded : Prop := ∀ {k : ℕ}, 2 ≤ k → ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)),
  k < n ∧ n ≤ m ∧ m < 2*n ∧ log (n:ℝ) < 10000*(k:ℝ)^3 ∧ pairwise A ∧ heavy A k ∧
    ∀ i, (1 - 1/(k:ℝ)) * √(n:ℝ) < (A i).card

def finite : Prop := ∀ {q k : ℕ}, q.Prime → 2 ≤ k → 2^(4096*k^3) ≤ q →
  ∃ (n : ℕ) (A : Fin (q^2+q+1) → Finset (Fin n)),
    n ≤ q^2+q+1 ∧ (k-1)*(q^2+q+1) < k*n ∧ pairwise A ∧ heavy A k ∧
    ∀ i, (1 - 1/(k:ℝ)) * √(n:ℝ) < (A i).card

def density : Prop := ∀ {q k : ℕ} [Fact q.Prime], 2 ≤ k → ∀ R : Finset (PG q),
  (∀ l, k * (linePts l \ R).card < (linePts l).card) → (k-1) * (q^2+q+1) < k * R.card

def chosen : Prop := ∀ {q k : ℕ} [Fact q.Prime], 2 ≤ k → 2^(4096*k^3) ≤ q →
  ∃ R : Finset (PG q), (∀ l, k * (linePts l \ R).card < (linePts l).card) ∧
    ∀ B : Finset (PG q), B ⊆ R → (∀ l, (B ∩ linePts l).Nonempty) →
      ∃ l, k < (B ∩ linePts l).card

def bad {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (S : Finset α) :=
  (univ : Finset (α × Fin (2*k))).powerset.filter fun X =>
    S.card ≤ k * (S \ X.image Prod.fst).card

def missing : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (S : Finset α),
  (bad k S).card * 2^S.card ≤ 2^(univ : Finset (α × Fin (2*k))).card

def lines : Prop := ∀ {q : ℕ} [Fact q.Prime], 6 ≤ q → ∀ k : ℕ,
  2 * (univ.biUnion (fun l : PG q => bad k (linePts l))).card <
    2^(univ : Finset (PG q × Fin (2*k))).card

def disjoint : Prop := ∀ {q k : ℕ} [Fact q.Prime], 2 ≤ k → ∀ C : Finset (PG q), C.card ≤ 6*k*q →
  (((univ : Finset (PG q × Fin (2*k))).powerset.filter fun X =>
    ∀ l, (X.image Prod.fst ∩ (C ∩ linePts l)).Nonempty).card : ℝ) ≤
      (1 - (1/2:ℝ)^(24*k^2)) ^ (q / (50*k)) * 2 ^ (univ : Finset (PG q × Fin (2*k))).card

def parameters : Prop := ∀ {r : ℕ}, 2 ≤ r → ∀ {C : ℝ}, 1 ≤ C →
  let W := (2:ℝ)^(4*r^2)*C
  1/W ≤ containerAlpha r C ∧ containerBeta r C ≤ W ∧
  containerMinTauN r C ≤ W ∧ 1/W^2 ≤ containerMaxTau r C

def small : Prop := ∀ {q k : ℕ}, 2 ≤ k → 2^(4096*k^3) ≤ q →
  let L := ⌈2 * log ((q:ℝ)+1) / containerAlpha (k+1) 2⌉₊
  let E := ⌊containerBeta (k+1) 2 * (6 * (k:ℝ) * q / (q:ℝ)^(1/(k:ℝ)))⌋₊
  (((q^2+q+2)^(L*E) : ℕ) : ℝ) * (1-(1/2:ℝ)^(24*k^2))^(q/(50*k)) < 1/2

end
end BlockTarget
