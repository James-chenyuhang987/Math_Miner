import NieSupport

open Finset Real Erdos664BlockDesign
open scoped Classical

namespace Design664

def planeN (q : ℕ) := q ^ 2 + q + 1
def threshold (k : ℕ) := 2 ^ (4096 * k ^ 3)

noncomputable def cap (r : ℕ) (C : ℝ) := (2 : ℝ) ^ (4 * r ^ 2) * C
noncomputable def scale (k : ℕ) := (2 : ℝ) ^ (32 * k ^ 2)
noncomputable def root (q k : ℕ) := (q : ℝ) ^ (1 / (4 * (k : ℝ)))
noncomputable def quota (q k : ℕ) := 6 * (k : ℝ) * q / (q : ℝ) ^ (1 / (k : ℝ))
noncomputable def steps (q k : ℕ) := ⌈2 * log ((q : ℝ) + 1) / containerAlpha (k+1) 2⌉₊
noncomputable def digits (q k : ℕ) := ⌊containerBeta (k+1) 2 * quota q k⌋₊
noncomputable def cost (q k : ℕ) := (planeN q + 1) ^ (steps q k * digits q k)
noncomputable def escape (k : ℕ) := (1 / 2 : ℝ) ^ (24 * k ^ 2)

abbrev Samples (α : Type) (k : ℕ) := Finset (α × Fin (2 * k))

def proj {α β : Type} [DecidableEq α] (X : Finset (α × β)) := X.image Prod.fst

def large {α : Type} [DecidableEq α] (k : ℕ) (R S : Finset α) :=
  k * (S \ R).card < S.card

def badLine {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (S : Finset α) :=
  (univ : Samples α k).powerset.filter fun X => S.card ≤ k * (S \ proj X).card

def badCover {q : ℕ} [Fact q.Prime] (k : ℕ) (C : Finset (PG q)) :=
  (univ : Samples (PG q) k).powerset.filter fun X =>
    ∀ l : PG q, (proj X ∩ (C ∩ linePts l)).Nonempty

def balanced {m n : ℕ} (A : Fin m → Finset (Fin n)) :=
  ∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i

def blocked {m n : ℕ} (A : Fin m → Finset (Fin n)) (k : ℕ) :=
  ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) → ∃ i, k < (B ∩ A i).card

end Design664
