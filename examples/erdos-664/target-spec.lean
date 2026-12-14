import Foundation

-- Formal Conjectures, Erdős #664, erdos_664.variants.two_fifths.
def Erdos664Target.twoFifths : Prop :=
  ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
    (∀ i, (2 / 5 : ℝ) * Real.sqrt n < (A i).card) →
    (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
    ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
      ∀ i, (B ∩ A i).card ≤ K

open scoped Topology
open ErdosProblems.P732

def Erdos664Target.logarithmic : Prop :=
  ∀ᶠ q : ℕ in Filter.atTop, PrimePower q →
    let n : ℕ := q ^ 2 + q + 1
    ∃ A : Fin n → Finset (Fin n),
      (∀ i, (2 / 5 : ℝ) * Real.sqrt n < (A i).card) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) ∧
      (∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, (1 / 10 : ℝ) * Real.logb 2 n ≤ (B ∩ A i).card)
