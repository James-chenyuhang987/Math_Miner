import Solution

-- Matches Formal Conjectures, erdos_664.variants.two_fifths.
example :
    ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, (2 / 5 : ℝ) * Real.sqrt n < (A i).card) →
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
      ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
        ∀ i, (B ∩ A i).card ≤ K :=
  Miner664.erdos_664_two_fifths

-- The construction also gives the witness for each bound with m = n.
example (K : ℕ) :
    ∃ (n : ℕ) (A : Fin n → Finset (Fin n)),
      (∀ i, (2 / 5 : ℝ) * Real.sqrt n < (A i).card) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) ∧
      (∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, K < (B ∩ A i).card) :=
  Miner664.exists_counterexample K
