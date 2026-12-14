import Solution

open scoped Filter

-- Alon, Problem 1.2. The target uses nonincreasing size profiles and natural log.
example :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
          ≤ (Set.ncard {xs : List ℕ | ErdosProblems.P732.BlockCompatibleSequence n xs} : ℝ) :=
  MathMinerErdos732.answer

-- Alon, Theorem 2.3. Check the finite binomial lower bound independently.
example (q : ℕ) (hq : ErdosProblems.P732.PrimePower q) :
    Nat.choose (q ^ 2 + q + 1 + q - 2) (q - 2)
      ≤ Set.ncard {xs : List ℕ | ErdosProblems.P732.BlockCompatibleSequence (q ^ 2 + q + 1) xs} :=
  MathMinerErdos732.exact_lower_bound q hq

-- Alon, Remarks, Section 3. Check the upper bound on the same set of lists.
example (n : ℕ) (hn : 2 ≤ n) :
    (Set.ncard {xs : List ℕ | ErdosProblems.P732.BlockCompatibleSequence n xs} : ℝ)
      ≤ Real.exp (21 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
  MathMinerErdos732.upper_bound n hn

example :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
          ≤ (Set.ncard {xs : List ℕ | ErdosProblems.P732.BlockCompatibleSequence n xs} : ℝ) ∧
        (Set.ncard {xs : List ℕ | ErdosProblems.P732.BlockCompatibleSequence n xs} : ℝ)
          ≤ Real.exp (C * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
  MathMinerErdos732.two_sided
