/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted for Math Miner. The three Formal Conjectures statements are independent
-- proposition definitions. The remaining statements are local extensions.
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open MeasureTheory
open scoped Topology unitInterval

namespace Erdos745Target

/-- The edge probability $1/n$, with zero at the empty index. -/
noncomputable def criticalEdgeProbability (n : ℕ) : unitInterval :=
  if hn : n = 0 then 0 else
    ⟨(1 : ℝ) / n, unitInterval.div_mem (by positivity) (Nat.cast_nonneg n)
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))⟩

/-- The independent-edge random graph $G(n,1/n)$. -/
noncomputable def criticalRandomGraph (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (criticalEdgeProbability n)

/-- The multiset of component sizes, retaining repetitions. -/
noncomputable def componentOrders {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Multiset ℕ := by
  classical
  exact (Finset.univ : Finset G.ConnectedComponent).val.map fun C ↦ C.supp.ncard

/-- Component sizes listed in decreasing order. -/
noncomputable def rankedComponentOrders {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : List ℕ :=
  (componentOrders G).sort (· ≥ ·)

/-- The second-largest component size, or zero if fewer than two components exist. -/
noncomputable def secondLargestComponentOrder {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (rankedComponentOrders G).getD 1 0

/-- The probability of an event in $G(n,1/n)$. -/
noncomputable def criticalProbability (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (criticalRandomGraph n).real {G | P G}

/-- The edge probability $\lambda/n$, clipped to $[0,1]$ at small indices. -/
noncomputable def edgeProbability (lam : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (lam / n)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

/-- The independent-edge random graph with clipped edge probability $\lambda/n$. -/
noncomputable def randomGraph (lam : ℝ) (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (edgeProbability lam n)

/-- The probability of an event in the model with parameter $\lambda$. -/
noncomputable def probability (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (randomGraph lam n).real {G | P G}

def critical : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε ≤ criticalProbability n (fun G ↦
          c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ) ∧
          (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ))

def supercritical : Prop :=
    ∀ (lam : ℝ), 1 < lam → ∀ A : ℝ, 1 / (lam - 1 - Real.log lam) < A →
    Filter.Tendsto (fun n : ℕ ↦ probability lam n (fun G ↦
      (secondLargestComponentOrder G : ℝ) ≤ A * Real.log (n : ℝ)))
      Filter.atTop (𝓝 1)

def noncritical : Prop :=
    ∀ (lam : ℝ), 0 < lam → lam ≠ 1 →
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n : ℕ ↦ probability lam n (fun G ↦
      |(secondLargestComponentOrder G : ℝ) / Real.log (n : ℝ) -
        1 / (lam - 1 - Real.log lam)| < ε)) Filter.atTop (𝓝 1)


def noLog : Prop :=
  ∀ A : ℝ, Tendsto (fun n ↦ criticalProbability n
    (fun G ↦ (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) atTop (𝓝 0)

def smaller : Prop :=
  ∀ {b : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ b n) →
    Tendsto (fun n : ℕ ↦ b n / (n : ℝ) ^ (2/3 : ℝ)) atTop (𝓝 0) →
    Tendsto (fun n ↦ criticalProbability n (fun G ↦ (secondLargestComponentOrder G : ℝ) ≤ b n))
      atTop (𝓝 0)

def larger : Prop :=
  ∀ {b : ℕ → ℝ}, Tendsto (fun n : ℕ ↦ b n / (n : ℝ) ^ (2/3 : ℝ)) atTop atTop →
    Tendsto (fun n ↦ criticalProbability n (fun G ↦ b n ≤ (secondLargestComponentOrder G : ℝ)))
      atTop (𝓝 0)

def subthreshold : Prop :=
  ∀ (lam A : ℝ), 0 < lam → lam ≠ 1 → A < 1 / (lam - 1 - Real.log lam) →
    Tendsto (fun n ↦ probability lam n
      (fun G ↦ (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) atTop (𝓝 0)

noncomputable def k : ℝ := max 1 (4 / (Real.exp (-19) / (4 * Real.sqrt 2)))
noncomputable def d : ℝ := 1 / (Real.exp (-2) / 4) + 1

def effective : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ n : ℕ, 64 ≤ n → 6 * k / ε ≤ (n : ℝ) ^ (2/3 : ℝ) →
    1 - ε ≤ criticalProbability n (fun G ↦
      min 1 (ε / (3 * k)) * (n : ℝ) ^ (2/3 : ℝ) < (secondLargestComponentOrder G : ℝ) ∧
      (secondLargestComponentOrder G : ℝ) < max 2 (3 * d / ε) * (n : ℝ) ^ (2/3 : ℝ))

end Erdos745Target
