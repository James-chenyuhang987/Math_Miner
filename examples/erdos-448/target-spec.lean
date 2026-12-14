/- Independent targets. Formal Conjectures Authors (2025, 2026), Apache-2.0,
and Jingxuan Ding (2026), MIT. See LICENSE.upstream. -/
import Mathlib

namespace Erdos448Target
open Filter Set
open scoped Topology Classical

noncomputable def freq (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ univ) ∩ Iio N).ncard / (univ ∩ Iio N).ncard

def strict (t : ℝ) : Set ℕ :=
  {n | ((n.divisors.image (Nat.log 2)).card : ℝ) < t * (n.divisors.card : ℝ)}

def negative : Prop :=
  ¬ ∀ ε : ℝ, 0 < ε → Tendsto (freq (strict ε)) atTop (𝓝 1)

def uniformGap : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ N : ℕ, freq (strict ε) N ≤ 1/2

def theoremOne : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    atTop.limsup (freq {n | 0 < n ∧ ((n.divisors.image (Nat.log 2)).card : ℝ)
      ≤ a * (n.divisors.card : ℝ)}) ≤ C * a ^ (1-η)

def hallTenenbaum : Prop :=
  (fun ε : ℝ => atTop.limsup (freq (strict ε)))
    =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ => ε * Real.log (2 / ε))

def negativeC4 : Prop :=
  ¬ ∃ E : Set ℕ, Tendsto (freq E) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n.divisors.image (Nat.log 2)).card : ℝ) / n.divisors.card)
      (atTop ⊓ 𝓟 Eᶜ) (𝓝 0)

end Erdos448Target

namespace Erdos448Target.Intervals

open Filter Finset Set
open scoped BigOperators Topology

noncomputable section

abbrev PosNat := {n : ℕ // 0 < n}

def divisorSet (n : PosNat) : Finset ℕ := n.1.divisors

def tau (n : PosNat) : ℕ := (divisorSet n).card

def OccupiesBin (n : PosNat) (theta : ℝ) (k : ℕ) : Prop :=
  ∃ d ∈ divisorSet n,
    theta ^ k ≤ (d : ℝ) ∧ (d : ℝ) < theta ^ (k + 1)

def occupiedBins (n : PosNat) (theta : ℝ) : Finset ℕ :=
  by
    classical
    exact if 1 < theta then
      (Finset.range (Nat.ceil (Real.log n.1 / Real.log theta) + 1)).filter
        fun k => OccupiesBin n theta k
    else ∅

def tauPlus (n : PosNat) (theta : ℝ) : ℕ :=
  (occupiedBins n theta).card

def prefixCount (A : Set ℕ) (x : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.range x).filter fun n => 0 < n ∧ n ∈ A).card

def prefixDensity (A : Set ℕ) (x : ℕ) : ℝ :=
  (prefixCount A x : ℝ) / x

def HasNaturalDensity (A : Set ℕ) (delta : ℝ) : Prop :=
  Tendsto (prefixDensity A) atTop (nhds delta)

def strictEvent (epsilon : ℝ) : Set ℕ :=
  {n | if hn : 0 < n then
      (tauPlus ⟨n, hn⟩ 2 : ℝ) < epsilon * tau ⟨n, hn⟩
    else False}

def OriginalClaim : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → HasNaturalDensity (strictEvent epsilon) 1

def NegativeAnswer : Prop := ¬ OriginalClaim

end
end Erdos448Target.Intervals

def Erdos448Target.intervalNegative : Prop := Erdos448Target.Intervals.NegativeAnswer
