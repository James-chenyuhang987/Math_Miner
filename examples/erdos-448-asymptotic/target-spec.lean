/- Independent statements for Erdős 448. See LICENSE.upstream and references.md.
   In particular, definitions of the interval model follow Jingxuan Ding (MIT). -/
import Mathlib

namespace AsymptoticTarget
open Filter Set
open scoped Topology Classical

noncomputable def freq (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ univ) ∩ Iio N).ncard / (univ ∩ Iio N).ncard

def strict (t : ℝ) : Set ℕ :=
  {n | ((n.divisors.image (Nat.log 2)).card : ℝ) < t * (n.divisors.card : ℝ)}

def weak (t : ℝ) : Set ℕ :=
  {n | ((n.divisors.image (Nat.log 2)).card : ℝ) / (n.divisors.card : ℝ) ≤ t}

def exponent (F : ℝ → ℝ) : Prop :=
  Tendsto (fun x : ℝ => Real.log (F x) / Real.log x) (𝓝[>] 0) (𝓝 1)

def density (S : Set ℕ) (d : ℝ) : Prop := Tendsto (freq S) atTop (𝓝 d)
def valid (F : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, ContinuousAt F z → density (weak z) (F z)

def power : Prop := ∀ {p : ℝ}, 1 < p →
  ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ p ≤ atTop.liminf (freq (strict x))

def erdosTenenbaum : Prop := exponent fun t => atTop.limsup (freq (strict t))
def strictLower : Prop := exponent fun t => atTop.liminf (freq (strict t))
def weakUpper : Prop := exponent fun t => atTop.limsup (freq (weak t))
def weakLower : Prop := exponent fun t => atTop.liminf (freq (weak t))

def distribution : Prop :=
  ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧ valid F

def exceptional : Prop := {z : ℝ | ¬ ∃ d : ℝ, density (weak z) d}.Countable

def probability : Prop :=
  ∃ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ ∧
    μ (Ioc 0 1) = 1 ∧ ContinuousAt (ProbabilityTheory.cdf μ) 0 ∧
    (∀ x : ℝ, 0 < x → 0 < ProbabilityTheory.cdf μ x) ∧
    valid (ProbabilityTheory.cdf μ) ∧ exponent (ProbabilityTheory.cdf μ)

def bracket : Prop :=
  ∀ x : ℝ, let F := Function.rightLim (fun t => atTop.liminf (freq (weak t)))
           Function.leftLim F x ≤ atTop.liminf (freq (strict x)) ∧
           atTop.liminf (freq (strict x)) ≤ atTop.limsup (freq (strict x)) ∧
           atTop.limsup (freq (strict x)) ≤ atTop.limsup (freq (weak x)) ∧
           atTop.limsup (freq (weak x)) ≤ F x

def common : Prop :=
  ∃ E : Set ℝ, E.Countable ∧ ∀ z : ℝ, z ∉ E → ∃ d : ℝ, density (strict z) d ∧ density (weak z) d

def uniqueLaw : Prop :=
  ∃! μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ ∧ valid (ProbabilityTheory.cdf μ)

def bounds : Prop :=
  ∀ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ → valid (ProbabilityTheory.cdf μ) →
    (fun x => ProbabilityTheory.cdf μ x) =O[𝓝[>] 0] (fun x => x * Real.log (2/x)) ∧
    (∀ z : ℝ, ContinuousAt (ProbabilityTheory.cdf μ) z → density (strict z) (ProbabilityTheory.cdf μ z)) ∧
    exponent (ProbabilityTheory.cdf μ)

end AsymptoticTarget

namespace AsymptoticTarget.Intervals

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
end AsymptoticTarget.Intervals

def AsymptoticTarget.interval : Prop :=
  AsymptoticTarget.exponent fun t =>
    Filter.atTop.limsup (AsymptoticTarget.freq (AsymptoticTarget.Intervals.strictEvent t))
