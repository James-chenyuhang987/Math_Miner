import CheckedDesign
import CheckedPartitions
import PrimeNumberTheoremAnd.Consequences

open Finset Filter Real ErdosProblems.P732
open scoped Classical Topology BigOperators

noncomputable section
namespace Sharp732

abbrev Family (n : ℕ) := {xs : List ℕ // BlockCompatibleSequence n xs}
def countLists (n : ℕ) : ℝ :=
  Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs}
def base (s k : ℕ) := if k ≤ s then s^2 / k + 1 else 1
def symbol (s k : ℕ) := if k ≤ s then 2*k-1 else 2*(k-s)
def packet (n s : ℕ) (xs : List ℕ) : Multiset ℕ :=
  ∑ k ∈ range (n+1), Multiset.replicate (xs.count k / base s k) (symbol s k)
def excess (s : ℕ) (xs : List ℕ) : ℕ :=
  ∑ i : Fin xs.length, (xs.get i - s)
def normalized (n : ℕ) := log (countLists n) / (√(n : ℝ) * log n)

end Sharp732
end

def Sharp732.through {ι α : Type} [DecidableEq α]
    (J : Finset ι) (A : ι → Finset α) (x : α) : Finset ι :=
  J.filter (fun i => x ∈ A i)
