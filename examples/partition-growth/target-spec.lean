import Mathlib

open Filter
open scoped Topology Classical
namespace PartitionTarget
noncomputable section

def partitions (n : ℕ) : ℝ := Fintype.card n.Partition
def C := Real.pi * Real.sqrt (2 / 3)

def emptyPartition : Prop := partitions 0 = 1
def positive : Prop := ∀ n : ℕ, 1 ≤ partitions n
def deleteCopies : Prop :=
  ∀ {n k j : ℕ}, 0 < j → k*j ≤ n →
    Fintype.card {q : n.Partition // k ≤ q.parts.count j} =
      Fintype.card (n-k*j).Partition

def formulaTwo : Prop :=
  ∀ n : ℕ, n * Fintype.card n.Partition = ∑ k ∈ Finset.Icc 1 n,
    ∑ j ∈ Finset.range (n+1), if k*j ≤ n then j * Fintype.card (n-k*j).Partition else 0

def geometricBound : Prop :=
  ∀ {x : ℝ}, 0 < x → Real.exp (-x) / (1 - Real.exp (-x))^2 ≤ 1 / x^2

def eventualMass : Prop :=
  ∀ {c : ℝ}, 0 < c → c < 2 * (Real.pi / Real.sqrt 6) →
    ∀ᶠ n : ℕ in atTop, (n : ℝ) < ∑ k ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.range (n+1), if k*j ≤ n then
        j * Real.exp (c * (Real.sqrt (↑(n-k*j) : ℝ) - Real.sqrt n)) else 0

def formulaFour : Prop :=
  ∀ {n : ℕ}, 0 < n → partitions n < Real.exp (C * Real.sqrt n)

def formulaFive : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
    1 / A * Real.exp ((C - ε) * Real.sqrt n) < partitions n

def normalized : Prop :=
  Tendsto (fun n : ℕ => Real.log (partitions n) / Real.sqrt n) atTop (𝓝 C)

def formulaThree : Prop :=
  Tendsto (fun n : ℕ => Real.log (partitions n) / (C * Real.sqrt n)) atTop (𝓝 1)

end
end PartitionTarget
