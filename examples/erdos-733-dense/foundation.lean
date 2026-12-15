import PriorJoin

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733 Join733
open scoped Topology Classical

namespace Dense733
noncomputable section

/-- The sparse subfamily whose mass falls below the required threshold. -/
def light (n t b : ℕ) := {X ∈ boundedLists n | mass X t < b}

def bundles (M : Multiset ℕ) (t d : ℕ) : Multiset ℕ :=
  ∑ j ∈ Finset.range (t+2), Multiset.replicate (M.count j / d) j

def residues (M : Multiset ℕ) (t d : ℕ) : Fin (t+2) → Fin (d+1) :=
  fun i => Fin.ofNat _ (M.count i.val % d)

def long (M : Multiset ℕ) (t : ℕ) := (M.filter (t+2 ≤ ·)).map (·-t)

def cost (n t b d : ℕ) := Fintype.card b.Partition *
  Fintype.card (2*n/d).Partition * (d+1)^(t+2)

def seed (n d : ℕ) := n - n / d
def budget (n d : ℕ) := 2 * seed n d - n/d

def scale (d : ℕ) : ℝ := 1 - 1 / (d : ℝ)
def K : ℝ := 2 * Real.pi / Real.sqrt 3
def C : ℝ := Real.pi * Real.sqrt (2/3)

def cutoff (e : ℕ → ℕ) (n : ℕ) := (e n).sqrt + 2
def leftRate (e : ℕ → ℕ) (n : ℕ) := Real.log (missed n (e n)).ncard / Real.sqrt n
end
end Dense733
