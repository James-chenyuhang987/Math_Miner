import PriorSparse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733
open scoped Topology Classical

namespace Grid733
noncomputable section

def mass (X : List ℕ) (t : ℕ) := (X.map (· - t)).sum

def incidenceSet (L : Finset Line) (x : Point) := L.filter (fun l => x ∈ l.val)

def excess (L : Finset Line) (x : Point) := (incidenceSet L x).card - 2

def gridMap (z : ℕ × ℕ) : Point := !₂[(z.1:ℝ) + 2*z.2, z.2]

def board (k : ℕ) : Finset Point :=
  ((Finset.range k) ×ˢ (Finset.range k)).image gridMap

def family (P : Finset Point) (s : ℝ) (R : Finset Line) : Prop :=
  (∀ x ∈ P, ∃ l ∈ R, x ∈ l.val) ∧
  ∀ l ∈ R, ∃ b : ℝ, ∀ x, x ∈ l.val ↔ slopeCoord s x = b

def threshold (n : ℕ) := (n.sqrt - 1) / 3

def missed (n e : ℕ) := allLinesSequences n \ rare n e

end
end Grid733
