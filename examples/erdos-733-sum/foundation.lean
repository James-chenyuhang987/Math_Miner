import PriorGrid

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733
open scoped Topology Classical

namespace Join733
noncomputable section

def shift (v : Point) (P : Finset Point) : Finset Point := P.image (v + ·)

def shifted (v : Point) (l : Line) : Line :=
  ⟨AffineSubspace.map (AffineEquiv.constVAdd ℝ Point v) l.val, by
    obtain ⟨x,hx⟩ := l.property.1
    exact ⟨_,AffineSubspace.mem_map.mpr ⟨x,hx,rfl⟩⟩, by
    rw [AffineSubspace.map_direction]
    rw [show (↑(AffineEquiv.constVAdd ℝ Point v) : Point →ᵃ[ℝ] Point).linear = LinearMap.id by rfl, Submodule.map_id]
    exact l.property.2⟩

def separate (P Q : Finset Point) : Prop :=
  Disjoint P Q ∧ (∀ j : Line, 2 ≤ lineCount P j → lineCount Q j = 0) ∧
    (∀ j : Line, 2 ≤ lineCount Q j → lineCount P j = 0)

def path (a u : ℝ) : Point := !₂[u,a*u]

def forbidden (P Q : Finset Point) (a : ℝ) : Set ℝ :=
  {u | ∃ x ∈ Q, ∃ l : Line, 2 ≤ lineCount P l ∧ path a u + x ∈ l.val}

def augmented (n m : ℕ) (X : List ℕ) (Y : List ℕ) (Z : List ℕ) : Prop :=
  Z ∈ allLinesSequences (n+m) ∧ core Z = core X + core Y

def saturated (n t b : ℕ) := {X ∈ boundedLists n | b ≤ mass X t}

end
end Join733
