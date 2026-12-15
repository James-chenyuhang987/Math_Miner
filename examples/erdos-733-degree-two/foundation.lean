import PriorCross

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733
open scoped Topology Classical

namespace Square733
noncomputable section

/-- Durfee square with the right arm written in row lengths, including zeros. -/
def rectangle (S : Multiset ℕ) (k : ℕ) (U V : Multiset ℕ) : Prop :=
  S = U.map (fun x => x+k) + V ∧ U.card = k ∧ ∀ j ∈ V, j ≤ k

/-- Even labels record the right arm by columns, odd labels the bottom by rows. -/
def tags (N : ℕ) (U V : Multiset ℕ) :=
  (columns N U).map (fun j => 2*j) + V.map (fun j => 2*j-1)

def admissible (N k : ℕ) (M : Multiset ℕ) : Prop :=
  (∀ j ∈ M, j ≤ 2*k) ∧ 2*k^2 + M.sum ≤ 2*N ∧ M.card ≤ 2*N

def high (m : ℕ) (S : Multiset ℕ) := S.filter (m^2 ≤ ·)
def shiftDown (m : ℕ) (S : Multiset ℕ) := S.map (· - m)

abbrev Key (m : ℕ) :=
  Fin (2*m^6+1) × (Fin (m^2) → Fin (2*m^6+1)) × (Fin (2*m^2+1) → Fin (2*m^6+1))

def key (m k : ℕ) (M : Multiset ℕ) : Key m :=
  (Fin.ofNat _ k, fun i => Fin.ofNat _ (M.count i.val),
    fun i => Fin.ofNat _ (height (high m M) (i.val * m)))

def allowance (m : ℕ) : ℕ := 2*m^6 + 40*m^5

def loss (m : ℕ) : ℕ := (2*m^6+1)^(3*m^2+2)

def density (n : ℕ) := Real.log (g n) / Real.sqrt n

def constant := Real.pi * Real.sqrt (2 / 3)

end
end Square733
