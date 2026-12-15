import ErdosProblems.Erdos745.CriticalUpper
import ErdosProblems.Erdos745.SubcriticalUpper
import ErdosProblems.Erdos746.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Erdos745
open scoped Classical

namespace Fixed745
noncomputable section


def size {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := G.edgeSet.ncard

def graphs (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G ↦ size G = m

def uniform (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ((graphs n m).filter P).card / ((graphs n m).card : ℝ)

def bin (lam : ℝ) (n m : ℕ) : ℝ :=
  probability lam n (fun G ↦ size G = m)

def mass (lam : ℝ) (n m : ℕ) : ℝ :=
  (edgeProbability lam n : ℝ) ^ m * (1 - (edgeProbability lam n : ℝ)) ^ (n.choose 2 - m)

def avg (lam : ℝ) (n : ℕ) : ℝ :=
  (n.choose 2 : ℕ) * (edgeProbability lam n : ℝ)

def window (lam : ℝ) (n : ℕ) (w : ℝ) : Finset ℕ :=
  (Finset.range (n.choose 2 + 1)).filter (fun m ↦ |(m:ℝ) - avg lam n| < w)


def rootScale (n : ℕ) : ℝ := Real.sqrt (criticalScale n)
def shifted (B : ℝ) (n : ℕ) : ℝ := 1 + B / rootScale n
def band (A : ℝ) (n m : ℕ) : Prop := |(m : ℝ) - n / 2| ≤ A * criticalScale n
def width (A : ℝ) : ℝ := 4 * (A + 2)

def big (n k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, k ≤ rootComponentOrder G v

def volume (n k : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  largeComponentVertexCount G k


abbrev PairEdge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev PairGraph (n : ℕ) := Finset (PairEdge n)

def pairMap (n : ℕ) : PairEdge n ↪ Edge n where
  toFun e := ⟨s(e.val.1, e.val.2), SimpleGraph.mem_edgeFinset.mpr
    e.property.ne⟩
  inj' := by
    intro e f he
    have h : s(e.val.1,e.val.2) = s(f.val.1,f.val.2) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · have hh := e.property
      rw [h1,h2] at hh
      exact (f.property.not_ge hh.le).elim

def decode {n : ℕ} (A : PairGraph n) := Erdos746.graphOfEdges (A.map (pairMap n))

def linked {n : ℕ} (A : PairGraph n) (u v : Fin n) : Prop :=
  ∃ e ∈ A, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)

def supportOf {n : ℕ} (A : PairGraph n) (v : Fin n) :=
  Finset.univ.filter fun w ↦ Relation.ReflTransGen (linked A) v w

def supports {n : ℕ} (A : PairGraph n) :=
  Finset.univ.image (supportOf A)

def atLeast {n : ℕ} (A : PairGraph n) (h : ℕ) :=
  ((supports A).filter fun S ↦ h ≤ S.card).card

def pairRank {n : ℕ} (A : PairGraph n) (i : ℕ) :=
  if i = 0 then 0 else
    (Finset.range (n+1)).sup fun h ↦ if i ≤ atLeast A h then h else 0

def pairLayer (n m : ℕ) :=
  ((Finset.univ : Finset (PairEdge n)).powerset).filter fun A ↦ A.card = m

def pairProb (n m : ℕ) (P : PairGraph n → Prop) : ℝ :=
  ((pairLayer n m).filter P).card / ((pairLayer n m).card : ℝ)

end
end Fixed745
