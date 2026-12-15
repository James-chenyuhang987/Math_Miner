import PriorWeak
open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745
open scoped Topology BigOperators Classical ENNReal

namespace Link745
noncomputable section

def joined {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  G ⊔ SimpleGraph.edge u v

def cluster {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin n) :=
  (G.connectedComponentMk u).supp.toFinset

def total {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ v : Fin n, (rootComponentOrder G v : ℝ)

def flag (k a : ℕ) : ℝ := if k ≤ a then 1 else 0

end
end Link745

namespace Link745
noncomputable section

def entry (x : Seq 2) (r : ℕ) : ℝ :=
  if r = 0 then 0 else x (r-1)

def score (x : Seq 2) (r : ℕ) : ℝ :=
  ‖x‖^2 + entry x r * |entry x r|

def signal (x : Seq 2) (r : ℕ) : ℝ :=
  score x r / (1 + score x r)

def energy {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : ℝ :=
  total G + (order G r : ℝ)^2

end
end Link745

namespace Link745
noncomputable section

def endpoints {n : ℕ} (e : Edge n) : Fin n × Fin n :=
  Classical.choose (Sym2.mk_surjective e.val)

def incidentMass {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge n) : ℝ :=
  (rootComponentOrder G (endpoints e).1:ℝ) * rootComponentOrder G (endpoints e).2

def sample {n : ℕ} (A : Finset (Edge n)) (J : Finset ℕ) : J → ℝ :=
  fun i ↦ signal (path 2 (Erdos746.graphOfEdges A)) i

end
end Link745

namespace Link745
noncomputable section

def pool (α : Type) [Fintype α] (m : ℕ) : Finset (Finset α) :=
  (Finset.univ : Finset α).powersetCard m

def mean {α : Type} [Fintype α] (m : ℕ) (f : Finset α → ℝ) :=
  (∑ A ∈ pool α m, f A) / ((pool α m).card:ℝ)

end
end Link745

namespace Link745

def compareTests (μ ν : ℕ → Law 2) : Prop :=
  ∀ (J : Finset ℕ) (f : (J → ℝ) → ℝ), (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) →
    (∃ L, LipschitzWith L f) →
    Tendsto (fun n ↦ (∫ x, f (fun i : J ↦ signal x i) ∂(μ n : Measure (Seq 2))) -
      (∫ x, f (fun i : J ↦ signal x i) ∂(ν n : Measure (Seq 2)))) atTop (𝓝 0)

def close (A : ℝ) (lam : ℕ → ℝ) (m : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, admissible A n (lam n) ∧ m n ≤ n.choose 2 ∧ band A n (m n)) ∧
    Tendsto (fun n ↦ (avg (lam n) n - m n)/criticalScale n) atTop (𝓝 0)

def modelPair (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℕ → ℝ) (m : ℕ → ℕ) (μ ν : ℕ → Law p) : Prop :=
  ∀ᶠ n in atTop, (μ n : Measure (Seq p)) = pathLaw p (lam n) n ∧
    (ν n : Measure (Seq p)) = fixedLaw p n (m n)

end Link745
