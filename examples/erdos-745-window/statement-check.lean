import Solution
open Erdos745 Fixed745
open scoped Classical

-- The empty graph gives a singleton sample space at m = 0.
example : (graphs 0 0).card = 1 := by rw [card_graphs]; decide
-- Infeasible layers carry zero mass, even for the sure event.
example (P : SimpleGraph (Fin 2) → Prop) : uniform 2 2 P = 0 := by
  simp [uniform,card_graphs]
example : (graphs 4 2).card = 15 := by rw [card_graphs]; decide
example : bin 1 2 1 = 1/2 := by
  rw [binomial, mass, coe_edgeProbability zero_le_one (by decide) (by norm_num)]
  norm_num [show (2:ℕ).choose 2 = 1 by decide]
example : bin 0 3 0 = 1 := by
  rw [binomial, mass, coe_edgeProbability (by norm_num) (by decide) (by norm_num)]
  norm_num
example : bin 3 3 0 = 0 := by
  rw [binomial, mass, coe_edgeProbability (by norm_num) (by decide) (by norm_num)]
  norm_num [show (3:ℕ).choose 2 = 3 by decide]
example : pairRank (∅ : PairGraph 0) 2 = 0 := by
  rw [rank_two]
  have h := twice_secondLargestComponentOrder_le (decode (∅ : PairGraph 0))
  rw [Fintype.card_fin] at h
  omega
example : pairRank (∅ : PairGraph 2) 2 = 1 := by
  rw [rank_two]
  let G := decode (∅ : PairGraph 2)
  have h0 : G = ⊥ := by
    ext u v
    rw [show G.Adj = _ from linked_iff (∅ : PairGraph 2)]
    simp [linked]
  change secondLargestComponentOrder G = 1
  have hu := twice_secondLargestComponentOrder_le G
  rw [Fintype.card_fin] at hu
  have hl : 1 ≤ secondLargestComponentOrder G := by
    apply (le_secondLargestComponentOrder_iff_exists G (by decide : 0 < 1)).2
    refine ⟨G.connectedComponentMk 0, G.connectedComponentMk 1, ?_, ?_, ?_⟩
    · simp [h0, SimpleGraph.ConnectedComponent.eq]
    · exact (Set.ncard_pos (Set.toFinite _)).mpr (G.connectedComponentMk 0).nonempty_supp
    · exact (Set.ncard_pos (Set.toFinite _)).mpr (G.connectedComponentMk 1).nonempty_supp
  omega
