import Solution
open Erdos745 Miner745 Filter
open scoped Topology BigOperators Classical

example : criticalEdgeProbability 0 = 0 := by simp [criticalEdgeProbability]
example : (edgeProbability 5 2 : ℝ) = 1 := by norm_num [edgeProbability]
example : (edgeProbability (-1) 2 : ℝ) = 0 := by norm_num [edgeProbability]

example (G : SimpleGraph (Fin 0)) : secondLargestComponentOrder G = 0 := by
  have h := twice_secondLargestComponentOrder_le G
  simp at h
  omega
example (G : SimpleGraph (Fin 1)) : secondLargestComponentOrder G = 0 := by
  have h := twice_secondLargestComponentOrder_le G
  simp at h
  omega

example : secondLargestComponentOrder (⊥ : SimpleGraph (Fin 2)) = 1 := by
  let G : SimpleGraph (Fin 2) := ⊥
  have hu := twice_secondLargestComponentOrder_le G
  rw [Fintype.card_fin] at hu
  have hl : 1 ≤ secondLargestComponentOrder G := by
    apply (le_secondLargestComponentOrder_iff_exists G (by decide : 0 < 1)).2
    refine ⟨G.connectedComponentMk 0, G.connectedComponentMk 1, ?_, ?_, ?_⟩
    · simp [G, SimpleGraph.ConnectedComponent.eq]
    · exact (Set.ncard_pos (Set.toFinite _)).mpr (G.connectedComponentMk 0).nonempty_supp
    · exact (Set.ncard_pos (Set.toFinite _)).mpr (G.connectedComponentMk 1).nonempty_supp
  change secondLargestComponentOrder G = 1
  omega

example : secondLargestComponentOrder (⊤ : SimpleGraph (Fin 2)) = 0 := by
  by_contra h
  obtain ⟨C, D, hne, _, _⟩ :=
    (le_secondLargestComponentOrder_iff_exists (⊤ : SimpleGraph (Fin 2)) (by decide : 0 < 1)).mp
      (Nat.one_le_iff_ne_zero.mpr h)
  apply hne
  induction C using SimpleGraph.ConnectedComponent.ind with | _ v =>
    induction D using SimpleGraph.ConnectedComponent.ind with | _ w =>
      apply SimpleGraph.ConnectedComponent.sound
      by_cases hv : v = w
      · subst w
        exact SimpleGraph.Reachable.rfl
      · exact (show (⊤ : SimpleGraph (Fin 2)).Adj v w from hv).reachable
