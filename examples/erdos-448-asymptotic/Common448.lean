import Miner448.Basic

open Filter

namespace Set
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

theorem HasDensity.empty : (∅ : Set ℕ).HasDensity 0 := by
  simp [HasDensity,partialDensity]

theorem HasDensity.univ : (Set.univ : Set ℕ).HasDensity 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [partialDensity, Set.ncard_Iio_nat,hn.ne']
end Set

theorem Erdos448.tauPlus_le_tau (n : ℕ) : Erdos448.tauPlus n ≤ n.divisors.card :=
  Finset.card_image_le
