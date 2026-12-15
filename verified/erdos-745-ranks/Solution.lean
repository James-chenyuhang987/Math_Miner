import Reuse

open Filter Erdos745 Fixed745 Rank745
open scoped Topology BigOperators Classical

theorem Rank745.filter_threshold (L : List ℕ) (hl : L.Pairwise (· ≥ ·))
    {k : ℕ} (hk : 0 < k) (i : ℕ) :
    k ≤ L.getD i 0 ↔ i+1 ≤ (L.filter (k ≤ ·)).length := (
  by
    induction L generalizing i with
    | nil => simp only [List.getD_nil, List.filter_nil, List.length_nil]; omega
    | cons a L ih =>
      obtain ⟨ha,hL⟩ := List.pairwise_cons.mp hl
      by_cases h : k ≤ a
      · rw [List.filter_cons_of_pos (by simpa using h)]
        cases i with
        | zero => simp [h]
        | succ i =>
          rw [List.getD_cons_succ, List.length_cons, Nat.succ_le_succ_iff]
          exact ih hL i
      · have he : (L.filter (k ≤ ·)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          simpa using (show ¬ k ≤ b from fun he ↦ h (he.trans (ha b hb)))
        rw [List.filter_cons_of_neg (by simpa using h), he, List.length_nil]
        cases i with
        | zero => simp [h]
        | succ i =>
          rw [List.getD_cons_succ, ih hL i, he, List.length_nil]
          omega
)

theorem Rank745.volume_sum {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    volume n k G = ∑ C : G.ConnectedComponent,
      if k ≤ C.supp.ncard then (C.supp.ncard:ℝ) else 0 := (
  by
    let S := (Finset.univ : Finset G.ConnectedComponent).filter (fun C ↦ k ≤ C.supp.ncard)
    let f := fun C : G.ConnectedComponent ↦ C.supp.toFinset
    have hd : (S : Set G.ConnectedComponent).PairwiseDisjoint f := by
      intro C _ D _ hne
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact hne (((C.mem_supp_iff v).mp (Set.mem_toFinset.mp hv)).symm.trans
        ((D.mem_supp_iff v).mp (Set.mem_toFinset.mp hw)))
    have hc : S.biUnion f = Finset.univ.filter (fun v : Fin n ↦ k ≤ rootComponentOrder G v) := by
      ext v
      constructor
      · intro hv
        obtain ⟨C,hC,hvC⟩ := Finset.mem_biUnion.mp hv
        have he := (C.mem_supp_iff v).mp (Set.mem_toFinset.mp hvC)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [rootComponentOrder, he]
        exact (Finset.mem_filter.mp hC).2
      · intro hv
        exact Finset.mem_biUnion.mpr ⟨G.connectedComponentMk v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩,
          Set.mem_toFinset.mpr (((G.connectedComponentMk v).mem_supp_iff v).mpr rfl)⟩
    rw [← Finset.sum_filter]
    change ((Finset.univ.filter (fun v : Fin n ↦ k ≤ rootComponentOrder G v)).card:ℝ) =
      ∑ C ∈ S, (C.supp.ncard : ℝ)
    rw [← hc,Finset.card_biUnion hd, Nat.cast_sum]
    simp only [f, Set.ncard_eq_toFinset_card']
)

theorem Rank745.edge_budget {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ C : G.ConnectedComponent, Nat.card (G.induce C.supp).edgeSet ≤ size G := (
  by
    let F : (Σ C : G.ConnectedComponent, (G.induce C.supp).edgeSet) → G.edgeSet :=
      fun e ↦ (SimpleGraph.Embedding.induce e.1.supp).mapEdgeSet e.2
    have he : ∀ e v, v ∈ (F e).val → v ∈ e.1.supp := by
      rintro ⟨C,e⟩ v hv
      change v ∈ Sym2.map (fun a : C.supp ↦ a.val) e.val at hv
      obtain ⟨a,_,ha⟩ := Sym2.mem_map.mp hv
      rw [← ha]
      exact a.property
    have hin : Function.Injective F := by
      rintro ⟨C,e⟩ ⟨D,f⟩ heq
      let v := (Quot.out (F ⟨C,e⟩).val).1
      have hm : v ∈ (F ⟨C,e⟩).val := Sym2.out_fst_mem _
      have hc : v ∈ C.supp := he ⟨C,e⟩ _ hm
      have hd : v ∈ D.supp := he ⟨D,f⟩ _ (heq ▸ hm)
      have h : C = D := ((C.mem_supp_iff v).mp hc).symm.trans ((D.mem_supp_iff v).mp hd)
      subst h
      have eq : e = f := (SimpleGraph.Embedding.induce (G := G) C.supp).mapEdgeSet.injective heq
      rw [eq]
    have h := Nat.card_le_card_of_injective F hin
    rw [Nat.card_sigma] at h
    exact h
)

theorem Rank745.mem_group {n : ℕ} (G : SimpleGraph (Fin n)) (r v : Fin n) :
    v ∈ groupOf G r ↔ G.Reachable r v := (
  by
    rw [groupOf, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff, eq_comm,
      SimpleGraph.ConnectedComponent.eq]
)

theorem Rank745.group_size {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    (groupOf G r).card = rootComponentOrder G r := (
  by
    rw [groupOf, ← Set.ncard_eq_toFinset_card']
    rfl
)

theorem Rank745.choose_all (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ a B C : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ B ∧ 1 ≤ C ∧ high A < C ∧
      high A ≤ δ*B ∧ (B+1+high A)*high A ≤ δ*(C-high A)^2 ∧
      2*(8*(C+1)) + 4/δ ≤ low A / a := (
  by
    have hH : 0 < high A := by
      have hp : 0 < pathHeightDecay := by unfold pathHeightDecay; positivity
      unfold high
      positivity
    let B := max 1 (high A / δ)
    let D := max 1 ((B+1+high A)*high A / δ)
    let C := high A + D
    let a := min 1 (low A / (2*(8*(C+1)) + 4/δ))
    have hB : 1 ≤ B := le_max_left _ _
    have hD : 1 ≤ D := le_max_left _ _
    have hC : 1 ≤ C := by unfold C; linarith
    have hg : 0 < low A := by unfold low; positivity
    have ha : 0 < a := lt_min zero_lt_one (by positivity)
    refine ⟨a,B,C,ha,min_le_left _ _,hB,hC,by unfold C; linarith,?_,?_,?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ hd).mp (le_max_right 1 _)
    · have h : (B+1+high A)*high A ≤ D*δ := (div_le_iff₀ hd).mp (le_max_right 1 _)
      rw [show C-high A = D by unfold C; ring, mul_comm δ]
      exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hD]) hd.le)
    · rw [le_div_iff₀ ha,mul_comm]
      exact (le_div_iff₀ (by positivity : (0:ℝ) < 2*(8*(C+1))+4/δ)).mp (min_le_right 1 _)
)

theorem Rank745.rs_one {r : ℕ} (hr : 0 < r) : 1 ≤ rootScale r := (
  by
    have h : (1:ℝ) ≤ (rootScale r)^3 := by rw [ref_rs_cube]; exact_mod_cast hr
    by_contra! he
    exact h.not_gt (pow_lt_one₀ (ref_rs_pos hr).le he (by decide))
)

theorem Rank745.length_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    0 < lengthScale n r := (
  by
    exact div_pos (ref_rs_pos hn) (ref_rs_pos hr)
)

theorem Rank745.scale_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    0 < rankScale n r := (
  by
    exact div_pos (criticalScale_pos hn) (criticalScale_pos hr)
)

theorem Rank745.length_sq (n r : ℕ) : (lengthScale n r)^2 = rankScale n r := (
  by
    rw [lengthScale,div_pow,ref_rs_sq,ref_rs_sq,rankScale]
)

theorem Rank745.mass_eq {n r : ℕ} (hr : 0 < r) :
    (r:ℝ) * rankScale n r = rootScale r * criticalScale n := (
  by
    have hp := ref_rs_pos hr
    rw [rankScale, ← ref_rs_sq r]
    rw [← mul_div_assoc]
    rw [div_eq_iff (by positivity), ← ref_rs_cube r]
    ring
)

theorem Rank745.scale_rpow (n r : ℕ) : rankScale n r = ((n:ℝ)/r)^(2/3:ℝ) := (
  by
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    rfl
)

theorem Rank745.round_scale {x : ℝ} (h : 2 ≤ x) :
    2 ≤ ⌊x⌋₊ ∧ x/2 ≤ (⌊x⌋₊:ℝ) := (
  by
    constructor
    · exact (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by norm_num; exact h)
    · linarith [Nat.lt_floor_add_one x]
)

theorem Rank745.eight_root (i : ℕ) : rootScale (8^i) = 2^i := (
  by
    have h := ref_rs_cube (8^i)
    push_cast at h
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change rootScale (8^i)^3 = ((2:ℝ)^i)^3
    rw [h,← pow_mul,mul_comm i,pow_mul]
    norm_num
)

theorem Rank745.room {A α : ℝ} (hα : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ m r : ℕ, band A n m → (r:ℝ) ≤ α*n → m + r ≤ n := (
  by
    have hd : 0 < 1/2-α := by linarith
    filter_upwards [ref_rs_tendsto.eventually_ge_atTop (A / (1/2-α))] with n hn
    intro m r hm hr
    have h : A * criticalScale n ≤ (1/2-α)*n := by
      have hs : criticalScale n * rootScale n = n := criticalScale_mul_sqrt n
      have hu := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hn) (criticalScale_nonneg n)
      linarith only [hu,congrArg (fun z ↦ (1/2-α)*z) hs]
    have hb : (m:ℝ) - n/2 ≤ A * criticalScale n := (abs_le.mp hm).2
    exact_mod_cast (by linarith only [hb,h,hr] : (m:ℝ)+r ≤ n)
)

theorem Rank745.transfer_event {n : ℕ} (hn : 2 ≤ n) {A lam δ : ℝ}
    (hA : A ≤ rootScale n) (hs : 1 ≤ criticalScale n) (hδ : 0 < δ)
    (hd : |lam-1| ≤ A / rootScale n)
    (E : SimpleGraph (Fin n) → Prop)
    (hE : ∀ m : ℕ, m ≤ n.choose 2 → band (A+2) n m → 1 - δ ≤ uniform n m E) :
    1 - δ - 1 / rootScale n ≤ probability lam n E := (
  by
    have ht := ref_rs_pos (show 0 < n by omega)
    have hl : |lam-1| ≤ 1 := hd.trans ((div_le_one ht).mpr hA)
    have h0 : 0 ≤ lam := by linarith [(abs_le.mp hl).1]
    have h2 : lam ≤ 2 := by linarith [(abs_le.mp hl).2]
    have hb : probability lam n (fun G ↦ ¬ E G) ≤ δ +
        probability lam n (fun G ↦ size G ∉ window lam n (criticalScale n)) := by
      apply ref_on_bound lam n _ _ hδ.le
      intro m hm
      have hcap := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hu := hE m hcap (ref_near_band hn h0 h2 hs hd hm)
      rw [ref_u_not hcap]
      linarith
    rw [probability_not, ref_outside_eq] at hb
    linarith only [hb,ref_near_concentration hn h0 h2]
)

theorem Rank745.threshold {n r k : ℕ} (G : SimpleGraph (Fin n)) (hr : 0 < r) (hk : 0 < k) :
    k ≤ order G r ↔ r ≤ largeComponentCount G k := (
  by
    rw [order, if_neg hr.ne', largeComponentCount_eq_filter_length,
      filter_threshold _ (pairwise_rankedComponentOrders G) hk, Nat.sub_add_cancel hr]
)

theorem Rank745.volume_lower {n j k : ℕ} (G : SimpleGraph (Fin n)) (h : k ≤ j) :
    (j:ℝ) * largeComponentCount G j ≤ volume n k G := (
  by
    rw [volume_sum]
    change (j:ℝ) * ((Finset.univ.filter fun C : G.ConnectedComponent ↦ j ≤ C.supp.ncard).card:ℝ) ≤ _
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro C _
    by_cases hj : j ≤ C.supp.ncard
    · rw [if_pos hj, if_pos (h.trans hj)]
      exact Nat.cast_le.mpr hj
    · rw [if_neg hj]
      split_ifs <;> positivity
)

theorem Rank745.volume_gap {n k : ℕ} (G : SimpleGraph (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    volume n k G ≤ volume n ⌈s⌉₊ G + (largeComponentCount G k : ℝ) * s := (
  by
    rw [volume_sum,volume_sum]
    change _ ≤ _ + ((Finset.univ.filter fun C : G.ConnectedComponent ↦ k ≤ C.supp.ncard).card:ℝ) * s
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro C _
    by_cases hk : k ≤ C.supp.ncard
    · rw [if_pos hk,if_pos hk]
      split_ifs with h
      · exact le_add_of_nonneg_right hs
      · rw [zero_add]
        exact (lt_of_not_ge (fun hl ↦ h (Nat.ceil_le.mpr hl))).le
    · rw [if_neg hk,if_neg hk]
      split_ifs <;> positivity
)

theorem Rank745.count_budget {n : ℕ} (G : SimpleGraph (Fin n)) :
    n ≤ size G + largeComponentCount G 1 := (
  by
    have h : ∑ C : G.ConnectedComponent, C.supp.ncard = n := by
      simpa using (sum_componentOrders G)
    have hc (C : G.ConnectedComponent) : 1 ≤ C.supp.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp
    have he : largeComponentCount G 1 = Fintype.card G.ConnectedComponent := by
      simp [largeComponentCount,hc]
    rw [he]
    calc
      _ = _ := h.symm
      _ ≤ ∑ C : G.ConnectedComponent, (Nat.card (G.induce C.supp).edgeSet + 1) := by
        exact Finset.sum_le_sum fun C _ ↦
          (C.maximal_connected_induce_supp.1).card_vert_le_card_edgeSet_add_one
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        simpa using Nat.add_le_add_right (edge_budget G) (Fintype.card G.ConnectedComponent)
)

theorem Rank745.group_inherit {n : ℕ} (G H : SimpleGraph (Fin n)) (r : Fin n)
    (h : ∀ u v, u ∈ groupOf G r → G.Adj u v → H.Adj u v) :
    groupOf G r ⊆ groupOf H r := (
  by
    intro v hv
    rw [mem_group, SimpleGraph.reachable_iff_reflTransGen] at hv
    rw [mem_group]
    induction hv with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail u v path he ih =>
      exact ih.trans (h u v ((mem_group G r u).mpr
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr path)) he).reachable
)

theorem Rank745.size_eq {n r : ℕ} (hr : 0 < r) :
    (r:ℝ) * rankScale n r * lengthScale n r = n := (
  by
    rw [mass_eq hr,lengthScale, ← ref_rs_sq n]
    have hp := ref_rs_pos hr
    field_simp
    exact ref_rs_cube n
)

theorem Rank745.sum_inverse (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∑ i ∈ Finset.range N, δ / rootScale (8^i) ≤ 2*δ := (
  by
    have h : ∑ i ∈ Finset.range N, δ / (2:ℝ)^i = 2*δ - 2*δ/2^N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ,ih,pow_succ]
        ring
    simp_rw [eight_root]
    rw [h]
    exact sub_le_self _ (by positivity)
)

theorem Rank745.antitone_rank {n i r : ℕ} (G : SimpleGraph (Fin n)) (hi : 0 < i)
    (hir : i ≤ r) : order G r ≤ order G i := (
  by
    by_cases hk : 0 < order G r
    · exact (threshold G hi hk).mpr (hir.trans ((threshold G (hi.trans_le hir) hk).mp le_rfl))
    omega
)

theorem Rank745.rank_bound {n r : ℕ} (G : SimpleGraph (Fin n)) (hr : 0 < r) :
    order G r ≤ n := (
  by
    by_cases hk : 0 < order G r
    · have hc := (threshold G hr hk).mp le_rfl
      obtain ⟨C,hC⟩ := Finset.card_pos.mp (hr.trans_le hc)
      have hN : C.supp.ncard ≤ n := by
        have h := Set.ncard_le_ncard (Set.subset_univ C.supp)
        simpa using h
      exact (Finset.mem_filter.mp hC).2.trans hN
    omega
)

theorem Rank745.volume_to_rank {n k r : ℕ} (G : SimpleGraph (Fin n))
    (hr : 0 < r) (hk : 0 < k) {s C : ℝ} (hs : 0 < s) (hC : 1 ≤ C)
    (hlo : (C+1) * r * s < volume n k G)
    (hhi : volume n ⌈s⌉₊ G ≤ C * r * s) :
    k ≤ order G r ∧ (order G r : ℝ) ≤ C * s := (
  by
    constructor
    · apply (threshold G hr hk).mpr
      by_contra! h
      have hlt := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h : (largeComponentCount G k:ℝ) < r) hs
      linarith only [volume_gap (k := k) G hs.le, hlo,hhi,hlt]
    · by_cases h : ⌈s⌉₊ ≤ order G r
      · have hpos : 0 < order G r := (Nat.ceil_pos.mpr hs).trans_le h
        have hc := (threshold G hr hpos).mp le_rfl
        have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)).trans
          ((volume_lower G h).trans hhi)
        apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
        linarith only [hu]
      · have hlt : (order G r:ℝ) < s := lt_of_not_ge fun he ↦ h (Nat.ceil_le.mpr he)
        exact hlt.le.trans (le_mul_of_one_le_left hs.le hC)
)

theorem Rank745.order_min {n r : ℕ} (G : SimpleGraph (Fin n))
    (hr : 0 < r) (hm : size G + r ≤ n) : 1 ≤ order G r := (
  by
    apply (threshold G hr one_pos).mpr
    have h := count_budget G
    omega
)

theorem Rank745.order_max {n r : ℕ} (G : SimpleGraph (Fin n)) (hr : 0 < r) :
    (order G r:ℝ) * r ≤ n := (
  by
    by_cases h : 0 < order G r
    · have hc := (threshold G hr h).mp le_rfl
      have hv : volume n 0 G ≤ n := by
        exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq
          (by simp : (Finset.univ : Finset (Fin n)).card = n))
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)).trans
        ((volume_lower G (Nat.zero_le _)).trans hv)
    · rw [Nat.eq_zero_of_not_pos h]
      simp
)

theorem Rank745.group_local {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    EdgeLocal (incidentEdges S) (fun G ↦ groupOf G r = S) := (
  by
    intro A
    let G := Erdos746.graphOfEdges A
    let H := Erdos746.graphOfEdges (A ∩ incidentEdges S)
    have hl : H ≤ G := Erdos746.graphOfEdges_mono Finset.inter_subset_left
    have he (u v : Fin n) (hu : u ∈ S) (ha : G.Adj u v) : H.Adj u v := by
      unfold H
      rw [pairEdge_mem_graphOfEdges u v ha.ne,Finset.mem_inter]
      exact ⟨(pairEdge_mem_graphOfEdges _ _ ha.ne A).mp ha,
        (mem_incidentEdges_pair S _ rfl).mpr (Or.inl hu)⟩
    have hsub := group_inherit H G r (fun _ _ _ ha ↦ hl ha)
    constructor
    · intro hG
      change groupOf G r = S at hG
      have h' := group_inherit G H r (fun u v hu ↦ he u v (hG ▸ hu))
      exact (Finset.Subset.antisymm hsub h').trans hG
    · intro hH
      change groupOf H r = S at hH
      have hs : groupOf G r ⊆ groupOf H r := by
        intro v hv
        rw [mem_group, SimpleGraph.reachable_iff_reflTransGen] at hv
        rw [mem_group]
        induction hv with
        | refl => exact SimpleGraph.Reachable.refl _
        | @tail u v _ ha ih =>
          have hu : u ∈ S := hH ▸ (mem_group H r u).mpr ih
          exact ih.trans (he u v hu ha).reachable
      exact (Finset.Subset.antisymm hs hsub).trans hH
)

theorem Rank745.outside_le {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    outside S G ≤ G := (
  by
    exact (Erdos746.graphOfEdges_mono Finset.inter_subset_left).trans_eq (graphOfEdges_edgeCoordinates G)
)

theorem Rank745.outside_exact {n : ℕ} (G : SimpleGraph (Fin n)) {r v : Fin n}
    (hv : v ∉ groupOf G r) :
    rootComponentOrder G v ≤ rootComponentOrder (outside (groupOf G r) G) v := (
  by
    rw [← group_size, ← group_size]
    apply Finset.card_le_card
    apply group_inherit
    intro u w hu ha
    have hvu := (mem_group G v u).mp hu
    have hu' : u ∈ (groupOf G r)ᶜ := Finset.mem_compl.mpr
      (fun h ↦ hv ((mem_group G r v).mpr (((mem_group G r u).mp h).trans hvu.symm)))
    have hw : w ∈ (groupOf G r)ᶜ := Finset.mem_compl.mpr
      (fun h ↦ hv ((mem_group G r v).mpr (((mem_group G r w).mp h).trans (hvu.trans ha.reachable).symm)))
    exact (internalEdge_restriction_adj _ (edgeCoordinates G) hu' hw).mp
      (by rw [graphOfEdges_edgeCoordinates]; exact ha)
)

theorem Rank745.path_balance {k : ℕ} {t : ℝ} (ht : 0 < t) (hk : t^2 ≤ k) :
    (1/pathHeightDecay) / ((⌊t⌋₊:ℝ)+1) + (⌊t⌋₊:ℝ)/k ≤ (1/pathHeightDecay + 1) / t := (
  by
    have hd : 0 < pathHeightDecay := by unfold pathHeightDecay; positivity
    have hkr := (sq_pos_of_pos ht).trans_le hk
    rw [add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by positivity) ht (Nat.lt_floor_add_one t).le
    · rw [div_le_div_iff₀ hkr ht, one_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) ht.le).trans
        (by rw [← pow_two]; exact hk)
)

theorem Rank745.rescale {n r : ℕ} (hr : 0 < r)
    {A a C δ : ℝ} (hd : 0 < δ)
    (hsize : 2*(C+1) + 4/δ ≤ low A / a) :
    (a/rootScale r)^2 * criticalScale n = a^2 * rankScale n r ∧
    (C+1) * r * rankScale n r = ((C+1)*rootScale r) * criticalScale n ∧
    2*((C+1)*rootScale r) + 4/δ ≤ low A / (a/rootScale r) := (
  by
    have hr1 := rs_one hr
    have hp := ref_rs_pos hr
    refine ⟨?_,?_,?_⟩
    · rw [div_pow,ref_rs_sq,rankScale]
      ring
    · rw [mul_assoc (C+1),mass_eq hr, mul_assoc]
    · have h := mul_le_mul_of_nonneg_right hsize hp.le
      rw [div_div_eq_mul_div, mul_div_right_comm]
      linarith only [h,le_mul_of_one_le_right (by positivity : 0 ≤ 4/δ) hr1]
)

theorem Rank745.dense_prob {n r : ℕ} (hn : 64 ≤ n) (hr : 0 < r)
    {A a C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n) (ha : 0 < a)
    (ha1 : a ≤ 1) (hC : 1 ≤ C) (hd : 0 < δ)
    (hsize : 2*(8*(C+1)) + 4/δ ≤ low A / a) :
    probability (shifted (-width A) n) n (fun G ↦ ¬ dense n r a C G) ≤ δ / rootScale r := (
  by
    have hp := ref_rs_pos hr
    have hr1 := rs_one hr
    have hB : 0 ≤ width A := by unfold width; positivity
    rw [probability_not]
    by_cases hs : 2 ≤ a^2 * rankScale n r
    · let k := ⌊a^2 * rankScale n r⌋₊
      have hk : 2 ≤ k := (round_scale hs).1
      have hks : (k:ℝ) ≤ (a/rootScale r)^2 * criticalScale n := by
        have he : (a/rootScale r)^2 * criticalScale n = a^2 * rankScale n r := by
          rw [div_pow,ref_rs_sq,rankScale]; ring
        rw [he]
        exact Nat.floor_le (by linarith)
      have ha' := div_pos ha hp
      have ha2 := (div_le_one hp).mpr (ha1.trans hr1)
      have hsum : 2*(8*(C+1)*rootScale r) + 4/(δ/rootScale r) ≤ low A / (a/rootScale r) := by
        rw [div_div_eq_mul_div,div_div_eq_mul_div]
        rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div]
        linarith only [mul_le_mul_of_nonneg_right hsize hp.le]
      have hgain := (mul_le_mul_of_nonneg_right hsum (criticalScale_nonneg n)).trans
        (ref_gain_window hn hk hB ht ha' ha2 hks)
      have hlarge : 1 ≤ 8*(C+1)*rootScale r :=
        one_le_mul_of_one_le_of_one_le (by linarith) hr1
      have hks' := hks.trans
        (mul_le_of_le_one_left (criticalScale_nonneg n) (pow_le_one₀ ha'.le ha2))
      have hv := ref_volume_likely hn hk hB ht hlarge (div_pos hd hp) hks' hgain
      have he : 1 - δ/rootScale r ≤ probability (shifted (-width A) n) n (dense n r a C) :=
        hv.trans (probability_mono (fun _ h _ ↦ h))
      linarith only [he]
    have he : probability (shifted (-width A) n) n (dense n r a C) = 1 := by
      have ht : dense n r a C = fun _ ↦ True := by funext G; simp [dense,hs]
      rw [ht]
      simp [probability]
    rw [he,sub_self]
    exact (div_pos hd hp).le
)

theorem Rank745.total_failure {n : ℕ} (N : ℕ) (l : ℝ)
    (P : ℕ → SimpleGraph (Fin n) → Prop) {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ r : ℕ, 0 < r → probability l n (P r) ≤ δ / rootScale r) :
    probability l n (fun G ↦ ∃ i ∈ Finset.range N, P (8^i) G) ≤ 2*δ := (
  by
    exact (probability_exists_finset_le l n _ (fun i ↦ P (8^i))).trans
      ((Finset.sum_le_sum (fun i _ ↦ hp _ (by positivity))).trans (sum_inverse N hd))
)

theorem Rank745.pair_order {n : ℕ} (A : PairGraph n) (r : ℕ) :
    pairRank A r = order (decode A) r := (
  by
    by_cases h : r = 0
    · simp [h,pairRank, order]
    have hr := Nat.pos_of_ne_zero h
    rw [pairRank, if_neg h]
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      split_ifs with h
      · rw [ref_count_eq] at h
        by_cases hk : 0 < k
        · exact (threshold _ hr hk).mpr h
        omega
      · exact Nat.zero_le _
    · let k := order (decode A) r
      by_cases hk : 0 < k
      · have h : r ≤ atLeast A k := by
          rw [ref_count_eq]
          exact (threshold _ hr hk).mp le_rfl
        have hmem : k ∈ Finset.range (n+1) := Finset.mem_range.mpr
          (Nat.lt_succ_of_le (rank_bound _ hr))
        have hu := Finset.le_sup (f := fun j ↦ if r ≤ atLeast A j then j else 0) hmem
        simp only [if_pos h] at hu
        exact hu
      · change k ≤ _
        omega
)

theorem Rank745.outside_local {n : ℕ} (S : Finset (Fin n))
    (P : SimpleGraph (Fin n) → Prop) :
    EdgeLocal (internalEdges Sᶜ) (fun G ↦ P (outside S G)) := (
  by
    intro A
    simp only [outside,edgeCoordinates_graphOfEdges,Finset.inter_assoc,Finset.inter_self]
)

theorem Rank745.volume_mean {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r)
    {A : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n) :
    expectation (shifted (width A) n) n (volume n ⌈rankScale n r⌉₊) ≤
      high A * r * rankScale n r := (
  by
    have hp : 0 < n := by omega
    have hb : 0 ≤ width A := by unfold width; positivity
    let t := lengthScale n r
    let k := ⌈rankScale n r⌉₊
    have ht0 := length_pos hp hr
    have hle : (⌊t⌋₊:ℝ) ≤ rootScale n :=
      (Nat.floor_le ht0.le).trans (div_le_self (ref_rs_pos hp).le (rs_one hr))
    have hk : 0 < k := Nat.ceil_pos.mpr (scale_pos hp hr)
    have hk' : t^2 ≤ k := by rw [length_sq]; exact Nat.le_ceil _
    rw [ref_volume_expectation]
    calc
      _ ≤ ∑ _ : Fin n, high A / t := by
        apply Finset.sum_le_sum
        intro v _
        refine (ref_shift_root hn hk hb ht hle v).trans ?_
        rw [high, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (path_balance ht0 hk') (Real.exp_pos _).le
      _ = (n:ℝ) * (high A / t) := by simp
      _ = _ := by
        rw [← mul_div_assoc, div_eq_iff ht0.ne']
        calc
          _ = ((r:ℝ) * rankScale n r * t) * high A := by rw [size_eq hr]
          _ = _ := by ring
)

theorem Rank745.volume_gain {n m r k : ℕ} (hn : 64 ≤ n) (hr : 0 < r) (hk : 2 ≤ k)
    {A a C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (hC : 1 ≤ C) (hd : 0 < δ) (hks : (k:ℝ) ≤ a^2 * rankScale n r)
    (hsize : 2*(C+1) + 4/δ ≤ low A / a) :
    1 - δ - 1 / rootScale n ≤ uniform n m (fun G ↦
      (C+1) * r * rankScale n r < volume n k G) := (
  by
    obtain ⟨h1,h2,h3⟩ := rescale (n := n) hr hd hsize
    have hr1 := rs_one hr
    rw [h2]
    refine ref_enough_volume hn hk hA ht hm hcap (div_pos ha (ref_rs_pos hr))
      ((div_le_one (ref_rs_pos hr)).mpr (ha1.trans hr1)) ?_ hd (hks.trans_eq h1.symm) h3
    exact one_le_mul_of_one_le_of_one_le (by linarith) hr1
)

theorem Rank745.dense_all {n m : ℕ} (hn : 64 ≤ n)
    {A a C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2) (ha : 0 < a)
    (ha1 : a ≤ 1) (hC : 1 ≤ C) (hd : 0 < δ)
    (hsize : 2*(8*(C+1)) + 4/δ ≤ low A / a) :
    1 - 2*δ - 1/rootScale n ≤ uniform n m
      (fun G ↦ ∀ i ∈ Finset.range (n+1), dense n (8^i) a C G) := (
  by
    let P := fun G ↦ ∀ i ∈ Finset.range (n+1), dense n (8^i) a C G
    have hf := total_failure (n+1) (shifted (-width A) n) (fun r G ↦ ¬dense n r a C G)
      hd (fun r hr ↦ dense_prob hn hr hA ht ha ha1 hC hd hsize)
    have hbad : probability (shifted (-width A) n) n (fun G ↦ ¬ P G) ≤ 2*δ := by
      refine (probability_mono ?_).trans hf
      intro G h
      unfold P at h
      push Not at h
      exact h
    rw [probability_not] at hbad
    have h := (ref_sandwich hA (by omega) ht hm hcap P
      (fun _ _ le h i hi hs ↦ (h i hi hs).trans_le (ref_volume_mono le))).1
    change _ ≤ uniform n m P
    linarith only [hbad,h]
)

theorem Rank745.short_scale {n r : ℕ} (G : SimpleGraph (Fin n)) (hr : 0 < r)
    (hmin : 1 ≤ order G r) {a : ℝ} (ha : 0 < a) (h : a^2 * rankScale n r < 2) :
    a^2 / 2 * rankScale n r ≤ order G r ∧ (order G r:ℝ) ≤ (2/a) * rankScale n r := (
  by
    have hn : 0 < n := hmin.trans (rank_bound G hr)
    have hs := scale_pos hn hr
    have h1 : (1:ℝ) ≤ order G r := by exact_mod_cast hmin
    have ht : lengthScale n r ≤ 2/a := by
      rw [le_div_iff₀ ha]
      rw [← length_sq, ← mul_pow] at h
      nlinarith only [h]
    refine ⟨by linarith only [h,h1],?_⟩
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
    refine (order_max G hr).trans ?_
    rw [← size_eq (n := n) hr]
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (r:ℝ) * rankScale n r)]
)

theorem Rank745.uniform_full {n m : ℕ} (hcap : m ≤ n.choose 2)
    (P : SimpleGraph (Fin n) → Prop) (h : ∀ G, size G = m → P G) : uniform n m P = 1 := (
  by
    have he : (graphs n m).filter P = graphs n m := by
      exact Finset.filter_true_of_mem fun G hG ↦ h G (Finset.mem_filter.mp hG).2
    rw [uniform,he,ref_card_graphs,div_self]
    exact_mod_cast (Nat.choose_pos hcap).ne'
)

theorem Rank745.constants (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ C ∧ 2*(C+1) + 4/δ ≤ low A / a ∧ high A ≤ δ*C := (
  by
    let C := max 1 (high A / δ)
    let a := min 1 (low A / (2*(C+1) + 4/δ))
    have hc : 1 ≤ C := le_max_left _ _
    have hg : 0 < low A := by unfold low; positivity
    have ha : 0 < a := lt_min zero_lt_one (by positivity)
    refine ⟨a,C,ha,min_le_left _ _,hc,?_,?_⟩
    · rw [le_div_iff₀ ha,mul_comm]
      exact (le_div_iff₀ (by positivity : (0:ℝ) < 2*(C+1)+4/δ)).mp (min_le_right 1 _)
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (le_max_right 1 _)
)

theorem Rank745.joint_count (n m : ℕ) (P : (ℕ → ℕ) → Prop) :
    ((pairLayer n m).filter fun G ↦ P (pairRank G)).card =
      ((graphs n m).filter fun G ↦ P (order G)).card := (
  by
    have hf (A : PairGraph n) : A ∈ pairLayer n m ↔ A.card = m := by
      simp [pairLayer,Finset.subset_univ]
    apply Finset.card_bij (fun A _ ↦ decode A)
    · intro A h
      obtain ⟨hA,hP⟩ := Finset.mem_filter.mp h
      rw [show pairRank A = order (decode A) from funext (pair_order A)] at hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(ref_decode_size A).trans ((hf A).mp hA)⟩,hP⟩
    · intro A _ B _ he
      exact (ref_decode_bijective n).1 he
    · intro G hG
      obtain ⟨A,rfl⟩ := (ref_decode_bijective n).2 G
      obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hG
      refine ⟨A,Finset.mem_filter.mpr ⟨(hf A).mpr ?_,?_⟩,rfl⟩
      · exact (ref_decode_size A).symm.trans (Finset.mem_filter.mp ha).2
      · rw [show pairRank A = order (decode A) from funext (pair_order A)]
        exact hp
)

theorem Rank745.independent_outside {n : ℕ} (lam : ℝ) (S : Finset (Fin n))
    (r : Fin n) (P : SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ groupOf G r = S ∧ P (outside S G)) =
      probability lam n (fun G ↦ groupOf G r = S) *
      probability lam n (fun G ↦ P (outside S G)) := (
  by
    exact probability_disjoint_blocks lam n _ _ (by
      unfold incidentEdges
      exact Finset.disjoint_left.mpr fun e he he' ↦ (Finset.mem_sdiff.mp he).2 he') _ _ (group_local S r) (outside_local S P)
)

theorem Rank745.volume_tail {n m r : ℕ} (hn : 2 ≤ n) (hr : 0 < r)
    {A C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2)
    (hC : 1 ≤ C) (hlarge : high A ≤ δ*C) :
    1 - δ - 1 / rootScale n ≤ uniform n m (fun G ↦
      volume n ⌈rankScale n r⌉₊ G ≤ C * r * rankScale n r) := (
  by
    let v := volume n ⌈rankScale n r⌉₊
    let y := C * r * rankScale n r
    have hs := scale_pos (by omega : 0 < n) hr
    have hp : 0 < y := by unfold y; positivity
    have hx : expectation (shifted (width A) n) n v ≤ δ * y := by
      refine (volume_mean hn hr hA ht).trans ?_
      simpa only [y,mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg r)) hs.le
    have hu : probability (shifted (width A) n) n (fun G ↦ y ≤ v G) ≤ δ := by
      exact (probability_ge_le_expectation_div hp (fun G ↦ Nat.cast_nonneg _)).trans
        ((div_le_iff₀ hp).mpr hx)
    have h := (ref_sandwich hA hn ht hm hcap (fun G ↦ y ≤ v G)
      (fun G H he hv ↦ hv.trans (ref_volume_mono he))).2.trans (add_le_add_left hu _)
    have hn' := ref_u_not hcap (fun G ↦ y ≤ v G)
    refine le_trans ?_ (ref_u_mono (P := fun G ↦ ¬ y ≤ v G) (fun G he ↦ (lt_of_not_ge he).le))
    rw [hn']
    linarith
)

theorem Rank745.joint_distribution (n m : ℕ) (P : (ℕ → ℕ) → Prop) :
    pairProb n m (fun G ↦ P (pairRank G)) =
      uniform n m (fun G ↦ P (order G)) := (
  by
    have hcard : (pairLayer n m).card = (graphs n m).card := by
      simpa only [Finset.filter_true] using joint_count n m (fun _ ↦ True)
    rw [pairProb, uniform, hcard, joint_count n m P]
)

theorem Rank745.disjoint_root_bound {n : ℕ} (lam : ℝ) (S : Finset (Fin n))
    (r v : Fin n) (k : ℕ) :
    probability lam n (fun G ↦ groupOf G r = S ∧ v ∉ S ∧ k ≤ rootComponentOrder G v) ≤
      probability lam n (fun G ↦ groupOf G r = S) *
      probability lam n (fun G ↦ k ≤ rootComponentOrder G v) := (
  by
    refine le_trans ?_ ((independent_outside lam S r (fun H ↦ k ≤ rootComponentOrder H v)).le.trans
      (mul_le_mul_of_nonneg_left (probability_mono fun G h ↦ h.trans
        (ref_root_mono (outside_le S G) v)) (probability_nonneg ..)))
    apply probability_mono
    rintro G ⟨h,hv,hk⟩
    subst S
    exact ⟨rfl,hk.trans (outside_exact G hv)⟩
)

theorem Rank745.finite_rank {n m r : ℕ} (hn : 64 ≤ n) (hr : 0 < r)
    {A a C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (hC : 1 ≤ C) (hd : 0 < δ) (hstart : 2 ≤ a^2 * rankScale n r)
    (hsize : 2*(C+1) + 4/δ ≤ low A / a) (hlarge : high A ≤ δ*C) :
    1 - 2*δ - 2 / rootScale n ≤ uniform n m (fun G ↦
      a^2 / 2 * rankScale n r ≤ order G r ∧ order G r ≤ C * rankScale n r) := (
  by
    let k := ⌊a^2 * rankScale n r⌋₊
    obtain ⟨hk,hlo⟩ := round_scale hstart
    have hv := volume_gain hn hr hk hA ht hm hcap ha ha1 hC hd
      (Nat.floor_le (by linarith)) hsize
    have ht' := volume_tail (by omega : 2 ≤ n) hr hA ht hm hcap hC hlarge
    refine le_trans ?_ (((sub_le_sub_right (add_le_add hv ht') 1).trans
      (ref_u_inter hcap _ _)).trans (ref_u_mono ?_))
    · exact le_of_eq (by ring)
    · intro G h
      obtain ⟨h₁,h₂⟩ := volume_to_rank (k := k) G hr (lt_of_lt_of_le (by decide) hk)
        (scale_pos (by omega) hr) hC h.1 h.2
      exact ⟨le_trans (by linarith only [hlo] : a^2 / 2 * rankScale n r ≤ (k:ℝ))
        (Nat.cast_le.mpr h₁),h₂⟩
)

theorem Rank745.hit_volume (lam : ℝ) (n k : ℕ)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    expectation lam n (fun G ↦ if P G then volume n k G else 0) =
      ∑ v : Fin n, probability lam n (fun G ↦ P G ∧ k ≤ rootComponentOrder G v) := (
  by
    refine Eq.trans ?_ (expectation_card_filter lam n Finset.univ
      (fun v G ↦ P G ∧ k ≤ rootComponentOrder G v))
    congr 1
    funext G
    by_cases h : P G
    · simp only [h,if_true,true_and]
      unfold volume largeComponentVertexCount
      congr 2
    simp [h]
)

theorem Rank745.fixed_ranks (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 →
      |(m:ℝ) - n/2| ≤ A * (n:ℝ)^(2/3:ℝ) →
      ∀ r : ℕ, 0 < r → m + r ≤ n → 1 - ε ≤ uniform n m (fun G ↦
        c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r ∧ (order G r:ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)) := (
  by
    let δ := ε/4
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨a,C,ha,ha1,hC,hsize,hlarge⟩ := constants A hd
    have hsep : a^2 / 2 < C := by linarith [pow_le_one₀ ha.le ha1 (n := 2)]
    refine ⟨a^2/2,max C (2/a), by positivity,lt_of_lt_of_le hsep (le_max_left _ _),
      eventually_atTop.mp ?_⟩
    filter_upwards [eventually_ge_atTop (64:ℕ), ref_rs_tendsto.eventually_ge_atTop (2*width A),
      ref_rs_tendsto.eventually_ge_atTop (1/δ)] with n hn ht hcut
    intro m hcap hm r hr hmr
    rw [← scale_rpow]
    by_cases hs : 2 ≤ a^2 * rankScale n r
    · have herr : 1 / rootScale n ≤ δ := by
        rw [div_le_iff₀ (ref_rs_pos (by omega : 0 < n)), mul_comm]
        exact (div_le_iff₀ hd).mp hcut
      refine le_trans ?_ ((finite_rank hn hr hA ht hm hcap ha ha1 hC hd hs hsize hlarge).trans
        (ref_u_mono fun G h ↦ ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (scale_pos (by omega) hr).le)⟩))
      unfold δ at *
      rw [show 2 / rootScale n = 2 * (1 / rootScale n) by ring]
      linarith only [herr]
    rw [uniform_full hcap]
    · linarith
    intro G hg
    have h := short_scale G hr (order_min G hr (by omega)) ha (lt_of_not_ge hs)
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos (by omega) hr).le)⟩
)

theorem Rank745.row_sum {n : ℕ} (lam : ℝ) (S : Finset (Fin n)) (r : Fin n) (k : ℕ) :
    expectation lam n (fun G ↦ if groupOf G r = S then volume n k G else 0) ≤
      probability lam n (fun G ↦ groupOf G r = S) * (S.card + expectation lam n (volume n k)) := (
  by
    let p := probability lam n (fun G ↦ groupOf G r = S)
    rw [hit_volume,ref_volume_expectation,mul_add,Finset.mul_sum]
    have h : p * S.card = ∑ v : Fin n, if v ∈ S then p else 0 := by
      rw [← Finset.sum_filter]
      simp [mul_comm]
    rw [h,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v ∈ S
    · rw [if_pos hv]
      exact (probability_mono (fun G h ↦ h.1)).trans
        (le_add_of_nonneg_right (mul_nonneg (probability_nonneg ..) (probability_nonneg ..)))
    rw [if_neg hv, zero_add]
    exact (probability_mono fun G h ↦ ⟨h.1,hv,h.2⟩).trans (disjoint_root_bound lam S r v k)
)

theorem Rank745.independent_ranks (A : ℝ) (hA : 0 ≤ A) {α : ℝ} (hα : α < 1/2)
    (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ,
      |lam - 1| ≤ A / Real.sqrt ((n:ℝ)^(2/3:ℝ)) →
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ α*n → 1 - ε ≤ probability lam n (fun G ↦
        c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r ∧ (order G r:ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)) := (
  by
    have hA' : 0 ≤ A+2 := by linarith
    obtain ⟨c,C,hc,hcC,N,hN⟩ := fixed_ranks (A+2) hA' (ε/2) (half_pos he)
    refine ⟨c,C,hc,hcC, eventually_atTop.mp ?_⟩
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ),
      ref_rs_tendsto.eventually_ge_atTop A, ref_rs_tendsto.eventually_ge_atTop (2/ε),
      criticalScale_tendsto.eventually_ge_atTop 1, room (A := A+2) hα] with n hn hn2 ha hr hs room'
    intro lam hd r hr' hαr
    have hcut : 1 / rootScale n ≤ ε/2 := by
      rw [div_le_iff₀ (ref_rs_pos (show 0 < n by omega))]
      linarith [(div_le_iff₀ he).mp hr]
    refine le_trans (by linarith only [hcut]) (transfer_event hn2 ha hs (half_pos he) hd _ ?_)
    exact fun m hcap hm ↦ hN n hn m hcap hm r hr' (room' m r hm hαr)
)

theorem Rank745.row_window {n : ℕ} (lam : ℝ) (k b : ℕ) (r : Fin n) :
    expectation lam n (fun G ↦ if k ≤ rootComponentOrder G r ∧ rootComponentOrder G r < b
      then volume n k G else 0) ≤
      probability lam n (fun G ↦ k ≤ rootComponentOrder G r ∧ rootComponentOrder G r < b) *
        (b + expectation lam n (volume n k)) := (
  by
    let I := Finset.univ.filter (fun S : Finset (Fin n) ↦ k ≤ S.card ∧ S.card < b)
    let f := fun G : SimpleGraph (Fin n) ↦ groupOf G r
    have he (G : SimpleGraph (Fin n)) : f G ∈ I ↔
        k ≤ rootComponentOrder G r ∧ rootComponentOrder G r < b := by
      simp [I,f,group_size]
    have hp : probability lam n (fun G ↦ k ≤ rootComponentOrder G r ∧ rootComponentOrder G r < b) =
        ∑ S ∈ I, probability lam n (fun G ↦ f G = S) := by
      simpa only [he, and_true] using probability_sum_fibers lam n I f (fun _ ↦ True)
    have hv : (fun G ↦ if k ≤ rootComponentOrder G r ∧ rootComponentOrder G r < b
          then volume n k G else (0:ℝ)) =
        (fun G ↦ ∑ S ∈ I, if f G = S then volume n k G else 0) := by
      funext G
      simp only [Finset.sum_ite_eq, he]
    rw [hv,expectation_finset_sum lam n I (fun S G ↦ if f G = S then volume n k G else 0),
      hp, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S hS
    exact (row_sum lam S r k).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr (Finset.mem_filter.mp hS).2.2.le) _) (probability_nonneg ..))
)

theorem Rank745.chunk_cross (lam : ℝ) (n k b : ℕ) :
    expectation lam n (fun G ↦ chunk n k b G * volume n k G) ≤
      expectation lam n (chunk n k b) * (b + expectation lam n (volume n k)) := (
  by
    let P := fun (v : Fin n) (G : SimpleGraph (Fin n)) ↦
      k ≤ rootComponentOrder G v ∧ rootComponentOrder G v < b
    have h : (fun G ↦ chunk n k b G * volume n k G) =
        (fun G ↦ ∑ v : Fin n, if P v G then volume n k G else 0) := by
      funext G
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    have he : expectation lam n (chunk n k b) = ∑ v : Fin n, probability lam n (P v) := by
      refine Eq.trans ?_ (expectation_card_filter lam n Finset.univ P)
      congr 1
      funext G
      unfold chunk
      congr 2
      ext v
      simp [P]
    rw [h,he,Finset.sum_mul,expectation_finset_sum lam n Finset.univ
      (fun v G ↦ if P v G then volume n k G else 0)]
    exact Finset.sum_le_sum fun v _ ↦ row_window lam k b v
)

theorem Rank745.chunk_parts {k b : ℕ} (h : k ≤ b) {n : ℕ} (G : SimpleGraph (Fin n)) :
    chunk n k b G + volume n b G = volume n k G := (
  by
    let S := Finset.univ.filter fun v : Fin n ↦ k ≤ rootComponentOrder G v
    have he := Finset.card_filter_add_card_filter_not (s := S)
      (fun v ↦ rootComponentOrder G v < b)
    have hu : S.filter (fun v ↦ ¬ rootComponentOrder G v < b) =
        Finset.univ.filter (fun v ↦ b ≤ rootComponentOrder G v) := by
      ext v
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,not_lt]
      omega
    rw [hu] at he
    simp only [S, Finset.filter_filter] at he
    unfold chunk volume largeComponentVertexCount
    exact_mod_cast he
)

theorem Rank745.chunk_deviation {k b : ℕ} (h : k ≤ b) (lam : ℝ) (n : ℕ) :
    expectation lam n (fun G ↦ (chunk n k b G - expectation lam n (volume n k))^2) ≤
      (b + expectation lam n (volume n b)) * expectation lam n (volume n k) := (
  by
    let X := chunk n k b
    let M := expectation lam n (volume n k)
    let D := expectation lam n X
    let V := expectation lam n (volume n b)
    have hp : D + V = M := by
      unfold D M X V
      rw [← expectation_add]
      simp_rw [chunk_parts h]
    have hv : 0 ≤ V := expectation_nonneg (fun _ ↦ Nat.cast_nonneg _)
    have hs : expectation lam n (fun G ↦ X G * X G) ≤ D * (b + M) := by
      refine le_trans (expectation_mono ?_) (chunk_cross lam n k b)
      intro G
      exact mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq (chunk_parts h G)) (Nat.cast_nonneg _)
    have he : (fun G ↦ (X G - M)^2) =
        (fun G ↦ (X G * X G - X G * (2*M)) + M^2) := by funext G; ring
    change expectation lam n (fun G ↦ (X G - M)^2) ≤ ((b:ℝ) + V) * M
    rw [he, expectation_add lam n _ (fun _ ↦ M^2), expectation_const, expectation_sub,
      expectation_mul_const]
    change _ - D * (2*M) + M^2 ≤ _
    rw [← hp] at hs ⊢
    linarith only [hs, mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) hv]
)

theorem Rank745.volume_down {n k b : ℕ} (G : SimpleGraph (Fin n)) (hk : k ≤ b) :
    volume n b G ≤ volume n k G := (
  by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans (Finset.mem_filter.mp hv).2⟩
)

theorem Rank745.chunk_small {n k b : ℕ} (G : SimpleGraph (Fin n)) (hk : k ≤ b)
    (hn : ¬ big n b G) : chunk n k b G = volume n k G := (
  by
    have he : volume n b G = 0 := by
      unfold volume largeComponentVertexCount
      have h : (Finset.univ.filter fun v ↦ b ≤ rootComponentOrder G v) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun v hv ↦ hn ⟨v,(Finset.mem_filter.mp hv).2⟩
      simp [h]
    exact (add_zero _).symm.trans (by rw [← he]; exact chunk_parts hk G)
)

theorem Rank745.mean_rank {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r)
    {A : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n) :
    expectation (shifted (width A) n) n (volume n ⌈rankScale n r⌉₊) ≤
      high A * rootScale r * criticalScale n := (
  by
    refine (volume_mean hn hr hA ht).trans_eq ?_
    rw [mul_assoc, mass_eq hr, mul_assoc]
)

theorem Rank745.scale_antitone {n i r : ℕ} (hi : 0 < i) (hir : i ≤ r) :
    rankScale n r ≤ rankScale n i := (
  by
    apply div_le_div_of_nonneg_left (criticalScale_nonneg _) (criticalScale_pos hi)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hir) (by norm_num)
)

theorem Rank745.scale_first (n : ℕ) : rankScale n 1 = criticalScale n ∧ rootScale 1 = 1 := (
  by
    simp [rankScale,rootScale,criticalScale]
)

theorem Rank745.truncated_second {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r)
    {A B : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n) (hB : 1 ≤ B)
    (hs : 1 ≤ criticalScale n) :
    expectation (shifted (width A) n) n (fun G ↦
      (chunk n ⌈rankScale n r⌉₊ ⌈B * criticalScale n⌉₊ G -
        expectation (shifted (width A) n) n (volume n ⌈rankScale n r⌉₊))^2) ≤
      ((B+1+high A) * criticalScale n) * (high A * rootScale r * criticalScale n) := (
  by
    let l := shifted (width A) n
    let b := ⌈B * criticalScale n⌉₊
    have h1 : ⌈criticalScale n⌉₊ ≤ b :=
      Nat.ceil_mono (le_mul_of_one_le_left (criticalScale_nonneg n) hB)
    have h2 : ⌈rankScale n r⌉₊ ≤ b :=
      (Nat.ceil_mono ((scale_antitone one_pos hr).trans_eq (scale_first n).1)).trans h1
    have hu : expectation l n (volume n b) ≤ high A * criticalScale n := by
      have hm := mean_rank hn one_pos hA ht
      rw [(scale_first n).1,(scale_first n).2,mul_one] at hm
      exact (expectation_mono (fun G ↦ volume_down G h1)).trans hm
    have hb : (b:ℝ) ≤ (B+1) * criticalScale n := by
      have hlt : (b:ℝ) < B * criticalScale n + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hB) (criticalScale_nonneg n))
      linarith
    have hbound : (b:ℝ) + expectation l n (volume n b) ≤ (B+1+high A) * criticalScale n := by
      rw [add_mul]; exact add_le_add hb hu
    exact (chunk_deviation h2 l n).trans (mul_le_mul hbound (mean_rank hn hr hA ht)
      (expectation_nonneg fun G ↦ Nat.cast_nonneg _) (le_trans
        (add_nonneg (Nat.cast_nonneg _) (expectation_nonneg fun G ↦ Nat.cast_nonneg _)) hbound))
)

theorem Rank745.ladder_scale {n r i : ℕ} (hr : 0 < r)
    (hlo : 8^i ≤ r) (hhi : r ≤ 8^(i+1)) :
    rankScale n r ≤ rankScale n (8^i) ∧ rankScale n (8^i) ≤ 4 * rankScale n r := (
  by
    refine ⟨scale_antitone (by positivity) hlo,?_⟩
    have h := mul_le_mul_of_nonneg_left (scale_antitone (n := n) hr hhi) (by norm_num : (0:ℝ) ≤ 4)
    refine le_trans ?_ h
    rw [rankScale,rankScale,← ref_rs_sq (8^i),← ref_rs_sq (8^(i+1)),eight_root,eight_root,pow_succ]
    exact le_of_eq (by field_simp; ring)
)

theorem Rank745.deviation_tail {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r)
    {A B C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n) (hB : 1 ≤ B)
    (hs : 1 ≤ criticalScale n) (hC : high A < C)
    (hδ : (B + 1 + high A) * high A ≤ δ * (C - high A)^2) :
    probability (shifted (width A) n) n (fun G ↦
      C * rootScale r * criticalScale n < volume n ⌈rankScale n r⌉₊ G ∧
      ¬ big n ⌈B * criticalScale n⌉₊ G) ≤ δ / rootScale r := (
  by
    let l := shifted (width A) n
    let q := ⌈rankScale n r⌉₊
    let b := ⌈B * criticalScale n⌉₊
    let T := (C - high A) * rootScale r * criticalScale n
    let M := expectation l n (volume n q)
    let X := fun G ↦ (chunk n q b G - M)^2
    have hp := ref_rs_pos hr
    have hz := zero_lt_one.trans_le hs
    have hT : 0 < T := mul_pos (mul_pos (sub_pos.mpr hC) hp) hz
    have hqb : q ≤ b :=
      Nat.ceil_mono (((scale_antitone one_pos hr).trans_eq (scale_first n).1).trans
        (le_mul_of_one_le_left hz.le hB))
    have hu : expectation l n X / T^2 ≤ δ / rootScale r := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hT) hp]
      refine (mul_le_mul_of_nonneg_right (truncated_second hn hr hA ht hB hs) hp.le).trans ?_
      unfold T
      linarith only [mul_le_mul_of_nonneg_right hδ
        (by positivity : 0 ≤ (rootScale r)^2 * (criticalScale n)^2)]
    refine le_trans (probability_mono ?_)
      ((probability_ge_le_expectation_div (sq_pos_of_pos hT) (X := X) (fun _ ↦ sq_nonneg _)).trans hu)
    rintro G ⟨hg,hnob⟩
    apply pow_le_pow_left₀ hT.le _ 2
    rw [chunk_small G hqb hnob]
    unfold T M q l
    linarith only [hg,mean_rank hn hr hA ht]
)

theorem Rank745.one_rung {n r i : ℕ} (G : SimpleGraph (Fin n)) (hr : 0 < r)
    (hr' : 0 < order G r) (hlo : 8^i ≤ r) (hhi : r ≤ 8^(i+1)) {a C : ℝ}
    (ha : 0 < a) (hC : 1 ≤ C) (h₁ : dense n (8^i) a C G) (h₂ : sparse n (8^i) C G) :
    a^2/2 * rankScale n r ≤ order G r ∧
    (order G r:ℝ) ≤ max (4*C) (2/a) * rankScale n r := (
  by
    have hn : 0 < n := hr'.trans_le (rank_bound G hr)
    have hs := scale_pos hn hr
    obtain ⟨hs1,hs2⟩ := ladder_scale (n := n) hr hlo hhi
    let j := 8^i
    have hj : 0 < j := by unfold j; positivity
    let s := rankScale n j
    have hsp := scale_pos hn hj
    by_cases h : 2 ≤ a^2 * s
    · let k := ⌊a^2 * s⌋₊
      obtain ⟨hk,hk'⟩ := round_scale h
      have hlow : (C+1) * (r:ℝ) * s < volume n k G := by
        have hrj : (r:ℝ) ≤ 8 * (j:ℝ) := by
          rw [pow_succ,mul_comm] at hhi
          exact_mod_cast hhi
        refine lt_of_le_of_lt ?_ (h₁ h)
        have hmass := mass_eq (n := n) hj
        change (j:ℝ) * s = _ at hmass
        change _ ≤ 8 * (C+1) * rootScale j * criticalScale n
        linarith only [mul_le_mul_of_nonneg_right hrj (by positivity : 0 ≤ (C+1)*s),
          congrArg (fun x ↦ 8*(C+1)*x) hmass]
      have hhigh : volume n ⌈s⌉₊ G ≤ C * (r:ℝ) * s := by
        refine le_trans h₂ ?_
        change C * rootScale j * criticalScale n ≤ _
        rw [mul_assoc, ← mass_eq hj]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlo) hsp.le) (zero_le_one.trans hC)
          |>.trans_eq (mul_assoc C (r:ℝ) s).symm
      obtain ⟨hl,hu⟩ := volume_to_rank (k := k) G hr (lt_of_lt_of_le (by decide) hk) hsp hC hlow hhigh
      constructor
      · refine le_trans ?_ (Nat.cast_le.mpr hl)
        change a^2 * s / 2 ≤ (k:ℝ) at hk'
        linarith only [hk', mul_le_mul_of_nonneg_left hs1 (sq_nonneg a)]
      refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le))
      linarith only [mul_le_mul_of_nonneg_left hs2 (zero_le_one.trans hC)]
    have ht := short_scale G hr hr' ha
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs1 (sq_nonneg a)) (lt_of_not_ge h))
    exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)⟩
)

theorem Rank745.sparse_all {n m : ℕ} (hn : 2 ≤ n)
    {A B C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2) (hB : 1 ≤ B)
    (hs : 1 ≤ criticalScale n) (hC : high A < C) (hd : 0 < δ)
    (hlarge : high A ≤ δ*B)
    (hδ : (B+1+high A)*high A ≤ δ*(C-high A)^2) :
    1 - 3*δ - 1/rootScale n ≤ uniform n m
      (fun G ↦ ∀ i ∈ Finset.range (n+1), sparse n (8^i) C G) := (
  by
    let l := shifted (width A) n
    let E := fun G ↦ ∀ i ∈ Finset.range (n+1), sparse n (8^i) C G
    let D := big n ⌈B * criticalScale n⌉₊
    let P := fun r G ↦ C * rootScale r * criticalScale n < volume n ⌈rankScale n r⌉₊ G ∧ ¬ D G
    have ht' := total_failure (n+1) l P hd
      (fun r hr ↦ deviation_tail hn hr hA ht hB hs hC hδ)
    have hb : 0 ≤ width A := by unfold width; positivity
    have hu : probability l n D ≤ δ := by
      refine (ref_shift_big hn hb ht hB (Nat.le_ceil _)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hB)]
      exact hlarge
    have hbad : probability l n (fun G ↦ ¬ E G) ≤ δ + 2*δ := by
      refine (probability_mono ?_).trans ((probability_or_le l n D _).trans (add_le_add hu ht'))
      intro G hg
      by_cases hg' : D G
      · exact Or.inl hg'
      right
      unfold E at hg
      push Not at hg
      obtain ⟨i,hi,h⟩ := hg
      exact ⟨i,hi,lt_of_not_ge h,hg'⟩
    have hm' : ∀ ⦃G H⦄, G ≤ H → ¬ E G → ¬ E H :=
      fun _ _ h hG hH ↦ hG (fun i hi ↦ (ref_volume_mono h).trans (hH i hi))
    have hu' := (ref_sandwich hA hn ht hm hcap _ hm').2.trans (add_le_add_left hbad _)
    rw [ref_u_not hcap E] at hu'
    change _ ≤ uniform n m E
    linarith only [hu']
)

theorem Rank745.all_rungs {n : ℕ} (G : SimpleGraph (Fin n))
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (h₁ : ∀ i ∈ Finset.range (n+1), dense n (8^i) a C G)
    (h₂ : ∀ i ∈ Finset.range (n+1), sparse n (8^i) C G) :
    profile n (a^2/2) (max (4*C) (2/a)) G := (
  by
    intro r hr hrn hp
    let i := Nat.log 8 r
    have hi : i ∈ Finset.range (n+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans hrn))
    rw [← scale_rpow]
    exact one_rung G hr hp (Nat.pow_log_le_self 8 hr.ne')
      (Nat.lt_pow_succ_log_self (by decide : 1 < 8) r).le ha hC (h₁ i hi) (h₂ i hi)
)

theorem Rank745.profile_bound {n m : ℕ} (hn : 64 ≤ n)
    {A a B C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2) (hs : 1 ≤ criticalScale n)
    (ha : 0 < a) (ha1 : a ≤ 1) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hC' : high A < C) (hd : 0 < δ)
    (hlarge : high A ≤ δ*B)
    (hδ : (B+1+high A)*high A ≤ δ*(C-high A)^2)
    (hsize : 2*(8*(C+1)) + 4/δ ≤ low A / a) :
    1 - 5*δ - 2/rootScale n ≤ uniform n m (profile n (a^2/2) (max (4*C) (2/a))) := (
  by
    have h₁ := dense_all hn hA ht hm hcap ha ha1 hC hd hsize
    have h₂ := sparse_all (by omega : 2 ≤ n) hA ht hm hcap hB hs hC' hd hlarge hδ
    refine le_trans ?_ (((sub_le_sub_right (add_le_add h₁ h₂) 1).trans
      (ref_u_inter hcap _ _)).trans (ref_u_mono fun G hg ↦ all_rungs G ha hC hg.1 hg.2))
    exact le_of_eq (by ring)
)

theorem Rank745.fixed_profile (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 →
      |(m:ℝ) - n/2| ≤ A * (n:ℝ)^(2/3:ℝ) →
      1 - ε ≤ uniform n m (profile n c C) := (
  by
    let δ := ε/7
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨a,B,C,ha,ha1,hB,hC,hC',hlarge,hδ,hsize⟩ := choose_all A hd
    have hsep : a^2/2 < 4*C := by linarith [pow_le_one₀ ha.le ha1 (n := 2)]
    refine ⟨a^2/2,max (4*C) (2/a), by positivity,hsep.trans_le (le_max_left _ _),
      eventually_atTop.mp ?_⟩
    filter_upwards [eventually_ge_atTop (64:ℕ), ref_rs_tendsto.eventually_ge_atTop (2*width A),
      criticalScale_tendsto.eventually_ge_atTop 1,
      ref_rs_tendsto.eventually_ge_atTop (1/δ)] with n hn ht hs hcut
    intro m hcap hm
    have herr : 1 / rootScale n ≤ δ := by
      rw [div_le_iff₀ (ref_rs_pos (by omega : 0 < n)), mul_comm]
      exact (div_le_iff₀ hd).mp hcut
    refine le_trans ?_ (profile_bound hn hA ht hm hcap hs ha ha1 hB hC hC' hd hlarge hδ hsize)
    unfold δ at *
    rw [show 2 / rootScale n = 2 * (1 / rootScale n) by ring]
    linarith only [herr]
)

theorem Rank745.fixed_simultaneous (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 →
      |(m:ℝ) - n/2| ≤ A * (n:ℝ)^(2/3:ℝ) →
      1 - ε ≤ uniform n m (fun G ↦ ∀ r : ℕ, 0 < r → m + r ≤ n →
        c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r ∧ (order G r:ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)) := (
  by
    obtain ⟨c,C,hc,hcC,N,hN⟩ := fixed_profile A hA ε he
    refine ⟨c,C,hc,hcC,N,fun n hn m hcap hm ↦ (hN n hn m hcap hm).trans ?_⟩
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro G hG
    obtain ⟨hg,hp⟩ := Finset.mem_filter.mp hG
    refine Finset.mem_filter.mpr ⟨hg, fun r hr hmr ↦ hp r hr (by omega) ?_⟩
    have hgm := (Finset.mem_filter.mp hg).2
    exact order_min G hr (by omega)
)

theorem Rank745.independent_profile (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ,
      |lam - 1| ≤ A / Real.sqrt ((n:ℝ)^(2/3:ℝ)) →
      1 - ε ≤ probability lam n (profile n c C) := (
  by
    obtain ⟨c,C,hc,hcC,N,hN⟩ := fixed_profile (A+2) (by linarith) (ε/2) (half_pos he)
    refine ⟨c,C,hc,hcC, eventually_atTop.mp ?_⟩
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ),
      ref_rs_tendsto.eventually_ge_atTop A, ref_rs_tendsto.eventually_ge_atTop (2/ε),
      criticalScale_tendsto.eventually_ge_atTop 1] with n hn hn2 ha hr hs
    intro lam hd
    have hcut : 1 / rootScale n ≤ ε/2 := by
      rw [div_le_iff₀ (ref_rs_pos (show 0 < n by omega))]
      linarith [(div_le_iff₀ he).mp hr]
    exact le_trans (by linarith only [hcut])
      (transfer_event hn2 ha hs (half_pos he) hd _ (hN n hn))
)

theorem Rank745.independent_simultaneous (A : ℝ) (hA : 0 ≤ A) {α : ℝ} (hα : α < 1/2)
    (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ,
      |lam - 1| ≤ A / Real.sqrt ((n:ℝ)^(2/3:ℝ)) →
      1 - ε ≤ probability lam n (fun G ↦ ∀ r : ℕ, 0 < r → (r:ℝ) ≤ α*n →
        c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r ∧ (order G r:ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)) := (
  by
    obtain ⟨c,C,hc,hcC,N,hN⟩ := fixed_simultaneous (A+2) (by linarith) (ε/2) (half_pos he)
    refine ⟨c,C,hc,hcC, eventually_atTop.mp ?_⟩
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ),
      ref_rs_tendsto.eventually_ge_atTop A, ref_rs_tendsto.eventually_ge_atTop (2/ε),
      criticalScale_tendsto.eventually_ge_atTop 1, room (A := A+2) hα] with n hn hn2 ha hr hs hroom
    intro lam hd
    have hcut : 1 / rootScale n ≤ ε/2 := by
      rw [div_le_iff₀ (ref_rs_pos (show 0 < n by omega))]
      linarith [(div_le_iff₀ he).mp hr]
    refine le_trans (by linarith only [hcut]) (transfer_event hn2 ha hs (half_pos he) hd _ ?_)
    exact fun m hcap hm ↦ (hN n hn m hcap hm).trans
      (ref_u_mono fun _ h r hr' hαr ↦ h r hr' (hroom m r hm hαr))
)

theorem Rank745.pair_sequence (M : ℕ → ℕ) (t : ℝ)
    (hfeas : ∀ᶠ n in atTop, M n ≤ n.choose 2)
    (hlim : Tendsto (fun n : ℕ ↦ (2 * (M n : ℝ) - n) / (n:ℝ)^(2/3:ℝ)) atTop (𝓝 t))
    (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
      1 - ε ≤ pairProb n (M n) (fun G ↦ ∀ r : ℕ, 0 < r → M n + r ≤ n →
        c * ((n:ℝ)/r)^(2/3:ℝ) ≤ pairRank G r ∧
        (pairRank G r : ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)) := (
  by
    let A := |t| + 1
    obtain ⟨c,C,hc,hcC,N,hN⟩ := fixed_simultaneous A (by unfold A; positivity) ε he
    refine ⟨c,C,hc,hcC,?_⟩
    have ht := hlim.abs.eventually (gt_mem_nhds (show |t| < A by unfold A; linarith))
    filter_upwards [ht,hfeas,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hm hn' hpos
    have hs := criticalScale_pos hpos
    change |(2 * (M n:ℝ) - n) / criticalScale n| < A at hn
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,abs_lt] at hn
    have hw : |(M n:ℝ) - n / 2| ≤ A * criticalScale n := by
      rw [abs_le]
      constructor <;> linarith
    let P := fun f : ℕ → ℕ ↦ ∀ r : ℕ, 0 < r → M n + r ≤ n →
      c * ((n:ℝ)/r)^(2/3:ℝ) ≤ f r ∧ (f r : ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)
    exact (hN n hn' (M n) hm hw).trans_eq (joint_distribution n (M n) P).symm
)
