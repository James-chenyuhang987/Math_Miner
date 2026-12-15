import Reuse

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745 Link745
open scoped Topology BigOperators Classical ENNReal

theorem Link745.mem_cluster {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    v ∈ cluster G u ↔ G.Reachable u v := (
  by
    rw [cluster, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
)

theorem Link745.cluster_size {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (cluster G u).card = rootComponentOrder G u := (
  by
    rw [cluster,rootComponentOrder,← Set.ncard_coe_finset,Set.coe_toFinset]
)

theorem Link745.equal_size {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Reachable u v) : rootComponentOrder G v = rootComponentOrder G u := (
  by
    rw [rootComponentOrder,rootComponentOrder,SimpleGraph.ConnectedComponent.sound h]
)

theorem Link745.closed_reach {n : ℕ} {G : SimpleGraph (Fin n)} {u v x y : Fin n}
    {P : Fin n → Prop} (h : ∀ a b, G.Adj a b → P a → P b)
    (he : P u ↔ P v) (hx : P x) (hr : (joined G u v).Reachable x y) : P y := (
  by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hx
    | @tail a b _ hab ih =>
      change G.Adj a b ∨ (SimpleGraph.edge u v).Adj a b at hab
      rcases hab with hab | hab
      · exact h a b hab ih
      rcases ((SimpleGraph.edge_adj u v a b).mp hab).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he.mp ih
      exact he.mpr ih
)

theorem Link745.connected_edge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (joined G u v).Reachable u v := (
  by
    by_cases h : u = v
    · rw [h]
    have hu : (SimpleGraph.edge u v).Adj u v :=
      (SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩
    exact hu.reachable.mono le_sup_right
)

theorem Link745.flag_gap {a b k : ℕ} :
    (flag k a + flag k b < flag k (a+b) ↔ a < k ∧ b < k ∧ k ≤ a + b) ∧
    (flag k (a+b) < flag k a + flag k b ↔ k ≤ a ∧ k ≤ b) := (
  by
    unfold flag
    split_ifs <;> norm_num <;> omega
)

theorem Link745.square_gain {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : y ≤ a+b) :
    (y:ℝ)^2 ≤ (x:ℝ)^2 + 3 * a * b := (
  by
    have h : (y:ℝ)^2 ≤ ((a:ℝ)+b)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hy) 2
    rcases le_total a b with h' | h'
    · have ht : (a:ℝ) ≤ b := Nat.cast_le.mpr h'
      have hx : (b:ℝ)^2 ≤ (x:ℝ)^2 := pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hb) 2
      nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg a)]
    have ht : (b:ℝ) ≤ a := Nat.cast_le.mpr h'
    have hx : (a:ℝ)^2 ≤ (x:ℝ)^2 := pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ha) 2
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg b)]
)

theorem Link745.endpoints_mk {n : ℕ} (e : Edge n) :
    Sym2.mk (endpoints e).1 (endpoints e).2 = e.val := (
  by
    exact Classical.choose_spec (Sym2.mk_surjective e.val)
)

theorem Link745.compress_delta {d z a b c : ℝ} (hd : 0 < d) (hz : 0 ≤ z)
    (ha : z ≤ a) (hb : z ≤ b) (h1 : 0 ≤ b-a) (h2 : b-a ≤ c) :
    0 ≤ b/(d+b) - a/(d+a) ∧ b/(d+b) - a/(d+a) ≤ c*d/(d+z)^2 := (
  by
    have ha' := hz.trans ha
    have hb' := hz.trans hb
    have he : b/(d+b) - a/(d+a) = (b-a)*d / ((d+a)*(d+b)) := by
      field_simp
      ring
    rw [he]
    refine ⟨by positivity,div_le_div₀ (by have hc := h1.trans h2; positivity)
      (mul_le_mul_of_nonneg_right h2 hd.le) (by positivity) ?_⟩
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
)

theorem Link745.in_pool {α : Type} [Fintype α] {m : ℕ} {A : Finset α} :
    A ∈ pool α m ↔ A.card = m := (
  by
    simp [pool,Finset.mem_powersetCard]
)

theorem Link745.half_parameter :
    Tendsto (fun n : ℕ ↦ (2 * ((n / 2 : ℕ) : ℝ) - n) / criticalScale n) atTop (𝓝 0) := (
  by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop criticalScale_tendsto)
    filter_upwards with n
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (criticalScale_nonneg _)]
    apply div_le_div_of_nonneg_right _ (criticalScale_nonneg n)
    have hl : (n:ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have hu : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n:ℝ) := by
      exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
    rw [abs_le]
    constructor <;> linarith
)

theorem Link745.canonical_window (t : ℝ) :
    Tendsto (fun n ↦ (1 + t / rootScale n - 1) * rootScale n) atTop (𝓝 t) ∧
    (∀ᶠ n in atTop, admissible |t| n (1 + t / rootScale n)) := (
  by
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [add_sub_cancel_left,div_mul_cancel₀ _ (ref_rs_pos hn).ne']
    filter_upwards [eventually_ge_atTop 1] with n hn
    change |1 + t / rootScale n - 1| ≤ |t| / rootScale n
    rw [add_sub_cancel_left,abs_div,abs_of_pos (ref_rs_pos hn)]
)

theorem Link745.remaining_edges {n m : ℕ} (hn : 6 ≤ n) (hm : m ≤ n) :
    m < Fintype.card (Edge n) ∧
    (n:ℝ)^2 ≤ 4 * ((Fintype.card (Edge n) - m : ℕ):ℝ) := (
  by
    rw [Erdos746.card_edge,Erdos746.edgeCount,Nat.choose_two_right]
    have he : 2 * (n * (n-1) / 2) = n * (n-1) := by
      rw [Nat.mul_div_cancel' (show 2 ∣ n * (n-1) by
        rcases Nat.even_or_odd n with h|h
        · exact dvd_mul_of_dvd_left h.two_dvd _
        exact dvd_mul_of_dvd_right (by obtain ⟨k,hk⟩ := h; omega) _)]
    have hpos : 0 < n := by omega
    have hh : n * (n-1) = n*n - n := by rw [Nat.mul_sub, Nat.mul_one]
    have hs : 6 * n ≤ n*n := Nat.mul_le_mul_right _ hn
    constructor
    · omega
    exact_mod_cast (show n^2 ≤ 4 * (n * (n-1) / 2 - m) by rw [pow_two]; omega)
)

theorem Link745.scale_cube (n : ℕ) : criticalScale n ^ 3 = (n:ℝ)^2 := (
  by
    rw [← ref_rs_sq, ← ref_rs_cube]
    ring
)

theorem Link745.root_error :
    Tendsto (fun n : ℕ ↦ Real.sqrt n / criticalScale n) atTop (𝓝 0) := (
  by
    have h := ref_rs_tendsto.inv_tendsto_atTop.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ht := ref_rs_pos hn
    have hd := criticalScale_pos hn
    have he : (rootScale n)⁻¹ = (n:ℝ) / criticalScale n^2 := by
      rw [← ref_rs_sq,← ref_rs_cube]; field_simp
    change Real.sqrt (rootScale n)⁻¹ = _
    rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq hd.le]
)

theorem Link745.room_eventual (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, band A n m → 4*m ≤ 3*n := (
  by
    filter_upwards [ref_rs_tendsto.eventually_ge_atTop (4*A)] with n hn
    intro m hm
    have hw : A * criticalScale n ≤ (n:ℝ)/4 := by
      rw [← ref_rs_sq,← ref_rs_cube]
      nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (rootScale n))]
    have ha := (le_abs_self _).trans (hm.trans hw)
    exact_mod_cast (show (4:ℝ)*m ≤ 3*n by linarith)
)

theorem Link745.unit_eventual (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, admissible A n lam → 0 ≤ lam ∧ lam ≤ 2 := (
  by
    filter_upwards [ref_rs_tendsto.eventually_ge_atTop A,eventually_ge_atTop 1] with n hn hn'
    intro lam hl
    have hu : |lam-1| ≤ 1 := hl.trans (div_le_one_of_le₀ hn (ref_rs_pos hn').le)
    exact ⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
)

theorem Link745.absolute_deviation (lam : ℝ) (n : ℕ) :
    (expectation lam n (fun G ↦ |(size G:ℝ)-avg lam n|))^2 ≤
      variance lam n (fun G ↦ (size G:ℝ)) := (
  by
    rw [variance,ref_mean]
    have hu := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (r := fun G ↦ atomWeight lam n G * |(size G:ℝ)-avg lam n|)
      (f := atomWeight lam n)
      (g := fun G ↦ atomWeight lam n G * ((size G:ℝ)-avg lam n)^2)
      Finset.univ (fun _ _ ↦ atomWeight_nonneg _ _ _)
      (fun _ _ ↦ mul_nonneg (atomWeight_nonneg _ _ _) (sq_nonneg _))
      (fun _ _ ↦ by rw [mul_pow,sq_abs,pow_two (atomWeight _ _ _)]; exact le_of_eq (by ring))
    rw [sum_atomWeight,one_mul] at hu
    exact hu
)

theorem Link745.hilbert_pair {A : ℝ} {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ ν : ℕ → Law p} (h : modelPair p lam m μ ν) :
    ∃ μ₂ ν₂ : ℕ → Law 2, modelPair 2 lam m μ₂ ν₂ ∧
      (∀ᶠ n in atTop, paired p 2 A n (μ n) (μ₂ n)) ∧
      (∀ᶠ n in atTop, paired p 2 A n (ν n) (ν₂ n)) := (
  by
    let μ₂ : ℕ → Law 2 := fun n ↦ ⟨pathLaw 2 (lam n) n,ref_law_prob _ _ _⟩
    let ν₂ : ℕ → Law 2 := fun n ↦ if hm : m n ≤ n.choose 2 then
      ⟨fixedLaw 2 n (m n),ref_layer_prob 2 hm⟩ else μ₂ n
    refine ⟨μ₂,ν₂,?_,?_,?_⟩
    · filter_upwards [hw.1] with n hn
      exact ⟨rfl,by simp only [ν₂,dif_pos hn.2.1]; rfl⟩
    · filter_upwards [hw.1,h] with n hn he
      exact Or.inl ⟨_,hn.1,he.1,rfl⟩
    filter_upwards [hw.1,h] with n hn he
    exact Or.inr ⟨_,hn.2.1,hn.2.2,he.2,by simp only [ν₂,dif_pos hn.2.1]; rfl⟩
)

theorem Link745.eventual_pair (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : ℝ} {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m) :
    ∃ μ ν : ℕ → Law p, modelPair p lam m μ ν := (
  by
    let μ : ℕ → Law p := fun n ↦ ⟨pathLaw p (lam n) n,ref_law_prob _ _ _⟩
    let ν : ℕ → Law p := fun n ↦ if hm : m n ≤ n.choose 2 then
      ⟨fixedLaw p n (m n),ref_layer_prob p hm⟩ else μ n
    refine ⟨μ,ν,?_⟩
    filter_upwards [hw.1] with n hn
    exact ⟨rfl,by simp only [ν,dif_pos hn.2.1]; rfl⟩
)

theorem Link745.entry_le (x : Seq 2) (r : ℕ) : |entry x r| ≤ ‖x‖ := (
  by
    rw [entry]
    split_ifs
    · rw [abs_zero]; exact norm_nonneg _
    rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) x _
)

theorem Link745.merged {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    cluster (joined G u v) u = cluster G u ∪ cluster G v := (
  by
    ext x
    simp only [Finset.mem_union,mem_cluster]
    constructor
    · intro hx
      refine closed_reach (P := fun a ↦ G.Reachable u a ∨ G.Reachable v a)
        (fun a b hab h ↦ h.imp (fun hu ↦ hu.trans hab.reachable) (fun hv ↦ hv.trans hab.reachable))
        ⟨fun _ ↦ Or.inr (SimpleGraph.Reachable.refl _),fun _ ↦ Or.inl (SimpleGraph.Reachable.refl _)⟩
        (Or.inl (SimpleGraph.Reachable.refl _)) hx
    rintro (hx | hx)
    · exact hx.mono le_sup_left
    exact (connected_edge G u v).trans (hx.mono le_sup_left)
)

theorem Link745.outside_unchanged {n : ℕ} (G : SimpleGraph (Fin n)) (u v x : Fin n)
    (hx : x ∉ cluster G u ∪ cluster G v) :
    rootComponentOrder (joined G u v) x = rootComponentOrder G x := (
  by
    have hu : ¬ G.Reachable x u := fun h ↦ hx (Finset.mem_union.mpr (Or.inl (mem_cluster.mpr h.symm)))
    have hv : ¬ G.Reachable x v := fun h ↦ hx (Finset.mem_union.mpr (Or.inr (mem_cluster.mpr h.symm)))
    have he : cluster (joined G u v) x = cluster G x := by
      ext y
      rw [mem_cluster,mem_cluster]
      exact ⟨closed_reach (P := G.Reachable x) (fun _ _ e h ↦ h.trans e.reachable)
          (iff_of_false hu hv) (SimpleGraph.Reachable.refl _), fun h ↦ h.mono le_sup_left⟩
    rw [← cluster_size,he,cluster_size]
)

theorem Link745.endpoints_inj {n : ℕ} :
    Function.Injective (endpoints (n := n)) := (
  by
    intro e f h
    apply Subtype.ext
    rw [← endpoints_mk e,← endpoints_mk f,h]
)

theorem Link745.graph_insert {n : ℕ} (A : Finset (Edge n)) (e : Edge n) :
    Erdos746.graphOfEdges (insert e A) =
      joined (Erdos746.graphOfEdges A) (endpoints e).1 (endpoints e).2 := (
  by
    apply SimpleGraph.edgeSet_injective
    rw [joined,SimpleGraph.edgeSet_sup,SimpleGraph.edgeSet_edge,endpoints_mk,
      Erdos746.edgeSet_graphOfEdges,Erdos746.edgeSet_graphOfEdges,Finset.map_insert,Finset.coe_insert]
    have hh : e.val ∉ Sym2.diagSet := SimpleGraph.not_isDiag_of_mem_edgeFinset e.property
    change insert e.val _ = _
    ext x
    simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_diff,Set.mem_singleton_iff]
    by_cases h : x = e.val
    · simp [h,hh]
    simp [h]
)

theorem Link745.after_sum {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (g : Finset α → ℝ) :
    (∑ A ∈ pool α m, ∑ e ∈ Aᶜ, g (insert e A)) =
      ((m:ℝ)+1) * (∑ B ∈ pool α (m+1), g B) := (
  by
    have he : (∑ B ∈ pool α (m+1), ∑ _ ∈ B, g B) =
        ((m:ℝ)+1) * (∑ B ∈ pool α (m+1), g B) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun B hB ↦ ?_)
      rw [Finset.sum_const,nsmul_eq_mul,in_pool.mp hB,Nat.cast_add,Nat.cast_one]
    rw [← he,Finset.sum_sigma',Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ ↦ ⟨insert p.2 p.1,p.2⟩) (fun p _ ↦ ⟨p.1.erase p.2,p.2⟩)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨A,e⟩ he
      simp only [Finset.mem_sigma,in_pool,Finset.mem_compl] at he ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem he.2,he.1], Finset.mem_insert_self _ _⟩
    · rintro ⟨B,e⟩ he
      simp only [Finset.mem_sigma,in_pool,Finset.mem_compl] at he ⊢
      exact ⟨by rw [Finset.card_erase_of_mem he.2,he.1];omega,Finset.notMem_erase _ _⟩
    · rintro ⟨A,e⟩ he
      simp only [Finset.mem_sigma,Finset.mem_compl] at he
      simp [Finset.erase_insert he.2]
    rintro ⟨B,e⟩ he
    simp only [Finset.mem_sigma] at he
    simp [Finset.insert_erase he.2]
)

theorem Link745.windows {lam : ℕ → ℝ} {m : ℕ → ℕ} {t : ℝ}
    (hl : Tendsto (fun n ↦ (lam n - 1) * rootScale n) atTop (𝓝 t))
    (hm : Tendsto (fun n ↦ (2 * (m n:ℝ) - n) / criticalScale n) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, admissible (|t|+1) n (lam n) ∧ m n ≤ n.choose 2 ∧ band (|t|+1) n (m n) := (
  by
    have ht : |t| < |t|+1 := by linarith
    filter_upwards [hl.abs.eventually (gt_mem_nhds ht),hm.abs.eventually (gt_mem_nhds ht),
      eventually_ge_atTop 6,room_eventual (|t|+1)] with n hn hr h6 hw
    have hs := criticalScale_pos (n := n) (by omega)
    have hx : |(2 * (m n:ℝ) - n) / criticalScale n| ≤ |t|+1 := le_of_lt hr
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs] at hx
    have hb : band (|t|+1) n (m n) := by
      unfold band
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,abs_nonneg (2*(m n:ℝ) - n)]
    have hc := (remaining_edges (m := m n) h6 (by have := hw (m n) hb; omega)).1
    rw [Erdos746.card_edge,Erdos746.edgeCount] at hc
    refine ⟨?_,hc.le,hb⟩
    change |lam n - 1| ≤ (|t|+1)/rootScale n
    have hy := ref_rs_pos (n := n) (by omega)
    rw [le_div_iff₀ hy,← abs_of_pos hy,← abs_mul]
    exact le_of_lt hn
)

theorem Link745.deviation_root {lam : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    expectation lam n (fun G ↦ |(size G:ℝ)-avg lam n|) ≤ Real.sqrt n := (
  by
    have h := absolute_deviation lam n
    rw [ref_var_edges] at h
    have ha : avg lam n ≤ n := by
      rw [ref_near_avg hn h0 h2]
      have hu : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hb : 0 ≤ avg lam n := mul_nonneg (Nat.cast_nonneg _) (edgeProbability lam n).property.1
    have he : 0 ≤ (edgeProbability lam n:ℝ) := (edgeProbability lam n).property.1
    nlinarith [mul_nonneg hb he,Real.sq_sqrt (Nat.cast_nonneg n),Real.sqrt_nonneg (n:ℝ)]
)

theorem Link745.score_nonneg (x : Seq 2) (r : ℕ) : 0 ≤ score x r := (
  by
    have he := pow_le_pow_left₀ (abs_nonneg _) (entry_le x r) 2
    have h := neg_le_abs (entry x r)
    unfold score
    nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg (entry x r))]
)

theorem Link745.root_pos {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    0 < rootComponentOrder G x := (
  by
    rw [← cluster_size]
    exact Finset.card_pos.mpr ⟨x,mem_cluster.mpr (SimpleGraph.Reachable.refl _)⟩
)

theorem Link745.inside_size {n : ℕ} (G : SimpleGraph (Fin n)) (u v x : Fin n)
    (hx : x ∈ cluster G u ∪ cluster G v) :
    rootComponentOrder (joined G u v) x = (cluster G u ∪ cluster G v).card := (
  by
    rw [← merged] at hx ⊢
    rw [cluster_size]
    exact equal_size (mem_cluster.mp hx)
)

theorem Link745.mass_sum {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Edge n)) :
    ∑ e ∈ E, incidentMass G e ≤ (total G)^2 := (
  by
    let f := fun p : Fin n × Fin n ↦ (rootComponentOrder G p.1:ℝ)*rootComponentOrder G p.2
    have he : ∑ e ∈ E, incidentMass G e = ∑ p ∈ E.image endpoints, f p :=
      (Finset.sum_image (s := E) (f := f) endpoints_inj.injOn).symm
    rw [he]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ ↦ by dsimp [f]; positivity)) ?_
    rw [Fintype.sum_prod_type,pow_two,total,Finset.sum_mul_sum]
)

theorem Link745.before_sum {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (g : Finset α → ℝ) :
    (∑ A ∈ pool α m, ∑ _ ∈ Aᶜ, g A) =
      ((Fintype.card α - m : ℕ):ℝ) * (∑ A ∈ pool α m, g A) := (
  by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A hA ↦ ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_compl,in_pool.mp hA]
)

theorem Link745.graph_fiber {n m : ℕ} (F : SimpleGraph (Fin n) → ℝ) :
    (∑ G ∈ graphs n m, F G) =
      ∑ A ∈ pool (Edge n) m, F (Erdos746.graphOfEdges A) := (
  by
    symm
    refine Finset.sum_bij' (fun A _ ↦ Erdos746.graphOfEdges A) (fun G _ ↦ edgeCoordinates G)
      ?_ ?_ (fun _ _ ↦ edgeCoordinates_graphOfEdges _) (fun _ _ ↦ graphOfEdges_edgeCoordinates _) (fun _ _ ↦ rfl)
    · intro A hA
      simp only [graphs,Finset.mem_filter,Finset.mem_univ,true_and,ref_size_coordinates,
        edgeCoordinates_graphOfEdges]
      exact in_pool.mp hA
    intro G hG
    rw [in_pool,← ref_size_coordinates]
    exact (Finset.mem_filter.mp hG).2
)

theorem Link745.parameter_match {lam : ℕ → ℝ} {m : ℕ → ℕ} {t : ℝ}
    (hl : Tendsto (fun n ↦ (lam n - 1) * rootScale n) atTop (𝓝 t))
    (hm : Tendsto (fun n ↦ (2 * (m n:ℝ) - n) / criticalScale n) atTop (𝓝 t)) :
    close (|t|+1) lam m := (
  by
    have hb := windows hl hm
    have hu : ∀ᶠ n in atTop, 0 ≤ lam n ∧ lam n ≤ 2 := by
      filter_upwards [unit_eventual (|t|+1),hb] with n hn hr
      exact hn (lam n) hr.1
    have he : Tendsto (fun n ↦ lam n / criticalScale n) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (2:ℝ))).div_atTop criticalScale_tendsto)
      · exact hu.mono fun n hn ↦ div_nonneg hn.1 (criticalScale_nonneg n)
      exact hu.mono fun n hn ↦ div_le_div_of_nonneg_right hn.2 (criticalScale_nonneg n)
    refine ⟨hb,?_⟩
    have h := ((hl.sub hm).sub he).div_const (2:ℝ)
    rw [sub_self,sub_zero,zero_div] at h
    refine h.congr' ?_
    filter_upwards [hu,eventually_ge_atTop 2] with n hn hn'
    have hs := criticalScale_pos (n := n) (by omega)
    have hz : rootScale n * criticalScale n = (n:ℝ) := by rw [← ref_rs_sq,← ref_rs_cube]; ring
    rw [ref_near_avg hn' hn.1 hn.2]
    field_simp
    nlinarith [congrArg (fun x ↦ lam n * x) hz]
)

theorem Link745.expectation_abs {n : ℕ} {lam b : ℝ} {X : SimpleGraph (Fin n) → ℝ}
    (Y : SimpleGraph (Fin n) → ℝ) (h : ∀ G, |X G - b| ≤ Y G) :
    |expectation lam n X - b| ≤ expectation lam n Y := (
  by
    have he := expectation_sub lam n X (fun _ ↦ b)
    rw [expectation_const] at he
    rw [← he,expectation,expectation]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro G _
    rw [abs_mul,abs_of_nonneg (atomWeight_nonneg lam n G)]
    exact mul_le_mul_of_nonneg_left (h G) (atomWeight_nonneg _ _ _)
)

theorem Link745.distance_mean {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (m : ℕ) :
    expectation lam n (fun G ↦ |(size G:ℝ)-m|) ≤ Real.sqrt n + |avg lam n - m| := (
  by
    refine le_trans (expectation_mono (fun G ↦ abs_sub_le (size G:ℝ) (avg lam n) m)) ?_
    rw [expectation_add,expectation_const]
    exact add_le_add_left (deviation_root hn h0 h2) _
)

theorem Link745.signal_cont : Continuous signal := (
  by
    have he (r : ℕ) : Continuous (fun x : Seq 2 ↦ entry x r) := by
      unfold entry
      split_ifs
      · exact continuous_const
      exact ref_coord_continuous _ _
    have hs (r : ℕ) : Continuous (fun x : Seq 2 ↦ score x r) := by
      exact (continuous_norm.pow 2).add ((he r).mul (he r).abs)
    exact continuous_pi fun r ↦ (hs r).div (continuous_const.add (hs r)) (fun x ↦
      (add_pos_of_pos_of_nonneg one_pos (score_nonneg x r)).ne')
)

theorem Link745.same_order {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Reachable u v) (x : Fin n) :
    rootComponentOrder (joined G u v) x = rootComponentOrder G x := (
  by
    by_cases hx : x ∈ cluster G u ∪ cluster G v
    · have he : cluster G u = cluster G v := by
        rw [cluster,cluster,SimpleGraph.ConnectedComponent.sound h]
      rw [inside_size G u v x hx, ← he,Finset.union_idempotent,cluster_size]
      rw [← he,Finset.union_idempotent] at hx
      exact (equal_size (mem_cluster.mp hx)).symm
    exact outside_unchanged G u v x hx
)

theorem Link745.disjoint_clusters {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : ¬ G.Reachable u v) : Disjoint (cluster G u) (cluster G v) := (
  by
    refine Finset.disjoint_left.mpr (fun x hu hv ↦ h ?_)
    exact (mem_cluster.mp hu).trans (mem_cluster.mp hv).symm
)

theorem Link745.mean_diff {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (g : Finset α → ℝ) :
    (∑ A ∈ pool α m, ∑ e ∈ Aᶜ, (g (insert e A) - g A)) =
      ((Fintype.card α - m : ℕ):ℝ) * (pool α m).card * (mean (m+1) g - mean m g) := (
  by
    have he : ((Fintype.card α - m : ℕ):ℝ) * (pool α m).card =
        ((m:ℝ)+1) * (pool α (m+1)).card := by
      have h := (before_sum (α := α) m (fun _ ↦ 1)).symm.trans (after_sum m (fun _ ↦ 1))
      simpa using h
    have hx (k : ℕ) : ((pool α k).card:ℝ) * mean k g = ∑ A ∈ pool α k, g A := by
      by_cases h0 : (pool α k).card = 0
      · simp [Finset.card_eq_zero.mp h0]
      rw [mean,mul_div_cancel₀ _ (by exact_mod_cast h0 : ((pool α k).card:ℝ) ≠ 0)]
    simp only [Finset.sum_sub_distrib]
    rw [before_sum,after_sum,mul_sub,he,mul_assoc,hx,← he,mul_assoc,hx]
)

theorem Link745.layer_mean {n m : ℕ} (F : SimpleGraph (Fin n) → ℝ) :
    Link745.mean (α := Edge n) m (fun A ↦ F (Erdos746.graphOfEdges A)) =
      (∑ G ∈ graphs n m, F G) / (graphs n m).card := (
  by
    rw [Link745.mean,graph_fiber,pool,Finset.card_powersetCard,Finset.card_univ,
      Erdos746.card_edge,Erdos746.edgeCount,ref_card_graphs]
)

theorem Link745.signal_injective : Function.Injective signal := (
  by
    intro x y h
    have he (r : ℕ) : score x r = score y r := by
      have hr := congrFun h r
      unfold signal at hr
      have hx := add_pos_of_pos_of_nonneg one_pos (score_nonneg x r)
      have hy := add_pos_of_pos_of_nonneg one_pos (score_nonneg y r)
      linarith [(div_eq_div_iff hx.ne' hy.ne').mp hr]
    have h0 : ‖x‖^2 = ‖y‖^2 := by simpa [score,entry] using he 0
    refine Subtype.ext (funext fun i ↦ ?_)
    have ha : x i * |x i| = y i * |y i| := by
      simpa [score,entry,h0] using he (i+1)
    by_cases hx : 0 ≤ x i <;> by_cases hy : 0 ≤ y i
    · rw [abs_of_nonneg hx,abs_of_nonneg hy] at ha; nlinarith
    · rw [abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy)] at ha; nlinarith [sq_nonneg (x i),sq_nonneg (y i)]
    · rw [abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy] at ha; nlinarith [sq_nonneg (x i),sq_nonneg (y i)]
    rw [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy)] at ha
    nlinarith
)

theorem Link745.root_sum {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (f : ℕ → ℝ) :
    ∑ x ∈ cluster G u, f (rootComponentOrder G x) =
      rootComponentOrder G u * f (rootComponentOrder G u) := (
  by
    rw [Finset.sum_congr (s₂ := cluster G u) (g := fun _ ↦ f (rootComponentOrder G u))
      rfl (fun _ hx ↦ congrArg f (equal_size (mem_cluster.mp hx)))]
    rw [Finset.sum_const,nsmul_eq_mul,cluster_size]
)

theorem Link745.pool_pos {α : Type} [Fintype α] {m : ℕ} (h : m ≤ Fintype.card α) :
    0 < ((pool α m).card:ℝ) := (
  by
    rw [pool,Finset.card_powersetCard,Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos h)
)

theorem Link745.fixed_integral (n m : ℕ) (F : Seq 2 → ℝ) :
    (∫ x, F x ∂fixedLaw 2 n m) =
      Link745.mean (α := Edge n) m (fun A ↦ F (path 2 (Erdos746.graphOfEdges A))) := (
  by
    rw [fixedLaw,integral_smul_measure,integral_finsetSum_measure,
      layer_mean (fun G ↦ F (path 2 G))]
    · simp [integral_dirac,div_eq_mul_inv,mul_comm]
    exact fun _ _ ↦ integrable_dirac (by finiteness)
)

theorem Link745.random_integral (n : ℕ) (lam : ℝ) (F : Seq 2 → ℝ) (hf : Continuous F) :
    (∫ x, F x ∂pathLaw 2 lam n) = expectation lam n (fun G ↦ F (path 2 G)) := (
  by
    haveI : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun _ ↦ measurableSet_graphEvent _⟩
    rw [pathLaw,integral_map_of_stronglyMeasurable (ref_measurable_path 2 n) hf.stronglyMeasurable,
      integral_fintype Integrable.of_finite]
    rfl
)

theorem Link745.expectation_layer (n : ℕ) (lam : ℝ) (F : SimpleGraph (Fin n) → ℝ) :
    expectation lam n F =
      expectation lam n (fun G ↦ Link745.mean (size G) (fun A ↦ F (Erdos746.graphOfEdges A))) := (
  by
    let I := Finset.range (n.choose 2 + 1)
    have h : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), size G ∈ I :=
      fun G _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (ref_capacity G))
    unfold expectation
    rw [← Finset.sum_fiberwise_of_maps_to h,← Finset.sum_fiberwise_of_maps_to h
      (fun G ↦ atomWeight lam n G * Link745.mean (size G) (fun A ↦ F (Erdos746.graphOfEdges A)))]
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hpos : ((graphs n m).card:ℝ) ≠ 0 := by rw [ref_card_graphs]; exact_mod_cast (Nat.choose_pos hm').ne'
    let C := Link745.mean (α := Edge n) m (fun A ↦ F (Erdos746.graphOfEdges A))
    calc
      _ = ∑ G ∈ graphs n m, mass lam n m * F G := by
        refine Finset.sum_congr rfl (fun G hG ↦ ?_)
        rw [ref_atom,(Finset.mem_filter.mp hG).2]
      _ = ∑ _ ∈ graphs n m, mass lam n m * C := by
        rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,show C =
          (∑ G ∈ graphs n m, F G) / (graphs n m).card from layer_mean F]
        field_simp
      _ = _ := by
        refine Finset.sum_congr rfl (fun G hG ↦ ?_)
        rw [ref_atom,(Finset.mem_filter.mp hG).2]
)

theorem Link745.observe_cont (J : Finset ℕ) :
    Continuous (fun x : Seq 2 ↦ fun i : J ↦ signal x i) := (
  by
    exact J.continuous_restrict.comp signal_cont
)

theorem Link745.observe_unique {μ ν : Law 2}
    (h : ∀ J : Finset ℕ, (μ : Measure (Seq 2)).map (fun x ↦ fun i : J ↦ signal x i) =
      (ν : Measure (Seq 2)).map (fun x ↦ fun i : J ↦ signal x i)) : μ = ν := (
  by
    haveI := ref_separable (p := 2) (by norm_num)
    have he := signal_cont.measurableEmbedding signal_injective
    apply ProbabilityMeasure.toMeasure_injective
    apply he.map_injective
    let P := fun J : Finset ℕ ↦ (ν : Measure (Seq 2)).map (fun x ↦ fun i : J ↦ signal x i)
    have hh : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) ((μ : Measure (Seq 2)).map signal) P := by
      intro J
      rw [Measure.map_map J.continuous_restrict.measurable signal_cont.measurable]
      exact h J
    have hh' : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) ((ν : Measure (Seq 2)).map signal) P := by
      intro J
      rw [Measure.map_map J.continuous_restrict.measurable signal_cont.measurable]
      rfl
    exact hh.unique hh'
)

theorem Link745.join_sum {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : ¬ G.Reachable u v) (f : ℕ → ℝ) :
    (∑ x, f (rootComponentOrder (joined G u v) x)) +
        rootComponentOrder G u * f (rootComponentOrder G u) +
        rootComponentOrder G v * f (rootComponentOrder G v) =
      (∑ x, f (rootComponentOrder G x)) +
        (rootComponentOrder G u + rootComponentOrder G v : ℕ) *
          f (rootComponentOrder G u + rootComponentOrder G v) := (
  by
    let s := cluster G u ∪ cluster G v
    let F := fun (H : SimpleGraph (Fin n)) (x : Fin n) ↦ f (rootComponentOrder H x)
    have he : s.card = rootComponentOrder G u + rootComponentOrder G v := by
      rw [Finset.card_union_of_disjoint (disjoint_clusters h),cluster_size,cluster_size]
    have h1 : ∑ x ∈ s, F (joined G u v) x = (s.card:ℝ) * f s.card := by
      rw [Finset.sum_congr (s₂ := s) (g := fun _ ↦ f s.card)
        rfl (fun x hx ↦ congrArg f (inside_size G u v x hx)),Finset.sum_const,nsmul_eq_mul]
    have h2 : ∑ x ∈ s, F G x = rootComponentOrder G u * f (rootComponentOrder G u) +
        rootComponentOrder G v * f (rootComponentOrder G v) := by
      exact (Finset.sum_union (disjoint_clusters h)).trans
        (congrArg₂ (· + ·) (root_sum G u f) (root_sum G v f))
    have h3 : ∑ x ∈ sᶜ, F (joined G u v) x = ∑ x ∈ sᶜ, F G x := by
      exact Finset.sum_congr rfl (fun x hx ↦ congrArg f
        (outside_unchanged G u v x (Finset.mem_compl.mp hx)))
    rw [← Finset.sum_add_sum_compl s (F (joined G u v)),← Finset.sum_add_sum_compl s (F G)]
    rw [h1,h2,h3,he]
    ring
)

theorem Link745.from_drift {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (hm : m < Fintype.card α)
    (g : Finset α → ℝ) (B : ℝ)
    (h : ∀ A ∈ pool α m, ∑ e ∈ Aᶜ, |g (insert e A) - g A| ≤ B) :
    |mean (m+1) g - mean m g| ≤ B / ((Fintype.card α - m : ℕ):ℝ) := (
  by
    have hp : 0 < ((Fintype.card α - m : ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hm)
    have hc := pool_pos hm.le
    apply (le_div_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ hc
    rw [show ((pool α m).card:ℝ) * (|mean (m+1) g - mean m g| * ↑(Fintype.card α - m)) =
      |((Fintype.card α - m:ℕ):ℝ) * (pool α m).card * (mean (m+1) g - mean m g)| by
        rw [abs_mul,abs_of_pos (mul_pos hp hc)]; ring,← mean_diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have ht := Finset.sum_le_card_nsmul (pool α m)
      (fun A ↦ |∑ e ∈ Aᶜ, (g (insert e A) - g A)|) B
      (fun A ha ↦ (Finset.abs_sum_le_sum_abs _ _).trans (h A ha))
    rwa [nsmul_eq_mul] at ht
)

theorem Link745.match_by_tests {μ ν : Law 2}
    (h : ∀ (J : Finset ℕ) (f : (J → ℝ) → ℝ), (∃ C, ∀ x y, dist (f x) (f y) ≤ C) →
      (∃ L, LipschitzWith L f) →
      (∫ x, f (fun i : J ↦ signal x i) ∂(μ : Measure (Seq 2))) =
      (∫ x, f (fun i : J ↦ signal x i) ∂(ν : Measure (Seq 2)))) : μ = ν := (
  by
    refine observe_unique (fun J ↦ ?_)
    let view := fun ρ : Law 2 ↦ ρ.map (observe_cont J).measurable.aemeasurable
    have ht : Tendsto (fun _ : ℕ ↦ view μ) atTop (𝓝 (view ν)) := by
      rw [tendsto_iff_forall_lipschitz_integral_tendsto]
      intro f hb hf
      obtain ⟨L,hL⟩ := hf
      simp only [view,ProbabilityMeasure.toMeasure_map,
        integral_map_of_stronglyMeasurable (observe_cont J).measurable hL.continuous.stronglyMeasurable]
      rw [h J f hb ⟨L,hL⟩]
      exact tendsto_const_nhds
    have he : view μ = view ν := tendsto_nhds_unique tendsto_const_nhds ht
    exact congrArg ProbabilityMeasure.toMeasure he
)

theorem Link745.total_join {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : ¬ G.Reachable u v) :
    total (joined G u v) = total G + 2 * rootComponentOrder G u * rootComponentOrder G v := (
  by
    have ht := join_sum h (fun k ↦ (k : ℝ))
    unfold total
    push_cast at ht
    linarith
)

theorem Link745.sum_roots {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → ℝ) :
    ∑ x : Fin n, f (rootComponentOrder G x) =
      ∑ C : G.ConnectedComponent, C.supp.ncard * f C.supp.ncard := (
  by
    rw [← Finset.sum_fiberwise Finset.univ G.connectedComponentMk]
    refine Finset.sum_congr rfl (fun C _ ↦ ?_)
    obtain ⟨u,hu⟩ := C.nonempty_supp
    have he := (C.mem_supp_iff _).mp hu
    have hf : (Finset.univ.filter (fun x ↦ G.connectedComponentMk x = C)) = cluster G u := by
      ext v
      rw [Finset.mem_filter, mem_cluster,← SimpleGraph.ConnectedComponent.eq,he]
      simp [eq_comm]
    rw [hf,root_sum,rootComponentOrder,he]
)

theorem Link745.test_limit {μ : ℕ → Law 2} {ρ : Law 2} (ht : Tendsto μ atTop (𝓝 ρ))
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) (hb : ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C)
    (hf : ∃ L, LipschitzWith L f) :
    Tendsto (fun n ↦ ∫ x, f (fun i : J ↦ signal x i) ∂(μ n : Measure (Seq 2)))
      atTop (𝓝 (∫ x, f (fun i : J ↦ signal x i) ∂(ρ : Measure (Seq 2)))) := (
  by
    obtain ⟨L,hL⟩ := hf
    obtain ⟨C,hC⟩ := hb
    let g := fun x : Seq 2 ↦ f (fun i : J ↦ signal x i)
    have hg : Continuous g := hL.continuous.comp (observe_cont J)
    let F := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ C (fun _ _ ↦ hC _ _)
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht F
)

theorem Link745.total_square {n : ℕ} (G : SimpleGraph (Fin n)) :
    total G = ∑ C : G.ConnectedComponent, (C.supp.ncard : ℝ)^2 := (
  by
    simpa only [total,pow_two] using sum_roots G (fun a ↦ (a:ℝ))
)

theorem Link745.same_limits {μ ν : ℕ → Law 2} (h : compareTests μ ν)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ρ σ : Law 2}
    (hρ : Tendsto (μ ∘ φ) atTop (𝓝 ρ)) (hσ : Tendsto (ν ∘ φ) atTop (𝓝 σ)) : ρ = σ := (
  by
    apply match_by_tests
    intro J f hb hf
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((test_limit hρ J f hb hf).sub (test_limit hσ J f hb hf))
      ((h J f hb hf).comp hφ)
)

theorem Link745.count_roots {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (largeComponentCount G k : ℝ) =
      ∑ x : Fin n, flag k (rootComponentOrder G x) / (rootComponentOrder G x : ℝ) := (
  by
    rw [sum_roots G (fun a ↦ flag k a / (a:ℝ)),largeComponentCount,← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun C _ ↦ ?_)
    have hc : 0 < C.supp.ncard := by obtain ⟨v,hv⟩ := C.nonempty_supp; have ht := root_pos G v; rw [rootComponentOrder,(C.mem_supp_iff v).mp hv] at ht; exact ht
    change flag k C.supp.ncard = _
    rw [mul_div_cancel₀ _ (by positivity : (C.supp.ncard:ℝ) ≠ 0)]
)

theorem Link745.padded_sum (l : List ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (n : ℕ) (hn : l.length ≤ n) :
    (∑ i ∈ Finset.range n, f (l.getD i 0)) = (l.map f).sum := (
  by
    induction l generalizing n with
    | nil => simp [h0]
    | cons a l ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have ht : l.length ≤ n := Nat.le_of_succ_le_succ hn
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero,List.getD_cons_succ,List.map_cons,List.sum_cons]
        rw [ih _ ht,add_comm]
)

theorem Link745.list_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    (rankedComponentOrders G).length ≤ n := (
  by
    have hf : Function.Surjective G.connectedComponentMk := by
      intro C
      obtain ⟨u,hu⟩ := C.nonempty_supp
      exact ⟨u,(C.mem_supp_iff _).mp hu⟩
    simpa [rankedComponentOrders,componentOrders] using Fintype.card_le_of_surjective _ hf
)

theorem Link745.count_join {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : ¬ G.Reachable u v) (k : ℕ) :
    (largeComponentCount (joined G u v) k : ℝ) +
      flag k (rootComponentOrder G u) + flag k (rootComponentOrder G v) =
    (largeComponentCount G k : ℝ) + flag k (rootComponentOrder G u + rootComponentOrder G v) := (
  by
    rw [count_roots,count_roots]
    have ht := join_sum h (fun a ↦ flag k a / (a:ℝ))
    have ha := root_pos G u
    have hb := root_pos G v
    rw [mul_div_cancel₀ _ (by positivity : (rootComponentOrder G u:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by positivity : (rootComponentOrder G v:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by positivity : ((rootComponentOrder G u + rootComponentOrder G v : ℕ):ℝ) ≠ 0)] at ht
    exact ht
)

theorem Link745.rank_same {n r : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Reachable u v) (hr : 0 < r) : order (joined G u v) r = order G r := (
  by
    have he (k : ℕ) : largeComponentCount (joined G u v) k = largeComponentCount G k := by
      apply Nat.cast_injective (R := ℝ)
      simp only [count_roots,same_order h]
    have hi (k : ℕ) (hk : 0 < k) : k ≤ order (joined G u v) r ↔ k ≤ order G r := by
      rw [ref_threshold _ hr hk,ref_threshold _ hr hk,he]
    exact le_antisymm (by by_cases ht : 0 < order (joined G u v) r; exact (hi _ ht).mp le_rfl; omega)
      (by by_cases ht : 0 < order G r; exact (hi _ ht).mpr le_rfl; omega)
)

theorem Link745.ranks_square {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ i ∈ Finset.range n, (order G (i+1):ℝ)^2 = total G := (
  by
    have ho (i : ℕ) : order G (i+1) = (rankedComponentOrders G).getD i 0 := by
      simp [order]
    simp_rw [ho]
    rw [padded_sum _ (fun a ↦ (a:ℝ)^2) (by simp) n (list_bound G),total_square]
    change (Multiset.map (fun a : ℕ ↦ (a:ℝ)^2)
      (↑(rankedComponentOrders G) : Multiset ℕ)).sum = _
    rw [rankedComponentOrders,Multiset.sort_eq,componentOrders,Multiset.map_map]
    rfl
)

theorem Link745.growing {n r k : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : ¬ G.Reachable u v) (hr : 0 < r)
    (h1 : order G r < k) (h2 : k ≤ order (joined G u v) r) :
    rootComponentOrder G u < k ∧ rootComponentOrder G v < k ∧
      k ≤ rootComponentOrder G u + rootComponentOrder G v := (
  by
    have hk : 0 < k := by omega
    have hl : largeComponentCount G k < r := lt_of_not_ge fun he ↦
      h1.not_ge ((ref_threshold G hr hk).mpr he)
    have hu := (ref_threshold _ hr hk).mp h2
    have hx : (largeComponentCount G k : ℝ) < largeComponentCount (joined G u v) k :=
      Nat.cast_lt.mpr (hl.trans_le hu)
    exact (flag_gap).1.mp (by linarith only [hx,count_join h k])
)

theorem Link745.shrinking {n r : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : ¬ G.Reachable u v) (hr : 0 < r)
    (ht : order (joined G u v) r < order G r) :
    order G r ≤ rootComponentOrder G u ∧ order G r ≤ rootComponentOrder G v := (
  by
    have hk : 0 < order G r := by omega
    have hl : largeComponentCount (joined G u v) (order G r) < r := lt_of_not_ge fun he ↦
      ht.not_ge ((ref_threshold _ hr hk).mpr he)
    have hu := (ref_threshold G hr hk).mp le_rfl
    have hx : (largeComponentCount (joined G u v) (order G r) : ℝ) < largeComponentCount G (order G r) :=
      Nat.cast_lt.mpr (hl.trans_le hu)
    exact flag_gap.2.mp (by linarith only [hx,count_join h (order G r)])
)

theorem Link745.norm_total {n : ℕ} (G : SimpleGraph (Fin n)) :
    ‖path 2 G‖^2 = total G / (criticalScale n)^2 := (
  by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have he := lp.norm_rpow_eq_tsum hp (path 2 G)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at he
    rw [he,tsum_eq_sum (s := Finset.range n)]
    · rw [← ranks_square,Finset.sum_div]
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      rw [ref_path_apply,if_pos (Finset.mem_range.mp hi),Real.norm_eq_abs,sq_abs,div_pow]
    intro i hi
    rw [ref_path_apply,if_neg (mt Finset.mem_range.mpr hi),norm_zero]
    norm_num
)

theorem Link745.zero_rank {n i : ℕ} (G : SimpleGraph (Fin n)) (hi : n ≤ i) :
    order G (i+1) = 0 := (
  by
    have ht := (list_bound G).trans hi
    simp [order,List.getD,List.getElem?_eq_none ht]
)

theorem Link745.rank_squared {n r : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    let a := (rootComponentOrder G u:ℝ)
    let b := (rootComponentOrder G v:ℝ)
    (order G r:ℝ)^2 - a * b ≤ (order (joined G u v) r:ℝ)^2 ∧
      (order (joined G u v) r:ℝ)^2 ≤ (order G r:ℝ)^2 + 3 * a * b := (
  by
    dsimp only
    have hx : 0 ≤ (rootComponentOrder G u:ℝ) * rootComponentOrder G v := by positivity
    by_cases hr : r = 0
    · rw [hr,show order _ 0 = 0 from rfl,show order _ 0 = 0 from rfl]
      constructor <;> linarith
    have hr' := Nat.pos_of_ne_zero hr
    by_cases hu : G.Reachable u v
    · rw [rank_same hu hr']
      constructor <;> linarith
    rcases lt_trichotomy (order G r) (order (joined G u v) r) with ht|ht|ht
    · have h := growing hu hr' (Nat.lt_succ_self _) ht
      have h' := growing hu hr' ht le_rfl
      have hl : (order G r:ℝ)^2 ≤ (order (joined G u v) r:ℝ)^2 :=
        pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ht.le) 2
      exact ⟨by linarith,square_gain (Nat.le_of_lt_succ h.1) (Nat.le_of_lt_succ h.2.1) h'.2.2⟩
    · rw [ht]; constructor <;> linarith
    obtain ⟨ha,hb⟩ := shrinking hu hr' ht
    have he : (order G r:ℝ)^2 ≤ (rootComponentOrder G u:ℝ) * rootComponentOrder G v := by
      rw [pow_two]
      exact mul_le_mul (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb) (by positivity) (by positivity)
    have hl : (order (joined G u v) r:ℝ)^2 ≤ (order G r:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ht.le) 2
    constructor <;> linarith [sq_nonneg (order (joined G u v) r : ℝ)]
)

theorem Link745.actual_coordinate {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) :
    path 2 G i = (order G (i+1):ℝ) / criticalScale n := (
  by
    rw [ref_path_apply]
    split_ifs with h
    · rfl
    rw [zero_rank G (le_of_not_gt h),Nat.cast_zero,zero_div]
)

theorem Link745.energy_step {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (r : ℕ) :
    0 ≤ energy (joined G u v) r - energy G r ∧
    energy (joined G u v) r - energy G r ≤ 5 * rootComponentOrder G u * rootComponentOrder G v := (
  by
    by_cases h : G.Reachable u v
    · have ht : total (joined G u v) = total G := by simp only [total,same_order h]
      have he : order (joined G u v) r = order G r := by
        by_cases hr : r = 0
        · simp [hr,order]
        exact rank_same h (Nat.pos_of_ne_zero hr)
      simp only [energy,ht,he,sub_self,le_refl,true_and]
      positivity
    have hr := rank_squared (r := r) G u v
    rw [energy,energy,total_join h]
    have hu : 0 ≤ (rootComponentOrder G u:ℝ) * rootComponentOrder G v := by positivity
    constructor <;> linarith [hr.1,hr.2]
)

theorem Link745.total_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ total G := (
  by
    exact Finset.sum_nonneg (fun _ _ ↦ by positivity)
)

theorem Link745.energy_ge {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : total G ≤ energy G r := (
  by
    exact le_add_of_nonneg_right (sq_nonneg _)
)

theorem Link745.graph_signal {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (r : ℕ) :
    signal (path 2 G) r = energy G r / (criticalScale n ^ 2 + energy G r) := (
  by
    have he : entry (path 2 G) r = (order G r : ℝ)/criticalScale n := by
      cases r with
      | zero => simp [entry,order]
      | succ i => simpa [entry] using actual_coordinate G i
    have hs : score (path 2 G) r = energy G r / criticalScale n^2 := by
      rw [score,norm_total,he,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (criticalScale_nonneg _)),
        ← pow_two,div_pow,energy,add_div]
    have hd := criticalScale_pos hn
    have hg := (total_nonneg G).trans (energy_ge G r)
    rw [signal,hs]
    field_simp
)

theorem Link745.signal_step {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (r : ℕ) :
    0 ≤ signal (path 2 (joined G u v)) r - signal (path 2 G) r ∧
    signal (path 2 (joined G u v)) r - signal (path 2 G) r ≤
      5 * rootComponentOrder G u * rootComponentOrder G v * criticalScale n ^ 2 /
        (criticalScale n ^ 2 + total G)^2 := (
  by
    have hn := Fin.pos u
    rw [graph_signal hn,graph_signal hn]
    have hd := criticalScale_pos hn
    have hs := energy_step G u v r
    exact compress_delta (by positivity) (total_nonneg G) (energy_ge G r)
      ((energy_ge G r).trans (sub_nonneg.mp hs.1)) hs.1 hs.2
)

theorem Link745.sample_dist {n : ℕ} (A : Finset (Edge n)) (e : Edge n) (J : Finset ℕ) :
    let G := Erdos746.graphOfEdges A
    dist (sample (insert e A) J) (sample A J) ≤
      5 * criticalScale n ^ 2 / (criticalScale n ^ 2 + total G)^2 * incidentMass G e := (
  by
    let G := Erdos746.graphOfEdges A
    have ht := total_nonneg G
    have hm : 0 ≤ incidentMass G e := by unfold incidentMass; positivity
    dsimp only
    refine (dist_pi_le_iff (by positivity)).mpr ?_
    intro i
    have he := signal_step G (endpoints e).1 (endpoints e).2 i
    rw [Real.dist_eq,sample,sample,graph_insert,abs_of_nonneg he.1]
    apply he.2.trans
    rw [incidentMass]
    dsimp [G]
    exact le_of_eq (by ring)
)

theorem Link745.drift {n : ℕ} (A E : Finset (Edge n)) (J : Finset ℕ)
    (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    ∑ e ∈ E, |f (sample (insert e A) J) - f (sample A J)| ≤
      5 * (L:ℝ) * criticalScale n ^ 2 := (
  by
    let G := Erdos746.graphOfEdges A
    let d := criticalScale n ^ 2
    let c := 5*d/(d+total G)^2
    have ht := total_nonneg G
    have hd : 0 ≤ d := sq_nonneg _
    have hc : 0 ≤ c := by unfold c; positivity
    have h' : c * (total G)^2 ≤ 5*d := by
      rw [show c = 5*d/(d+total G)^2 from rfl, div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      exact div_le_one_of_le₀ (pow_le_pow_left₀ ht (by linarith) 2) (by positivity)
    calc
      _ ≤ ∑ e ∈ E, (L:ℝ) * (c * incidentMass G e) := by
        refine Finset.sum_le_sum (fun e _ ↦ ?_)
        rw [← Real.dist_eq]
        exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (sample_dist A e J) L.coe_nonneg)
      _ = (L:ℝ) * (c * ∑ e ∈ E, incidentMass G e) := by rw [Finset.mul_sum,Finset.mul_sum]
      _ ≤ (L:ℝ) * (5*d) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (mass_sum G E) hc).trans h') L.coe_nonneg
      _ = _ := by dsimp [d]; ring
)

theorem Link745.expectation_step {n m : ℕ} (hn : 6 ≤ n) (hm : m ≤ n)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    |mean (α := Edge n) (m+1) (fun A ↦ f (sample A J)) -
     mean (α := Edge n) m (fun A ↦ f (sample A J))| ≤
       20 * (L:ℝ) / criticalScale n := (
  by
    obtain ⟨hcap,hleft⟩ := remaining_edges hn hm
    have hpos : 0 < ((Fintype.card (Edge n) - m : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcap
    have hs := criticalScale_pos (show 0 < n by omega)
    refine (from_drift hcap _ _ (fun A _ ↦ drift A Aᶜ J f hf)).trans ?_
    apply (div_le_div_iff₀ hpos hs).mpr
    calc
      _ = 5 * (L:ℝ) * criticalScale n ^ 3 := by ring
      _ = 5 * (L:ℝ) * (n:ℝ)^2 := by rw [scale_cube]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hleft L.coe_nonneg]
)

theorem Link745.telescope {m k : ℕ} (hm : m ≤ k) (g : ℕ → ℝ) (B : ℝ)
    (h : ∀ j, j < k → |g (j+1) - g j| ≤ B) :
    |g k - g m| ≤ ((k:ℝ) - m) * B := (
  by
    induction k,hm using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have ht := ih (fun j hj ↦ h j (by omega))
      have hh := abs_sub_le (g (k+1)) (g k) (g m)
      push_cast
      linarith [h k (by omega)]
)

theorem Link745.layer_change {n m k : ℕ} (hn : 6 ≤ n) (hm : m ≤ n) (hk : k ≤ n)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    |mean (α := Edge n) m (fun A ↦ f (sample A J)) -
     mean (α := Edge n) k (fun A ↦ f (sample A J))| ≤
       |(m:ℝ)-k| * (20 * (L:ℝ) / criticalScale n) := (
  by
    let g := fun m ↦ mean (α := Edge n) m (fun A ↦ f (sample A J))
    have h (l : ℕ) (hl : l ≤ n) := expectation_step hn hl J f hf
    rcases le_total k m with hmk|hmk
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmk) : 0 ≤ (m:ℝ)-k)]
      exact telescope hmk g _ (fun j hj ↦ h j (by omega))
    rw [abs_sub_comm (m:ℝ),abs_sub_comm (mean _ _),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmk) : 0 ≤ (k:ℝ)-m)]
    exact telescope hmk g _ (fun j hj ↦ h j (by omega))
)

theorem Link745.layer_limit {m k : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, m n ≤ n) (hk : ∀ᶠ n in atTop, k n ≤ n)
    (h : Tendsto (fun n ↦ ((m n:ℝ) - k n) / criticalScale n) atTop (𝓝 0))
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    Tendsto (fun n ↦ mean (α := Edge n) (m n) (fun A ↦ f (sample A J)) -
      mean (α := Edge n) (k n) (fun A ↦ f (sample A J))) atTop (𝓝 0) := (
  by
    have ht := h.abs.mul_const (20 * (L:ℝ))
    rw [abs_zero,zero_mul] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hm,hk,eventually_ge_atTop 6] with n h1 h2 h3
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (criticalScale_nonneg n)]
    exact (layer_change h3 h1 h2 J f hf).trans (by apply le_of_eq; ring)
)

theorem Link745.mean_bound {α : Type} [Fintype α] (m : ℕ) (g : Finset α → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ A, |g A| ≤ M) :
    |Link745.mean m g| ≤ M := (
  by
    rw [Link745.mean,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (pool α m).card from Nat.cast_nonneg _)]
    have hu := Finset.abs_sum_le_sum_abs g (pool α m)
    have ht := Finset.sum_le_card_nsmul (pool α m) (fun A ↦ |g A|) M (fun _ _ ↦ h _)
    rw [nsmul_eq_mul] at ht
    by_cases h0 : (pool α m).card = 0
    · simpa [h0] using hM
    rw [div_le_iff₀ (by positivity)]
    exact (hu.trans ht).trans (mul_comm _ _).le
)

theorem Link745.large_gap {m k n : ℕ} (hn : 6 ≤ n) (hm : n < m) (hk : 4*k ≤ 3*n) :
    1 ≤ 4 * |(m:ℝ)-k| / criticalScale n := (
  by
    have hs := criticalScale_pos (show 0 < n by omega)
    have he : criticalScale n ≤ (n:ℝ) := by
      rw [criticalScale]
      exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    rw [le_div_iff₀ hs,one_mul]
    have hu : (n:ℝ) + 4*k ≤ 4*m := by exact_mod_cast (show n+4*k ≤ 4*m by omega)
    linarith [le_abs_self ((m:ℝ)-k)]
)

theorem Link745.any_layer {n m k : ℕ} (hn : 6 ≤ n) (hk : 4*k ≤ 3*n)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    |Link745.mean (α := Edge n) m (fun A ↦ f (sample A J)) -
     Link745.mean (α := Edge n) k (fun A ↦ f (sample A J))| ≤
       |(m:ℝ)-k| * ((20 * (L:ℝ) + 8 * M) / criticalScale n) := (
  by
    have hs := criticalScale_pos (show 0 < n by omega)
    by_cases hm : m ≤ n
    · refine (layer_change hn hm (by omega : k ≤ n) J f hf).trans ?_
      gcongr
      linarith
    refine (abs_sub _ _).trans ?_
    have ht := large_gap hn (lt_of_not_ge hm) hk
    let g := fun A : Finset (Edge n) ↦ f (sample A J)
    have h1 := mean_bound m g hM (fun _ ↦ hb _)
    have h2 := mean_bound k g hM (fun _ ↦ hb _)
    refine (add_le_add h1 h2).trans ?_
    calc
      _ ≤ 2*M * (4 * |(m:ℝ)-k| / criticalScale n) := by nlinarith
      _ = |(m:ℝ)-k| * ((8 * M) / criticalScale n) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
)

theorem Link745.graph_expectation {n m : ℕ} {lam : ℝ} (hn : 6 ≤ n) (h0 : 0 ≤ lam)
    (h2 : lam ≤ 2) (hm : 4*m ≤ 3*n)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    |expectation lam n (fun G ↦ f (fun i : J ↦ signal (path 2 G) i)) -
      Link745.mean (α := Edge n) m (fun A ↦ f (sample A J))| ≤
    (Real.sqrt n + |avg lam n - m|) * ((20 * (L:ℝ) + 8 * M) / criticalScale n) := (
  by
    rw [expectation_layer]
    have hs := criticalScale_pos (show 0 < n by omega)
    let c := (20 * (L:ℝ) + 8 * M) / criticalScale n
    refine le_trans (expectation_abs (fun G ↦ |(size G:ℝ)-m| * c)
      (fun G ↦ any_layer hn hm J f hf hM hb)) ?_
    rw [expectation_mul_const]
    exact mul_le_mul_of_nonneg_right (distance_mean (by omega) h0 h2 m) (by unfold c; positivity)
)

theorem Link745.integral_bound {n m : ℕ} {lam : ℝ} (hn : 6 ≤ n) (h0 : 0 ≤ lam)
    (h2 : lam ≤ 2) (hm : 4*m ≤ 3*n)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    |(∫ x, f (fun i : J ↦ signal x i) ∂pathLaw 2 lam n) -
      (∫ x, f (fun i : J ↦ signal x i) ∂fixedLaw 2 n m)| ≤
    (Real.sqrt n + |avg lam n - m|) * ((20 * (L:ℝ) + 8 * M) / criticalScale n) := (
  by
    have hc : Continuous (fun x ↦ f (fun i : J ↦ signal x i)) :=
      hf.continuous.comp (J.continuous_restrict.comp signal_cont)
    rw [random_integral _ _ _ hc,fixed_integral]
    exact graph_expectation hn h0 h2 hm J f hf hM hb
)

theorem Link745.integral_limit {A : ℝ} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (hw : ∀ᶠ n in atTop, admissible A n (lam n) ∧ band A n (m n))
    (ha : Tendsto (fun n ↦ (avg (lam n) n - m n)/criticalScale n) atTop (𝓝 0))
    (J : Finset ℕ) (f : (J → ℝ) → ℝ)
    (hb : ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) (hf : ∃ L, LipschitzWith L f) :
    Tendsto (fun n ↦ (∫ x, f (fun i : J ↦ signal x i) ∂pathLaw 2 (lam n) n) -
      (∫ x, f (fun i : J ↦ signal x i) ∂fixedLaw 2 n (m n))) atTop (𝓝 0) := (
  by
    obtain ⟨C,hC⟩ := hb
    obtain ⟨L,hL⟩ := hf
    let M := C + |f 0|
    have hM : 0 ≤ M := add_nonneg ((dist_nonneg).trans (hC 0 0)) (abs_nonneg _)
    have hf' (x : J → ℝ) : |f x| ≤ M := by
      have ht := hC x 0
      rw [Real.dist_eq] at ht
      dsimp [M]
      linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
    have ht := (root_error.add ha.abs).mul_const (20 * (L:ℝ) + 8*M)
    rw [abs_zero,zero_add,zero_mul] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hw,room_eventual A,unit_eventual A,eventually_ge_atTop 6] with n hn hr hu h6
    have hl := hu _ hn.1
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (criticalScale_nonneg _)]
    exact (integral_bound h6 hl.1 hl.2 (hr _ hn.2) J f hL hM hf').trans (by apply le_of_eq; ring)
)

theorem Link745.compare_models {A : ℝ} {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {μ ν : ℕ → Law 2} (h : modelPair 2 lam m μ ν) : compareTests μ ν := (
  by
    intro J f hb hf
    refine (integral_limit (hw.1.mono fun n hn ↦ ⟨hn.1,hn.2.2⟩) hw.2 J f hb hf).congr' ?_
    filter_upwards [h] with n hn
    rw [hn.1,hn.2]
)

theorem Link745.eligible_models {A : ℝ} {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ ν : ℕ → Law p} (h : modelPair p lam m μ ν) :
    (∀ᶠ n in atTop, eligible p A n (μ n)) ∧ (∀ᶠ n in atTop, eligible p A n (ν n)) := (
  by
    constructor
    · filter_upwards [hw.1,h] with n hn he
      exact Or.inl ⟨lam n,hn.1,he.1⟩
    filter_upwards [hw.1,h] with n hn he
    exact Or.inr ⟨m n,hn.2.1,hn.2.2,he.2⟩
)

theorem Link745.joint_limits {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {A : ℝ} (hA : 0 ≤ A) {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {μ ν : ℕ → Law p} (h : modelPair p lam m μ ν) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ρ σ : Law p} (hρ : Tendsto (μ ∘ φ) atTop (𝓝 ρ)) (hσ : Tendsto (ν ∘ φ) atTop (𝓝 σ)) : ρ = σ := (
  by
    obtain ⟨μ₂,ν₂,h₂,hμ,hν⟩ := hilbert_pair hw h
    obtain ⟨ρ₂,hρ₂,he⟩ := ref_transfer (by norm_num) hA (s := φ) (ν := μ₂ ∘ φ)
      (hφ.eventually hμ) hρ
    obtain ⟨σ₂,hσ₂,hf⟩ := ref_transfer (by norm_num) hA (s := φ) (ν := ν₂ ∘ φ)
      (hφ.eventually hν) hσ
    have heq := same_limits (compare_models hw h₂) hφ hρ₂ hσ₂
    subst σ₂
    haveI := ref_separable hp
    have hemb : MeasurableEmbedding (fun x : Seq p ↦ fun i ↦ x i) :=
      ref_sequence_map.measurableEmbedding fun _ _ he ↦ Subtype.ext he
    exact ProbabilityMeasure.toMeasure_injective (hemb.map_injective (he.trans hf.symm))
)

theorem Link745.joint_subsequence {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {A : ℝ} (hA : 0 ≤ A) {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {μ ν : ℕ → Law p} (h : modelPair p lam m μ ν) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ρ : Law p, Tendsto (μ ∘ φ ∘ ψ) atTop (𝓝 ρ) ∧
      Tendsto (ν ∘ φ ∘ ψ) atTop (𝓝 ρ) := (
  by
    obtain ⟨hμ,hν⟩ := eligible_models hw h
    obtain ⟨ρ,ψ,hψ,hρ⟩ := ref_subsequence hp A hA φ (μ ∘ φ) (hφ.eventually hμ)
    have hχ := hφ.comp hψ.tendsto_atTop
    obtain ⟨σ,ξ,hξ,hσ⟩ := ref_subsequence hp A hA (φ ∘ ψ) (ν ∘ (φ ∘ ψ)) (hχ.eventually hν)
    have hρ' := hρ.comp hξ.tendsto_atTop
    have hf : p ≠ ⊤ := by intro he; rw [he,ENNReal.toReal_top] at hp; linarith
    have heq : ρ = σ := joint_limits hf hA hw h (hχ.comp hξ.tendsto_atTop) hρ' hσ
    subst σ
    exact ⟨ψ ∘ ξ,hψ.comp hξ,ρ,hρ',hσ⟩
)

theorem Link745.metric_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {A : ℝ} (hA : 0 ≤ A) {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {μ ν : ℕ → Law p} (h : modelPair p lam m μ ν) :
    Tendsto (fun n ↦ levyProkhorovDist (μ n : Measure (Seq p)) (ν n : Measure (Seq p)))
      atTop (𝓝 0) := (
  by
    have hf : p ≠ ⊤ := by intro he; rw [he,ENNReal.toReal_top] at hp; linarith
    haveI := ref_separable hf
    refine tendsto_of_subseq_tendsto ?_
    intro φ hφ
    obtain ⟨ψ,_,ρ,hρ,hσ⟩ := joint_subsequence hp hA hw h hφ
    have hc := (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Seq p)).continuous.tendsto ρ
    have ht := (hc.comp hρ).dist (hc.comp hσ)
    rw [dist_self] at ht
    exact ⟨ψ,ht⟩
)

theorem Link745.all_integrals {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {A : ℝ} (hA : 0 ≤ A) {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {μ ν : ℕ → Law p} (h : modelPair p lam m μ ν) (f : BoundedContinuousFunction (Seq p) ℝ) :
    Tendsto (fun n ↦ (∫ x, f x ∂(μ n : Measure (Seq p))) -
      (∫ x, f x ∂(ν n : Measure (Seq p)))) atTop (𝓝 0) := (
  by
    refine tendsto_of_subseq_tendsto ?_
    intro φ hφ
    obtain ⟨ψ,_,ρ,hρ,hσ⟩ := joint_subsequence hp hA hw h hφ
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ f).sub
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hσ f)
    rw [sub_self] at ht
    exact ⟨ψ,ht⟩
)

theorem Link745.metric_actual {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {lam : ℕ → ℝ} {m : ℕ → ℕ} {t : ℝ}
    (hl : Tendsto (fun n ↦ (lam n - 1) * rootScale n) atTop (𝓝 t))
    (hm : Tendsto (fun n ↦ (2 * (m n:ℝ) - n) / criticalScale n) atTop (𝓝 t)) :
    Tendsto (fun n ↦ levyProkhorovDist (pathLaw p (lam n) n) (fixedLaw p n (m n))) atTop (𝓝 0) := (
  by
    have hw := parameter_match hl hm
    obtain ⟨μ,ν,h⟩ := eventual_pair p hw
    refine (metric_limit hp (by positivity) hw h).congr' ?_
    filter_upwards [h] with n hn
    rw [hn.1,hn.2]
)

theorem Link745.subsequence_equivalence {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {A : ℝ} (hA : 0 ≤ A) {lam : ℕ → ℝ} {m : ℕ → ℕ} (hw : close A lam m)
    {μ ν : ℕ → Law p} (h : modelPair p lam m μ ν) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (ρ : Law p) :
    Tendsto (μ ∘ φ) atTop (𝓝 ρ) ↔ Tendsto (ν ∘ φ) atTop (𝓝 ρ) := (
  by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto,
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    constructor
    · intro he f
      have ht := (he f).sub ((all_integrals hp hA hw h f).comp hφ)
      rw [sub_zero] at ht
      refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
      exact sub_sub_cancel _ _
    intro he f
    have ht := ((all_integrals hp hA hw h f).comp hφ).add (he f)
    rw [zero_add] at ht
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    exact sub_add_cancel _ _
)

theorem Link745.critical_distance {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal) :
    Tendsto (fun n ↦ levyProkhorovDist (pathLaw p 1 n) (fixedLaw p n (n / 2))) atTop (𝓝 0) := (
  by
    exact metric_actual (lam := fun _ ↦ 1) (m := fun n ↦ n / 2) hp (by simp) half_parameter
)

theorem Link745.universal_pair (t : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : Measure (ℕ → ℝ), IsProbabilityMeasure η ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 3/2 < p.toReal →
        ∃ ρ : Law p, η = (ρ : Measure (Seq p)).map (fun x ↦ fun i ↦ x i) ∧
          ∀ (lam : ℕ → ℝ) (m : ℕ → ℕ),
            Tendsto (fun n ↦ (lam n - 1) * rootScale n) atTop (𝓝 t) →
            Tendsto (fun n ↦ (2 * (m n:ℝ) - n) / criticalScale n) atTop (𝓝 t) →
            ∀ μ ν : ℕ → Law p, modelPair p lam m μ ν →
              Tendsto (μ ∘ φ) atTop (𝓝 ρ) ∧ Tendsto (ν ∘ φ) atTop (𝓝 ρ) := (
  by
    let c : ℕ → ℝ := fun n ↦ 1 + t / rootScale n
    let F := fun (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) ↦
      (⟨pathLaw p (c n) n,ref_law_prob _ _ _⟩ : Law p)
    obtain ⟨hc,hw⟩ := canonical_window t
    have he : ∀ᶠ n in atTop, eligible 2 |t| (id n) (F 2 n) :=
      hw.mono fun n hn ↦ Or.inl ⟨_,hn,rfl⟩
    obtain ⟨φ,hφ,σ,_,_,hall⟩ := ref_shared_subsequence (abs_nonneg t) tendsto_id (F 2) he
    refine ⟨φ,hφ,(σ : Measure (Seq 2)).map (fun x ↦ fun i ↦ x i),
      Measure.isProbabilityMeasure_map ref_sequence_map.measurable.aemeasurable,?_⟩
    intro p inst hp
    obtain ⟨ρ,hρ,heq⟩ := hall p hp (F p) (hw.mono fun n hn ↦ Or.inl ⟨_,hn,rfl,rfl⟩)
    refine ⟨ρ,heq,?_⟩
    intro lam m hl hm μ ν h
    have h' : modelPair p c m (F p) ν := h.mono fun _ hn ↦ ⟨rfl,hn.2⟩
    have hν := (subsequence_equivalence hp (by positivity) (parameter_match hc hm)
      h' hφ.tendsto_atTop ρ).mp hρ
    exact ⟨(subsequence_equivalence hp (by positivity) (parameter_match hl hm)
      h hφ.tendsto_atTop ρ).mpr hν,hν⟩
)
