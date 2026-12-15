import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733
open scoped Topology Classical

theorem Sparse733.cover (n e : ℕ) :
    boundedLists n ⊆ rare n e ∧ rare n e ⊆ allLinesSequences n := (
  by
    constructor
    · rintro X ⟨P,hP,hc,h⟩
      exact ⟨P,∅,hP,Finset.empty_subset _,by simp,by simpa using hc,h⟩
    · rintro X ⟨P,_,hP,_,_,_,h⟩
      exact ⟨P,hP,h⟩
)

theorem Sparse733.cut_count {P E : Finset Point} (he : E ⊆ P) (l : Line) :
    lineCount (P \ E) l + lineCount E l = lineCount P l := (
  by
    let q := fun x : Point => x ∈ l.val
    have h : (P \ E).filter q = P.filter q \ E.filter q := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    exact (congrArg (fun s => s.card + (E.filter q).card) h).trans
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter q he))
)

theorem Sparse733.regular_sum {P E : Finset Point} {A : Finset Line}
    (hc : ∀ x ∈ P \ E, degreeTwo P x) (ha : ∀ l ∈ A, 3 ≤ lineCount P l) :
    ∑ l ∈ A, lineCount (P \ E) l ≤ 2 * P.card := (
  by
    let r := fun (l : Line) (x : Point) => x ∈ l.val
    change (∑ l ∈ A, (Finset.bipartiteAbove r (P \ E) l).card) ≤ _
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    calc
      _ ≤ ∑ _ ∈ P \ E, 2 := by
        apply Finset.sum_le_sum
        intro x hx
        apply hc x hx
        intro l hl
        obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hl
        exact ⟨ha l hm,hi⟩
      _ = 2 * (P \ E).card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
)

theorem Sparse733.divide_room {t n d : ℕ} (hd : 0 < d) (ht : d*t ≤ (d+1)*(2*n)) :
    t ≤ room n d := (
  by
    unfold room
    suffices t - 2*n ≤ 2*n/d by omega
    rw [Nat.le_div_iff_mul_le hd, Nat.sub_mul, mul_comm t, mul_comm (2*n)]
    rw [add_mul, one_mul] at ht
    omega
)

theorem Sparse733.save_partition {M : Multiset ℕ} {N : ℕ} (hm : ∀ j ∈ M, 3 ≤ j)
    (he : (M.map Nat.pred).sum ≤ N) : ∃ a : N.Partition, decode N a = M := (
  by
    let T := M.map Nat.pred
    have ht : ∀ j ∈ T, 2 ≤ j := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
      have := hm i hi
      rw [Nat.pred_eq_sub_one]
      omega
    let U := T + Multiset.replicate (N-T.sum) 1
    have hu : U.sum = N := by
      dsimp only [U]
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      exact Nat.add_sub_of_le he
    have hp : ∀ j ∈ U, 0 < j := by
      intro j hj
      rcases Multiset.mem_add.mp hj with h|h
      · exact lt_of_lt_of_le (by decide : 0 < 2) (ht j h)
      · rw [(Multiset.mem_replicate.mp h).2]; decide
    refine ⟨⟨U,fun {j} hj => hp j hj,hu⟩,?_⟩
    change (U.filter (2 ≤ ·)).map Nat.succ = M
    dsimp only [U]
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr ht]
    have hz : (Multiset.replicate (N-T.sum) 1).filter (2 ≤ ·) = 0 := by
      simp [Multiset.mem_replicate]
    rw [hz,add_zero]
    dsimp only [T]
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id M]
    apply Multiset.map_congr rfl
    intro j hj
    have := hm j hj
    simp only [Function.comp_apply, id_eq, Nat.pred_eq_sub_one]
    omega
)

theorem Sparse733.scale_le {d k q e m : ℕ} (hs : q ≤ (d+1)*k)
    (hb : k^3*m ≤ 2304*e^2 ∨ k*m ≤ 2304*e) :
    q^3*m ≤ factor d*e^2 ∨ q*m ≤ factor d*e := (
  by
    unfold factor
    rcases hb with h|h
    · left
      calc
        _ ≤ ((d+1)*k)^3*m := by gcongr
        _ = (d+1)^3*(k^3*m) := by ring
        _ ≤ (d+1)^3*(2304*e^2) := by gcongr
        _ = _ := by ring
    · right
      have hl : d+1 ≤ (d+1)^3 := by nlinarith [Nat.zero_le (d^3)]
      calc
        _ ≤ (d+1)*k*m := by gcongr
        _ = (d+1)*(k*m) := by ring
        _ ≤ (d+1)^3*(2304*e) := by gcongr
        _ = _ := by ring
)

theorem Sparse733.cap_alternative {e A m i : ℕ}
    (h : dyadicScale i ^ 3 * m ≤ A*e^2 ∨ dyadicScale i * m ≤ A*e) :
    m ≤ dyadicAnalyticCap A e i := (
  by
    let q := dyadicScale i
    have hq : 0 < q := by unfold q dyadicScale; positivity
    by_cases hs : q^2 ≤ e
    · rw [dyadicAnalyticCap_of_sq_le hs, Nat.le_div_iff_mul_le (by positivity), mul_comm]
      rcases h with h|h
      · exact h
      calc
        _ = q^2*(q*m) := by unfold q; ring
        _ ≤ e * (A*e) := Nat.mul_le_mul hs h
        _ = _ := by ring
    · rw [dyadicAnalyticCap_of_lt_sq (lt_of_not_ge hs), Nat.le_div_iff_mul_le hq, mul_comm]
      rcases h with h|h
      · apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
        calc
          _ = q^3*m := by unfold q; ring
          _ ≤ A * e^2 := h
          _ = e * (A*e) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (le_of_not_ge hs)
      · exact h
)

theorem Sparse733.cut_core {P : Finset Point} {L : Finset Line} (r : Line → Prop) :
    let R := L.filter (fun l => 3 ≤ lineCount P l)
    core (lineSizeSequence P L) = lineSizeMultiset P (R.filter r) +
      lineSizeMultiset P (R.filter (fun l => ¬r l)) := (
  by
    intro R
    rw [core, lineSizeSequence_toMultiset, lineSizeMultiset, Multiset.filter_map,
        lineSizeMultiset, lineSizeMultiset, ← Multiset.map_add, Finset.filter_val r R,
        Finset.filter_val (fun l => ¬r l) R, Multiset.filter_add_not]
    rfl
)

theorem Sparse733.room_upper {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (room n d : ℝ) ≤ (2+2/(d : ℝ))*n := (
  by
    have hm : (↑(2*n / d) : ℝ) * d ≤ 2 * n := by exact_mod_cast Nat.div_mul_le_self (2*n) d
    have ht := (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr hm
    unfold room
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,div_mul_eq_mul_div]
    gcongr
)

theorem Sparse733.small_error (D : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → D * Real.sqrt t < x := (
  by
    have h : Tendsto (fun t : ℝ => D * Real.sqrt t) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).const_mul D
    obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp (h.eventually (gt_mem_nhds hx))
    refine ⟨δ,hδ,fun t ht htδ => he (y := t) ?_⟩
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg ht]
)

theorem Sparse733.bad_set (n e : ℕ) :
    rare n e = {X | ∃ P : Finset Point, P.card = n ∧
      (P.filter (fun x => ¬degreeTwo P x)).card ≤ e ∧
      ∃ L : Finset Line, (∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) ∧ X = lineSizeSequence P L} := (
  by
    ext X
    constructor
    · rintro ⟨P,E,hp,_,hs,hc,h⟩
      refine ⟨P,hp,le_trans (Finset.card_le_card ?_) hs,h⟩
      intro x hx
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hx
      by_contra hh
      exact hd (hc x (Finset.mem_sdiff.mpr ⟨hm,hh⟩))
    · rintro ⟨P,hp,hs,h⟩
      refine ⟨P,_,hp,Finset.filter_subset _ _,hs,?_,h⟩
      intro x hx
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨hm,hh⟩)
)

theorem Sparse733.sqrt_fraction :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) / n) atTop (𝓝 0) := (
  by
    have ht := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ ht.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : (n.sqrt : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      rw [sq]
      exact_mod_cast Nat.sqrt_le n
    change _ ≤ (Real.sqrt n)⁻¹
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
)

theorem Sparse733.bin_size (n e d : ℕ) :
    (Nat.card (Bin n e d) : ℝ) ≤ Real.exp (dyadicAnalyticConstant (factor d) * Real.sqrt e) := (
  by
    have h : 1 ≤ factor d := by unfold factor; exact Nat.succ_le_of_lt (by positivity)
    refine le_trans ?_ (use_bucket_product (factor d) n.log2 e h)
    exact_mod_cast use_natCard_cappedDyadicMultisets_le n.log2 (caps e d n.log2)
)

theorem Sparse733.edge_tendsto :
    Tendsto edgeLimit atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := (
  by
    have h : Tendsto (fun d : ℕ => (2:ℝ) / d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := ((tendsto_const_nhds (x := (2:ℝ))).add h).sqrt
    rw [add_zero] at he
    rw [← use_evaluate]
    exact he.const_mul (Real.pi * Real.sqrt (2/3))
)

theorem Sparse733.often_large (h : ¬Tendsto rate atTop (𝓝 (2 * Real.pi / Real.sqrt 3))) :
    ∃ b : ℝ, 2 * Real.pi / Real.sqrt 3 < b ∧ ∃ᶠ n in atTop, b ≤ rate n := (
  by
    by_contra! hc
    apply h
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards [use_value.eventually (lt_mem_nhds ha)] with n hn
      have hp : 1 ≤ (g n : ℝ) := by exact_mod_cast (use_sandwich n).2.1
      have hle : (g n : ℝ) ≤ f n := by exact_mod_cast (use_sandwich n).2.2
      exact hn.trans_le (div_le_div_of_nonneg_right
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one hp) hle) (Real.sqrt_nonneg _))
    · intro b hb
      exact hc b hb
)

theorem Sparse733.zero_family (n : ℕ) : rare n 0 = boundedLists n := (
  by
    refine Set.Subset.antisymm ?_ (cover n 0).1
    rintro X ⟨P,E,hP,_,he,hc,h⟩
    have h0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨P,hP,by simpa [h0] using hc,h⟩
)

theorem Sparse733.full_family (n : ℕ) : rare n n = allLinesSequences n := (
  by
    refine Set.Subset.antisymm (cover n n).2 ?_
    rintro X ⟨P,hP,h⟩
    exact ⟨P,P,hP,Finset.Subset.refl _,hP.le,by simp,h⟩
)

theorem Sparse733.compare_counts (n e : ℕ) :
    (rare n e).Finite ∧ 1 ≤ countLists n e ∧ g n ≤ countLists n e ∧ countLists n e ≤ f n := (
  by
    obtain ⟨h1,h2⟩ := cover n e
    have hf := (use_finite_both n).1
    have hg := hf.subset h2
    have hr : g n ≤ countLists n e := Set.ncard_le_ncard h1 hg
    exact ⟨hg,(use_sandwich n).2.1.trans hr,hr,Set.ncard_le_ncard h2 hf⟩
)

theorem Sparse733.not_cheap {P E : Finset Point} {d : ℕ} {l : Line}
    (he : E ⊆ P) (h : ¬cheap P E d l) :
    2 ≤ lineCount E l ∧ lineCount P l ≤ (d+1)*lineCount E l := (
  by
    have hsum := cut_count he l
    unfold cheap at h
    have ht : d * (lineCount P l - 1) ≤ d * lineCount P l :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    constructor
    · by_contra! hb
      have hm : lineCount P l - 1 ≤ lineCount (P \ E) l := by omega
      exact h ((Nat.mul_le_mul_left d hm).trans (Nat.mul_le_mul_right _ (by omega)))
    · have heq := congrArg (d * ·) hsum
      simp only [mul_add] at heq
      rw [add_mul,one_mul] at h ⊢
      omega
)

theorem Sparse733.charge {P E : Finset Point} {A : Finset Line} {d : ℕ} (hd : 0 < d)
    (hc : ∀ x ∈ P \ E, degreeTwo P x) (ha : ∀ l ∈ A, 3 ≤ lineCount P l)
    (hk : ∀ l ∈ A, cheap P E d l) :
    ((lineSizeMultiset P A).map Nat.pred).sum ≤ room P.card d := (
  by
    apply divide_room hd
    rw [lineSizeMultiset, Multiset.map_map, Finset.sum_map_val, Finset.mul_sum]
    apply le_trans _ (Nat.mul_le_mul_left (d+1) (regular_sum hc ha))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l hl => hk l hl)
)

theorem Sparse733.scaled_rich {E : Finset Point} {R : Finset Line} {e d q : ℕ}
    (he : E.card ≤ e)
    (hr : ∀ l ∈ R, 2 ≤ lineCount E l ∧ q ≤ (d+1)*lineCount E l) :
    q^3*R.card ≤ factor d*e^2 ∨ q*R.card ≤ factor d*e := (
  by
    by_cases h : R.Nonempty
    · obtain ⟨l,hl,hmin⟩ := R.exists_min_image (lineCount E) h
      have ht := use_rich_lines E R (lineCount E l) (hr l hl).1 hmin
      apply scale_le (hr l hl).2
      rcases le_total ((lineCount E l)^2) E.card with h|h
      · exact Or.inl ((ht.1 h).trans (by gcongr))
      · exact Or.inr ((ht.2 h).trans (by gcongr))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
)

theorem Sparse733.money_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Real.log (PartitionGrowth.p (room n d)) / Real.sqrt n ≤
    Real.log (PartitionGrowth.p (room n d)) / Real.sqrt (room n d) *
      Real.sqrt (2 + 2 / (d : ℝ)) := (
  by
    have ht : 0 < room n d := by unfold room; positivity
    have hx : 0 ≤ Real.log (PartitionGrowth.p (room n d)) :=
      Real.log_nonneg (use_part_one_le _)
    have he := Real.sqrt_le_sqrt (room_upper hd n)
    rw [Real.sqrt_mul (by positivity)] at he
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left he hx
)

theorem Sparse733.proportion {n e : ℕ} {a b : ℝ} (hn : 0 < n)
    (ha : Real.log (countLists n e) / Real.sqrt n < a) (hb : b ≤ rate n) :
    (countLists n e : ℝ) / f n < Real.exp (-(b-a)*Real.sqrt n) := (
  by
    have h1 : 1 ≤ (countLists n e : ℝ) := by exact_mod_cast (compare_counts n e).2.1
    have h2 : (countLists n e : ℝ) ≤ f n := by exact_mod_cast (compare_counts n e).2.2.2
    have h3 : 0 < (f n : ℝ) := by linarith
    have h4 : 0 < (countLists n e : ℝ) := by linarith
    have hs : 0 < Real.sqrt (n:ℝ) := by positivity
    change b ≤ Real.log (f n) / Real.sqrt n at hb
    rw [div_lt_iff₀ hs] at ha
    rw [le_div_iff₀ hs] at hb
    rw [← Real.log_lt_iff_lt_exp (div_pos h4 h3), Real.log_div h4.ne' h3.ne']
    linarith
)

theorem Sparse733.uniform_lower (h : Tendsto rate atTop (𝓝 (2 * Real.pi / Real.sqrt 3)))
    {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ e : ℕ,
      Real.exp (-c * Real.sqrt n) < (countLists n e : ℝ) / f n := (
  by
    have ht := use_value.sub h
    rw [sub_self] at ht
    filter_upwards [ht.eventually (lt_mem_nhds (neg_lt_zero.mpr hc)),eventually_gt_atTop 0]
      with n hn hp
    intro e
    have hg : 1 ≤ (g n : ℝ) := by exact_mod_cast (use_sandwich n).2.1
    have hv : (g n : ℝ) ≤ countLists n e := by exact_mod_cast (compare_counts n e).2.2.1
    have hf : (g n : ℝ) ≤ f n := by exact_mod_cast (use_sandwich n).2.2
    have h1 : 0 < (g n : ℝ) := by linarith
    have h2 : 0 < (f n : ℝ) := by linarith
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hv h2.le)
    change -c < Real.log (g n) / Real.sqrt n - Real.log (f n) / Real.sqrt n at hn
    rw [← sub_div,lt_div_iff₀ (by positivity)] at hn
    rw [← Real.lt_log_iff_exp_lt (div_pos h1 h2),Real.log_div h1.ne' h2.ne']
    exact hn
)

theorem Sparse733.expensive_cap {P E : Finset Point} {B : Finset Line} {e d : ℕ}
    (he : E ⊆ P) (hs : E.card ≤ e) (hb : ∀ l ∈ B, ¬cheap P E d l) (i : ℕ) :
    (dyadicBucket i (lineSizeMultiset P B)).card ≤ dyadicAnalyticCap (factor d) e i := (
  by
    rw [← lineSizeSequence_toMultiset, use_bucket_card]
    apply cap_alternative
    apply scaled_rich hs
    intro l hl
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hl
    obtain ⟨h1,h2⟩ := not_cheap he (hb l hm)
    exact ⟨h1,hi.1.trans h2⟩
)

theorem Sparse733.money_eventually {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : edgeLimit d < a) :
    ∀ᶠ n : ℕ in atTop, Real.log (PartitionGrowth.p (room n d)) / Real.sqrt n < a := (
  by
    have ht : Tendsto (fun n => room n d) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => by exact le_trans (by simp only [id_eq]; omega : id n ≤ 2*n) (Nat.le_add_right _ _)) tendsto_id
    have hb := (use_part_log_limit.comp ht).mul_const (Real.sqrt (2 + 2 / (d : ℝ)))
    filter_upwards [hb.eventually (gt_mem_nhds ha),eventually_gt_atTop 0] with n hi hn
    exact (money_bound hn hd).trans_lt hi
)

theorem Sparse733.save_bins {P E : Finset Point} {B : Finset Line} {e d : ℕ}
    (he : E ⊆ P) (hs : E.card ≤ e) (ha : ∀ l ∈ B, 3 ≤ lineCount P l)
    (hb : ∀ l ∈ B, ¬cheap P E d l) :
    ∃ b : Bin P.card e d, b.val = lineSizeMultiset P B := (
  by
    have hX : LineCompatible P.card (lineSizeSequence P B) :=
      ⟨P,rfl,B,fun l hl => le_trans (by decide : 2 ≤ 3) (ha l hl),rfl⟩
    have h := use_profile_support hX
    rw [lineSizeSequence_toMultiset] at h
    exact ⟨⟨_,h,fun i => expensive_cap he hs hb i⟩, rfl⟩
)

theorem Sparse733.package {n e d : ℕ} {X : List ℕ} (hd : 0 < d) (hx : X ∈ rare n e) :
    ∃ w : (room n d).Partition × Bin n e d,
      core X = decode (room n d) w.1 + w.2.val := (
  by
    obtain ⟨P,E,rfl,he,hs,hc,L,_,rfl⟩ := hx
    let R := L.filter (fun l => 3 ≤ lineCount P l)
    let A := R.filter (cheap P E d)
    let B := R.filter (fun l => ¬cheap P E d l)
    have ha : ∀ l ∈ A, 3 ≤ lineCount P l :=
      fun _ hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    have hb : ∀ l ∈ B, 3 ≤ lineCount P l :=
      fun _ hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    have hp := charge hd hc ha (fun _ hl => (Finset.mem_filter.mp hl).2)
    have hm : ∀ j ∈ lineSizeMultiset P A, 3 ≤ j := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp hj
      exact ha l hl
    obtain ⟨a,ea⟩ := save_partition hm hp
    obtain ⟨b,eb⟩ := save_bins (d:=d) he hs hb (fun _ hl => (Finset.mem_filter.mp hl).2)
    refine ⟨(a,b),?_⟩
    dsimp only
    rw [ea,eb]
    exact cut_core (cheap P E d)
)

theorem Sparse733.card_codes {n e d : ℕ} (hd : 0 < d) :
    countLists n e ≤ Fintype.card (room n d).Partition * Nat.card (Bin n e d) := (
  by
    letI : Finite (Bin n e d) :=
      Finite.of_injective encodeCappedDyadicMultiset use_encodeCappedDyadicMultiset_injective
    choose w hw using fun X : rare n e => package hd X.property
    have hi : Function.Injective w := by
      intro X Y he
      apply Subtype.ext
      apply use_core_inj n ((cover n e).2 X.property) ((cover n e).2 Y.property)
      rw [hw X, hw Y, he]
    have h := Nat.card_le_card_of_injective w hi
    rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
    exact h
)

theorem Sparse733.finite_bound {n e d : ℕ} (hd : 0 < d) :
    (countLists n e : ℝ) ≤ PartitionGrowth.p (room n d) *
      Real.exp (dyadicAnalyticConstant (factor d) * Real.sqrt e) := (
  by
    apply le_trans _ (mul_le_mul_of_nonneg_left (bin_size n e d)
      (show 0 ≤ PartitionGrowth.p (room n d) by unfold PartitionGrowth.p; positivity))
    unfold PartitionGrowth.p
    exact_mod_cast card_codes hd
)

theorem Sparse733.rate_bound {n e d : ℕ} (hd : 0 < d) :
    Real.log (countLists n e) / Real.sqrt n ≤
    Real.log (PartitionGrowth.p (room n d)) / Real.sqrt n +
      dyadicAnalyticConstant (factor d) * Real.sqrt ((e : ℝ) / n) := (
  by
    have hpos : 1 ≤ (countLists n e : ℝ) := by exact_mod_cast (compare_counts n e).2.1
    have hp : 0 < PartitionGrowth.p (room n d) := lt_of_lt_of_le zero_lt_one (use_part_one_le _)
    have h := Real.log_le_log (by linarith : 0 < (countLists n e : ℝ)) (finite_bound hd)
    rw [Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    rw [Real.sqrt_div (by positivity), ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)
)

theorem Sparse733.uniform_upper {a : ℝ} (ha : 2 * Real.pi / Real.sqrt 3 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, (e : ℝ) < δ*n →
      Real.log (countLists n e) / Real.sqrt n < a := (
  by
    obtain ⟨d,h1,hd⟩ := ((edge_tendsto.eventually (gt_mem_nhds ha)).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨b,hb,hba⟩ := exists_between h1
    obtain ⟨δ,hδ,hx⟩ := small_error (dyadicAnalyticConstant (factor d)) (sub_pos.mpr hba)
    refine ⟨δ,hδ,?_⟩
    filter_upwards [money_eventually hd hb,eventually_gt_atTop 0] with n hn ht
    intro e he
    have hv := hx ((e:ℝ)/n) (by positivity) ((div_lt_iff₀ (by positivity)).mpr he)
    refine (rate_bound hd).trans_lt ?_
    linarith
)

theorem Sparse733.sparse_limit {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (sparseRate e) atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := (
  by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [use_value.eventually (lt_mem_nhds ha)] with n hn
      have h1 : 1 ≤ (g n : ℝ) := by exact_mod_cast (use_sandwich n).2.1
      have h2 : (g n : ℝ) ≤ countLists n (e n) := by exact_mod_cast (compare_counts n (e n)).2.2.1
      exact hn.trans_le (div_le_div_of_nonneg_right
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2) (Real.sqrt_nonneg _))
    · intro a ha
      obtain ⟨δ,hδ,h⟩ := uniform_upper ha
      filter_upwards [h,he.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with n hn hu ht
      exact hn (e n) ((div_lt_iff₀ (by positivity)).mp hu)
)

theorem Sparse733.floor_upper {a : ℝ} (ha : 2 * Real.pi / Real.sqrt 3 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      Real.log (countLists n ⌊δ*n⌋₊) / Real.sqrt n < a := (
  by
    obtain ⟨δ,hδ,h⟩ := uniform_upper ha
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with n hn ht
    exact hn _ ((Nat.floor_le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (by positivity : (0:ℝ) < n)))
)

theorem Sparse733.fixed_limit (e : ℕ) :
    Tendsto (fun n : ℕ => Real.log (countLists n e) / Real.sqrt n)
      atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := (
  by
    exact sparse_limit (e := fun _ => e) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
)

theorem Sparse733.criterion {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, allLinesSequences n ⊆ rare n (e n)) :
    Tendsto rate atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := (
  by
    refine (sparse_limit he).congr' ?_
    filter_upwards [hf] with n hn
    have hh := Set.Subset.antisymm (cover n (e n)).2 hn
    simp only [sparseRate,countLists,rate,hh]
)

theorem Sparse733.sqrt_limit :
    Tendsto (fun n : ℕ => Real.log (countLists n n.sqrt) / Real.sqrt n)
      atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := (
  by
    exact sparse_limit (e := Nat.sqrt) sqrt_fraction
)

theorem Sparse733.concentration {b : ℝ} (hb : 2 * Real.pi / Real.sqrt 3 < b) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, b ≤ rate n →
      (countLists n ⌊δ*n⌋₊ : ℝ) / f n < Real.exp (-c * Real.sqrt n) := (
  by
    obtain ⟨a,ha,hab⟩ := exists_between hb
    obtain ⟨δ,hδ,h⟩ := floor_upper ha
    refine ⟨δ,b-a,hδ,sub_pos.mpr hab,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with n hn ht
    exact proportion ht hn
)

theorem Sparse733.dichotomy :
    Tendsto rate atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) ∨
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      (countLists n ⌊δ*n⌋₊ : ℝ) / f n < Real.exp (-c * Real.sqrt n) := (
  by
    by_cases h : Tendsto rate atTop (𝓝 (2 * Real.pi / Real.sqrt 3))
    · exact Or.inl h
    obtain ⟨b,hb,hf⟩ := often_large h
    obtain ⟨δ,c,hδ,hc,hu⟩ := concentration hb
    exact Or.inr ⟨δ,c,hδ,hc,(hf.and_eventually hu).mono (fun _ hi => hi.2 hi.1)⟩
)

theorem Sparse733.alternative_iff :
    ¬Tendsto rate atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) ↔
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      (countLists n ⌊δ*n⌋₊ : ℝ) / f n < Real.exp (-c * Real.sqrt n) := (
  by
    constructor
    · exact fun h => dichotomy.resolve_left h
    · rintro ⟨δ,c,_,hc,hf⟩ h
      obtain ⟨n,hn,he⟩ := (hf.and_eventually (uniform_lower h hc)).exists
      exact hn.not_ge (he _).le
)
