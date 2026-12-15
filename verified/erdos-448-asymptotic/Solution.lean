import Reuse

open Filter Set Erdos448 OMA.Distribution OMA.Erdos448Bound Tail448
open scoped Topology Classical

theorem Tail448.freq_bounds (S : Set ℕ) : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (freq S) ∧
    (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (freq S) := (
  by
    constructor
    · refine isBoundedUnder_of_eventually_ge (a := (0:ℝ)) ?_
      exact Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ Set.partialDensity_le_one S univ n)
)

theorem Tail448.grid_continuation {s u p : ℝ} (hs : 0 < s) (hu : 0 < u) (hp : u < s*p)
    {F : ℝ → ℝ} (hF : Monotone F)
    (hg : ∀ᶠ k : ℕ in atTop, Real.exp (-u*k) ≤ F (Real.exp (-s*k))) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ p ≤ F x := (
  by
    let t := fun x : ℝ ↦ -Real.log x / s
    have ht : Tendsto t (𝓝[>] 0) atTop :=
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hs
    have hround := (tendsto_nat_ceil_atTop.comp ht).eventually hg
    have hslack := (ht.atTop_mul_const (sub_pos.mpr hp)).eventually_ge_atTop u
    filter_upwards [self_mem_nhdsWithin, ht.eventually_ge_atTop 0, hround, hslack]
      with x hx htx hgrid hmargin
    change 0 < x at hx
    let k := ⌈t x⌉₊
    have hb : t x * s = -Real.log x := div_mul_cancel₀ _ hs.ne'
    have hk : t x ≤ (k:ℝ) := Nat.le_ceil _
    have hkt : (k:ℝ) < t x + 1 := Nat.ceil_lt_add_one htx
    have ha : Real.exp (-s * k) ≤ x := (Real.le_log_iff_exp_le hx).mp (by
      linarith only [hb, mul_le_mul_of_nonneg_right hk hs.le])
    have he : Real.log x * p ≤ -u * k := by
      change u ≤ t x * (s*p-u) at hmargin
      linarith only [mul_lt_mul_of_pos_left hkt hu, hmargin, congrArg (fun z ↦ z*p) hb]
    rw [Real.rpow_def_of_pos hx]
    exact (Real.exp_le_exp.mpr he).trans (hgrid.trans (hF ha))
)

theorem Tail448.den_pos {n : ℕ} (hn : n ≠ 0) : 0 < (n.divisors.card : ℝ) := (
  by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
)

theorem Tail448.zero_error (N : ℕ) : freq {0} N ≤ 1 / N := (
  by
    simp only [freq,Set.partialDensity,Set.inter_univ,Set.univ_inter, Set.ncard_Iio_nat]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (Set.ncard_le_ncard (Set.inter_subset_left (s := ({0} : Set ℕ)) (t := Iio N))).trans_eq
      (Set.ncard_singleton _)
)

theorem Tail448.exponent_lower {F : ℝ → ℝ} (hf : ∀ x > 0, 0 < F x)
    (hu : ∀ h : ℝ, 0 < h → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x < 1 → F x ≤ C * x ^ (1-h))
    {a : ℝ} (ha : a < 1) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, a < Real.log (F x) / Real.log x := (
  by
    obtain ⟨b,hab,hb⟩ := exists_between ha
    obtain ⟨C,hC,hup⟩ := hu (1-b) (sub_pos.mpr hb)
    have he := Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-Real.log C / (b-a))
    filter_upwards [he, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x h hx hx1
    change 0 < x at hx
    change x < 1 at hx1
    have hs := (lt_div_iff₀ (sub_pos.mpr hab)).mp h
    have hlog := Real.log_le_log (hf x hx) (hup x hx hx1)
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at hlog
    apply (lt_div_iff_of_neg (Real.log_neg hx hx1)).mpr
    linarith only [hs,hlog]
)

theorem Tail448.two_stage {f g k : ℕ → ℝ} {η δ : ℝ}
    (ha : ∀ᶠ N in atTop, freq {n | η/2 < |f n - g n|} N ≤ δ/2)
    (hb : ∀ᶠ N in atTop, freq {n | η/2 < |g n - k n|} N ≤ δ/2) :
    ∀ᶠ N in atTop, freq {n | η < |f n - k n|} N ≤ δ := (
  by
    have h : {n | η < |f n - k n|} ⊆ {n | η/2 < |f n - g n|} ∪ {n | η/2 < |g n - k n|} := by
      intro n hn
      by_cases h₁ : η/2 < |f n - g n|
      · exact Or.inl h₁
      right
      by_contra h₂
      exact hn.not_ge ((abs_sub_le (f n) (g n) (k n)).trans
        ((add_le_add (not_lt.mp h₁) (not_lt.mp h₂)).trans_eq (add_halves η)))
    filter_upwards [ha,hb] with N h₁ h₂
    exact (freq_cover h N).trans ((add_le_add h₁ h₂).trans_eq (add_halves δ))
)

theorem Tail448.ratio_range (n : ℕ) : 0 ≤ ratio n ∧ ratio n ≤ 1 := (
  by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    exact div_le_one_of_le₀ (by exact_mod_cast tauPlus_le_tau n) (Nat.cast_nonneg _)
)

theorem Tail448.lower_order {S T : Set ℕ} (h : S ⊆ T) :
    S.lowerDensity ≤ T.lowerDensity := (
  by
    exact liminf_le_liminf (Eventually.of_forall (freq_mono h)) (freq_bounds S).1
      (freq_bounds T).2.isCoboundedUnder_ge
)

theorem Tail448.strict_weak (x : ℝ) : smallRatio x ⊆ {n | ratio n ≤ x} := (
  by
    intro n hn
    by_cases h : n = 0
    · simp [OMA.Erdos448Bound.smallRatio,h,tauPlus] at hn
    exact ((div_lt_iff₀ (den_pos h)).mpr hn).le
)

theorem Tail448.shift_count_le (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    freq S N ≤ (((Finset.range N).filter fun i ↦ i+1 ∈ S).card : ℝ) / N + 1/N := (
  by
    let B := (Finset.range N).filter fun i ↦ i + 1 ∈ S
    have h : S ⊆ {n | n ∈ S ∧ 0 < n} ∪ {0} := by
      intro n hn
      exact (Nat.eq_zero_or_pos n).elim Or.inr (fun hpos ↦ Or.inl ⟨hn,hpos⟩)
    have hs : {n | n ∈ S ∧ 0 < n} ∩ Iio N ⊆ (B.image Nat.succ : Finset ℕ) := by
      rintro (_|n) ⟨⟨hn,hp⟩,hlt⟩
      · omega
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_of_succ_lt hlt),hn⟩)
    refine (freq_cover h N).trans (add_le_add ?_ (zero_error N))
    simp only [freq,partialDensity,inter_univ,univ_inter,Set.ncard_Iio_nat]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (Set.ncard_le_ncard hs).trans
      ((Set.ncard_coe_finset _).le.trans Finset.card_image_le)
)

theorem Tail448.cdf_mono : Monotone cdf := (
  by
    exact lowerCDF_mono ratio
)

theorem Tail448.density_order (S : Set ℕ) : S.lowerDensity ≤ S.upperDensity := (
  by
    exact liminf_le_limsup (freq_bounds S).2 (freq_bounds S).1
)

theorem Tail448.weak_low (x : ℝ) : {n | ratio n ≤ x} ⊆ Miner448.low x ∪ {0} := (
  by
    intro n hn
    by_cases h : n = 0
    · exact Or.inr h
    exact Or.inl ⟨Nat.pos_of_ne_zero h, (div_le_iff₀ (den_pos h)).mp hn⟩
)

theorem Tail448.collision_freq {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ y : ℕ, ∀ᶠ N : ℕ in atTop, freq {n | η < |ratio n - splitAverage y n|} N ≤ δ := (
  by
    obtain ⟨J,hJ⟩ := (ref_all_collision_count hη (half_pos hδ)).exists
    refine ⟨scaleStart J,?_⟩
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_le_const
      (half_pos hδ), eventually_gt_atTop 0] with N hN hpos
    refine (shift_count_le _ N).trans ((add_le_add ?_ hN).trans_eq (add_halves δ))
    apply (div_le_iff₀ (Nat.cast_pos.mpr hpos : (0:ℝ) < N)).mpr
    rw [mul_comm]
    convert! hJ N using 1
)

theorem Tail448.cdf_neg {x : ℝ} (hx : x < 0) : cdf x = 0 := (
  by
    have he : {n | ratio n ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ hx.not_ge ((ratio_range n).1.trans hn)
    unfold cdf lowerCDF
    rw [he]
    exact Set.HasDensity.empty.liminf_eq
)

theorem Tail448.strict_mono : Monotone strictLower := (
  by
    intro a b h
    exact lower_order (S := smallRatio a) (T := smallRatio b)
      (fun n hn ↦ lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
)

theorem Tail448.density_sandwich (x : ℝ) :
    strictLower x ≤ strictUpper x ∧ strictUpper x ≤ weakUpper x ∧
    strictLower x ≤ cdf x ∧ cdf x ≤ weakUpper x := (
  by
    refine ⟨density_order _, ?_, lower_order (strict_weak x), density_order _⟩
    exact limsup_le_limsup (Eventually.of_forall (freq_mono (strict_weak x)))
      (freq_bounds _).1.isCoboundedUnder_le (freq_bounds _).2
)

theorem Tail448.weak_uniform (h : ℝ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → weakUpper x ≤ C * x ^ (1-h) := (
  by
    obtain ⟨C,hC,hb⟩ := ref_low_uniform h hh
    refine ⟨C,hC,fun x hx hx1 ↦ ?_⟩
    have ht : Tendsto (fun N : ℕ ↦ C * x ^ (1-h) + 1 / (N:ℝ)) atTop (𝓝 (C * x ^ (1-h))) := by
      simpa only [add_zero] using
        (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add (C * x ^ (1-h))
    have bound : ∀ N, freq {n | ratio n ≤ x} N ≤ C * x ^ (1-h) + 1 / N :=
      fun N ↦ (freq_cover (weak_low x) N).trans (add_le_add (hb x hx hx1 N) (zero_error N))
    exact (limsup_le_limsup (Eventually.of_forall bound)
      (freq_bounds _).1.isCoboundedUnder_le ht.isBoundedUnder_le).trans_eq ht.limsup_eq
)

theorem Tail448.shift_lower {x y : ℝ} (hxy : x < y) : cdf x ≤ strictLower y := (
  by
    have sub : {n | ratio n ≤ x} ⊆ {0} ∪ smallRatio y := by
      intro n hn
      by_cases h : n = 0
      · exact Or.inl h
      exact Or.inr ((div_lt_iff₀ (den_pos h)).mp (lt_of_le_of_lt hn hxy))
    have ht := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
    have hb := freq_bounds (smallRatio y)
    have he : freq {n | ratio n ≤ x} ≤ᶠ[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) + freq (smallRatio y) :=
      Eventually.of_forall fun N ↦ (freq_cover sub N).trans (add_le_add (zero_error N) le_rfl)
    have hl := liminf_add_le ht.isBoundedUnder_ge ht.isBoundedUnder_le hb.1 hb.2.isCoboundedUnder_ge
    rw [ht.limsup_eq,zero_add] at hl
    exact (liminf_le_liminf he (freq_bounds _).1
      (isCoboundedUnder_ge_add ht.isBoundedUnder_le hb.2.isCoboundedUnder_ge)).trans hl
)

theorem Tail448.ratio_approximable : Approximable ratio := (
  by
    intro η hη δ hδ
    obtain ⟨y,hc⟩ := collision_freq (half_pos hη) (half_pos hδ)
    refine ⟨fun n ↦ phaseMean (smoothPart y.primesLE n), fun t ↦ ⟨{n | phaseMean (smoothPart y.primesLE n) ≤ t}.lowerDensity,?_⟩,
      two_stage hc (ref_splitAverage_mixing y (half_pos hη) (half_pos hδ))⟩
    exact ref_smooth_level_density _ (fun _ hp ↦ (Nat.mem_primesLE.mp hp).2) phaseMean t
)

theorem Tail448.cdf_one {x : ℝ} (hx : 1 ≤ x) : cdf x = 1 := (
  by
    have he : {n | ratio n ≤ x} = univ :=
      Set.eq_univ_of_forall fun n ↦ (ratio_range n).2.trans hx
    unfold cdf lowerCDF
    rw [he]
    exact Set.HasDensity.univ.liminf_eq
)

theorem Tail448.lower_power {p : ℝ} (hp : 1 < p) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ p ≤ strictLower x := (
  by
    have hp0 := zero_lt_one.trans hp
    have hr : rate / p < rate := (div_lt_iff₀ hp0).mpr (lt_mul_of_one_lt_right rate_pos hp)
    obtain ⟨s,hlo,hhi⟩ := exists_between hr
    obtain ⟨u,hu,hgap⟩ := exists_between ((div_lt_iff₀ hp0).mp hlo)
    exact grid_continuation ((div_pos rate_pos hp0).trans hlo)
      (rate_pos.trans hu) hgap strict_mono (ref_grid_lower hhi hu)
)

theorem Tail448.cdf_at {z : ℝ} (hz : ContinuousAt cdf z) :
    {n | ratio n ≤ z}.HasDensity (cdf z) := (
  by
    exact ref_level_density ratio_approximable hz
)

theorem Tail448.cdf_zero : cdf 0 = 0 := (
  by
    obtain ⟨C,_,h⟩ := weak_uniform (1/2) (by norm_num)
    refine le_antisymm ((density_sandwich 0).2.2.2.trans ((h 0 le_rfl zero_le_one).trans ?_)) ?_
    · rw [Real.zero_rpow (show (1:ℝ)-1/2 ≠ 0 by norm_num) , mul_zero]
    · exact (cdf_neg (by norm_num : (-1:ℝ) < 0)).symm.le.trans (cdf_mono (by norm_num))
)

theorem Tail448.law_upper (h : ℝ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x < 1 → law x ≤ C * x ^ (1-h) := (
  by
    obtain ⟨C,hC,hu⟩ := weak_uniform h hh
    refine ⟨C,hC,fun x hx hx1 ↦ ?_⟩
    have ht : Tendsto (fun y : ℝ ↦ y) (𝓝[>] x) (𝓝 x) := nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (cdf_mono.tendsto_rightLim x)
      ((ht.rpow_const (p := 1-h) (Or.inl hx.ne')).const_mul C) ?_
    filter_upwards [Ioo_mem_nhdsGT hx1] with y hy
    exact (density_sandwich y).2.2.2.trans (hu y (hx.trans hy.1).le hy.2.le)
)

theorem Tail448.lower_positive {x : ℝ} (hx : 0 < x) : 0 < strictLower x := (
  by
    have hev := lower_power (by norm_num : (1:ℝ) < 2)
    have hor : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < x ∧ t^(2:ℝ) ≤ strictLower t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx), hev]
        with t ht htx hlo
      exact ⟨ht,htx,hlo⟩
    obtain ⟨t,ht,htx,hlo⟩ := hor.exists
    exact (Real.rpow_pos_of_pos ht (2:ℝ)).trans_le (hlo.trans (strict_mono htx.le))
)

theorem Tail448.exponent_upper {F : ℝ → ℝ} (lo : ∀ x, strictLower x ≤ F x)
    {b : ℝ} (hb : 1 < b) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, Real.log (F x) / Real.log x < b := (
  by
    obtain ⟨p,hp,hpb⟩ := exists_between hb
    filter_upwards [lower_power hp, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x h hx hx1
    change 0 < x at hx
    change x < 1 at hx1
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx p) (h.trans (lo x))
    rw [Real.log_rpow hx] at hlog
    exact lt_of_le_of_lt ((div_le_iff_of_neg (Real.log_neg hx hx1)).mpr hlog) hpb
)

theorem Tail448.hall_tenenbaum_distribution :
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ z : ℝ, ContinuousAt F z →
        {n : ℕ | (tauPlus n : ℝ) / (n.divisors.card : ℝ) ≤ z}.HasDensity (F z) := (
  by
    refine ⟨cdf,cdf_mono,?_,?_,fun _ hz ↦ cdf_at hz⟩
    · exact tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun _ hx ↦ (cdf_neg hx).symm)
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hx ↦ (cdf_one hx).symm)
)

theorem Tail448.exceptional_countable :
    {z : ℝ | ¬ ∃ d : ℝ, {n | ratio n ≤ z}.HasDensity d}.Countable := (
  by
    exact cdf_mono.countable_not_continuousAt.mono
      (fun z hz hc ↦ hz ⟨cdf z,cdf_at hc⟩)
)

theorem Tail448.weak_law (x : ℝ) : weakUpper x ≤ law x := (
  by
    refine ge_of_tendsto (cdf_mono.tendsto_rightLim x) ?_
    filter_upwards [self_mem_nhdsWithin] with y hxy
    obtain ⟨z,hz,hxz,hzy⟩ :=
      (cdf_mono.countable_not_continuousAt.dense_compl ℝ).exists_between (show x < y from hxy)
    have hc : ContinuousAt cdf z := not_not.mp hz
    have hsub : {n | ratio n ≤ x} ⊆ {n | ratio n ≤ z} := fun _ hn ↦ le_trans hn hxz.le
    refine le_trans ?_ (cdf_mono hzy.le)
    exact (limsup_le_limsup (Eventually.of_forall (freq_mono hsub))
      (freq_bounds _).1.isCoboundedUnder_le (freq_bounds _).2).trans_eq (cdf_at hc).limsup_eq
)

theorem Tail448.law_at_cont {z : ℝ} (hz : ContinuousAt law z) :
    ContinuousAt cdf z ∧ law z = cdf z := (
  by
    have he := law.mono.continuousAt_iff_leftLim_eq_rightLim.mp hz
    rw [law.rightLim_eq] at he
    have hc : ContinuousAt cdf z := cdf_mono.continuousAt_iff_leftLim_eq_rightLim.mpr
      ((leftLim_rightLim (cdf_mono.tendsto_leftLim z)).symm.trans he)
    exact ⟨hc, cdf_mono.continuousWithinAt_Ioi_iff_rightLim_eq.mp hc.continuousWithinAt⟩
)

theorem Tail448.cdf_cont_zero : ContinuousAt cdf 0 := (
  by
    obtain ⟨C,hC,h⟩ := weak_uniform (1/2) (by norm_num)
    have hzero : Tendsto (fun x : ℝ ↦ C * |x| ^ ((1:ℝ)-1/2)) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow (show (1:ℝ)-1/2 ≠ 0 by norm_num), mul_zero, abs_zero] using
        ((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).abs.rpow_const
          (Or.inr (by norm_num : (0:ℝ) ≤ 1-1/2))).const_mul C
    change Tendsto cdf (𝓝 0) (𝓝 (cdf 0))
    rw [cdf_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hzero ?_ ?_
    · exact Eventually.of_forall fun x ↦ by
        by_cases hx : x < 0
        · exact (cdf_neg hx).ge
        exact cdf_zero.symm.le.trans (cdf_mono (not_lt.mp hx))
    · filter_upwards [ge_mem_nhds zero_lt_one] with x hx
      by_cases hn : x < 0
      · rw [cdf_neg hn]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg x) _)
      rw [abs_of_nonneg (not_lt.mp hn)]
      exact (density_sandwich x).2.2.2.trans (h x (not_lt.mp hn) hx)
)

theorem Tail448.cdf_positive {x : ℝ} (hx : 0 < x) : 0 < cdf x := (
  by
    exact (lower_positive hx).trans_le (density_sandwich x).2.2.1
)

theorem Tail448.exponent {F : ℝ → ℝ} (lo : ∀ x, strictLower x ≤ F x)
    (hi : ∀ x, F x ≤ weakUpper x) :
    Tendsto (fun x : ℝ ↦ Real.log (F x) / Real.log x) (𝓝[>] 0) (𝓝 1) := (
  by
    have hf : ∀ x > 0, 0 < F x := fun x hx ↦ (lower_positive hx).trans_le (lo x)
    refine tendsto_order.mpr ⟨fun _ ha ↦ exponent_lower hf ?_ ha, fun _ hb ↦ exponent_upper lo hb⟩
    intro h hh
    obtain ⟨C,hC,hu⟩ := weak_uniform h hh
    exact ⟨C,hC,fun x hx hx1 ↦ (hi x).trans (hu x hx.le hx1.le)⟩
)

theorem Tail448.law_bracket (x : ℝ) :
    Function.leftLim law x ≤ strictLower x ∧ strictLower x ≤ strictUpper x ∧
    strictUpper x ≤ weakUpper x ∧ weakUpper x ≤ law x := (
  by
    refine ⟨?_,(density_sandwich x).1,(density_sandwich x).2.1,weak_law x⟩
    change Function.leftLim (Function.rightLim cdf) x ≤ strictLower x
    rw [leftLim_rightLim (cdf_mono.tendsto_leftLim x)]
    refine le_of_tendsto (cdf_mono.tendsto_leftLim x) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact shift_lower hy
)

theorem Tail448.law_density {z : ℝ} (hz : ContinuousAt law z) :
    {n | ratio n ≤ z}.HasDensity (law z) := (
  by
    rw [(law_at_cont hz).2]
    exact cdf_at (law_at_cont hz).1
)

theorem Tail448.law_zero : law 0 = 0 ∧ ContinuousAt law 0 := (
  by
    have h : law 0 = cdf 0 := cdf_mono.continuousWithinAt_Ioi_iff_rightLim_eq.mp
      cdf_cont_zero.continuousWithinAt
    refine ⟨h.trans cdf_zero, law.mono.continuousAt_iff_leftLim_eq_rightLim.mpr ?_⟩
    rw [law.rightLim_eq,h]
    exact (leftLim_rightLim (cdf_mono.tendsto_leftLim 0)).trans
      (cdf_mono.continuousWithinAt_Iio_iff_leftLim_eq.mp cdf_cont_zero.continuousWithinAt)
)

theorem Tail448.law_exponent :
    Tendsto (fun ε : ℝ ↦ Real.log (law ε) / Real.log ε) (𝓝[>] 0) (𝓝 1) := (
  by
    have lo : ∀ x, strictLower x ≤ law x :=
      fun x ↦ (density_sandwich x).1.trans ((density_sandwich x).2.1.trans (weak_law x))
    have hp : ∀ x > 0, 0 < law x :=
      fun x hx ↦ (cdf_positive hx).trans_le (cdf_mono.le_rightLim le_rfl)
    exact tendsto_order.mpr ⟨fun _ ha ↦ exponent_lower hp law_upper ha,
      fun _ hb ↦ exponent_upper lo hb⟩
)

theorem Tail448.sharp_law :
    (fun x : ℝ ↦ law x) =O[𝓝[>] 0] (fun x : ℝ ↦ x * Real.log (2/x)) := (
  by
    obtain ⟨K,hK,hu⟩ := ref_strict_uniform
    apply Asymptotics.IsBigO.of_bound K
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1/2 := hx.2
    have hpos : 0 ≤ law x := (cdf_positive hx0).le.trans (cdf_mono.le_rightLim le_rfl)
    rw [Real.norm_eq_abs,abs_of_nonneg hpos,Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hK.le)
    have ht : Tendsto (fun y : ℝ ↦ y) (𝓝[>] x) (𝓝 x) := nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (cdf_mono.tendsto_rightLim x)
      ((ht.mul (((tendsto_const_nhds (x := (2:ℝ))).div ht hx0.ne').log
        (by positivity))).const_mul K) ?_
    filter_upwards [Ioo_mem_nhdsGT hx1] with y hy
    change cdf y ≤ K * (y * Real.log (2/y))
    have hcont : ContinuousAt (fun t : ℝ ↦ K * (t * Real.log (2/t))) y := by
      have h : 0 < y := hx0.trans hy.1
      fun_prop (disch := positivity)
    refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi y) hcont.tendsto) ?_
    filter_upwards [Ioo_mem_nhdsGT hy.2] with z hz
    refine (shift_lower hz.1).trans ((density_sandwich z).1.trans ?_)
    exact limsup_le_of_le (freq_bounds (smallRatio z)).1.isCoboundedUnder_le
      (Eventually.of_forall (hu z ((hx0.trans hy.1).trans hz.1) hz.2.le))
)

theorem Tail448.erdos_tenenbaum :
    Tendsto (fun ε : ℝ ↦ Real.log ({n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}.upperDensity)
      / Real.log ε) (𝓝[>] 0) (𝓝 1) := (
  by
    exact exponent (F := strictUpper) (fun x ↦ (density_sandwich x).1)
      (fun x ↦ (density_sandwich x).2.1)
)

theorem Tail448.strict_lower_exponent :
    Tendsto (fun ε : ℝ ↦ Real.log (strictLower ε) / Real.log ε) (𝓝[>] 0) (𝓝 1) := (
  by
    exact exponent (F := strictLower) (fun _ ↦ le_rfl)
      (fun x ↦ (density_sandwich x).1.trans (density_sandwich x).2.1)
)

theorem Tail448.weak_upper_exponent :
    Tendsto (fun ε : ℝ ↦ Real.log (weakUpper ε) / Real.log ε) (𝓝[>] 0) (𝓝 1) := (
  by
    exact exponent (F := weakUpper)
      (fun x ↦ (density_sandwich x).1.trans (density_sandwich x).2.1) (fun _ ↦ le_rfl)
)

theorem Tail448.cdf_exponent :
    Tendsto (fun ε : ℝ ↦ Real.log (cdf ε) / Real.log ε) (𝓝[>] 0) (𝓝 1) := (
  by
    exact exponent (F := cdf) (fun x ↦ (density_sandwich x).2.2.1)
      (fun x ↦ (density_sandwich x).2.2.2)
)

theorem Tail448.law_strict {z : ℝ} (hz : ContinuousAt law z) :
    (smallRatio z).HasDensity (law z) := (
  by
    have h := law_bracket z
    have he := law.mono.continuousWithinAt_Iio_iff_leftLim_eq.mp hz.continuousWithinAt
    have hl : law z ≤ strictLower z := he.symm.le.trans h.1
    have hu : strictUpper z ≤ law z := h.2.2.1.trans h.2.2.2
    exact tendsto_order.mpr ⟨fun _ ha ↦ eventually_lt_of_lt_liminf (ha.trans_le hl) (freq_bounds _).1,
      fun _ hb ↦ eventually_lt_of_limsup_lt (hu.trans_lt hb) (freq_bounds _).2⟩
)

theorem Tail448.order_dense (F G : StieltjesFunction ℝ)
    (h : ∀ z : ℝ, ContinuousAt F z → ContinuousAt G z → F z = G z) (x : ℝ) :
    F x ≤ G x := (
  by
    have hd := (F.mono.countable_not_continuousAt.union
      G.mono.countable_not_continuousAt).dense_compl ℝ
    have ht := G.mono.tendsto_rightLim x
    rw [G.rightLim_eq] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z,hz,hxz,hzy⟩ := hd.exists_between (show x < y from hy)
    have hF : ContinuousAt F z := Classical.byContradiction fun hc ↦ hz (Or.inl hc)
    have hG : ContinuousAt G z := Classical.byContradiction fun hc ↦ hz (Or.inr hc)
    exact (F.mono hxz.le).trans ((h z hF hG).le.trans (G.mono hzy.le))
)

theorem Tail448.law_ends : Tendsto law atBot (𝓝 0) ∧ Tendsto law atTop (𝓝 1) := (
  by
    constructor
    · refine tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
      exact le_antisymm ((cdf_neg hx).symm.le.trans (cdf_mono.le_rightLim le_rfl))
        ((law.mono hx.le).trans law_zero.1.le)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun x hx ↦ ?_)
      refine le_antisymm ((cdf_one hx).symm.le.trans (cdf_mono.le_rightLim le_rfl)) ?_
      exact (cdf_mono.rightLim_le (lt_add_one x)).trans (cdf_one (hx.trans (lt_add_one x).le)).le
)

theorem Tail448.interval_exponent :
    Tendsto (fun ε : ℝ ↦ Real.log (Stage4.strictEvent ε).upperDensity / Real.log ε)
      (𝓝[>] 0) (𝓝 1) := (
  by
    simp_rw [ref_event_eq]
    exact erdos_tenenbaum
)

theorem Tail448.common_density :
    ∃ E : Set ℝ, E.Countable ∧ ∀ z : ℝ, z ∉ E → ∃ d : ℝ,
      (smallRatio z).HasDensity d ∧ {n | ratio n ≤ z}.HasDensity d := (
  by
    refine ⟨_,law.mono.countable_not_continuousAt,fun z hz ↦ ?_⟩
    have hc : ContinuousAt law z := not_not.mp hz
    exact ⟨law z,law_strict hc,law_density hc⟩
)

theorem Tail448.identify (μ : MeasureTheory.Measure ℝ)
    (hμ : ∀ z : ℝ, ContinuousAt (ProbabilityTheory.cdf μ) z →
      {n | ratio n ≤ z}.HasDensity (ProbabilityTheory.cdf μ z)) :
    ProbabilityTheory.cdf μ = law := (
  by
    have h : ∀ z : ℝ, ContinuousAt (ProbabilityTheory.cdf μ) z → ContinuousAt law z →
        ProbabilityTheory.cdf μ z = law z :=
      fun z h₁ h₂ ↦ tendsto_nhds_unique (hμ z h₁) (law_density h₂)
    exact StieltjesFunction.ext fun x ↦ le_antisymm (order_dense _ _ h x)
      (order_dense _ _ (fun z h₂ h₁ ↦ (h z h₁ h₂).symm) x)
)

theorem Tail448.probability_limit :
    ∃ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ ∧
      μ (Ioc 0 1) = 1 ∧ ContinuousAt (ProbabilityTheory.cdf μ) 0 ∧
      (∀ x : ℝ, 0 < x → 0 < ProbabilityTheory.cdf μ x) ∧
      (∀ z : ℝ, ContinuousAt (ProbabilityTheory.cdf μ) z →
        {n | ratio n ≤ z}.HasDensity (ProbabilityTheory.cdf μ z)) ∧
      Tendsto (fun ε : ℝ ↦ Real.log (ProbabilityTheory.cdf μ ε) / Real.log ε)
        (𝓝[>] 0) (𝓝 1) := (
  by
    refine ⟨law.measure,law.isProbabilityMeasure law_ends.1 law_ends.2,?_⟩
    rw [ProbabilityTheory.cdf_measure_stieltjesFunction law law_ends.1 law_ends.2]
    refine ⟨?_,law_zero.2, fun x hx ↦ (cdf_positive hx).trans_le (cdf_mono.le_rightLim le_rfl),
      fun _ hz ↦ law_density hz, law_exponent⟩
    have h : law 1 = 1 := le_antisymm
      ((cdf_mono.rightLim_le (by norm_num : (1:ℝ) < 2)).trans (cdf_one (by norm_num)).le)
      ((cdf_one le_rfl).symm.le.trans (cdf_mono.le_rightLim le_rfl))
    rw [law.measure_Ioc,law_zero.1,h,sub_zero,ENNReal.ofReal_one]
)

theorem Tail448.all_law_bounds (μ : MeasureTheory.Measure ℝ)
    (_hμ : MeasureTheory.IsProbabilityMeasure μ)
    (h : ∀ z : ℝ, ContinuousAt (ProbabilityTheory.cdf μ) z →
      {n | ratio n ≤ z}.HasDensity (ProbabilityTheory.cdf μ z)) :
    (fun x : ℝ ↦ ProbabilityTheory.cdf μ x) =O[𝓝[>] 0] (fun x : ℝ ↦ x * Real.log (2/x)) ∧
    (∀ z : ℝ, ContinuousAt (ProbabilityTheory.cdf μ) z →
        (smallRatio z).HasDensity (ProbabilityTheory.cdf μ z)) ∧
    Tendsto (fun ε : ℝ ↦ Real.log (ProbabilityTheory.cdf μ ε) / Real.log ε)
        (𝓝[>] 0) (𝓝 1) := (
  by
    rw [identify μ h]
    exact ⟨sharp_law,fun _ hz ↦ law_strict hz,law_exponent⟩
)

theorem Tail448.unique_distribution :
    ∃! μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ z : ℝ, ContinuousAt (ProbabilityTheory.cdf μ) z →
        {n | ratio n ≤ z}.HasDensity (ProbabilityTheory.cdf μ z) := (
  by
    obtain ⟨μ,hμ,_,_,_,h,_⟩ := probability_limit
    refine ⟨μ,⟨hμ,h⟩,?_⟩
    rintro ν ⟨hν,h'⟩
    exact ν.eq_of_cdf μ ((identify ν h').trans (identify μ h).symm)
)
