import Reuse

open Erdos745 Miner745 Filter
open scoped Topology BigOperators Classical

theorem Miner745.reverse_tail {n : ℕ} {P Q : SimpleGraph (Fin n) → Prop} {a : ℝ}
    (h : criticalProbability n P ≤ a) (incl : ∀ G, ¬ P G → Q G) :
    1 - a ≤ criticalProbability n Q := (
  by
    have hm := criticalProbability_mono (P := fun G ↦ ¬ P G) incl
    rw [← probability_one, probability_not, probability_one] at hm
    exact (sub_le_sub_left h 1).trans hm
)

theorem Miner745.whp_from_two {lam : ℝ}
    (P Q R : (n : ℕ) → SimpleGraph (Fin n) → Prop)
    (hP : WithHighProbabilityAt lam P) (hQ : WithHighProbabilityAt lam Q)
    (h : ∀ᶠ n in atTop, ∀ G, P n G → Q n G → R n G) :
    WithHighProbabilityAt lam R := (
  by
    unfold WithHighProbabilityAt at *
    have base := (hP.add hQ).sub (tendsto_const_nhds (x := (1:ℝ)))
    norm_num at base
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' base tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ probability_le_one _ _ _)
    filter_upwards [h] with n hn
    exact (probability_inter_ge lam n (P n) (Q n)).trans
      (probability_mono fun G hG ↦ hn G hG.1 hG.2)
)

theorem Miner745.lowK_ge_one : 1 ≤ lowK := (
  by
    exact le_max_left _ _
)

theorem Miner745.finite_upper_tail {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 1 ≤ C) :
    criticalProbability n (fun G ↦ C * criticalScale n ≤ secondOrder n G) ≤ highK / C := (
  by
    let x := C * criticalScale n
    let y := Real.sqrt (criticalScale n)
    have hn' : 0 < n := by omega
    have hx : 0 < x := mul_pos (zero_lt_one.trans_le hC) (criticalScale_pos hn')
    have hk : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
    rw [← probability_one]
    have tail := ref_critical_secondLargest_tail hn hk ⌊y⌋₊
    refine le_trans (probability_mono ?_) (tail.trans ?_)
    · intro G h
      exact Nat.ceil_le.mpr h
    · exact ref_critical_tail_scale_bound hn' hC (Nat.le_ceil x)
        (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.lt_floor_add_one y).le
)

theorem Miner745.away_lower {lam B : ℝ} (hp : 0 < lam) (hne : lam ≠ 1)
    (hb : 0 < B) (hb' : B < logarithmicConstant lam) :
    WithHighProbabilityAt lam (fun n G ↦ B * Real.log n ≤ secondOrder n G) := (
  by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (ref_tendsto_secondLargest_lt_logarithmicOrder hp hne hb hb')
    rw [sub_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds _
      (fun n ↦ probability_le_one _ _ _)
    intro n
    dsimp only
    rw [← probability_not]
    apply probability_mono
    intro G hG
    exact (logarithmicOrder_ge B n).trans (Nat.cast_le.mpr (le_of_not_gt hG))
)

theorem Miner745.away_upper {lam A : ℝ} (hp : 0 < lam) (hne : lam ≠ 1)
    (ha : logarithmicConstant lam < A) :
    WithHighProbabilityAt lam (fun n G ↦ secondOrder n G ≤ A * Real.log n) := (
  by
    refine ref_logarithmic_upper_of_macroscopic_uniqueness_of_ne_one hp hne ?_ ha
    rcases lt_or_gt_of_ne hne with h | h
    · exact ref_subcritical_macroscopic_uniqueness hp.le h
    · exact ref_supercritical_macroscopic_uniqueness h
)

theorem Miner745.mean_to_tail {n m : ℕ} (hn : 64 ≤ n) (hm : 2 ≤ m)
    {z : ℝ} (hz : 0 < z) (hsmall : lowK * z < 1)
    (hmz : (m : ℝ) ≤ z * criticalScale n) :
    probability 1 n (fun G ↦ secondLargestComponentOrder G < m) ≤ lowK * z := (
  by
    have hg : 0 < treeGain := by unfold treeGain; positivity
    have hz1 : z ≤ 1 := by
      exact (one_mul z).symm.le.trans ((mul_le_mul_of_nonneg_right lowK_ge_one hz.le).trans hsmall.le)
    have hcharge : 4 / (treeGain / z) ≤ lowK * z := by
      rw [div_div_eq_mul_div, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le
    have hbig : 4 < treeGain / z := (div_lt_one (by positivity)).mp (hcharge.trans_lt hsmall)
    let I := Finset.Icc m (2 * m)
    have hμ : treeGain / z ≤ ∑ j ∈ I, treeMean 1 n j := by
      rw [treeGain, div_div]
      exact ref_critical_window_mean_scaled hn hm hz hz1 hmz
    have h2 : 2 ≤ ∑ j ∈ I, treeMean 1 n j := (by norm_num : (2:ℝ) ≤ 4).trans (hbig.le.trans hμ)
    apply (ref_critical_secondLargest_lt_le (by omega : 2 ≤ n) (by omega : 0 < m) I
      (fun j hj ↦ (Finset.mem_Icc.mp hj).1) (by linarith)).trans
    exact (ref_second_moment_ratio_le h2).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hμ).trans hcharge)
)

theorem Miner745.large_threshold {b : ℕ → ℝ}
    (h : Tendsto (fun n ↦ b n / criticalScale n) atTop atTop) :
    Tendsto (fun n ↦ criticalProbability n (fun G ↦ b n ≤ secondOrder n G)) atTop (𝓝 0) := (
  by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.const_div_atTop highK)
      (Eventually.of_forall fun n ↦ criticalProbability_nonneg _ _)
    filter_upwards [eventually_ge_atTop (2 : ℕ), h.eventually_ge_atTop 1] with n hn hc
    have t := finite_upper_tail hn hc
    simpa only [div_mul_cancel₀ _ (criticalScale_pos (show 0 < n by omega)).ne'] using t
)

theorem Miner745.supercritical (lam : ℝ) (hlam : 1 < lam) (A : ℝ)
    (hA : 1 / (lam - 1 - Real.log lam) < A) :
    Tendsto (fun n : ℕ ↦ probability lam n (fun G ↦
      (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) atTop (𝓝 1) := (
  by
    apply away_upper (zero_lt_one.trans hlam) (ne_of_gt hlam)
    simpa only [logarithmicConstant, logarithmicDecay, one_div] using hA
)

theorem Miner745.noncritical (lam : ℝ) (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ probability lam n (fun G ↦
      |(secondLargestComponentOrder G : ℝ) / Real.log n -
        1 / (lam - 1 - Real.log lam)| < ε)) atTop (𝓝 1) := (
  by
    intro ε he
    simp only [one_div]
    let a := logarithmicConstant lam
    let d := min (a / 2) (ε / 2)
    have ha : 0 < a := logarithmicConstant_pos_of_ne_one hlam hne
    have hd : 0 < d := lt_min (half_pos ha) (half_pos he)
    have ha' : d < a := (min_le_left _ _).trans_lt (half_lt_self ha)
    have he' : d < ε := (min_le_right _ _).trans_lt (half_lt_self he)
    refine whp_from_two _ _ _ (away_lower hlam hne (sub_pos.mpr ha') (sub_lt_self a hd))
      (away_upper hlam hne (lt_add_of_pos_right a hd)) ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    intro G lo hi
    have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    have l := (le_div_iff₀ hlog).mpr lo
    have u := (div_le_iff₀ hlog).mpr hi
    change |secondOrder n G / Real.log n - a| < ε
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
)

theorem Miner745.finite_lower_tail {n : ℕ} (hn : 64 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    criticalProbability n (fun G ↦ secondOrder n G ≤ x) ≤ lowK * ((x + 2) / criticalScale n) := (
  by
    let z := (x + 2) / criticalScale n
    by_cases hs : lowK * z < 1
    · have hp := criticalScale_pos (show 0 < n by omega)
      have hz : 0 < z := div_pos (by linarith) hp
      have hm : ((⌊x⌋₊ + 2 : ℕ) : ℝ) ≤ z * criticalScale n := by
        dsimp [z]
        rw [div_mul_cancel₀ _ hp.ne']
        push_cast
        exact add_le_add_left (Nat.floor_le hx) _
      rw [← probability_one]
      refine le_trans (probability_mono ?_) (mean_to_tail hn (by omega) hz hs hm)
      intro G h
      have hlt := lt_of_le_of_lt h (Nat.lt_floor_add_one x)
      unfold secondOrder at hlt
      have h' : secondLargestComponentOrder G < ⌊x⌋₊ + 1 := by exact_mod_cast hlt
      omega
    · exact (criticalProbability_le_one _ _).trans (le_of_not_gt hs)
)

theorem Miner745.below_constant (lam A : ℝ) (hp : 0 < lam) (hne : lam ≠ 1)
    (hA : A < 1 / (lam - 1 - Real.log lam)) :
    Tendsto (fun n ↦ probability lam n (fun G ↦ secondOrder n G ≤ A * Real.log n))
      atTop (𝓝 0) := (
  by
    let a := 1 / (lam - 1 - Real.log lam)
    have lim := (tendsto_const_nhds (x := (1:ℝ))).sub (noncritical lam hp hne _ (sub_pos.mpr hA))
    rw [sub_self] at lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun n ↦ probability_nonneg _ _ _)
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    rw [← probability_not]
    apply probability_mono
    intro G h hc
    have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    have bound := (div_le_iff₀ hlog).mpr h
    change |secondOrder n G / Real.log n - a| < a - A at hc
    linarith only [(abs_lt.mp hc).1, bound]
)

theorem Miner745.small_threshold {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (h : Tendsto (fun n ↦ b n / criticalScale n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ criticalProbability n (fun G ↦ secondOrder n G ≤ b n)) atTop (𝓝 0) := (
  by
    have bound := (h.add (criticalScale_tendsto.const_div_atTop 2)).const_mul lowK
    simp only [← add_div, add_zero, mul_zero] at bound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
      (Eventually.of_forall fun n ↦ criticalProbability_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop (64 : ℕ), hb] with n hn hbn
    exact finite_lower_tail hn hbn
)

theorem Miner745.finite_interval {n : ℕ} (hn : 64 ≤ n) {a C : ℝ}
    (ha : 0 ≤ a) (hC : 1 ≤ C) :
    1 - (lowK * ((a + 2) / criticalScale n) + highK / C) ≤
      criticalProbability n (fun G ↦ a < secondOrder n G ∧ secondOrder n G < C * criticalScale n) := (
  by
    have hlo := reverse_tail (finite_lower_tail hn ha) (fun _ h ↦ lt_of_not_ge h)
    have hup := reverse_tail (finite_upper_tail (by omega : 2 ≤ n) hC) (fun _ h ↦ lt_of_not_ge h)
    refine le_trans ?_ (criticalProbability_inter_ge n
      (fun G ↦ a < secondOrder n G) (fun G ↦ secondOrder n G < C * criticalScale n))
    linarith
)

theorem Miner745.no_log_bound (A : ℝ) :
    Tendsto (fun n ↦ criticalProbability n (fun G ↦ secondOrder n G ≤ A * Real.log n))
      atTop (𝓝 0) := (
  by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log n / criticalScale n) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    have hlimit : Tendsto (fun n : ℕ ↦ |A| * Real.log n / criticalScale n) atTop (𝓝 0) := by
      simpa only [mul_div_assoc, mul_zero] using hlog.const_mul |A|
    have hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n := by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      exact Real.log_nonneg (by exact_mod_cast hn)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (small_threshold (b := fun n ↦ |A| * Real.log n)
        (hpos.mono fun n hn ↦ mul_nonneg (abs_nonneg _) hn) hlimit)
      (Eventually.of_forall fun n ↦ criticalProbability_nonneg _ _)
    filter_upwards [hpos] with n hn
    exact criticalProbability_mono fun G hG ↦ hG.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn)
)

theorem Miner745.effective_interval {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (hn : 64 ≤ n) (hcut : 6 * lowK / ε ≤ criticalScale n) :
    1 - ε ≤ criticalProbability n (fun G ↦
      min 1 (ε / (3 * lowK)) * criticalScale n < secondOrder n G ∧
      secondOrder n G < max 2 (3 * highK / ε) * criticalScale n) := (
  by
    let c := min 1 (ε / (3 * lowK))
    let C := max 2 (3 * highK / ε)
    have hK : 0 < lowK := zero_lt_one.trans_le lowK_ge_one
    have hs := criticalScale_pos (show 0 < n by omega)
    have hc : 0 < c := lt_min zero_lt_one (by positivity)
    have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
    have h1 := (le_div_iff₀ (by positivity : 0 < 3 * lowK)).mp
      (show c ≤ ε / (3 * lowK) from min_le_right _ _)
    have h2 := (div_le_iff₀ hε).mp hcut
    have h3 := (div_le_iff₀ hε).mp (show 3 * highK / ε ≤ C from le_max_right _ _)
    have hi : highK / C ≤ ε / 3 := (div_le_iff₀ (zero_lt_one.trans_le hC)).mpr (by linarith)
    have lo : lowK * ((c * criticalScale n + 2) / criticalScale n) ≤ 2 * ε / 3 := by
      rw [← mul_div_assoc, div_le_iff₀ hs]
      linarith only [mul_le_mul_of_nonneg_right h1 hs.le, h2]
    exact (sub_le_sub_left (show lowK * ((c * criticalScale n + 2) / criticalScale n) +
      highK / C ≤ ε by linarith) 1).trans (finite_interval hn (mul_pos hc hs).le hC)
)

theorem Miner745.erdos_745 :
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε ≤ criticalProbability n (fun G ↦
          c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ) ∧
          (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)) := (
  by
    intro ε hε
    have hK := zero_lt_one.trans_le lowK_ge_one
    refine ⟨min 1 (ε / (3 * lowK)), max 2 (3 * highK / ε),
      lt_min zero_lt_one (by positivity), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    · obtain ⟨N, hN⟩ := eventually_atTop.1
        (criticalScale_tendsto.eventually_ge_atTop (6 * lowK / ε))
      refine ⟨max 64 N, ?_⟩
      intro n hn
      obtain ⟨h64,hN'⟩ := max_le_iff.mp hn
      exact (effective_interval hε n h64 (hN n hN')).trans
        (criticalProbability_mono fun _ h ↦ ⟨h.1.le, h.2.le⟩)
)
