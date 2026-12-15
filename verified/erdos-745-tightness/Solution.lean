import Reuse

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745
open scoped Topology BigOperators Classical ENNReal

theorem Sequence745.path_apply {n : ℕ} (p : ℝ≥0∞) (G : SimpleGraph (Fin n)) (i : ℕ) :
    path p G i = if i < n then (Rank745.order G (i+1):ℝ)/criticalScale n else 0 := (
  by
    simp only [path, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
      Finset.sum_pi_single, Finset.mem_range]
)

theorem Sequence745.weight_series {p : ℝ≥0∞} (hp : 3/2 < p.toReal)
    {C : ℝ} (hc : 0 ≤ C) : Summable fun i ↦ weight C i ^ p.toReal := (
  by
    have h := (Real.summable_one_div_nat_rpow (p := (2/3)*p.toReal)).mpr (by linarith)
    have ht := ((summable_nat_add_iff 1).mpr h).mul_left (C ^ p.toReal)
    refine ht.congr ?_
    intro i
    rw [weight,Real.div_rpow hc (criticalScale_nonneg _),criticalScale, ← Real.rpow_mul]
    · ring
    positivity
)

theorem Sequence745.compact_domination {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (w : ℕ → ℝ) (hw : Summable fun i ↦ w i ^ p.toReal) :
    IsCompact {x : Seq p | ∀ i : ℕ, ‖x i‖ ≤ w i} := (
  by
    let U := (i : ℕ) → Icc (-w i) (w i)
    let E := fun (u : U) (i : ℕ) ↦ (u i).val
    have hb (u : U) (i : ℕ) : ‖E u i‖ ≤ w i := by
      rw [Real.norm_eq_abs, abs_le]
      exact (u i).property
    have hd (u : U) : Memℓp (E u) p := by
      exact memℓp_gen (hw.of_nonneg_of_le (fun i ↦ by positivity)
        (fun i ↦ Real.rpow_le_rpow (norm_nonneg _) (hb u i) hp.le))
    let F := fun u : U ↦ (⟨E u,hd u⟩ : Seq p)
    have hf : Continuous F := by
      apply continuous_iff_continuousAt.mpr
      intro u
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      let D := fun v : U ↦ fun i : ℕ ↦ ‖E v i - E u i‖ ^ p.toReal
      have hsum : Summable fun i ↦ (2*w i) ^ p.toReal := by
        refine (hw.mul_left ((2:ℝ) ^ p.toReal)).congr ?_
        intro i
        exact (Real.mul_rpow (by norm_num) ((norm_nonneg _).trans (hb u i))).symm
      have hD : Tendsto (fun v ↦ ∑' i, D v i) (𝓝 u) (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
        refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
        · intro i
          have ht : Continuous (fun v : U ↦ D v i) := by
            dsimp [D,E]
            fun_prop (disch := exact hp.le)
          have he : D u i = 0 := by simp [D,Real.zero_rpow hp.ne']
          exact he ▸ ht.continuousAt.tendsto
        · exact Eventually.of_forall fun v i ↦ by
            dsimp only [D]
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
            exact (norm_sub_le _ _).trans (by linarith [hb v i,hb u i])
      simp only [tsum_zero] at hD
      have ht := hD.rpow_const (p := 1/p.toReal) (Or.inr (by positivity))
      rw [Real.zero_rpow (by positivity : 1/p.toReal ≠ 0)] at ht
      simp_rw [lp.norm_eq_tsum_rpow hp]
      exact ht
    have hs : Set.range F = {x : Seq p | ∀ i : ℕ, ‖x i‖ ≤ w i} := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩; exact hb u
      · intro hx
        have he (i : ℕ) : x i ∈ Icc (-w i) (w i) := abs_le.mp (by rw [← Real.norm_eq_abs]; exact hx i)
        exact ⟨fun i ↦ ⟨x i,he i⟩, Subtype.ext rfl⟩
    exact hs ▸ isCompact_range hf
)

theorem Sequence745.measurable_path (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Measurable (path p : SimpleGraph (Fin n) → Seq p) := (
  by
    exact fun _ _ ↦ measurableSet_graphEvent _
)

theorem Sequence745.central_layer {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ (2*k).choose 2 ∧ band A (2*k) k := (
  by
    constructor
    · rw [Nat.choose_two_right]
      have h : 2*k ≤ 2*k * (2*k - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    unfold band
    push_cast
    rw [show (k:ℝ) - 2*k/2 = 0 by ring,abs_zero]
    exact mul_nonneg hA (criticalScale_nonneg _)
)

theorem Sequence745.harmonic_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, 1 / ((i:ℝ)+1) := (
  by
    simp [harmonic]
)

theorem Sequence745.coord_continuous (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ℕ) :
    Continuous (fun x : Seq p ↦ x i) := (
  by
    exact (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p i).continuous
)

theorem Sequence745.separable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (Seq p) := (
  by
    let F := fun (n : ℕ) (u : ℕ → ℝ) ↦
      ∑ i ∈ Finset.range n, (lp.single p i (u i) : Seq p)
    have hf (n : ℕ) : Continuous (F n) := by
      apply continuous_finsetSum
      intro i _
      exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) p i).continuous.comp (continuous_apply i)
    have hd : Dense (⋃ n, Set.range (F n)) := by
      intro x
      refine mem_closure_of_tendsto (lp.hasSum_single hp x).tendsto_sum_nat ?_
      exact Eventually.of_forall fun n ↦ Set.mem_iUnion.mpr ⟨n,x,rfl⟩
    exact hd.isSeparable_iff.mp (TopologicalSpace.IsSeparable.iUnion
      (fun n ↦ TopologicalSpace.isSeparable_range (hf n)))
)

theorem Sequence745.pass_closed {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν : ProbabilityMeasure (Seq p)} {μ : ℕ → ProbabilityMeasure (Seq p)}
    (ht : Tendsto μ atTop (𝓝 ν)) {K : Set (Seq p)} (hk : IsClosed K) {b : ℝ}
    (h : ∀ᶠ n in atTop, b ≤ (μ n : Measure (Seq p)).real K) :
    ENNReal.ofReal b ≤ (ν : Measure (Seq p)) K := (
  by
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hk)
    refine le_trans (le_liminf_of_le (by isBoundedDefault) ?_) (liminf_le_limsup)
    filter_upwards [h] with n hn
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hn
)

theorem Sequence745.layer_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n m : ℕ)
    {K : Set (Seq p)} (hK : MeasurableSet K) :
    fixedLaw p n m K =
      ((graphs n m).filter (fun G ↦ path p G ∈ K)).card / (↑(graphs n m).card : ℝ≥0∞) := (
  by
    rw [fixedLaw, Measure.smul_apply,smul_eq_mul, Measure.finsetSum_apply,div_eq_mul_inv,mul_comm]
    simp only [Measure.dirac_apply' _ hK, Set.indicator, Pi.one_apply, Finset.sum_boole]
)

theorem Sequence745.coord_nonneg {n : ℕ} (p : ℝ≥0∞) (G : SimpleGraph (Fin n)) (i : ℕ) :
    0 ≤ path p G i := (
  by
    rw [path_apply]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (criticalScale_nonneg n)
    · exact le_rfl
)

theorem Sequence745.weight_nonneg {C : ℝ} (hC : 0 ≤ C) (i : ℕ) :
    0 ≤ weight C i := (
  by
    exact div_nonneg hC (criticalScale_nonneg _)
)

theorem Sequence745.weight_mono {c C : ℝ} (h : c ≤ C) (i : ℕ) :
    weight c i ≤ weight C i := (
  by
    exact div_le_div_of_nonneg_right h (criticalScale_nonneg _)
)

theorem Sequence745.box_compact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {C : ℝ} (hc : 0 ≤ C) : IsCompact (box p C) := (
  by
    exact compact_domination (by linarith : 0 < p.toReal) (weight C) (weight_series hp hc)
)

theorem Sequence745.law_prob (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) (n : ℕ) :
    IsProbabilityMeasure (pathLaw p lam n) := (
  by
    exact Measure.isProbabilityMeasure_map (measurable_path p n).aemeasurable
)

theorem Sequence745.law_real (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) (n : ℕ)
    {K : Set (Seq p)} (hK : MeasurableSet K) :
    (pathLaw p lam n).real K = probability lam n (fun G ↦ path p G ∈ K) := (
  by
    rw [Measure.real_def,pathLaw,Measure.map_apply (measurable_path p n) hK]
    rfl
)

theorem Sequence745.quarter_bound {n : ℕ} (hn : 4 ≤ n) :
    1 + Real.log n ≤ 5 * (harmonic (n/4) : ℝ) := (
  by
    have h1 : (1:ℝ) ≤ harmonic (n/4) := by
      rw [harmonic_real]
      have h := Finset.single_le_sum (f := fun i : ℕ ↦ 1 / ((i:ℝ)+1))
        (fun i _ ↦ by positivity) (show 0 ∈ Finset.range (n/4) by simp; omega)
      simpa using h
    have hmul : (n:ℝ) ≤ 4 * ↑(n/4+1:ℕ) := by
      exact_mod_cast (show n ≤ 4*(n/4+1) by omega)
    have ht := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hmul
    rw [Real.log_mul (by norm_num) (by positivity)] at ht
    linarith [log_add_one_le_harmonic (n/4),Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
)

theorem Sequence745.closed_envelope (p : ℝ≥0∞) [Fact (1 ≤ p)] (c C : ℝ) (k : ℕ) :
    IsClosed (envelope p c C k) := (
  by
    change IsClosed ({x : Seq p | ∀ i j : ℕ, i ≤ j → x j ≤ x i} ∩
      {x : Seq p | ∀ i < k, weight c i ≤ x i ∧ x i ≤ weight C i})
    simp only [Set.setOf_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (coord_continuous p j) (coord_continuous p i)
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      (isClosed_le continuous_const (coord_continuous p i)).inter
        (isClosed_le (coord_continuous p i) continuous_const)
)

theorem Sequence745.layer_prob (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ} (hm : m ≤ n.choose 2) :
    IsProbabilityMeasure (fixedLaw p n m) := (
  by
    constructor
    rw [layer_apply _ _ _ MeasurableSet.univ]
    simp only [Set.mem_univ, Finset.filter_true,ref_card_graphs]
    exact ENNReal.div_self (by exact_mod_cast (Nat.choose_pos hm).ne') (ENNReal.natCast_ne_top _)
)

theorem Sequence745.layer_real (p : ℝ≥0∞) [Fact (1 ≤ p)] (n m : ℕ)
    {K : Set (Seq p)} (hK : MeasurableSet K) :
    (fixedLaw p n m).real K = uniform n m (fun G ↦ path p G ∈ K) := (
  by
    rw [Measure.real_def,layer_apply _ _ _ hK,ENNReal.toReal_div,uniform]
    simp
)

theorem Sequence745.coord_compare {n i : ℕ} (p : ℝ≥0∞) (G : SimpleGraph (Fin n))
    (hi : i < n) (C : ℝ) :
    (‖path p G i‖ ≤ weight C i ↔
      (Rank745.order G (i+1):ℝ) ≤ C * ((n:ℝ) / (↑(i+1:ℕ)))^(2/3:ℝ)) ∧
    (weight C i ≤ ‖path p G i‖ ↔
      C * ((n:ℝ) / (↑(i+1:ℕ)))^(2/3:ℝ) ≤ Rank745.order G (i+1)) := (
  by
    have hs := criticalScale_pos (show 0 < n by omega)
    have hc := criticalScale_pos (Nat.succ_pos i)
    rw [Real.norm_eq_abs,abs_of_nonneg (coord_nonneg p G i),path_apply,if_pos hi,
      weight, ← ref_scale_rpow, rankScale, div_le_iff₀ hs, le_div_iff₀ hs]
    have he : C / criticalScale (i+1) * criticalScale n =
        C * (criticalScale n / criticalScale (i+1)) := by ring
    rw [he]
    exact ⟨Iff.rfl,Iff.rfl⟩
)

theorem Sequence745.weight_power {p : ℝ≥0∞} (hp : p.toReal ≤ 3/2)
    {c : ℝ} (hc : 0 ≤ c) (i : ℕ) :
    c ^ p.toReal * (1 / ((i:ℝ)+1)) ≤ weight c i ^ p.toReal := (
  by
    rw [weight, Real.div_rpow hc (criticalScale_nonneg _),criticalScale,
      ← Real.rpow_mul (by positivity), Nat.cast_add,Nat.cast_one,mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((Real.rpow_le_rpow_of_exponent_le (by simp) (show (2/3)*p.toReal ≤ 1 by linarith)).trans
        (Real.rpow_one _).le)
)

theorem Sequence745.transfer_good {p : ℝ≥0∞} [Fact (1 ≤ p)] {A c C ε : ℝ}
    {n : ℕ} (h :
      (∀ lam, admissible A n lam → 1-ε ≤ probability lam n (good p c C n)) ∧
      (∀ m, m ≤ n.choose 2 → band A n m → 1-ε ≤ uniform n m (good p c C n)))
    {μ : ProbabilityMeasure (Seq p)} (hm : eligible p A n μ)
    {F : Set (Seq p)} (hf : MeasurableSet F)
    (hh : ∀ G, good p c C n G → path p G ∈ F) : 1-ε ≤ (μ : Measure (Seq p)).real F := (
  by
    rcases hm with ⟨lam,hl,heu⟩|⟨m,hcap,hw,heu⟩
    · rw [heu,law_real _ _ _ hf]
      exact (h.1 lam hl).trans (probability_mono hh)
    rw [heu,layer_real _ _ _ hf]
    exact (h.2 m hcap hw).trans (ref_u_mono hh)
)

theorem Sequence745.large_box {n : ℕ} (p : ℝ≥0∞) (G : SimpleGraph (Fin n))
    {c C : ℝ} (hc : 0 < C) (hp : profile n c C G) : path p G ∈ box p C := (
  by
    intro i
    by_cases hi : i < n
    · apply (coord_compare p G hi C).1.mpr
      by_cases ho : 0 < Rank745.order G (i+1)
      · exact (hp _ (Nat.succ_pos _) hi ho).2
      rw [Nat.eq_zero_of_not_pos ho, Nat.cast_zero]
      positivity
    rw [path_apply, if_neg hi, norm_zero]
    exact weight_nonneg hc.le i
)

theorem Sequence745.small_box {n : ℕ} (p : ℝ≥0∞) (G : SimpleGraph (Fin n)) :
    path p G ∈ box p n := (
  by
    intro i
    by_cases hi : i < n
    · apply (coord_compare p G hi n).1.mpr
      refine (Nat.cast_le.mpr (ref_rank_bound _ (Nat.succ_pos i))).trans ?_
      refine le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow ?_ (by norm_num))
      exact (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hi)
    rw [path_apply, if_neg hi, norm_zero]
    exact weight_nonneg (Nat.cast_nonneg _) i
)

theorem Sequence745.first_ranks {p : ℝ≥0∞} {n N : ℕ} (hn : 4 * N ≤ n)
    (G : SimpleGraph (Fin n)) {c : ℝ}
    (h : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (1/4)*n → c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r) :
    ∀ i < N, weight c i ≤ ‖path p G i‖ := (
  by
    intro i hi
    apply (coord_compare p G (show i < n by omega) c).2.mpr
    have hu : (4:ℝ)*↑(i+1:ℕ) ≤ n := by exact_mod_cast (show 4*(i+1) ≤ n by omega)
    exact h _ (Nat.succ_pos _) (by linarith)
)

theorem Sequence745.norm_lower {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (hu : p.toReal ≤ 3/2) {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (x : Seq p)
    (hx : ∀ i < N, weight c i ≤ ‖x i‖) :
    c ^ p.toReal * (∑ i ∈ Finset.range N, 1 / ((i:ℝ)+1)) ≤ ‖x‖ ^ p.toReal := (
  by
    rw [lp.norm_rpow_eq_tsum hp,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) ((lp.hasSum_norm hp x).summable.sum_le_tsum _
      (fun i _ ↦ by positivity))
    exact fun i hi ↦ (weight_power hu hc i).trans
      (Real.rpow_le_rpow (weight_nonneg hc i) (hx i (Finset.mem_range.mp hi)) hp.le)
)

theorem Sequence745.bound_independent (p : ℝ≥0∞) (A : ℝ) (hA : 0 ≤ A)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ lam : ℝ, admissible A n lam →
      1 - ε ≤ probability lam n (fun G ↦ path p G ∈ box p C) := (
  by
    obtain ⟨c,C,hc,hcC,N,hN⟩ := ref_independent_profile A hA ε he
    refine ⟨max C N, (hc.trans hcC).trans_le (le_max_left _ _),fun n lam hl ↦ ?_⟩
    by_cases h : N ≤ n
    · refine (hN n h lam hl).trans (probability_mono ?_)
      exact fun G hg i ↦ (large_box p G (hc.trans hcC) hg i).trans (weight_mono (le_max_left _ _) _)
    have hu : (n:ℝ) ≤ max C N := (Nat.cast_le.mpr (le_of_not_ge h)).trans (le_max_right _ _)
    refine le_trans ?_ (probability_mono (P := fun _ ↦ True) ?_)
    · rw [probability_true]; linarith
    exact fun G _ i ↦ (small_box p G i).trans (weight_mono hu _)
)

theorem Sequence745.bound_fixed (p : ℝ≥0∞) (A : ℝ) (hA : 0 ≤ A)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, m ≤ n.choose 2 → band A n m →
      1 - ε ≤ uniform n m (fun G ↦ path p G ∈ box p C) := (
  by
    obtain ⟨c,C,hc,hcC,N,hN⟩ := ref_fixed_profile A hA ε he
    refine ⟨max C N, (hc.trans hcC).trans_le (le_max_left _ _),fun n m hcap hm ↦ ?_⟩
    by_cases h : N ≤ n
    · refine (hN n h m hcap hm).trans (ref_u_mono ?_)
      exact fun G hg i ↦ (large_box p G (hc.trans hcC) hg i).trans (weight_mono (le_max_left _ _) _)
    have hu : (n:ℝ) ≤ max C N := (Nat.cast_le.mpr (le_of_not_ge h)).trans (le_max_right _ _)
    rw [ref_uniform_full hcap]
    · linarith
    exact fun G _ i ↦ (small_box p G i).trans (weight_mono hu _)
)

theorem Sequence745.decreasing {n : ℕ} (p : ℝ≥0∞) (G : SimpleGraph (Fin n)) :
    Antitone (fun i ↦ path p G i) := (
  by
    intro i j hij
    by_cases h : j < n
    · simp only [path_apply,if_pos (lt_of_le_of_lt hij h),if_pos h]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (ref_antitone_rank _ (Nat.succ_pos _) (Nat.succ_le_succ hij)))
        (criticalScale_nonneg _)
    dsimp only
    rw [path_apply,if_neg h]
    exact coord_nonneg p G i
)

theorem Sequence745.norm_threshold {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (hu : p.toReal ≤ 3/2) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ N : ℕ, ∀ x : Seq p, (∀ i < N, weight c i ≤ ‖x i‖) → M < ‖x‖ := (
  by
    have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N,hN⟩ := (ht.eventually_gt_atTop ((max M 0) ^ p.toReal / c ^ p.toReal)).exists
    refine ⟨N,fun x hx ↦ ?_⟩
    have h := (div_lt_iff₀' (by positivity : 0 < c ^ p.toReal)).mp hN
    by_contra! h'
    exact (h.trans_le (norm_lower hp hu hc.le x hx)).not_ge
      (Real.rpow_le_rpow (norm_nonneg _) (h'.trans (le_max_left _ _)) hp.le)
)

theorem Sequence745.endpoint_power {p : ℝ≥0∞} (hp : p.toReal = 3/2)
    {C : ℝ} (hC : 0 ≤ C) (i : ℕ) :
    weight C i ^ p.toReal = C ^ p.toReal * (1 / ((i:ℝ)+1)) := (
  by
    rw [weight, Real.div_rpow hC (criticalScale_nonneg _),criticalScale,
      ← Real.rpow_mul (by positivity), show (2/3)*p.toReal = 1 by rw [hp]; norm_num,
      Real.rpow_one,Nat.cast_add,Nat.cast_one,mul_one_div]
)

theorem Sequence745.endpoint_lower {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p.toReal = 3/2)
    {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) {c : ℝ} (hc : 0 < c)
    (h : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (1/4)*n → c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r) :
    (c ^ p.toReal / 5) * (1 + Real.log n) ≤ ‖path p G‖ ^ p.toReal := (
  by
    have hg := first_ranks (p := p) (show 4*(n/4) ≤ n by omega) G h
    have hu := norm_lower (by linarith : 0 < p.toReal) hp.le hc.le _ hg
    rw [← harmonic_real] at hu
    have ht := mul_le_mul_of_nonneg_left (quarter_bound hn) (by positivity : 0 ≤ c ^ p.toReal)
    linarith
)

theorem Sequence745.summability_index {p : ℝ≥0∞} (x : Seq p) {c C : ℝ} (hc : 0 < c) (hcC : c < C)
    (h : ∀ i, weight c i ≤ x i ∧ x i ≤ weight C i) {q : ℝ} (hq : 0 < q) :
    (Summable fun i ↦ ‖x i‖ ^ q) ↔ 3/2 < q := (
  by
    have hx (i : ℕ) : ‖x i‖ = x i := by
      rw [Real.norm_eq_abs,abs_of_nonneg ((weight_nonneg hc.le _).trans (h i).1)]
    have ht : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
    constructor
    · intro hs
      by_contra! hu
      have hpow (i : ℕ) := weight_power (p := ENNReal.ofReal q) (by rwa [ht]) hc.le i
      simp only [ht] at hpow
      have hdiv : Summable (fun i : ℕ ↦ c ^ q * (1 / ((i:ℝ)+1))) := by
        refine hs.of_nonneg_of_le (fun i ↦ by positivity) ?_
        intro i
        rw [hx]
        exact (hpow i).trans (Real.rpow_le_rpow (weight_nonneg hc.le _) (h i).1 hq.le)
      have hh : Summable fun i : ℕ ↦ 1 / (↑(i+1:ℕ) : ℝ) := by
        refine (hdiv.mul_left ((c ^ q)⁻¹)).congr ?_
        intro i
        rw [inv_mul_cancel_left₀ (by positivity : c ^ q ≠ 0),Nat.cast_add,Nat.cast_one]
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hh)
    intro hq'
    have hsum := weight_series (p := ENNReal.ofReal q) (by rwa [ht]) (hc.trans hcC).le
    rw [ht] at hsum
    refine hsum.of_nonneg_of_le (fun i ↦ by positivity) ?_
    intro i
    exact Real.rpow_le_rpow (norm_nonneg _) (by rw [hx]; exact (h i).2) hq.le
)

theorem Sequence745.compact_both {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set (Seq p), IsCompact K ∧
      (∀ n lam, admissible A n lam →
        1 - ε ≤ probability lam n (fun G ↦ path p G ∈ K)) ∧
      (∀ n m, m ≤ n.choose 2 → band A n m →
        1 - ε ≤ uniform n m (fun G ↦ path p G ∈ K)) := (
  by
    obtain ⟨C,hC,hu⟩ := bound_independent p A hA he
    obtain ⟨D,hD,hv⟩ := bound_fixed p A hA he
    refine ⟨box p C ∪ box p D, (box_compact hp hC.le).union (box_compact hp hD.le),?_,?_⟩
    · exact fun n l hl ↦ (hu n l hl).trans (probability_mono fun _ hg ↦ Or.inl hg)
    exact fun n m hc hm ↦ (hv n m hc hm).trans (ref_u_mono fun _ hg ↦ Or.inr hg)
)

theorem Sequence745.joint_good (p : ℝ≥0∞) (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in atTop,
      (∀ lam, admissible A n lam → 1-ε ≤ probability lam n (good p c C n)) ∧
      (∀ m, m ≤ n.choose 2 → band A n m → 1-ε ≤ uniform n m (good p c C n)) := (
  by
    obtain ⟨b,hb,hB⟩ := bound_independent p A hA (half_pos he)
    obtain ⟨d,hd,hD⟩ := bound_fixed p A hA (half_pos he)
    obtain ⟨u,U,hu,_,N,hN⟩ := ref_independent_simultaneous A hA (α := 1/4) (by norm_num) _ (half_pos he)
    obtain ⟨v,V,hv,_,M,hM⟩ := ref_fixed_simultaneous A hA _ (half_pos he)
    let c := min u v
    let C := max (max b d) (c+1)
    have hc : 0 < c := lt_min hu hv
    have hcC : c < C := lt_of_lt_of_le (by linarith : c < c+1) (le_max_right _ _)
    refine ⟨c,C,hc,hcC,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,
      ref_room (A := A) (α := 1/4) (by norm_num)] with n hn hm hroom
    constructor
    · intro lam hl
      have h1 := hB n lam hl
      have h2 := hN n hn lam hl
      have h3 := (sub_le_sub_right (add_le_add h1 h2) 1 :
        (1-ε/2)+(1-ε/2)-1 ≤ _ + _ - 1)
      refine le_trans (by linarith : 1-ε ≤ (1-ε/2)+(1-ε/2)-1)
        (h3.trans ((probability_inter_ge lam n _ _).trans (probability_mono ?_)))
      rintro G ⟨hg,h⟩
      refine ⟨fun i ↦ (hg i).trans (weight_mono ((le_max_left b d).trans (le_max_left _ _)) _),
        fun r hr hr' ↦ ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left u v) (by positivity)) (h r hr hr').1
    intro m hcap hw
    have h1 := hD n m hcap hw
    have h2 := hM n hm m hcap hw
    have h3 := (sub_le_sub_right (add_le_add h1 h2) 1 :
      (1-ε/2)+(1-ε/2)-1 ≤ _ + _ - 1)
    refine le_trans (by linarith : 1-ε ≤ (1-ε/2)+(1-ε/2)-1)
      (h3.trans ((ref_u_inter hcap _ _).trans (ref_u_mono ?_)))
    rintro G ⟨hg,h⟩
    refine ⟨fun i ↦ (hg i).trans (weight_mono ((le_max_right b d).trans (le_max_left _ _)) _),
      fun r hr hr' ↦ ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right u v) (by positivity))
      (h r hr (hroom m r hw hr')).1
)

theorem Sequence745.in_envelope {p : ℝ≥0∞} {c C : ℝ} {n k : ℕ}
    (hn : 4*k ≤ n) (G : SimpleGraph (Fin n)) (h : good p c C n G) :
    path p G ∈ envelope p c C k := (
  by
    refine ⟨decreasing _ _,fun i hi ↦ ?_⟩
    have hu := h.1 i
    have hl := first_ranks (p := p) hn G h.2 i hi
    rw [Real.norm_eq_abs,abs_of_nonneg (coord_nonneg p G i)] at hu hl
    exact ⟨hl,hu⟩
)

theorem Sequence745.escape_independent {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (hu : p.toReal ≤ 3/2) (A : ℝ) (hA : 0 ≤ A)
    (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, admissible A n lam →
      1 - ε ≤ probability lam n (fun G ↦ M < ‖path p G‖) := (
  by
    obtain ⟨c,C,hc,_,N,hN⟩ := ref_independent_simultaneous A hA (α := 1/4) (by norm_num) ε he
    obtain ⟨k,hk⟩ := norm_threshold hp hu hc M
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (4*k)] with n hn h
    intro lam hl
    refine (hN n hn lam hl).trans (probability_mono ?_)
    exact fun G hg ↦ hk _ (first_ranks h G fun r hr hr' ↦ (hg r hr hr').1)
)

theorem Sequence745.escape_fixed {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (hu : p.toReal ≤ 3/2) (A : ℝ) (hA : 0 ≤ A)
    (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n.choose 2 → band A n m →
      1 - ε ≤ uniform n m (fun G ↦ M < ‖path p G‖) := (
  by
    obtain ⟨c,C,hc,_,N,hN⟩ := ref_fixed_simultaneous A hA ε he
    obtain ⟨k,hk⟩ := norm_threshold hp hu hc M
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (4*k),
      ref_room (A := A) (α := 1/4) (by norm_num)] with n hn h hroom
    intro m hcap hm
    refine (hN n hn m hcap hm).trans (ref_u_mono ?_)
    exact fun G hg ↦ hk _ (first_ranks h G fun r hr hr' ↦ (hg r hr (hroom m r hm hr')).1)
)

theorem Sequence745.endpoint_upper {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p.toReal = 3/2)
    {n : ℕ} (G : SimpleGraph (Fin n)) {C : ℝ} (hC : 0 < C) (h : path p G ∈ box p C) :
    ‖path p G‖ ^ p.toReal ≤ C ^ p.toReal * (1 + Real.log n) := (
  by
    have hpos : 0 < p.toReal := by linarith
    rw [lp.norm_rpow_eq_tsum hpos,tsum_eq_sum (s := Finset.range n)]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n)
        (by positivity : 0 ≤ C ^ p.toReal))
      rw [harmonic_real,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (Real.rpow_le_rpow (norm_nonneg _) (h i) hpos.le).trans
        (endpoint_power hp hC.le i).le
    intro i hi
    rw [path_apply,if_neg (mt Finset.mem_range.mpr hi),norm_zero,Real.zero_rpow hpos.ne']
)

theorem Sequence745.tight {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) : IsTightMeasureSet (family p A) := (
  by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε he
    by_cases h : ε = ⊤
    · exact ⟨∅,isCompact_empty,fun _ _ ↦ h.symm ▸ le_top⟩
    have hd := ENNReal.toReal_pos he.ne' h
    obtain ⟨K,hK,hb,_⟩ := compact_both hp A hA hd
    refine ⟨K,hK,?_⟩
    rintro _ ⟨n,lam,hl,rfl⟩
    haveI := law_prob p lam n
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd.le).mpr ?_ |>.trans
      (ENNReal.ofReal_toReal_le)
    change (pathLaw p lam n).real Kᶜ ≤ _
    rw [measureReal_compl hK.measurableSet,probReal_univ,law_real _ _ _ hK.measurableSet]
    linarith only [hb n lam hl]
)

theorem Sequence745.layers_tight {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) : IsTightMeasureSet (layers p A) := (
  by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε he
    by_cases h : ε = ⊤
    · exact ⟨∅,isCompact_empty,fun _ _ ↦ h.symm ▸ le_top⟩
    have hd := ENNReal.toReal_pos he.ne' h
    obtain ⟨K,hK,_,hb⟩ := compact_both hp A hA hd
    refine ⟨K,hK,?_⟩
    rintro _ ⟨n,m,hc,hm,rfl⟩
    haveI := layer_prob p hc
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd.le).mpr ?_ |>.trans
      ENNReal.ofReal_toReal_le
    change (fixedLaw p n m).real Kᶜ ≤ _
    rw [measureReal_compl hK.measurableSet,probReal_univ,layer_real _ _ _ hK.measurableSet]
    linarith only [hb n m hc hm]
)

theorem Sequence745.limit_box {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : ℝ) (hA : 0 ≤ A)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (μ : ℕ → ProbabilityMeasure (Seq p)) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    {ν : ProbabilityMeasure (Seq p)} (ht : Tendsto μ atTop (𝓝 ν)) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ 1-ε ≤ (ν : Measure (Seq p)).real (⋂ k, envelope p c C k) := (
  by
    obtain ⟨c,C,hc,hcC,hg⟩ := joint_good p A hA ε he
    have hd : Antitone (envelope p c C) := by
      intro i j hij x hx
      exact ⟨hx.1,fun t hit ↦ hx.2 t (hit.trans_le hij)⟩
    have hm := tendsto_measure_iInter_atTop (μ := (ν : Measure (Seq p)))
      (fun k ↦ (closed_envelope p c C k).measurableSet.nullMeasurableSet) hd ⟨0,measure_ne_top _ _⟩
    refine ⟨c,C,hc,hcC,(ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_⟩
    refine ge_of_tendsto' hm (fun k ↦ pass_closed ht (closed_envelope p c C k) ?_)
    filter_upwards [h,hs.eventually hg,hs.eventually_ge_atTop (4*k)] with n hn hn' hk
    exact transfer_good hn' hn (closed_envelope p c C k).measurableSet (in_envelope hk)
)

theorem Sequence745.not_tight {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (hu : p.toReal ≤ 3/2) (A : ℝ) (hA : 0 ≤ A) :
    ¬ IsTightMeasureSet (family p A) := (
  by
    intro ht
    obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      (ENNReal.ofReal (1/4)) (by positivity)
    obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
    obtain ⟨n,hn⟩ := (escape_independent hp hu A hA M (1/4) (by norm_num)).exists
    have ha : admissible A n 1 := by
      rw [admissible,sub_self,abs_zero]; positivity
    haveI := law_prob p 1 n
    have hl : (pathLaw p 1 n).real Kᶜ ≤ 1/4 :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num : (0:ℝ) ≤ 1/4)).mp
        (h _ ⟨n,1,ha,rfl⟩)
    rw [law_real _ _ _ hK.measurableSet.compl] at hl
    have hg := (hn 1 ha).trans (probability_mono (Q := fun G ↦ path p G ∈ Kᶜ)
      fun G hG hk ↦ hG.not_ge (hM ⟨_,hk,rfl⟩))
    linarith
)

theorem Sequence745.layers_not_tight {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (hu : p.toReal ≤ 3/2) (A : ℝ) (hA : 0 ≤ A) :
    ¬ IsTightMeasureSet (layers p A) := (
  by
    intro ht
    obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      (ENNReal.ofReal (1/4)) (by positivity)
    obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
    obtain ⟨N,hN⟩ := eventually_atTop.mp (escape_fixed hp hu A hA M (1/4) (by norm_num))
    let k := N+1
    have hk : 1 ≤ k := Nat.succ_pos _
    obtain ⟨hc,hm⟩ := central_layer hA hk
    have hn := hN (2*k) (by dsimp [k]; omega) k hc hm
    haveI := layer_prob p hc
    have hl : (fixedLaw p (2*k) k).real Kᶜ ≤ 1/4 :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num : (0:ℝ) ≤ 1/4)).mp
        (h _ ⟨2*k,k,hc,hm,rfl⟩)
    rw [layer_real _ _ _ hK.measurableSet.compl] at hl
    have hg := hn.trans (ref_u_mono (Q := fun G ↦ path p G ∈ Kᶜ)
      fun G hG hk' ↦ hG.not_ge (hM ⟨_,hk',rfl⟩))
    linarith
)

theorem Sequence745.endpoint_order {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p.toReal = 3/2)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ᶠ n : ℕ in atTop, ∀ μ, eligible p A n μ →
      1-ε ≤ (μ : Measure (Seq p)).real {x | a * (1 + Real.log n) ≤ ‖x‖ ^ (3/2:ℝ) ∧
        ‖x‖ ^ (3/2:ℝ) ≤ b * (1 + Real.log n)} := (
  by
    obtain ⟨c,C,hc,hcC,h⟩ := joint_good p A hA ε he
    have hu := hc.trans hcC
    have hpos : 0 < p.toReal := by linarith
    have hlt := Real.rpow_lt_rpow hc.le hcC hpos
    refine ⟨c ^ p.toReal / 5,C ^ p.toReal,by positivity,by linarith [show 0 < c ^ p.toReal by positivity],?_⟩
    filter_upwards [h,eventually_ge_atTop 4] with n hn hn4
    intro μ hm
    refine transfer_good hn hm ?_ ?_
    · have hf : Continuous (fun x : Seq p ↦ ‖x‖ ^ (3/2:ℝ)) := by fun_prop (disch := norm_num)
      exact ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)).measurableSet
    intro G hg
    refine ⟨?_,?_⟩
    · rw [← hp]
      exact endpoint_lower hp hn4 G hc hg.2
    rw [← hp]
    exact endpoint_upper hp G hu hg.1
)

theorem Sequence745.law_compact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) :
    IsCompact (closure {μ : ProbabilityMeasure (Seq p) | (μ : Measure (Seq p)) ∈ family p A}) := (
  by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε he
    obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (tight hp A hA) ε he
    refine ⟨K,hK,?_⟩
    rintro _ ⟨μ,hμ,rfl⟩
    exact h _ hμ
)

theorem Sequence745.tight_two (A : ℝ) (hA : 0 ≤ A) : IsTightMeasureSet (family 2 A) := (
  by
    exact tight (by norm_num) A hA
)

theorem Sequence745.layers_compact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) :
    IsCompact (closure {μ : ProbabilityMeasure (Seq p) | (μ : Measure (Seq p)) ∈ layers p A}) := (
  by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε he
    obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (layers_tight hp A hA) ε he
    refine ⟨K,hK,?_⟩
    rintro _ ⟨μ,hμ,rfl⟩
    exact h _ hμ
)

theorem Sequence745.limit_envelope {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : ℝ) (hA : 0 ≤ A)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (μ : ℕ → ProbabilityMeasure (Seq p)) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    {ν : ProbabilityMeasure (Seq p)} (ht : Tendsto μ atTop (𝓝 ν)) :
    ∀ᵐ x ∂(ν : Measure (Seq p)), Antitone (fun i ↦ x i) ∧
      ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ i, weight c i ≤ x i ∧ x i ≤ weight C i := (
  by
    let bad : Set (Seq p) := {x | ¬ (Antitone (fun i ↦ x i) ∧
      ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ i, weight c i ≤ x i ∧ x i ≤ weight C i)}
    rw [ae_iff]
    change (ν : Measure (Seq p)) bad = 0
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
    by_contra hn
    have hp' := lt_of_le_of_ne (measureReal_nonneg (μ := (ν : Measure (Seq p))) (s := bad)) (Ne.symm hn)
    obtain ⟨c,C,hc,hcC,hb⟩ := limit_box A hA s hs μ h ht _ (half_pos hp')
    have hsub : bad ⊆ (⋂ k, envelope p c C k)ᶜ := by
      intro x hx hx'
      have h' := Set.mem_iInter.mp hx'
      exact hx ⟨(h' 0).1,c,C,hc,hcC,fun i ↦ (h' (i+1)).2 i (Nat.lt_succ_self _)⟩
    have hm := measureReal_mono (μ := (ν : Measure (Seq p))) hsub
    rw [measureReal_compl (MeasurableSet.iInter fun k ↦ (closed_envelope p c C k).measurableSet),
      probReal_univ] at hm
    linarith only [hm,hp',hb]
)

theorem Sequence745.tight_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : ℝ) (hA : 0 ≤ A) : IsTightMeasureSet (family p A) ↔ 3/2 < p.toReal := (
  by
    have h : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hp
    exact ⟨fun ht ↦ lt_of_not_ge fun hu ↦ not_tight h hu A hA ht,fun hu ↦ tight hu A hA⟩
)

theorem Sequence745.layers_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : ℝ) (hA : 0 ≤ A) : IsTightMeasureSet (layers p A) ↔ 3/2 < p.toReal := (
  by
    have h : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hp
    exact ⟨fun ht ↦ lt_of_not_ge fun hu ↦ layers_not_tight h hu A hA ht,fun hu ↦ layers_tight hu A hA⟩
)

theorem Sequence745.subsequence {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Seq p))
    (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n)) :
    ∃ ν : ProbabilityMeasure (Seq p), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := (
  by
    haveI := separable (p := p) (by intro he; rw [he,ENNReal.toReal_top] at hp; linarith)
    have hc := (law_compact hp A hA).union (layers_compact hp A hA)
    suffices hh : ∃ᶠ n in atTop, μ n ∈ closure {ν : ProbabilityMeasure (Seq p) |
        (ν : Measure (Seq p)) ∈ family p A} ∪ closure {ν : ProbabilityMeasure (Seq p) |
        (ν : Measure (Seq p)) ∈ layers p A} by
      obtain ⟨ν,_,φ,hφ,ht⟩ := hc.tendsto_subseq' hh
      exact ⟨ν,φ,hφ,ht⟩
    apply Eventually.frequently
    filter_upwards [h] with n hn
    rcases hn with ⟨lam,ha,he⟩ | ⟨m,hcap,hw,he⟩
    · exact Or.inl (subset_closure (show (μ n : Measure (Seq p)) ∈ family p A from
        ⟨s n,lam,ha,he⟩))
    exact Or.inr (subset_closure (show (μ n : Measure (Seq p)) ∈ layers p A from
      ⟨s n,m,hcap,hw,he⟩))
)

theorem Sequence745.limit_index {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : ℝ) (hA : 0 ≤ A)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (μ : ℕ → ProbabilityMeasure (Seq p)) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    {ν : ProbabilityMeasure (Seq p)} (ht : Tendsto μ atTop (𝓝 ν)) :
    ∀ᵐ x ∂(ν : Measure (Seq p)), ∀ q : ℝ, 0 < q →
      ((Summable fun i ↦ ‖x i‖ ^ q) ↔ 3/2 < q) := (
  by
    filter_upwards [limit_envelope A hA s hs μ h ht] with x hx
    obtain ⟨c,C,hc,hcC,hg⟩ := hx.2
    exact fun _ hq ↦ summability_index x hc hcC hg hq
)

theorem Sequence745.critical_two :
    ∃ μ : ℕ → ProbabilityMeasure (Seq 2), (∀ n, (μ n : Measure (Seq 2)) = pathLaw 2 1 n) ∧
      ∃ ν : ProbabilityMeasure (Seq 2), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧
      ∀ᵐ x ∂(ν : Measure (Seq 2)), Antitone (fun i ↦ x i) ∧
        ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ i, weight c i ≤ x i ∧ x i ≤ weight C i := (
  by
    let μ := fun n ↦ (⟨pathLaw 2 1 n,law_prob _ _ _⟩ : ProbabilityMeasure (Seq 2))
    have h (n : ℕ) : eligible 2 0 n (μ n) := Or.inl ⟨1,by simp [admissible],rfl⟩
    obtain ⟨ν,φ,hφ,ht⟩ := subsequence (by norm_num) 0 le_rfl id μ (Eventually.of_forall h)
    exact ⟨μ,fun _ ↦ rfl,ν,φ,hφ,ht,limit_envelope 0 le_rfl φ hφ.tendsto_atTop (μ ∘ φ)
      (Eventually.of_forall fun n ↦ h _) ht⟩
)

theorem Sequence745.no_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (hu : p.toReal ≤ 3/2) (A : ℝ) (hA : 0 ≤ A)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (μ : ℕ → ProbabilityMeasure (Seq p)) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    (ν : ProbabilityMeasure (Seq p)) : ¬ Tendsto μ atTop (𝓝 ν) := (
  by
    intro ht
    obtain ⟨x,hx⟩ := (limit_index A hA s hs μ h ht).exists
    exact hu.not_gt ((hx _ hp).mp (lp.hasSum_norm hp x).summable)
)

theorem Sequence745.subseq_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (μ : ℕ → ProbabilityMeasure (Seq p)) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n)) :
    (∃ ν : ProbabilityMeasure (Seq p), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν)) ↔ 3/2 < p.toReal := (
  by
    refine ⟨?_,fun hu ↦ subsequence hu A hA s μ h⟩
    rintro ⟨ν,φ,hφ,ht⟩
    by_contra! hu
    have hpos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hp
    have h' : ∀ᶠ n in atTop, eligible p A ((s ∘ φ) n) ((μ ∘ φ) n) := hφ.tendsto_atTop.eventually h
    exact no_limit hpos hu A hA _ (hs.comp hφ.tendsto_atTop) _ h' ν ht
)
