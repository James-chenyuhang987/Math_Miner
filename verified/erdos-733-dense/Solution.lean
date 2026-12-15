import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733 Join733 Dense733
open scoped Topology Classical

theorem Dense733.bundle_count (M : Multiset ℕ) (t d j : ℕ) :
    (bundles M t d).count j = if j < t+2 then M.count j / d else 0 := (
  by
    rw [bundles,Multiset.count_sum']
    simp [Multiset.count_replicate]
)

theorem Dense733.sum_le {M N : Multiset ℕ} (h : M ≤ N) : M.sum ≤ N.sum := (
  by
    obtain ⟨U,rfl⟩ := Multiset.le_iff_exists_add.mp h
    rw [Multiset.sum_add]
    exact Nat.le_add_right _ _
)

theorem Dense733.long_lower (M : Multiset ℕ) (t : ℕ) (j : ℕ) (hj : j ∈ long M t) :
    2 ≤ j := (
  by
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hj
    have h : t+2 ≤ x := (Multiset.mem_filter.mp hx).2
    omega
)

theorem Dense733.long_back (M : Multiset ℕ) (t : ℕ) :
    (long M t).map (·+t) = M.filter (t+2 ≤ ·) := (
  by
    rw [long,Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (M.filter (t+2 ≤ ·))]
    apply Multiset.map_congr rfl
    intro j hj
    have h : t+2 ≤ j := (Multiset.mem_filter.mp hj).2
    exact Nat.sub_add_cancel (by omega)
)

theorem Dense733.pack {M : Multiset ℕ} {b : ℕ} (hm : ∀ j ∈ M, 2 ≤ j) (hb : M.sum ≤ b) :
    ∃ p : b.Partition, p.parts.filter (2 ≤ ·) = M := (
  by
    let S := M + Multiset.replicate (b-M.sum) 1
    have he : S.sum = b := by
      dsimp only [S]
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      exact Nat.add_sub_of_le hb
    have hp : ∀ j ∈ S, 0 < j := by
      intro j hj
      rcases Multiset.mem_add.mp hj with h|h
      · exact lt_of_lt_of_le (by decide : 0 < 2) (hm j h)
      · rw [(Multiset.mem_replicate.mp h).2]; decide
    refine ⟨⟨S,fun {j} hj => hp j hj,he⟩,?_⟩
    change S.filter (2 ≤ ·) = M
    dsimp only [S]
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hm]
    simp [Multiset.mem_replicate]
)

theorem Dense733.cutoff_bounds (e : ℕ → ℕ) (n : ℕ) :
    2 ≤ cutoff e n ∧ e n ≤ cutoff e n ^ 2 := (
  by
    unfold cutoff
    exact ⟨by omega, by rw [sq]; exact (Nat.lt_succ_sqrt _).le.trans (by gcongr <;> omega)⟩
)

theorem Dense733.cutoff_rate {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (cutoff e n : ℝ)/Real.sqrt n) atTop (𝓝 0) := (
  by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (e n) / Real.sqrt n) atTop (𝓝 0) := by
      have hx := he.sqrt
      rw [Real.sqrt_zero] at hx
      exact hx.congr (fun n => Real.sqrt_div (by positivity) _)
    have h2 : Tendsto (fun n : ℕ => (2:ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hs := h1.add h2
    rw [zero_add] at hs
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hs
    rw [← add_div,cutoff,Nat.cast_add,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply add_le_add_left
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le _
)

theorem Dense733.seed_large {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n => seed n d) atTop atTop := (
  by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    have h : n/d ≤ n/2 := Nat.div_le_div_left hd (by decide)
    unfold seed
    omega
)

theorem Dense733.seed_limit :
    Tendsto (fun d : ℕ => K * Real.sqrt (scale d)) atTop (𝓝 K) := (
  by
    have h : Tendsto (fun d : ℕ => (1:ℝ) / d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [scale,sub_zero,Real.sqrt_one,mul_one] using (h.const_sub 1).sqrt.const_mul K
)

theorem Dense733.twice_small {u v : ℕ → ℕ} {a b : ℝ} (hab : a < b)
    (hu : Tendsto (fun n : ℕ => Real.log (u n) / Real.sqrt n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => Real.log (v n) / Real.sqrt n) atTop (𝓝 b))
    (h1 : ∀ n, 0 < (u n : ℝ)) (h2 : ∀ n, 0 < (v n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 2 * u n < v n := (
  by
    have hz : Tendsto (fun n : ℕ => Real.log 2 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h := (hz.add hu).eventually_lt hv (by simpa)
    filter_upwards [h,eventually_gt_atTop 0] with n hn ht
    rw [← add_div,← Real.log_mul (by norm_num) (h1 n).ne',
      div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt (n:ℝ))] at hn
    have h' := (Real.log_lt_log_iff (mul_pos (by norm_num) (h1 n)) (h2 n)).mp hn
    exact_mod_cast h'
)

theorem Dense733.extend_zero {u v : ℕ → ℕ} (hu : StrictMono u)
    (hv : Tendsto (fun i : ℕ => (v i : ℝ)/u i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((Function.extend u v (fun _ => 0) n : ℕ) : ℝ) / n) atTop (𝓝 0) := (
  by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n => ha.trans_le (by positivity))
    · intro b hb
      obtain ⟨i,hi⟩ := eventually_atTop.1 (hv.eventually (gt_mem_nhds hb))
      filter_upwards [eventually_ge_atTop (u i)] with n hn
      by_cases h : ∃ k, u k = n
      · obtain ⟨k,rfl⟩ := h
        rw [hu.injective.extend_apply]
        exact hi k (hu.le_iff_le.mp hn)
      · rw [Function.extend_apply' _ _ n h]
        simpa using hb
)

theorem Dense733.partition_scale {s : ℕ → ℕ} {x : ℝ}
    (hs : Tendsto s atTop atTop) (hx : Tendsto (fun n : ℕ => (s n : ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => Real.log (PartitionGrowth.p (s n)) / Real.sqrt n)
      atTop (𝓝 (C * Real.sqrt x)) := (
  by
    apply ((use_part_log_limit.comp hs).mul hx.sqrt).congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hp
    simp only [Function.comp_apply,Real.sqrt_div (by positivity : (0:ℝ) ≤ s n)]
    field_simp
)

theorem Dense733.cost_log (m t b j : ℕ) :
    0 < (cost m t b j : ℝ) ∧
    Real.log (cost m t b j) =
      Real.log (PartitionGrowth.p b) + Real.log (PartitionGrowth.p (2*m/j)) +
      ((t:ℝ)+2) * Real.log (j+1 : ℝ) := (
  by
    have h1 : 0 < PartitionGrowth.p b := lt_of_lt_of_le zero_lt_one (use_part_one_le _)
    have h2 : 0 < PartitionGrowth.p (2*m/j) := lt_of_lt_of_le zero_lt_one (use_part_one_le _)
    rw [cost,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    change 0 < PartitionGrowth.p b * PartitionGrowth.p (2*m/j) * ((j:ℝ)+1)^(t+2) ∧ _
    refine ⟨by positivity,?_⟩
    unfold PartitionGrowth.p at *
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul h1.ne' h2.ne',
      Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
)

theorem Dense733.light_split (n t b : ℕ) :
    g n = (light n t b).ncard + (saturated n t b).ncard := (
  by
    have hs : light n t b ⊆ boundedLists n := fun _ h => h.1
    have ht : saturated n t b = boundedLists n \ light n t b := by
      ext X
      simp only [saturated,light,Set.mem_setOf_eq,Set.mem_diff]
      rw [← not_lt]
      tauto
    rw [ht,Set.ncard_diff hs ((use_sandwich n).1.subset hs)]
    exact (Nat.add_sub_of_le (Set.ncard_le_ncard hs (use_sandwich n).1)).symm
)

theorem Dense733.gap {d : ℕ} (hd : 2 ≤ d) :
    C * Real.sqrt (2 * scale d - 1/(d:ℝ)) < K * Real.sqrt (scale d) := (
  by
    have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hp : 0 < (d:ℝ) := by linarith
    have hx : (1:ℝ)/d ≤ 1/2 := by gcongr
    have hC : 0 < C := by unfold C; positivity
    have he : K = C * Real.sqrt 2 := use_evaluate.symm
    rw [he,mul_assoc,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hC
    · unfold scale
      linarith
    · exact sub_lt_self _ (by positivity)
)

theorem Dense733.seed_fraction {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => (seed n d : ℝ) / n) atTop (𝓝 (scale d)) := (
  by
    apply ((use_div_scale d (by omega)).const_sub 1).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [seed,Nat.cast_sub (Nat.div_le_self _ _),sub_div,div_self (by positivity)]
)

theorem Dense733.bundle_le (M : Multiset ℕ) (t d : ℕ) :
    d • bundles M t d ≤ M := (
  by
    apply Multiset.le_iff_count.mpr
    intro j
    rw [Multiset.count_nsmul,bundle_count]
    split
    · rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    · simp
)

theorem Dense733.bundle_lower {M : Multiset ℕ} (hm : ∀ j ∈ M, 3 ≤ j)
    (t d : ℕ) (j : ℕ) (hj : j ∈ bundles M t d) : 2 ≤ j := (
  by
    have h := Multiset.count_pos.mpr hj
    rw [bundle_count] at h
    by_contra! hh
    have hz : M.count j = 0 := Multiset.count_eq_zero_of_notMem (fun h => hh.not_ge
      (le_trans (by decide : 2 ≤ 3) (hm j h)))
    simp [hz] at h
)

theorem Dense733.mod_recover {M N : Multiset ℕ} {t d : ℕ} (hd : 0 < d)
    (hb : bundles M t d = bundles N t d) (hr : residues M t d = residues N t d)
    {j : ℕ} (hj : j < t+2) : M.count j = N.count j := (
  by
    have hu := congrArg (Multiset.count j) hb
    rw [bundle_count,bundle_count,if_pos hj,if_pos hj] at hu
    have hv := congrArg Fin.val (congrFun hr ⟨j,hj⟩)
    change M.count j % d % (d+1) = N.count j % d % (d+1) at hv
    rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hd) (Nat.lt_succ_self d)),
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hd) (Nat.lt_succ_self d))] at hv
    exact (Nat.div_add_mod (M.count j) d).symm.trans
      (by rw [hu,hv,Nat.div_add_mod])
)

theorem Dense733.long_sum {X : List ℕ} {n t : ℕ} (hx : X ∈ boundedLists n) (ht : 2 ≤ t) :
    (long (core X) t).sum ≤ mass X t := (
  by
    rw [use_core_sum (use_subset_lists n hx) ht]
    apply sum_le
    exact Multiset.map_le_map (Multiset.filter_le _ _)
)

theorem Dense733.room_left {e : ℕ → ℕ} {d : ℕ} (hd : 2 ≤ d)
    (he : Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, cutoff e n * (6*((n/d).sqrt+1)) < n/d := (
  by
    have hh : Tendsto (fun n : ℕ => (cutoff e n : ℝ) / Real.sqrt n * 12) atTop (𝓝 0) := by
      simpa using (cutoff_rate he).mul_const 12
    have h := hh.eventually_lt (use_div_scale d (by omega)) (by positivity)
    filter_upwards [h,eventually_ge_atTop 1] with n hn hn'
    have h1 : 0 < Real.sqrt (n:ℝ) := by positivity
    have h2 : 0 < (n:ℝ) := by positivity
    have hn1 : 1 ≤ Real.sqrt (n:ℝ) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      simpa using hn'
    have h3 : ((n/d).sqrt : ℝ) ≤ Real.sqrt n := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [sq]
      exact_mod_cast (Nat.sqrt_le (n/d)).trans (Nat.div_le_self n d)
    have h4 : (cutoff e n : ℝ) * (12 * Real.sqrt n) < ((n/d:ℕ):ℝ) := by
      calc
        _ = (cutoff e n : ℝ) / Real.sqrt n * 12 * n := by
          field_simp
          rw [Real.sq_sqrt h2.le]
        _ < _ := (lt_div_iff₀ h2).mp hn
    have h5 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show 6 * (((n/d).sqrt:ℝ)+1) ≤ 12 * Real.sqrt n by linarith)
      (show 0 ≤ (cutoff e n:ℝ) by positivity)) h4
    exact_mod_cast h5
)

theorem Dense733.budget_large {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n => budget n d) atTop atTop := (
  by
    refine tendsto_atTop_mono ?_ (seed_large hd)
    intro n
    have h : n/d ≤ n/2 := Nat.div_le_div_left hd (by decide)
    unfold budget seed
    omega
)

theorem Dense733.uniformize {P : ℕ → ℕ → Prop}
    (h : ∀ e : ℕ → ℕ, Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, P n (e n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ δ*n → P n k := (
  by
    by_contra! hn
    have hbad : ∀ i N : ℕ, ∃ n : ℕ, N < n ∧ ∃ k : ℕ, (k:ℝ)/n ≤ 1/((i:ℝ)+1) ∧ ¬P n k := by
      intro i N
      obtain ⟨n,hn',k,hk,hp⟩ := frequently_atTop.1 (hn (1/((i:ℝ)+1)) (by positivity)) (N+1)
      exact ⟨n,hn',k,(div_le_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0:ℝ) < n)).mpr hk,hp⟩
    choose r hr hu using hbad
    let u : ℕ → ℕ := Nat.rec (r 0 0) (fun i x => r (i+1) x)
    have hmono : StrictMono u := strictMono_nat_of_lt_succ (fun i => hr (i+1) (u i))
    have hh : ∀ i : ℕ, ∃ k : ℕ, (k:ℝ)/(Nat.cast (u i) : ℝ) ≤ 1/((i:ℝ)+1) ∧ ¬P (u i) k := by
      intro i
      cases i with
      | zero => exact hu 0 0
      | succ i => exact hu (i+1) (u i)
    choose v hv hf using hh
    have ht : Tendsto (fun i : ℕ => (v i:ℝ)/(Nat.cast (u i) : ℝ)) atTop (𝓝 0) :=
      squeeze_zero (fun i => by positivity) hv tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨i,hi⟩ := (hmono.tendsto_atTop.eventually (h _ (extend_zero hmono ht))).exists
    rw [hmono.injective.extend_apply] at hi
    exact hf i hi
)

theorem Dense733.pick_size {d : ℕ} (hd : 2 ≤ d) :
    ∃ j : ℕ, 0 < j ∧ C * Real.sqrt (2*scale d - 1/d) +
      C * Real.sqrt (2*scale d/j) < K * Real.sqrt (scale d) := (
  by
    have hv : Tendsto (fun j : ℕ => 2*scale d / j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := (hv.sqrt.const_mul C).const_add (C * Real.sqrt (2*scale d - 1/d))
    rw [Real.sqrt_zero,mul_zero,add_zero] at h
    exact ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds (gap hd)))).exists
)

theorem Dense733.budget_fraction {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => (budget n d : ℝ) / n) atTop (𝓝 (2*scale d - 1/d)) := (
  by
    apply (((seed_fraction hd).const_mul 2).sub (use_div_scale d (by omega))).congr'
    filter_upwards with n
    have h : n/d ≤ n/2 := Nat.div_le_div_left hd (by decide)
    have hn : n/d ≤ 2*seed n d := by unfold seed;omega
    rw [budget,Nat.cast_sub hn,Nat.cast_mul,Nat.cast_ofNat,sub_div,mul_div_assoc]
)

theorem Dense733.secondary {d j : ℕ} (hd : 2 ≤ d) (hj : 0 < j) :
    Tendsto (fun n : ℕ => Real.log (PartitionGrowth.p (2*seed n d / j)) / Real.sqrt n)
      atTop (𝓝 (C * Real.sqrt (2*scale d / j))) := (
  by
    have hu : Tendsto (fun n => 2 * seed n d) atTop atTop :=
      tendsto_atTop_mono (fun n => by omega) (seed_large hd)
    have hv : Tendsto (fun n => 2 * seed n d / j) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [hu.eventually (eventually_ge_atTop (b*j))] with n hn
      exact (Nat.le_div_iff_mul_le hj).mpr hn
    apply partition_scale hv
    have h1 := ((use_div_scale j hj).comp hu).mul ((seed_fraction hd).const_mul 2)
    rw [show 1 / (j:ℝ) * (2*scale d) = 2*scale d/j by ring] at h1
    apply h1.congr'
    filter_upwards [(seed_large hd).eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
)

theorem Dense733.bundle_sum {M : Multiset ℕ} {n d : ℕ} (h : M.sum ≤ 2*n) (t : ℕ)
    (hd : 0 < d) : (bundles M t d).sum ≤ 2*n/d := (
  by
    have he := (sum_le (bundle_le M t d)).trans h
    rw [Multiset.sum_nsmul,smul_eq_mul] at he
    rw [Nat.le_div_iff_mul_le hd,mul_comm]
    exact he
)

theorem Dense733.recover_all {M N : Multiset ℕ} {t d : ℕ} (hd : 0 < d)
    (hl : long M t = long N t) (hb : bundles M t d = bundles N t d)
    (hr : residues M t d = residues N t d) : M = N := (
  by
    ext j
    by_cases hj : j < t+2
    · exact mod_recover hd hb hr hj
    have h : M.filter (t+2 ≤ ·) = N.filter (t+2 ≤ ·) := by
      rw [← long_back,← long_back,hl]
    have h1 : t+2 ≤ j := le_of_not_gt hj
    simpa only [Multiset.count_filter,if_pos h1] using congrArg (Multiset.count j) h
)

theorem Dense733.cost_limit {e : ℕ → ℕ} {d j : ℕ} (hd : 2 ≤ d) (hj : 0 < j)
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (cost (seed n d) (cutoff e n) (budget n d) j) / Real.sqrt n)
      atTop (𝓝 (C * Real.sqrt (2 * scale d - 1 / d) + C * Real.sqrt (2 * scale d / j))) := (
  by
    have ha := partition_scale (budget_large hd) (budget_fraction hd)
    have hb := secondary hd hj
    have h2 : Tendsto (fun n : ℕ => (2:ℝ)/Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hh := (ha.add hb).add (((cutoff_rate he).add h2).mul_const (Real.log ((j:ℝ)+1)))
    rw [zero_add,zero_mul,add_zero] at hh
    apply hh.congr
    intro n
    rw [(cost_log _ _ _ _).2]
    ring
)

theorem Dense733.code_exists {X : List ℕ} {n t b d : ℕ} (ht : 2 ≤ t) (hd : 0 < d)
    (hx : X ∈ light n t b) :
    ∃ z : b.Partition × (2*n/d).Partition × (Fin (t+2) → Fin (d+1)),
      z.1.parts.filter (2 ≤ ·) = long (core X) t ∧
      z.2.1.parts.filter (2 ≤ ·) = bundles (core X) t d ∧
      z.2.2 = residues (core X) t d := (
  by
    obtain ⟨ha,hb⟩ := hx
    have hm : ∀ j ∈ core X, 3 ≤ j := fun _ hj => (Multiset.mem_filter.mp hj).2
    obtain ⟨p,hp⟩ := pack (long_lower (core X) t) ((long_sum ha ht).trans hb.le)
    obtain ⟨q,hq⟩ := pack (bundle_lower hm t d) (bundle_sum (use_incidence_core ha) t hd)
    exact ⟨(p,q,_),hp,hq,rfl⟩
)

theorem Dense733.light_upper {n t b d : ℕ} (ht : 2 ≤ t) (hd : 0 < d) :
    (light n t b).ncard ≤ cost n t b d := (
  by
    choose z hz using fun X : light n t b => code_exists ht hd X.property
    have hi : Function.Injective z := by
      intro X Y he
      apply Subtype.ext
      apply use_core_inj n (use_subset_lists n X.property.1) (use_subset_lists n Y.property.1)
      apply recover_all (t:=t) hd
      · rw [← (hz X).1,← (hz Y).1,he]
      · rw [← (hz X).2.1,← (hz Y).2.1,he]
      · rw [← (hz X).2.2,← (hz Y).2.2,he]
    have hf : (light n t b).Finite := (use_sandwich n).1.subset (fun _ h => h.1)
    letI := hf.fintype
    simpa only [cost,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_assoc] using
      Fintype.card_le_of_injective z hi
)

theorem Dense733.finite_sum {m r t e d : ℕ} (hd : 0 < d) (ht : 2 ≤ t) (he : e ≤ t^2)
    (hr : t*(6*(r.sqrt+1)) < r) :
    g m ≤ cost m t (2*m-r) d + (missed (m+r) e).ncard := (
  by
    rw [light_split m t (2*m-r)]
    exact Nat.add_le_add (light_upper ht hd) (use_transfer ht he hr)
)

theorem Dense733.combined {e : ℕ → ℕ} {d j : ℕ} (hd : 2 ≤ d) (hj : 0 < j)
    (he : Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, g (seed n d) ≤
      cost (seed n d) (cutoff e n) (budget n d) j + (missed n (e n)).ncard := (
  by
    filter_upwards [room_left hd he] with n hn
    have h := finite_sum (m:=seed n d) hj (cutoff_bounds e n).1 (cutoff_bounds e n).2 hn
    rw [show seed n d + n/d = n from Nat.sub_add_cancel (Nat.div_le_self _ _)] at h
    exact h
)

theorem Dense733.half {e : ℕ → ℕ} {d : ℕ} (hd : 2 ≤ d)
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, g (seed n d) < 2 * (missed n (e n)).ncard := (
  by
    obtain ⟨j,hj,hgap⟩ := pick_size hd
    have hb := use_g_scale (seed_large hd) (seed_fraction hd)
    have h := twice_small hgap (cost_limit hd hj he) hb
      (fun n => (cost_log _ _ _ _).1)
      (fun n => by exact_mod_cast (use_sandwich (seed n d)).2.1)
    filter_upwards [h,combined hd hj he] with n hu hv
    omega
)

theorem Dense733.eventual {e : ℕ → ℕ} {a : ℝ} (ha : a < K)
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, a < leftRate e n := (
  by
    obtain ⟨d,hd,hg⟩ := ((eventually_ge_atTop 2).and
      (seed_limit.eventually (lt_mem_nhds ha))).exists
    have hb := use_g_scale (seed_large hd) (seed_fraction hd)
    have hz : Tendsto (fun n : ℕ => Real.log 2 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hs := hb.sub hz
    rw [sub_zero] at hs
    filter_upwards [half hd he,hs.eventually (lt_mem_nhds hg),eventually_gt_atTop 0] with n hn hu ht
    have hp := (use_sandwich (seed n d)).2.1
    have hm : 0 < (missed n (e n)).ncard := by omega
    have h1 : 0 < (g (seed n d) : ℝ) := by exact_mod_cast hp
    have h2 : (g (seed n d) : ℝ) < 2 * (missed n (e n)).ncard := by exact_mod_cast hn
    have hx := Real.log_lt_log h1 h2
    rw [Real.log_mul (by norm_num) (by positivity)] at hx
    rw [← sub_div] at hu
    exact hu.trans (div_lt_div_of_pos_right (by linarith) (by positivity : 0 < Real.sqrt (n:ℝ)))
)

theorem Dense733.abundance {e : ℕ → ℕ} {a : ℝ} (ha : a < K)
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (a * Real.sqrt n) < ((missed n (e n)).ncard : ℝ) := (
  by
    filter_upwards [eventual ha he,half (d:=2) le_rfl he,eventually_gt_atTop 0] with n hn hh ht
    have h : 0 < (missed n (e n)).ncard := by omega
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp ((lt_div_iff₀ (by positivity)).mp hn)
)

theorem Dense733.floor_difference {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => max K (leftRate e n) - leftRate e n) atTop (𝓝 0) := (
  by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n => ha.trans_le (sub_nonneg.mpr (le_max_right _ _)))
    · intro a ha
      filter_upwards [eventual (show K-a < K from sub_lt_self _ ha) he] with n hn
      rw [sub_lt_iff_lt_add,max_lt_iff]
      constructor <;> linarith
)

theorem Dense733.uniform_abundance {a : ℝ} (ha : a < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ δ*n →
      Real.exp (a*Real.sqrt n) < ((missed n k).ncard:ℝ) := (
  by
    exact uniformize (P := fun n k => Real.exp (a * Real.sqrt n) < ((missed n k).ncard:ℝ))
      (fun _ he => abundance ha he)
)

theorem Dense733.same_rate {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => rate n - leftRate e n) atTop (𝓝 0) := (
  by
    have h1 : Tendsto (fun n : ℕ => rate n - max K (leftRate e n)) atTop (𝓝 0) :=
      use_difference_zero he
    simpa only [zero_add,sub_add_sub_cancel] using h1.add (floor_difference he)
)

theorem Dense733.limit_transfer {e : ℕ → ℕ} {L : ℝ}
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto rate atTop (𝓝 L) ↔ Tendsto (leftRate e) atTop (𝓝 L) := (
  by
    constructor
    · intro h
      simpa only [sub_zero,sub_sub_cancel] using h.sub (same_rate he)
    · intro h
      simpa only [zero_add,sub_add_cancel] using (same_rate he).add h
)

theorem Dense733.share_log {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (((missed n (e n)).ncard:ℝ) / f n) / Real.sqrt n)
      atTop (𝓝 0) := (
  by
    have h := (same_rate he).neg
    rw [neg_zero] at h
    apply h.congr'
    filter_upwards [half (d:=2) le_rfl he] with n hn
    have hp : 0 < (missed n (e n)).ncard := by omega
    have hf : 0 < f n := (use_sandwich n).2.1.trans (use_sandwich n).2.2
    change -(Real.log (f n) / Real.sqrt n - Real.log (missed n (e n)).ncard / Real.sqrt n) = _
    rw [Real.log_div (by positivity) (by positivity),sub_div,neg_sub]
)

theorem Dense733.share_lower {e : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (he : Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-a * Real.sqrt n) < ((missed n (e n)).ncard:ℝ) / f n := (
  by
    filter_upwards [(share_log he).eventually (lt_mem_nhds (neg_lt_zero.mpr ha)),
      half (d:=2) le_rfl he,eventually_gt_atTop 0] with n hn hh ht
    have hp : 0 < (missed n (e n)).ncard := by omega
    have hf : 0 < f n := (use_sandwich n).2.1.trans (use_sandwich n).2.2
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp ((lt_div_iff₀ (by positivity)).mp hn)
)

theorem Dense733.uniform_share {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ δ*n →
      Real.exp (-a*Real.sqrt n) < ((missed n k).ncard:ℝ) / f n := (
  by
    exact uniformize (P := fun n k => Real.exp (-a * Real.sqrt n) < ((missed n k).ncard:ℝ) / f n)
      (fun _ he => share_lower ha he)
)
