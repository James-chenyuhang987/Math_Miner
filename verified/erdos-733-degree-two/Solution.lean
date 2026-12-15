import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733
open scoped Topology Classical

theorem Square733.height_le (S : Multiset ℕ) (j : ℕ) : height S j ≤ S.card := (
  by
    exact Multiset.card_le_card (Multiset.filter_le _ _)
)

theorem Square733.jump (S : Multiset ℕ) (i : ℕ) :
    height S i = height S (i+1) + S.count (i+1) := (
  by
    induction S using Multiset.induction_on with
    | empty => simp [height]
    | @cons j S ih =>
      simp only [height,Multiset.filter_cons,Multiset.count_cons] at ih ⊢
      split_ifs <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] <;> omega
)

theorem Square733.cost_square {S U V : Multiset ℕ} {k : ℕ} (h : rectangle S k U V) :
    k^2 + U.sum + V.sum = S.sum := (
  by
    rw [h.1, Multiset.sum_add, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
      h.2.1,smul_eq_mul,show (fun x : ℕ => x) = id from rfl,Multiset.map_id]
    ring
)

theorem Square733.height_anti (M : Multiset ℕ) : Antitone (height M) := (
  by
    intro i j h
    apply Multiset.card_le_card
    apply Multiset.le_iff_count.mpr
    intro x
    simp only [Multiset.count_filter]
    split_ifs <;> omega
)

theorem Square733.card_weight {S : Multiset ℕ} {b : ℕ} (h : ∀ j ∈ S, b ≤ j) :
    b * S.card ≤ S.sum := (
  by
    have e := Multiset.sum_map_le_sum_map (s := S) (fun _ => b) id h
    rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm, Multiset.map_id] at e
    exact e
)

theorem Square733.split_tags {N : ℕ} {U V : Multiset ℕ} (hv : ∀ j ∈ V, 0 < j) :
    (tags N U V).filter (fun j => j%2=0) = (columns N U).map (fun j => 2*j) := (
  by
    rw [tags,Multiset.filter_add,Multiset.filter_map,Multiset.filter_map,
      Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr, Multiset.map_zero, add_zero]
    · intro j hj
      have := hv j hj
      simp only [Function.comp_apply]
      omega
    · intro j _
      simp
)

theorem Square733.side_le {m k : ℕ} {M : Multiset ℕ} (h : admissible (m^6) k M) :
    k ≤ m^3 ∧ k ≤ 2*m^6 := (
  by
    have h₁ := h.2.1
    have h₂ : k ≤ m^3 := by
      by_contra! hn
      have he := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
      rw [← pow_mul, show 3*2=6 by rfl] at he
      omega
    exact ⟨h₂,by nlinarith [Nat.zero_le k, show k ≤ k^2 from Nat.le_self_pow (by decide) k]⟩
)

theorem Square733.unmod {R a b : ℕ} (ha : a ≤ R) (hb : b ≤ R)
    (he : Fin.ofNat (R+1) a = Fin.ofNat (R+1) b) : a=b := (
  by
    have h := congrArg Fin.val he
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)] using h
)

theorem Square733.key_count (m : ℕ) : Fintype.card (Key m) = loss m := (
  by
    simp only [Key,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,loss]
    rw [← pow_add]
    conv_lhs => lhs; rw [← pow_one (2*m^6+1)]
    rw [← pow_add]
    congr 1
    omega
)

theorem Square733.shift_height (m i : ℕ) (S : Multiset ℕ) :
    height (shiftDown m S) i = height S (i+m) := (
  by
    rw [height,shiftDown,Multiset.filter_map,Multiset.card_map,height]
    congr 1
    apply Multiset.filter_congr
    intro x _
    change i < x-m ↔ _
    omega
)

theorem Square733.main_cost (k : ℕ) :
    (2*k+3).choose 2 + 3*(2*k+3) = 2*k^2 + 11*k + 12 := (
  by
    rw [Nat.choose_two_right,show 2*k+3-1 = 2*k+2 by omega,
      show (2*k+3)*(2*k+2) = (2*k^2+5*k+3)*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring
)

theorem Square733.shift_back (m : ℕ) (N : Multiset ℕ) :
    small (m+3) (shiftDown m (high m N)) = (high m N).map (·+3) := (
  by
    rw [small,shiftDown,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    have h : m^2 ≤ i := (Multiset.mem_filter.mp hi).2
    have := Nat.le_self_pow (by decide : 2 ≠ 0) m
    change i-m+(m+3) = i+3
    omega
)

theorem Square733.large_fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β]
    (z : α → β) : ∃ y : β, Fintype.card α ≤ Fintype.card β * Fintype.card {x // z x=y} := (
  by
    have hp : 0 < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
    let b : ℝ := Fintype.card α / (Fintype.card β : ℝ)
    have he : Fintype.card β • b ≤ (Fintype.card α : ℝ) := by
      rw [nsmul_eq_mul,show b = _ from rfl, mul_div_cancel₀ _ hp.ne']
    obtain ⟨y,hy⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card z he
    refine ⟨y, ?_⟩
    rw [Fintype.card_subtype]
    unfold b at hy
    rw [div_le_iff₀ hp, mul_comm] at hy
    exact_mod_cast hy
)

theorem Square733.log_cost :
    Tendsto (fun m : ℕ => Real.log (loss m) / (m:ℝ)^3) atTop (𝓝 0) := (
  by
    have ht : Tendsto (fun m : ℕ => Real.log m / (m:ℝ)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,Real.rpow_one] using h
    have h1 : Tendsto (fun m : ℕ => Real.log 3 / (m:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hu : Tendsto (fun m : ℕ => 5 * (Real.log 3 / (m:ℝ) + 6 * (Real.log m / (m:ℝ))))
        atTop (𝓝 0) := by simpa using ((h1.add (ht.const_mul 6)).const_mul 5)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun m => div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hx : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have h2 := one_le_pow₀ (n := 2) hx
    have h6 := one_le_pow₀ (n := 6) hx
    simp only [loss,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Real.log_pow]
    have he : Real.log (2*(m:ℝ)^6+1) ≤ Real.log 3 + 6 * Real.log m := by
      have hh := Real.log_le_log (by positivity : 0 < 2*(m:ℝ)^6+1)
        (show 2*(m:ℝ)^6+1 ≤ 3*(m:ℝ)^6 by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hh
      norm_num at hh
      exact hh
    calc
      _ ≤ 5 * (m:ℝ)^2 * (Real.log 3 + 6 * Real.log m) / (m:ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul (by linarith) he
          (Real.log_nonneg (by linarith)) (by positivity)) (by positivity)
      _ = _ := by field_simp
)

theorem Square733.budget_scale :
    Tendsto (fun m : ℕ => Real.sqrt (allowance (m+1)) / (m:ℝ)^3)
      atTop (𝓝 (Real.sqrt 2)) := (
  by
    have ht : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht' : Tendsto (fun m : ℕ => 1+1/(m:ℝ)) atTop (𝓝 1) := by
      simpa using ht.const_add 1
    have h : Tendsto (fun m : ℕ =>
        2*(1+1/(m:ℝ))^6 + 40*(1+1/(m:ℝ))^5*(1/m)) atTop (𝓝 2) := by
      simpa using ((ht'.pow 6).const_mul 2).add (((ht'.pow 5).const_mul 40).mul ht)
    apply h.sqrt.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [allowance,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one]
    rw [show 2*(1+1/(m:ℝ))^6 + 40*(1+1/(m:ℝ))^5*(1/m) =
      (2*((m:ℝ)+1)^6 + 40*((m:ℝ)+1)^5) / ((m:ℝ)^3)^2 by field_simp]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
)

theorem Square733.allowance_strict : StrictMono allowance := (
  by
    intro i j hij
    have h1 := Nat.pow_lt_pow_left hij (by decide : 6 ≠ 0)
    have h2 := Nat.pow_lt_pow_left hij (by decide : 5 ≠ 0)
    unfold allowance
    omega
)

theorem Square733.improved : constant < constant * Real.sqrt 2 := (
  by
    have hc : 0 < constant := by unfold constant; positivity
    have hs : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact lt_mul_of_one_lt_right hc hs
)

theorem Square733.evaluate : constant * Real.sqrt 2 = 2 * Real.pi / Real.sqrt 3 := (
  by
    rw [constant, mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2/3),
      show (2:ℝ)/3*2=4/3 by norm_num, Real.sqrt_div (by norm_num)]
    rw [show Real.sqrt 4 = 2 by norm_num]
    ring
)

theorem Square733.columns_step (k : ℕ) (M : Multiset ℕ) :
    columns (k+1) M = height M 0 ::ₘ columns k (stripOne M) := (
  by
    rw [columns, use_range_zero, Multiset.map_cons, Multiset.map_map, columns]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    exact (use_strip_height M i).symm
)

theorem Square733.rate_compare (n : ℕ) : density n ≤ rate n := (
  by
    have hg : 1 ≤ (g n : ℝ) := by exact_mod_cast (use_sandwich n).2.1
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (show (g n : ℝ) ≤ (f n : ℝ) by exact_mod_cast (use_sandwich n).2.2)) (Real.sqrt_nonneg _)
)

theorem Square733.growth_scale :
    Tendsto (fun m : ℕ => Real.log (PartitionGrowth.p (m^6)) / (m:ℝ)^3)
      atTop (𝓝 constant) := (
  by
    have h := use_part_log_limit.comp (tendsto_pow_atTop (α := ℕ) (by decide : 6 ≠ 0))
    apply h.congr'
    filter_upwards with m
    simp only [Function.comp_apply, Nat.cast_pow]
    rw [show (m:ℝ)^6 = ((m:ℝ)^3)^2 by ring,Real.sqrt_sq (by positivity)]
)

theorem Square733.upper_scale :
    Tendsto (fun n : ℕ => Real.log (PartitionGrowth.p (2*n)) / Real.sqrt n)
      atTop (𝓝 (constant * Real.sqrt 2)) := (
  by
    have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun _ => by simp; omega) tendsto_id
    apply ((use_part_log_limit.comp ht).mul_const (Real.sqrt 2)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
)

theorem Square733.square_side (S : Multiset ℕ) :
    ∃ k : ℕ, height S k ≤ k ∧ k ≤ height S k + S.count k := (
  by
    have h : ∃ k, height S k ≤ k := ⟨S.card, height_le S _⟩
    let k := Nat.find h
    refine ⟨k, Nat.find_spec h, ?_⟩
    by_cases hk : k = 0
    · omega
    have hh : ¬height S (k-1) ≤ k-1 := Nat.find_min h (show k-1<k by omega)
    rw [jump, show k-1+1=k by omega] at hh
    omega
)

theorem Square733.head_max {k i : ℕ} {M : Multiset ℕ} (h : i ∈ columns k M) :
    i ≤ height M 0 := (
  by
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h
    exact height_anti M (Nat.zero_le x)
)

theorem Square733.arm_bounds {N k : ℕ} {q : N.Partition} {U V : Multiset ℕ}
    (h : rectangle q.parts k U V) :
    (∀ j ∈ U, j ≤ N) ∧ (∀ j ∈ V, 0 < j) ∧ V.card ≤ N := (
  by
    have hc := cost_square h
    rw [q.parts_sum] at hc
    have hp : ∀ j ∈ V, 0 < j := by
      intro j hj
      apply q.parts_pos
      rw [h.1]
      exact Multiset.mem_add.mpr (Or.inr hj)
    refine ⟨fun j hj => (Multiset.le_sum_of_mem hj).trans (by omega),hp, ?_⟩
    have hb := card_weight (b := 1) hp
    omega
)

theorem Square733.high_bound {m k : ℕ} {M : Multiset ℕ} (hm : 0 < m)
    (h : admissible (m^6) k M) :
    2*k^2 + (high m M).sum ≤ 2*m^6 ∧ (high m M).card ≤ 2*m^4 ∧
    ∀ j ∈ high m M, m ≤ j ∧ j ≤ 2*k := (
  by
    have hh : (high m M).sum ≤ M.sum := by
      have he := congrArg Multiset.sum (Multiset.filter_add_not (m^2 ≤ ·) M)
      rw [Multiset.sum_add] at he
      exact le_trans (Nat.le_add_right _ _) he.le
    have hl : ∀ j ∈ high m M, m^2 ≤ j := fun j hj => (Multiset.mem_filter.mp hj).2
    have hc := (card_weight hl).trans hh
    have hv := h.2.1
    refine ⟨by omega,?_,fun j hj => ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) m).trans (hl j hj),
      h.1 j (Multiset.mem_filter.mp hj).1⟩⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    rw [show m^2*(2*m^4)=2*m^6 by ring]
    omega
)

theorem Square733.aligned {m k l : ℕ} {M N : Multiset ℕ} (hM : admissible (m^6) k M)
    (hN : admissible (m^6) l N) (he : key m k M = key m l N) :
    k=l ∧ (∀ i < m^2, M.count i = N.count i) ∧
      ∀ i ≤ 2*m^2, height (high m M) (i*m) = height (high m N) (i*m) := (
  by
    simp only [key,Prod.mk.injEq] at he
    refine ⟨unmod (side_le hM).2 (side_le hN).2 he.1, ?_, ?_⟩
    · intro i hi
      exact unmod ((Multiset.count_le_card i M).trans hM.2.2)
        ((Multiset.count_le_card i N).trans hN.2.2) (congrFun he.2.1 ⟨i,hi⟩)
    · intro i hi
      have use_bound (S : Multiset ℕ) : height (high m S) (i*m) ≤ S.card :=
        (height_le _ _).trans (Multiset.card_le_card (Multiset.filter_le _ _))
      exact unmod ((use_bound M).trans hM.2.2) ((use_bound N).trans hN.2.2)
        (congrFun he.2.2 ⟨i,Nat.lt_succ_of_le hi⟩)
)

theorem Square733.discern {m k : ℕ} {M N : Multiset ℕ}
    (hN : admissible (m^6) k N) :
    (small (m+3) (shiftDown m (high m N)) + big (2*k+3) (high m M)).filter (· ≤ 2*k+3) =
      (high m N).map (·+3) := (
  by
    rw [shift_back,Multiset.filter_add,Multiset.filter_eq_self.mpr,Multiset.filter_eq_nil.mpr,add_zero]
    · intro j hj
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hj
      omega
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
      have := hN.1 i (Multiset.mem_filter.mp hi).1
      omega
)

theorem Square733.columns_sum {k : ℕ} {M : Multiset ℕ} (h : ∀ j ∈ M, j ≤ k) :
    (columns k M).sum = M.sum := (
  by
    induction k generalizing M with
    | zero => simp [columns, (use_zero_strip h).2]
    | succ k ih =>
      rw [columns_step, Multiset.sum_cons, ih (use_strip_bound h), add_comm, use_strip_sum]
)

theorem Square733.lower_scale :
    Tendsto (fun m : ℕ => (2 * (Real.log (PartitionGrowth.p (m^6)) - Real.log (loss m))) /
      Real.sqrt (allowance (m+1))) atTop (𝓝 (constant * Real.sqrt 2)) := (
  by
    have he : 2 * (constant - 0) / Real.sqrt 2 = constant * Real.sqrt 2 := by
      rw [div_eq_iff (by positivity : Real.sqrt 2 ≠ 0),mul_assoc,Real.mul_self_sqrt (by norm_num)]
      ring
    rw [← he]
    apply (((growth_scale.sub log_cost).const_mul 2).div budget_scale (by positivity)).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.div_apply]
    rw [← sub_div, ← mul_div_assoc, div_div_div_cancel_right₀ (by positivity : (m:ℝ)^3 ≠ 0)]
)

theorem Square733.split_square (S : Multiset ℕ) : ∃ k U V, rectangle S k U V := (
  by
    obtain ⟨k,hk,hh⟩ := square_side S
    let W := S.filter (k < ·)
    let L := S.filter (fun j => ¬ k < j)
    let Z := Multiset.replicate (k - W.card) k
    have hz : Z ≤ L := by
      apply Multiset.le_iff_count.mpr
      intro j
      rw [show Z = _ from rfl, Multiset.count_replicate, show L = _ from rfl, Multiset.count_filter]
      change k ≤ W.card + S.count k at hh
      by_cases hj : j = k
      · subst j; simp; omega
      · simp [Ne.symm hj]
    obtain ⟨V,hv⟩ := Multiset.le_iff_exists_add.mp hz
    let T := W + Z
    have ht : S = T + V := by
      unfold T
      rw [add_assoc, ← hv]
      exact (Multiset.filter_add_not _ S).symm
    have he : (T.map (·-k)).map (·+k) = T := by
      rw [Multiset.map_map]
      refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
      intro j hj
      change j-k+k=j
      rcases Multiset.mem_add.mp hj with hj|hj
      · exact Nat.sub_add_cancel (le_of_lt (Multiset.mem_filter.mp hj).2)
      · simp [(Multiset.mem_replicate.mp hj).2]
    refine ⟨k,T.map (·-k), V, ?_, ?_, ?_⟩
    · rw [he,ht]
    · rw [Multiset.card_map, show T = _ from rfl, Multiset.card_add,
        show Z = _ from rfl, Multiset.card_replicate]
      exact Nat.add_sub_of_le hk
    · intro j hj
      have h : j ∈ L := by rw [hv]; exact Multiset.mem_add.mpr (Or.inr hj)
      exact le_of_not_gt (Multiset.mem_filter.mp h).2
)

theorem Square733.column_recovery {k : ℕ} {M N : Multiset ℕ}
    (hm : ∀ j ∈ M, j ≤ k) (hn : ∀ j ∈ N, j ≤ k)
    (he : columns k M = columns k N) : M.filter (0 < ·) = N.filter (0 < ·) := (
  by
    induction k generalizing M N with
    | zero =>
      rw [Multiset.filter_eq_nil.mpr (fun j hj => not_lt.mpr (hm j hj)),
          Multiset.filter_eq_nil.mpr (fun j hj => not_lt.mpr (hn j hj))]
    | succ k ih =>
      have h₁ (S : Multiset ℕ) : height S 0 ∈ columns (k+1) S := by
        rw [columns_step]
        exact Multiset.mem_cons_self _ _
      have hz : height M 0 = height N 0 :=
        le_antisymm (head_max (he ▸ h₁ M : height M 0 ∈ columns (k+1) N))
          (head_max (he.symm ▸ h₁ N : height N 0 ∈ columns (k+1) M))
      rw [columns_step,columns_step,hz, Multiset.cons_inj_right] at he
      have hc : (stripOne M).card = (stripOne N).card := by rw [(use_strip_card M).1,(use_strip_card N).1,hz]
      have eq := ih (use_strip_bound hm) (use_strip_bound hn) he
      have hr : stripOne M = stripOne N := by
        have e := congrArg Multiset.card eq
        change height (stripOne M) 0 = height (stripOne N) 0 at e
        rw [← (use_strip_card _).1, ← (use_strip_card _).1] at e
        have hh : (stripOne M).count 0 = (stripOne N).count 0 := by
          have := (use_strip_card (stripOne M)).2
          have := (use_strip_card (stripOne N)).2
          omega
        have dec (S : Multiset ℕ) : S = S.filter (0 < ·) + Multiset.replicate (S.count 0) 0 := by
          rw [← Multiset.filter_eq']
          have h : S.filter (fun x => x=0) = S.filter (fun x => ¬0<x) :=
            Multiset.filter_congr fun x _ => by omega
          rw [h,Multiset.filter_add_not]
        rw [dec (stripOne M), dec (stripOne N), eq, hh]
      have dec (S : Multiset ℕ) : (stripOne S).map Nat.succ = S.filter (0 < ·) := by
        rw [stripOne,Multiset.map_map]
        refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
        intro j hj
        exact Nat.succ_pred_eq_of_pos (Multiset.mem_filter.mp hj).2
      rw [← dec M, ← dec N, hr]
)

theorem Square733.afford {m k l : ℕ} {M N : Multiset ℕ} (hm : 0 < m)
    (hM : admissible (m^6) k M) (hN : admissible (m^6) l N) :
    bill (2*k+3) (m+3) (high m M) (shiftDown m (high m N)) ≤ allowance m := (
  by
    have ha := (high_bound hm hM).1
    have hb := (high_bound hm hN).2.1
    have hk := (side_le hM).1
    have ht := Nat.mul_le_mul_left (m+3) hb
    rw [show (m+3)*(2*m^4) = 2*m^5 + 6*m^4 by ring] at ht
    have h1 := Nat.pow_le_pow_right hm (by decide : 3 ≤ 5)
    have h2 := Nat.pow_le_pow_right hm (by decide : 4 ≤ 5)
    have h3 : 0 < m^5 := by positivity
    rw [bill, main_cost, shiftDown,Multiset.card_map,allowance]
    omega
)

theorem Square733.high_inj {m k l : ℕ} {M N : Multiset ℕ} (hM : admissible (m^6) k M)
    (hN : admissible (m^6) l N) (he : key m k M = key m l N)
    (hh : high m M = high m N) : M=N := (
  by
    ext i
    by_cases hi : i < m^2
    · exact (aligned hM hN he).2.1 i hi
    · simpa [high,Multiset.count_filter,not_lt.mp hi] using congrArg (Multiset.count i) hh
)

theorem Square733.dominance {m k l : ℕ} (hm : 0 < m) {M N : Multiset ℕ}
    (hM : admissible (m^6) k M) (hN : admissible (m^6) l N) (he : key m k M = key m l N)
    (i : ℕ) : height (shiftDown m (high m N)) i ≤ height (high m M) i := (
  by
    rw [shift_height]
    by_cases hi : i < 2*m^3
    · let j := i/m+1
      have hj : j ≤ 2*m^2 := by
        have h : i/m < 2*m^2 := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_assoc, ← pow_succ]; exact hi)
        omega
      have h1 : i ≤ j*m := by rw [mul_comm]; exact (Nat.lt_mul_div_succ i hm).le
      have h2 : j*m ≤ i+m := by
        rw [mul_comm, show j = i/m+1 by rfl, mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
      exact (height_anti _ h2).trans (((aligned hM hN he).2.2 j hj).symm.le.trans (height_anti _ h1))
    · have h : height (high m N) (i+m) = 0 := by
        apply Multiset.card_eq_zero.mpr
        apply Multiset.filter_eq_nil.mpr
        intro x hx
        have := hN.1 x (Multiset.mem_filter.mp hx).1
        have := (side_le hN).1
        omega
      simp [h]
)

theorem Square733.tag_mass {N k : ℕ} {q : N.Partition} {U V : Multiset ℕ}
    (h : rectangle q.parts k U V) : admissible N k (tags N U V) := (
  by
    have hc := cost_square h
    rw [q.parts_sum] at hc
    obtain ⟨hu,_,hv⟩ := arm_bounds h
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases Multiset.mem_add.mp hj with hj|hj
      · obtain ⟨j,hj',rfl⟩ := Multiset.mem_map.mp hj
        obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hj'
        have := (height_le U i).trans h.2.1.le
        omega
      · obtain ⟨j,hj',rfl⟩ := Multiset.mem_map.mp hj
        have := h.2.2 j hj'
        omega
    · have double (S : Multiset ℕ) : (S.map (fun j => 2*j)).sum = 2*S.sum := by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons j S ih => simp [ih, mul_add]
      have hodd := Multiset.sum_map_le_sum_map (s := V) (fun j => 2*j-1) (fun j => 2*j)
        (fun _ _ => Nat.sub_le _ _)
      rw [tags,Multiset.sum_add,double,columns_sum hu]
      rw [double] at hodd
      omega
    · simp only [tags,Multiset.card_add,Multiset.card_map,columns,Multiset.card_range]
      omega
)

theorem Square733.columns_inj {k : ℕ} {M N : Multiset ℕ}
    (hm : ∀ j ∈ M, j ≤ k) (hn : ∀ j ∈ N, j ≤ k) (hc : M.card=N.card)
    (he : columns k M = columns k N) : M=N := (
  by
    have h := column_recovery hm hn he
    have hn0 : M.count 0 = N.count 0 := by
      have e := congrArg Multiset.card h
      change height M 0 = height N 0 at e
      rw [← (use_strip_card _).1, ← (use_strip_card _).1] at e
      have h1 := (use_strip_card M).2
      have h2 := (use_strip_card N).2
      omega
    ext j
    by_cases hj : j=0
    · simpa [hj] using hn0
    · simpa [Multiset.count_filter, Nat.pos_of_ne_zero hj] using congrArg (Multiset.count j) h
)

theorem Square733.high_big {m k : ℕ} (hm : 0 < m) {M N : Multiset ℕ}
    (hM : admissible (m^6) k M) (hN : admissible (m^6) k N)
    (he : big (2*k+3) (high m M) = big (2*k+3) (high m N)) : high m M = high m N := (
  by
    have hi (c : ℕ) : Function.Injective (fun j : ℕ => j+c) :=
      fun _ _ h => Nat.add_right_cancel h
    have hb (S : Multiset ℕ) (h : admissible (m^6) k S) :
        ∀ j ∈ high m S, j ≤ 2*k+3 := by
      intro j hj
      have := h.1 j (Multiset.mem_filter.mp hj).1
      omega
    have hh (S : Multiset ℕ) : (high m S).filter (0 < ·) = high m S :=
      Multiset.filter_eq_self.mpr fun _ hj => lt_of_lt_of_le (by positivity : 0 < m^2)
        (Multiset.mem_filter.mp hj).2
    have eq := column_recovery (hb M hM) (hb N hN) (Multiset.map_injective (hi _) he)
    simpa only [hh] using eq
)

theorem Square733.recover_tags {N k : ℕ} {q r : N.Partition} {U V W Z : Multiset ℕ}
    (h : rectangle q.parts k U V) (h' : rectangle r.parts k W Z)
    (he : tags N U V = tags N W Z) : q = r := (
  by
    obtain ⟨hu,hv,_⟩ := arm_bounds h
    obtain ⟨hw,hz,_⟩ := arm_bounds h'
    have hh := split_tags (N := N) (U := U) hv
    rw [he,split_tags hz] at hh
    have hc := Multiset.map_injective (show Function.Injective (fun j : ℕ => 2*j) by
      intro a b heq; change 2*a=2*b at heq; omega) hh
    have h1 := columns_inj hw hu (h'.2.1.trans h.2.1.symm) hc
    subst W
    rw [tags,tags,add_right_inj] at he
    have oddDecode (M : Multiset ℕ) (hm : ∀ j ∈ M, 0 < j) :
        (M.map (fun j => 2*j-1)).map (fun j => (j+1)/2) = M := by
      rw [Multiset.map_map]
      refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
      intro j hj
      have := hm j hj
      change (2*j-1+1)/2 = j
      omega
    apply Nat.Partition.ext
    rw [h.1,h'.1,←oddDecode V hv,←oddDecode Z hz,he]
)

theorem Square733.pair_inj {m k : ℕ} (hm : 0 < m) {M N U V : Multiset ℕ}
    (hM : admissible (m^6) k M) (hN : admissible (m^6) k N)
    (hU : admissible (m^6) k U) (hV : admissible (m^6) k V)
    (h₁ : key m k M = key m k U) (h₂ : key m k N = key m k V)
    (he : small (m+3) (shiftDown m (high m N)) + big (2*k+3) (high m M) =
          small (m+3) (shiftDown m (high m V)) + big (2*k+3) (high m U)) :
    M=U ∧ N=V := (
  by
    have hs := discern (M := M) hN
    rw [he,discern hV] at hs
    have hi : Function.Injective (fun j : ℕ => j+3) := fun _ _ h => Nat.add_right_cancel h
    have hv := high_inj hV hN h₂.symm (Multiset.map_injective hi hs)
    subst V
    rw [add_right_inj] at he
    exact ⟨high_inj hM hU h₁ (high_big hm hM hU he),rfl⟩
)

theorem Square733.fiber_design (m : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (k : ℕ) (M : T → Multiset ℕ),
    Fintype.card (m^6).Partition ≤ loss m * Fintype.card T ∧
      (∀ t, admissible (m^6) k (M t)) ∧
      (∀ t u, key m k (M t) = key m k (M u)) ∧ Function.Injective M := (
  by
    let N := m^6
    choose side U V hs using fun q : N.Partition => split_square q.parts
    let labels := fun q : N.Partition => tags N (U q) (V q)
    let z := fun q : N.Partition => key m (side q) (labels q)
    have use_bound (q : N.Partition) : admissible N (side q) (labels q) := tag_mass (hs q)
    obtain ⟨y,hy⟩ := large_fiber z
    let T := {x // z x=y}
    have hp : 0 < Fintype.card T := by
      have h : 0 < Fintype.card N.Partition := Fintype.card_pos
      exact (Nat.pos_of_mul_pos_left (h.trans_le hy))
    obtain ⟨t⟩ := Fintype.card_pos_iff.mp hp
    let k := side t.val
    have he (u : T) : side u.val = k :=
      (aligned (use_bound u.val) (use_bound t.val) (u.property.trans t.property.symm)).1
    have hh (u : T) : key m k (labels u.val) = y := by rw [← he u]; exact u.property
    rw [key_count] at hy
    refine ⟨T, inferInstance, k, fun u => labels u.val, hy, ?_, fun u v => (hh u).trans (hh v).symm, ?_⟩
    · intro u
      rw [← he u]
      exact use_bound u.val
    · intro u v huv
      apply Subtype.ext
      have h := hs v.val
      rw [show side v.val = side u.val from (he v).trans (he u).symm] at h
      exact recover_tags (hs u.val) h huv
)

theorem Square733.double_family {T : Type} [Fintype T] {m n k : ℕ} (hm : 0 < m)
    (hn : allowance m ≤ n) (M : T → Multiset ℕ) (ha : ∀ t, admissible (m^6) k (M t))
    (hk : ∀ t u, key m k (M t) = key m k (M u)) (hi : Function.Injective M) :
    (Fintype.card T)^2 ≤ g n := (
  by
    rw [sq,← Fintype.card_prod]
    let A := fun t : T × T => high m (M t.1)
    let B := fun t : T × T => shiftDown m (high m (M t.2))
    apply use_pair_count (k := 2*k+3) (v := m+3) (by omega) A B
    · intro t j hj
      have := (ha t.1).1 j (Multiset.mem_filter.mp hj).1
      omega
    · intro t j hj
      obtain ⟨i,hmem,rfl⟩ := Multiset.mem_map.mp hj
      have := (ha t.2).1 i (Multiset.mem_filter.mp hmem).1
      omega
    · exact fun t => dominance hm (ha _) (ha _) (hk _ _)
    · exact fun t => (afford hm (ha _) (ha _)).trans hn
    · intro t u h
      have he := pair_inj hm (ha t.1) (ha t.2) (ha u.1) (ha u.2) (hk _ _) (hk _ _) h
      exact Prod.ext (hi he.1) (hi he.2)
)

theorem Square733.finite_bound {m n : ℕ} (hm : 0 < m) (hn : allowance m ≤ n) :
    (Fintype.card (m^6).Partition)^2 ≤ loss m ^ 2 * g n := (
  by
    obtain ⟨T,I,k,M,hcard,ha,hk,hi⟩ := fiber_design m
    have h := Nat.pow_le_pow_left hcard 2
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ (double_family hm hn M ha hk hi))
)

theorem Square733.log_estimate {m n : ℕ} (hm : 0 < m) (hn : allowance m ≤ n) :
    2 * (Real.log (PartitionGrowth.p (m^6)) - Real.log (loss m)) ≤ Real.log (g n) := (
  by
    have hg : 1 ≤ (g n : ℝ) := by exact_mod_cast (use_sandwich n).2.1
    have hp : 1 ≤ PartitionGrowth.p (m^6) := use_part_one_le _
    have hl : 0 < loss m := by unfold loss; positivity
    have h : (PartitionGrowth.p (m^6))^2 ≤ (loss m : ℝ)^2 * (g n : ℝ) := by
      unfold PartitionGrowth.p
      exact_mod_cast finite_bound hm hn
    have hpp : 0 < PartitionGrowth.p (m^6) := by linarith
    have he := Real.log_le_log (pow_pos hpp _) h
    rw [Real.log_pow,Real.log_mul (by positivity) (by linarith),Real.log_pow] at he
    norm_num at he
    linarith
)

theorem Square733.lower_eventually {c : ℝ} (hc : c < constant * Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop, c < density n := (
  by
    obtain ⟨M,hM⟩ := eventually_atTop.1 (lower_scale.eventually (lt_mem_nhds hc))
    filter_upwards [eventually_ge_atTop (allowance (M+1)), eventually_gt_atTop 0] with n hn hn0
    obtain ⟨i,hi,hl,hu⟩ := use_bracket allowance_strict hn
    have h1 : 0 < i := by omega
    have h2 : 0 < allowance (i+1) := by omega
    apply lt_of_lt_of_le (hM i (by omega))
    apply le_trans (div_le_div_of_nonneg_right (log_estimate h1 hl) (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity : 0 < Real.sqrt n)
      (Real.sqrt_le_sqrt (by exact_mod_cast hu.le))
)

theorem Square733.exact_limit :
    Tendsto density atTop (𝓝 (constant * Real.sqrt 2)) := (
  by
    apply tendsto_order.2
    refine ⟨fun _ hc => lower_eventually hc, fun b hb => ?_⟩
    filter_upwards [upper_scale.eventually (gt_mem_nhds hb)] with n hn
    have hg : 1 ≤ (g n : ℝ) := by exact_mod_cast (use_sandwich n).2.1
    have he : (g n : ℝ) ≤ PartitionGrowth.p (2*n) := by
      unfold PartitionGrowth.p
      exact_mod_cast use_upper n
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) he) (Real.sqrt_nonneg _)) hn
)

theorem Square733.full_growth {c : ℝ} (hc : c < constant * Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop, Real.exp (c * Real.sqrt n) < (f n : ℝ) := (
  by
    filter_upwards [lower_eventually hc,eventually_gt_atTop 0] with n hn hn0
    have hf : 1 ≤ f n := (use_sandwich n).2.1.trans (use_sandwich n).2.2
    apply (Real.lt_log_iff_exp_lt (by positivity)).mp
    exact (lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp (hn.trans_le (rate_compare n))
)

theorem Square733.full_bound :
    constant * Real.sqrt 2 ≤ liminf rate atTop := (
  by
    obtain ⟨C,_,hC⟩ := use_bound
    have hb := isBoundedUnder_of_eventually_le (f := atTop) (u := rate)
      (Eventually.of_forall fun n => (hC n).2)
    rw [← exact_limit.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall rate_compare)
      exact_limit.isBoundedUnder_ge hb.isCoboundedUnder_ge
)

theorem Square733.ratio_gap :
    constant * Real.sqrt 2 - constant ≤
      liminf (fun n : ℕ => Real.log ((f n : ℝ) / (pencils n).ncard) / Real.sqrt n) atTop := (
  by
    have hh : Tendsto (fun n : ℕ => density n - Real.log (pencils n).ncard / Real.sqrt n)
        atTop (𝓝 (constant * Real.sqrt 2 - constant)) := exact_limit.sub use_pencil_limit
    let u := fun n : ℕ => Real.log ((f n : ℝ) / (pencils n).ncard) / Real.sqrt n
    obtain ⟨C,_,hC⟩ := use_bound
    have hu : ∀ᶠ n in atTop, u n ≤ C := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      unfold u
      rw [use_log_ratio_eq hn]
      exact (sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _))).trans
        (hC n).2
    rw [← hh.liminf_eq]
    apply liminf_le_liminf _ hh.isBoundedUnder_ge
      (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold u
    rw [use_log_ratio_eq hn]
    exact sub_le_sub (rate_compare n) le_rfl
)

theorem Square733.value :
    Tendsto (fun n : ℕ => Real.log (boundedLists n).ncard / Real.sqrt n)
      atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := (
  by
    rw [← evaluate]
    exact exact_limit
)

theorem Square733.full_not_pencil : ¬ Tendsto rate atTop (𝓝 constant) := (
  by
    intro h
    exact improved.not_ge (h.liminf_eq ▸ full_bound)
)

theorem Square733.value_bound :
    2 * Real.pi / Real.sqrt 3 ≤ liminf rate atTop := (
  by
    rw [← evaluate]
    exact full_bound
)

theorem Square733.ratio_not_zero :
    ¬ Tendsto (fun n : ℕ => Real.log ((f n : ℝ) / (pencils n).ncard) / Real.sqrt n)
      atTop (𝓝 0) := (
  by
    intro h
    have h' := ratio_gap
    rw [h.liminf_eq] at h'
    exact improved.not_ge (sub_nonpos.mp h')
)

theorem Square733.gap_positive :
    1 < liminf (fun n : ℕ => Real.log ((f n : ℝ) / (pencils n).ncard) / Real.sqrt n) atTop := (
  by
    apply lt_of_lt_of_le _ ratio_gap
    rw [evaluate,constant]
    have hs : Real.sqrt (2/3) < 0.817 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have ht : Real.sqrt 3 < 1.733 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have ha : Real.pi * Real.sqrt (2/3) < 2.58 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hs Real.pi_pos) (by linarith [Real.pi_lt_d2])
    have hb : 3.6 < 2*Real.pi/Real.sqrt 3 :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_d2])
    linarith
)
