import Reuse

open scoped BigOperators Filter
open ErdosProblems.P732

theorem MathMinerErdos732.injection (q : ℕ) : Set.InjOn (AlonList q) {ys : List ℕ | AdmissibleHead q ys} := (
  by
    intro ys hys zs hzs heq
    have take_head (xs : List ℕ) (hx : AdmissibleHead q xs) :
        (AlonList q xs).take (q ^ 2 + q + 1) = xs := by
      rw [← hx.length_eq, AlonList, List.take_left]
    rw [← take_head ys hys, ← take_head zs hzs, heq]
)

theorem MathMinerErdos732.overlap {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}
    (D : PairwiseBalancedDesign α m) (i j : Fin m) (hij : i ≠ j) :
    (D.block i ∩ D.block j).card ≤ 1 := (
  by
    by_contra! hcard
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨k, _, hk⟩ := D.pair_unique hab
    have ha' := Finset.mem_inter.mp ha
    have hb' := Finset.mem_inter.mp hb
    exact hij ((hk i ⟨ha'.1, hb'.1⟩).trans (hk j ⟨ha'.2, hb'.2⟩).symm)
)

theorem MathMinerErdos732.union_estimate {ι α : Type} [DecidableEq α]
    (s : Finset ι) (B : ι → Finset α)
    (h : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (∑ i ∈ s, (B i).card) ≤ (s.biUnion B).card + s.card ^ 2 := (
  by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hit ih =>
        have hinter : B i ∩ t.biUnion B = t.biUnion (fun j => B i ∩ B j) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_biUnion]
          constructor
          · rintro ⟨hxi, j, hj, hxj⟩
            exact ⟨j, hj, hxi, hxj⟩
          · rintro ⟨j, hj, hxi, hxj⟩
            exact ⟨hxi, j, hj, hxj⟩
        have hdup : (B i ∩ t.biUnion B).card ≤ t.card := by
          rw [hinter]
          calc
            _ ≤ ∑ j ∈ t, (B i ∩ B j).card := Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ t, 1 := Finset.sum_le_sum fun j hj =>
              h i j (fun hij => hit (hij ▸ hj))
            _ = t.card := by simp
        have hcard := Finset.card_union_add_card_inter (B i) (t.biUnion B)
        rw [Finset.sum_insert hit, Finset.biUnion_insert, Finset.card_insert_of_notMem hit]
        nlinarith
)

theorem MathMinerErdos732.exponent_bound (n : ℕ) (hn : 2 ≤ n) :
    (((n * n + 1) ^ (2 * (n.sqrt + 1) + 1) * (n + 2) ^ (n.sqrt + 1) : ℕ) : ℝ)
      ≤ Real.exp (21 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := (
  by
    let s := n.sqrt + 1
    change (((n * n + 1) ^ (2 * s + 1) * (n + 2) ^ s : ℕ) : ℝ) ≤ _
    have hs : ((s : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hfloor := Real.le_sqrt_of_sq_le
        (show ((n.sqrt : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) by exact_mod_cast Nat.sqrt_le' n)
      have hone := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ (n : ℝ) by
        norm_num
        exact_mod_cast (show 1 ≤ n by omega))
      dsimp [s]
      push_cast
      linarith
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hroot := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ (n : ℝ) by norm_num; linarith)
    have hbase : n + 2 ≤ n * n + 1 := by nlinarith [Nat.mul_le_mul_left n hn]
    have hgrowth : (n : ℝ) * (n : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
      have hsq : 1 ≤ (n : ℝ) * (n : ℝ) := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) * (n : ℝ) by positivity)
        (show 0 ≤ (n : ℝ) - 2 by linarith)]
    have hlog : Real.log ((n : ℝ) * (n : ℝ) + 1) ≤ 3 * Real.log (n : ℝ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by positivity) hgrowth
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    calc
      _ ≤ (((n * n + 1) ^ (2 * s + 1) * (n * n + 1) ^ s : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase s)
      _ = Real.exp (((3 * s + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) * (n : ℝ) + 1)) := by
        rw [← pow_add, show 2 * s + 1 + s = 3 * s + 1 by omega]
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        push_cast
        rfl
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hlenR : (((3 * s + 1 : ℕ) : ℝ)) ≤ 7 * Real.sqrt (n : ℝ) := by
          push_cast
          linarith
        calc
          _ ≤ (7 * Real.sqrt (n : ℝ)) * (3 * Real.log (n : ℝ)) :=
            mul_le_mul hlenR hlog (Real.log_nonneg (by nlinarith [sq_nonneg (n : ℝ)])) (by positivity)
          _ = _ := by ring
)

theorem MathMinerErdos732.eventual_scale : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ q : ℕ, PrimePower q ∧ q ^ 2 + q + 1 ≤ n ∧ Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ (Nat.choose ((q ^ 2 + q + 1) + q - 2) (q - 2) : ℝ) := (
  by
    refine ⟨1 / 4096, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1024 ^ 2 : ℕ)] with n hn
    obtain ⟨q, hprime, hq, hfit, hs, hp⟩ := MathMinerErdos732.choose_prime n hn
    have hnpos : 1 ≤ n := by omega
    have hpower : PrimePower q := ⟨q, 1, hprime, by decide, by simp⟩
    exact ⟨q, hpower, hfit, MathMinerErdos732.binomial_growth hnpos hq hs hp⟩
)

theorem MathMinerErdos732.exact_lower_bound (q : ℕ) (hq : PrimePower q) : Nat.choose ((q ^ 2 + q + 1) + q - 2) (q - 2) ≤ Set.ncard {xs : List ℕ | BlockCompatibleSequence (q ^ 2 + q + 1) xs} := (
  by
    obtain ⟨π⟩ := MathMinerErdos732.plane_exists hq
    rw [← MathMinerErdos732.head_count q hq.two_le]
    apply Set.ncard_le_ncard_of_injOn (ht := MathMinerErdos732.finite_profiles _) (AlonList q)
    · exact fun ys hys => MathMinerErdos732.complete q π ys hys
    · exact MathMinerErdos732.injection q
)

theorem MathMinerErdos732.large_index {n s : ℕ} {xs : List ℕ}
    (hx : BlockCompatibleSequence n xs) (hs : n < s ^ 2)
    (i : Fin xs.length) (hb : 2 * s < xs.get i) : i.val < s := (
  by
    classical
    by_contra! hi
    obtain ⟨α, instF, instD, hcard, D, hblocks⟩ := hx.2
    letI : Fintype α := instF
    letI : DecidableEq α := instD
    let e (j : Fin s) : Fin xs.length := ⟨j.val, by
      have hj := j.isLt
      have hii := i.isLt
      omega⟩
    let B (j : Fin s) := D.block (e j)
    have hB : ∀ j k, j ≠ k → (B j ∩ B k).card ≤ 1 := by
      intro j k hjk
      apply MathMinerErdos732.overlap D
      intro he
      exact hjk (Fin.ext (congrArg (fun a : Fin xs.length => a.val) he))
    have hbig (j : Fin s) : 2 * s ≤ (B j).card := by
      change 2 * s ≤ (D.block (e j)).card
      rw [hblocks]
      have he : e j ≤ i := by
        change j.val ≤ i.val
        have hj := j.isLt
        omega
      exact (le_of_lt hb).trans (hx.1.1 (e j) i he)
    have hlo : s * (2 * s) ≤ ∑ j : Fin s, (B j).card := by
      calc
        _ = ∑ _j : Fin s, 2 * s := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hbig j
    have hhi : (∑ j : Fin s, (B j).card) ≤ n + s ^ 2 := by
      have hu := MathMinerErdos732.union_estimate (Finset.univ : Finset (Fin s)) B hB
      have hcu : ((Finset.univ : Finset (Fin s)).biUnion B).card ≤ n := by
        rw [← hcard]
        exact Finset.card_le_univ _
      exact (by simpa using hu : (∑ j : Fin s, (B j).card) ≤
        ((Finset.univ : Finset (Fin s)).biUnion B).card + s ^ 2).trans
        (Nat.add_le_add_right hcu _)
    nlinarith
)

theorem MathMinerErdos732.answer : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ (Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs} : ℝ) := (
  by
    obtain ⟨c, hc, H⟩ := MathMinerErdos732.eventual_scale
    refine ⟨c, hc, ?_⟩
    filter_upwards [H] with n hn
    obtain ⟨q, hq, hfit, hlower⟩ := hn
    have hn2 : 2 ≤ n := by
      have hq2 := hq.two_le
      omega
    have h := (MathMinerErdos732.exact_lower_bound q hq).trans
      (MathMinerErdos732.monotone_profiles hfit hn2)
    exact hlower.trans (by exact_mod_cast h)
)

theorem MathMinerErdos732.count_large_in_prefix {n s k : ℕ} {xs : List ℕ}
    (hx : BlockCompatibleSequence n xs) (hs : n < s ^ 2) (hk : 2 * s < k) :
    xs.count k = (xs.take s).count k := (
  by
    have habsent : k ∉ xs.drop s := by
      intro hmem
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      rw [List.getElem?_drop] at hi
      by_cases hlen : s + i < xs.length
      · rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at hi
        have hb : 2 * s < xs.get ⟨s + i, hlen⟩ := by
          simpa only [List.get_eq_getElem, hi] using hk
        have hsmall := MathMinerErdos732.large_index hx hs ⟨s + i, hlen⟩ hb
        change s + i < s at hsmall
        omega
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt hlen)] at hi
        contradiction
    calc
      xs.count k = (xs.take s ++ xs.drop s).count k := by rw [List.take_append_drop]
      _ = (xs.take s).count k := by
        simp only [List.count_append, List.count_eq_zero_of_not_mem habsent, Nat.add_zero]
)

theorem MathMinerErdos732.encoding_bound (n s : ℕ) (hs : n < s ^ 2) :
    Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs}
      ≤ (n * n + 1) ^ (2 * s + 1) * (n + 2) ^ s := (
  by
    let V := {xs : List ℕ // BlockCompatibleSequence n xs}
    let small (x : V) (k : Fin (2 * s + 1)) : Fin (n * n + 1) :=
      ⟨x.1.count k.val, Nat.lt_succ_of_le (List.count_le_length.trans (MathMinerErdos732.profile_length x.2))⟩
    let first (x : V) (i : Fin s) : Option (Fin (n + 1)) :=
      if hi : i.val < x.1.length then
        some ⟨x.1[i.val], Nat.lt_succ_of_le ((x.2.1.2 ⟨i.val, hi⟩).2)⟩
      else none
    let code (x : V) := (small x, first x)
    have decode (x : V) (i : Fin s) :
        (first x i).map Fin.val = x.1[i.val]? := by
      by_cases h : i.val < x.1.length
      · rw [show first x i = some ⟨x.1[i.val], Nat.lt_succ_of_le ((x.2.1.2 ⟨i.val, h⟩).2)⟩
             by exact dif_pos h, List.getElem?_eq_getElem h]
        rfl
      · simp [first, h]
    have recover (x y : V) (h : first x = first y) : x.1.take s = y.1.take s := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < s
      · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
        rw [← decode x ⟨i, hi⟩, ← decode y ⟨i, hi⟩, h]
      · rw [List.getElem?_take_eq_none (Nat.le_of_not_gt hi),
            List.getElem?_take_eq_none (Nat.le_of_not_gt hi)]
    have sorted (x : V) : x.1.SortedGE := by
      apply List.sortedGE_iff_getElem_ge_getElem_of_le.mpr
      intro i j hi hj hji
      exact x.2.1.1 ⟨j, hj⟩ ⟨i, hi⟩ hji
    have injective : Function.Injective code := by
      intro x y h
      have hsmall := congrArg Prod.fst h
      have hfirst := recover x y (congrArg Prod.snd h)
      apply Subtype.ext
      refine List.Perm.eq_of_sortedGE (sorted x) (sorted y) (List.perm_iff_count.mpr ?_)
      intro k
      by_cases hk : k ≤ 2 * s
      · exact congrArg (fun f => (f ⟨k, Nat.lt_succ_of_le hk⟩).val) hsmall
      · have hlarge := Nat.lt_of_not_ge hk
        rw [MathMinerErdos732.count_large_in_prefix x.2 hs hlarge,
            MathMinerErdos732.count_large_in_prefix y.2 hs hlarge, hfirst]
    have hc := Nat.card_le_card_of_injective code injective
    change Nat.card {xs : List ℕ | BlockCompatibleSequence n xs} ≤ _ at hc
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hc
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Nat.succ_eq_add_one, Nat.add_assoc] using hc
)

theorem MathMinerErdos732.upper_bound (n : ℕ) (hn : 2 ≤ n) :
    (Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs} : ℝ)
      ≤ Real.exp (21 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := (
  by
    have hc := MathMinerErdos732.encoding_bound n (n.sqrt + 1) (Nat.lt_succ_sqrt' n)
    exact (Nat.cast_le.mpr hc).trans (MathMinerErdos732.exponent_bound n hn)
)

theorem MathMinerErdos732.two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
          ≤ (Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs} : ℝ) ∧
        (Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs} : ℝ)
          ≤ Real.exp (C * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := (
  by
    obtain ⟨c, hc, hlower⟩ := MathMinerErdos732.answer
    refine ⟨c, 21, hc, by norm_num, ?_⟩
    filter_upwards [hlower, Filter.eventually_ge_atTop (2 : ℕ)] with n hn htwo
    exact ⟨hn, MathMinerErdos732.upper_bound n htwo⟩
)
