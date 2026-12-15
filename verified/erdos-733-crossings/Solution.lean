import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733
open scoped Topology Classical

theorem Cross733.separating (P : Finset Point) :
    ∃ a : ℝ, Set.InjOn (slopeCoord a) P := (
  by
    let T := (P ×ˢ P).image fun z => (z.1 1 - z.2 1) / (z.1 0 - z.2 0)
    obtain ⟨a, ha⟩ := T.finite_toSet.exists_notMem
    refine ⟨a, ?_⟩
    intro x hx y hy h
    unfold slopeCoord at h
    have h0 : x 0 = y 0 := by
      by_contra hn
      apply ha
      refine Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
      linarith
    rw [h0] at h
    have h1 : x 1 = y 1 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
)

theorem Cross733.graph_fiber (a b : ℝ) :
    ∃ l : Line, (l.val : Set Point).Infinite ∧ ∀ x, x ∈ l.val ↔ slopeCoord a x = b := (
  by
    let p : Point := !₂[0,b]
    let q : Point := !₂[1,a+b]
    have hpq : p ≠ q := by
      intro h
      have := congrArg (fun x : Point => x 0) h
      norm_num [p,q] at this
    let l : Line := ⟨graphLine a b, ⟨p,left_mem_affineSpan_pair ℝ p q⟩, isLine_pair hpq⟩
    refine ⟨l, ?_, fun x => ?_⟩
    · apply (Set.infinite_range_of_injective (AffineMap.lineMap_injective ℝ hpq)).mono
      rintro _ ⟨r,rfl⟩
      exact AffineMap.lineMap_mem_affineSpan_pair r p q
    · change x ∈ line[ℝ,p,q] ↔ x 1 - a*x 0 = b
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      constructor
      · rintro ⟨r,rfl⟩
        rw [AffineMap.lineMap_apply_module]
        simp [p,q]
        ring
      · intro hx
        refine ⟨x 0, ?_⟩
        rw [AffineMap.lineMap_apply_module]
        ext i
        fin_cases i <;> simp [p,q]
        linarith
)

theorem Cross733.hits {P : Finset Point} {a : ℝ} (ha : Set.InjOn (slopeCoord a) P)
    (b : ℝ) (j : Line) (hj : 2 ≤ lineCount P j) :
    ∃ x ∈ j.val, slopeCoord a x = b := (
  by
    obtain ⟨u, hu, v, hv, hn⟩ := Finset.one_lt_card.mp hj
    obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    have ne : slopeCoord a v - slopeCoord a u ≠ 0 := sub_ne_zero.mpr (ha.ne hv hu hn.symm)
    let t := (b-slopeCoord a u)/(slopeCoord a v-slopeCoord a u)
    refine ⟨AffineMap.lineMap u v t, ?_, ?_⟩
    · rw [← line_pair_eq j.property.2 hu' hv' hn]
      exact AffineMap.lineMap_mem_affineSpan_pair t u v
    · have hh : t * (slopeCoord a v - slopeCoord a u) = b - slopeCoord a u :=
        div_mul_cancel₀ _ ne
      rw [AffineMap.lineMap_apply_module]
      simp [slopeCoord] at hh ⊢
      linarith
)

theorem Cross733.preserve {P Q : Finset Point} {l : Line} (hp : simple P)
    (hu : ∀ x ∈ l.val, ∀ i j : Line, 2 ≤ lineCount P i → 2 ≤ lineCount P j →
      x ∈ i.val → x ∈ j.val → i = j)
    (hQ : ∀ j : Line, j ≠ l → 3 ≤ lineCount Q j → 3 ≤ lineCount P j) :
    simple Q := (
  by
    intro x R hR
    by_cases hl : l ∈ R
    · have hh (j : Line) (hj : j ∈ R.erase l) : 2 ≤ lineCount P j ∧ x ∈ j.val := by
        obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hj
        exact ⟨le_trans (by decide : 2 ≤ 3) (hQ j hn (hR j hm).1), (hR j hm).2⟩
      have h : (R.erase l).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
        hu x (hR l hl).2 i j (hh i hi).1 (hh j hj).1 (hh i hi).2 (hh j hj).2
      rw [Finset.card_erase_of_mem hl] at h
      omega
    · exact hp x R fun j hj =>
        ⟨hQ j (by rintro rfl; contradiction) (hR j hj).1, (hR j hj).2⟩
)

theorem Cross733.pick_crossings {P : Finset Point} (R : Finset Line)
    (hr : ∀ i ∈ R, 3 ≤ lineCount P i) {l : Line}
    (ht : ∀ j : Line, 2 ≤ lineCount P j → ∃ x ∈ j.val, x ∈ l.val)
    (hu : ∀ x ∈ l.val, ∀ i j : Line, 2 ≤ lineCount P i → 2 ≤ lineCount P j →
      x ∈ i.val → x ∈ j.val → i = j) :
    ∃ S : Finset Point, S.card = R.card ∧ (∀ x ∈ S, x ∈ l.val) ∧
      (∀ i ∈ R, ∃ x ∈ S, x ∈ i.val) ∧
      ∀ j : Line, 2 ≤ lineCount P j → (∃ x ∈ S, x ∈ j.val) → j ∈ R := (
  by
    have rh (j : Line) (hj : j ∈ R) : 2 ≤ lineCount P j :=
      le_trans (by decide : 2 ≤ 3) (hr j hj)
    choose! pt hp hq using fun i hi => ht i (rh i hi)
    have hi : Set.InjOn pt R := by
      intro i hi j hj e
      exact hu _ (hq i hi) i j (rh i hi) (rh j hj) (hp i hi) (e.symm ▸ hp j hj)
    refine ⟨R.image pt, Finset.card_image_of_injOn hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact hq j hj
    · exact fun i hi => ⟨pt i, Finset.mem_image_of_mem pt hi, hp i hi⟩
    · rintro j hj ⟨x,hx,hx'⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (hu _ (hq i hi) i j (rh i hi) hj (hp i hi) hx') ▸ hi
)

theorem Cross733.meet_one {S : Finset Point} {l : Line} (hs : ∀ x ∈ S, x ∈ l.val)
    {j : Line} (hn : j ≠ l) : lineCount S j ≤ 1 := (
  by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨h₃, h₄⟩ := Finset.mem_filter.mp hy
    by_contra ne
    exact hn (Subtype.ext ((line_pair_eq j.property.2 h₂ h₄ ne).symm.trans
      (line_pair_eq l.property.2 (hs x h₁) (hs y h₃) ne)))
)

theorem Cross733.disjoint_counts {P S : Finset Point} {l : Line}
    (hl : lineCount P l = 0) (hs : ∀ x ∈ S, x ∈ l.val) :
    (P ∪ S).card = P.card + S.card ∧ lineCount (P ∪ S) l = S.card ∧
      ∀ j, lineCount (P ∪ S) j = lineCount P j + lineCount S j := (
  by
    have he : P.filter (fun x => x ∈ l.val) = ∅ := Finset.card_eq_zero.mp hl
    have h : Disjoint P S := Finset.disjoint_left.mpr fun x hx hy => by
      have t := Finset.mem_filter.mpr (show x ∈ P ∧ x ∈ l.val from ⟨hx, hs x hy⟩)
      rw [he] at t
      exact Finset.notMem_empty _ t
    have e (j : Line) : lineCount (P ∪ S) j = lineCount P j + lineCount S j := by
      unfold lineCount
      rw [Finset.filter_union, Finset.card_union_of_disjoint (h.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    refine ⟨Finset.card_union_of_disjoint h, ?_, e⟩
    rw [e, hl, zero_add, lineCount, Finset.filter_true_of_mem hs]
)

theorem Cross733.strip_height (M : Multiset ℕ) (i : ℕ) :
    height (stripOne M) i = height M (i+1) := (
  by
    unfold height stripOne
    rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_filter]
    congr 1
    apply Multiset.filter_congr
    intro a _
    simp only [Function.comp_apply, Nat.pred_eq_sub_one]
    omega
)

theorem Cross733.strip_sum (M : Multiset ℕ) :
    (stripOne M).sum + height M 0 = M.sum := (
  by
    induction M using Multiset.induction_on with
    | empty => simp [stripOne, height]
    | @cons k s ih =>
      cases k with
      | zero => simpa [stripOne, height] using ih
      | succ k =>
        simp [stripOne, height] at ih ⊢
        omega
)

theorem Cross733.range_zero (k : ℕ) :
    Multiset.range (k+1) = 0 ::ₘ (Multiset.range k).map Nat.succ := (
  by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Multiset.range_succ, ih, Multiset.cons_swap]
      congr 1
      rw [← ih, Multiset.range_succ, Multiset.map_cons]
)

theorem Cross733.small_step (v : ℕ) (B : Multiset ℕ) :
    small v B = Multiset.replicate (B.count 0) v + liftAll (small v (stripOne B)) := (
  by
    induction B using Multiset.induction_on with
    | empty => simp [small, liftAll, stripOne]
    | @cons k B ih =>
      cases k with
      | zero =>
        rw [small, Multiset.map_cons, zero_add, ← small, ih, Multiset.count_cons_self,
          Multiset.replicate_succ, Multiset.cons_add]
        simp [stripOne]
      | succ k =>
        rw [small, Multiset.map_cons, ← small, ih, Multiset.count_cons_of_ne (by omega : 0 ≠ k+1)]
        simp [liftAll, small, stripOne, Nat.succ_add]
)

theorem Cross733.strip_card (M : Multiset ℕ) :
    (stripOne M).card = height M 0 ∧ M.card = (stripOne M).card + M.count 0 := (
  by
    refine ⟨Multiset.card_map _ _, ?_⟩
    induction M using Multiset.induction_on with
    | empty => simp [stripOne]
    | @cons k M ih =>
      cases k <;> simp [stripOne] at ih ⊢ <;> omega
)

theorem Cross733.empty :
    simple ∅ ∧ Realizes ∅ 0 := (
  by
    refine ⟨?_, ∅, fun j => by simp [lineCount], rfl⟩
    intro x R hR
    have he : R = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      have h := (hR j hj).1
      simp [lineCount] at h
    simp [he]
)

theorem Cross733.zero_strip {M : Multiset ℕ} (hm : ∀ j ∈ M, j ≤ 0) :
    M = Multiset.replicate M.card 0 ∧ M.sum = 0 := (
  by
    have h : M = Multiset.replicate (M.count 0) 0 := by
      rw [← Multiset.filter_eq']
      exact (Multiset.filter_eq_self.mpr fun j hj => Nat.eq_zero_of_le_zero (hm j hj)).symm
    rw [h]
    simp
)

theorem Cross733.strip_bound {M : Multiset ℕ} {k : ℕ} (hm : ∀ j ∈ M, j ≤ k+1) :
    ∀ j ∈ stripOne M, j ≤ k := (
  by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hj
    rw [Nat.pred_eq_sub_one]
    have := hm i (Multiset.mem_filter.mp hi).1
    omega
)

theorem Cross733.subset_lists (n : ℕ) : boundedLists n ⊆ allLinesSequences n := (
  by
    rintro X ⟨P, hP, _, h⟩
    exact ⟨P, hP, h⟩
)

theorem Cross733.incidence {P : Finset Point} {M : Multiset ℕ}
    (hp : ∀ x ∈ P, degreeTwo P x) (hM : Realizes P M) :
    M.sum ≤ 2*P.card := (
  by
    obtain ⟨R,hR,rfl⟩ := hM
    let r := fun (l : Line) (x : Point) => x ∈ l.val
    change (∑ l ∈ R, (Finset.bipartiteAbove r P l).card) ≤ _
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    calc
      _ ≤ ∑ _ ∈ P, 2 := by
        apply Finset.sum_le_sum
        intro x hx
        apply hp x hx
        intro l hl
        obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hl
        exact ⟨(hR l).mp hm, hi⟩
      _ = 2*P.card := by simp [mul_comm]
)

theorem Cross733.transverse (P : Finset Point) :
    ∃ l : Line, (l.val : Set Point).Infinite ∧ lineCount P l = 0 ∧
      (∀ j : Line, 2 ≤ lineCount P j → ∃ x ∈ j.val, x ∈ l.val) ∧
      ∀ x ∈ l.val, ∀ i j : Line, 2 ≤ lineCount P i → 2 ≤ lineCount P j →
        x ∈ i.val → x ∈ j.val → i = j := (
  by
    let S := {j : Line | 2 ≤ lineCount P j}
    have hs : S.Finite := (use_all_rich_lines P 2 le_rfl).1
    let B := ⋃ i ∈ S, ⋃ j ∈ S \ {i}, (i.val : Set Point) ∩ (j.val : Set Point)
    have hb : B.Finite := hs.biUnion fun i _ => hs.diff.biUnion fun j hj => use_meet_finite hj.2
    obtain ⟨a, ha⟩ := separating P
    obtain ⟨b, h⟩ := ((P.finite_toSet.union hb).image (slopeCoord a)).exists_notMem
    obtain ⟨l, hi, hl⟩ := graph_fiber a b
    have safe (x : Point) (hx : x ∈ l.val) : x ∉ (P : Set Point) ∪ B :=
      fun h' => h ⟨x, h', (hl x).mp hx⟩
    refine ⟨l, hi, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_), ?_, ?_⟩
    · exact fun x hx he => safe x he (Or.inl hx)
    · intro j hj
      obtain ⟨x, hx, he⟩ := hits ha b j hj
      exact ⟨x, hx, (hl x).mpr he⟩
    · intro x hx i j hi hj hxi hxj
      by_contra hn
      exact safe x hx (Or.inr (Set.mem_biUnion (show i ∈ S from hi)
        (Set.mem_biUnion (show j ∈ S \ {i} from ⟨hj, Ne.symm hn⟩) ⟨hxi, hxj⟩)))
)

theorem Cross733.big_step (k : ℕ) (A : Multiset ℕ) :
    big (k+1) A = (height A 0 + (k+3)) ::ₘ liftAll (big k (stripOne A)) := (
  by
    simp only [big, columns, liftAll, range_zero k, Multiset.map_cons, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp only [Function.comp_apply, strip_height]
    rfl
)

theorem Cross733.step_bill (k v : ℕ) (A B : Multiset ℕ) :
    bill k v (stripOne A) (stripOne B) + (height A 0 + (k+3)) + v * (B.count 0)
    = bill (k+1) v A B := (
  by
    unfold bill
    rw [Nat.choose_succ_succ, Nat.choose_one_right, (strip_card B).2, mul_add v]
    rw [show Nat.succ 1 = 2 by rfl]
    have := strip_sum A
    omega
)

theorem Cross733.incidence_core {n : ℕ} {X : List ℕ} (hX : X ∈ boundedLists n) :
    (core X).sum ≤ 2*n := (
  by
    obtain ⟨P,hP,hc,L,hL,rfl⟩ := hX
    rw [← hP]
    apply incidence hc
    refine ⟨L.filter (fun j => 3 ≤ lineCount P j), fun j => ?_, ?_⟩
    · simp only [Finset.mem_filter, hL]
      omega
    · rw [core, lineSizeSequence_toMultiset, lineSizeMultiset, Multiset.filter_map, ← Finset.filter_val]
      rfl
)

theorem Cross733.insert_line {P : Finset Point} {M : Multiset ℕ} (hp : simple P)
    (hM : Realizes P M) (share : Bool) {k : ℕ} (hk : share = true → M.card ≤ k) :
    ∃ Q : Finset Point, Q.card = P.card + k ∧ simple Q ∧
      Realizes Q ((if 3 ≤ k then {k} else 0) + (if share then liftAll M else M)) := (
  by
    obtain ⟨R, hR, rfl⟩ := hM
    let T := if share then R else ∅
    have ht : T ⊆ R := by unfold T; split <;> simp
    have hle : T.card ≤ k := by
      unfold T
      split
      · rename_i he
        simpa using hk he
      · simp
    obtain ⟨l, hi, hl, h₁, hu⟩ := transverse P
    have hnl : l ∉ R := by simp [hR, hl]
    obtain ⟨S, hs, hall, ha, hb⟩ :=
      pick_crossings T (fun i hi => (hR i).mp (ht hi)) h₁ hu
    obtain ⟨hu₁, hu₂, hu₃⟩ := disjoint_counts hl hall
    obtain ⟨Q, _, hQ, eq, keep⟩ := use_add_ray (P ∪ S) l hi (k-T.card)
    rw [hu₁, hs, add_assoc, Nat.add_sub_of_le hle] at hQ
    rw [hu₂, hs, Nat.add_sub_of_le hle] at eq
    have other (j : Line) (hn : j ≠ l) : 3 ≤ lineCount Q j ↔ 3 ≤ lineCount P j := by
      rw [(keep j hn).1, hu₃]
      have h := meet_one hall hn
      by_cases he : 2 ≤ lineCount P j ∧ 0 < lineCount S j
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp he.2
        have hr := (hR j).mp (ht (hb j he.1 ⟨x,Finset.mem_filter.mp hx⟩))
        omega
      · omega
    have map : R.val.map (lineCount Q) =
        (if share then liftAll (R.val.map (lineCount P)) else R.val.map (lineCount P)) := by
      have update (j : Line) (hj : j ∈ R) :
          lineCount Q j = lineCount P j + if share then 1 else 0 := by
        have hn : j ≠ l := by rintro rfl; contradiction
        have h3 := (hR j).mp hj
        have hU : 3 ≤ lineCount (P ∪ S) j := by rw [hu₃]; omega
        rw [(keep j hn).2 hU, hu₃]
        congr 1
        have h := meet_one hall hn
        split
        · rename_i he
          obtain ⟨x, hx, hj'⟩ := ha j (by simpa [T, he] using hj)
          have hpos : 0 < lineCount S j :=
            Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hj'⟩⟩
          omega
        · rename_i he
          apply Finset.card_eq_zero.mpr
          apply Finset.filter_eq_empty_iff.mpr
          intro x hx hj'
          have := hb j (by omega) ⟨x,hx,hj'⟩
          simp [T,he] at this
      split
      · rename_i h
        rw [liftAll, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro j hj
        simpa [h] using update j hj
      · rename_i h
        apply Multiset.map_congr rfl
        intro j hj
        simpa [h] using update j hj
    refine ⟨Q,hQ,preserve hp hu (fun j hn => (other j hn).mp), ?_⟩
    split
    · rename_i hk'
      refine ⟨insert l R, fun j => ?_, ?_⟩
      · by_cases hj : j = l
        · subst j; simp [eq, hk']
        rw [Finset.mem_insert, or_iff_right hj, hR, other j hj]
      · rw [Finset.insert_val_of_notMem hnl, Multiset.map_cons, eq, map, Multiset.singleton_add]
    · rename_i hk'
      refine ⟨R, fun j => ?_, by rw [zero_add,map]⟩
      by_cases hj : j = l
      · subst j; simp [eq, hnl, hk']
      rw [hR, other j hj]
)

theorem Cross733.list_partition {n : ℕ} {X : List ℕ} (hX : X ∈ boundedLists n) :
    ∃ p : (2*n).Partition, p.parts.filter (3 ≤ ·) = core X := (
  by
    let M := core X
    have h : ∀ j ∈ M, 3 ≤ j := fun j hj => (Multiset.mem_filter.mp hj).2
    have he : M.sum ≤ 2*n := incidence_core hX
    let s := M + Multiset.replicate (2*n-M.sum) 1
    have hs : s.sum = 2*n := by
      rw [show s = _ from rfl, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      exact Nat.add_sub_of_le he
    have hp : ∀ j ∈ s, 0 < j := by
      intro j hj
      rcases Multiset.mem_add.mp hj with h1|h1
      · have := h j h1
        omega
      · rw [(Multiset.mem_replicate.mp h1).2]; decide
    refine ⟨⟨s, fun {j} hj => hp j hj, hs⟩, ?_⟩
    change s.filter (3 ≤ ·) = M
    rw [show s = _ from rfl, Multiset.filter_add, Multiset.filter_eq_self.mpr h]
    simp [Multiset.mem_replicate]
)

theorem Cross733.isolated {P : Finset Point} {M : Multiset ℕ} (hp : simple P)
    (hM : Realizes P M) {v : ℕ} (hv : 3 ≤ v) (r : ℕ) :
    ∃ Q : Finset Point, Q.card = P.card + v*r ∧ simple Q ∧
      Realizes Q (Multiset.replicate r v + M) := (
  by
    induction r with
    | zero => exact ⟨P, by simp, hp, by simpa using hM⟩
    | succ r ih =>
      obtain ⟨S, hs, hu, hz⟩ := ih
      obtain ⟨Q,hq,ht,hu⟩ := insert_line hu hz false (k := v) (by simp)
      refine ⟨Q, by rw [hq,hs,mul_add,mul_one,add_assoc], ht, ?_⟩
      simpa only [hv, if_true, Bool.false_eq_true, if_false, Multiset.singleton_add,
        Multiset.replicate_succ, Multiset.cons_add] using hu
)

theorem Cross733.pad {P : Finset Point} {M : Multiset ℕ} (hp : simple P)
    (hM : Realizes P M) {n : ℕ} (hn : P.card ≤ n) :
    ∃ Q : Finset Point, Q.card = n ∧ simple Q ∧ Realizes Q M := (
  by
    suffices h : ∀ k : ℕ, ∃ Q : Finset Point, Q.card = P.card + k ∧ simple Q ∧ Realizes Q M by
      simpa [Nat.add_sub_of_le hn] using h (n-P.card)
    intro k
    induction k with
    | zero => exact ⟨P,rfl,hp,hM⟩
    | succ k ih =>
      obtain ⟨S,hs,hu,hz⟩ := ih
      obtain ⟨Q,hq,ht,hu⟩ := insert_line hu hz false (k := 1) (by simp)
      exact ⟨Q, by rw [hq,hs,add_assoc], ht, by simpa using hu⟩
)

theorem Cross733.build_lines {k v : ℕ} (hv : 3 ≤ v) {A B : Multiset ℕ}
    (ha : ∀ j ∈ A, j ≤ k) (hb : ∀ j ∈ B, j ≤ k) (hh : ∀ i, height B i ≤ height A i) :
    ∃ P : Finset Point, P.card = bill k v A B ∧ simple P ∧ Realizes P (small v B + big k A) := (
  by
    induction k generalizing A B with
    | zero =>
      obtain ⟨P, hp, h, hz⟩ := isolated Cross733.empty.1 Cross733.empty.2 hv B.card
      have he := congrArg (small v) (zero_strip hb).1
      rw [small, small, Multiset.map_replicate, zero_add] at he
      refine ⟨P, by simpa [bill,(zero_strip ha).2] using hp, h, ?_⟩
      simpa [big,columns,small,he] using hz
    | succ k ih =>
      have h (i : ℕ) : height (stripOne B) i ≤ height (stripOne A) i := by
        rw [strip_height, strip_height]
        exact hh (i+1)
      obtain ⟨P,hp,hs,hz⟩ := ih (strip_bound ha) (strip_bound hb) h
      have hk : (small v (stripOne B) + big k (stripOne A)).card ≤ height A 0 + (k+3) := by
        rw [Multiset.card_add, small, big, columns, Multiset.card_map, Multiset.card_map,
          Multiset.card_map, Multiset.card_range, (strip_card B).1]
        have := hh 0
        omega
      obtain ⟨Q,hq,hs',hh'⟩ := insert_line hs hz true (fun _ => hk)
      obtain ⟨S,hS,hs'',hz'⟩ := isolated hs' hh' hv (B.count 0)
      refine ⟨S, ?_,hs'', ?_⟩
      · rw [hS,hq,hp,step_bill]
      · have hl : 3 ≤ height A 0 + (k+3) := by omega
        rw [big_step, small_step]
        simpa only [if_pos hl, if_true, liftAll, Multiset.map_add, Multiset.singleton_add,
          Multiset.add_cons, add_assoc] using hz'
)

theorem Cross733.list_of_simple {P : Finset Point} {M : Multiset ℕ} (hp : simple P)
    (hM : Realizes P M) {n : ℕ} (hn : P.card ≤ n) :
    ∃ X ∈ boundedLists n, core X = M := (
  by
    obtain ⟨Q,hq,hs,hz⟩ := pad hp hM hn
    have hf : {j : Line | 2 ≤ lineCount Q j}.Finite := (use_all_rich_lines Q 2 le_rfl).1
    have e (j : Line) : j ∈ hf.toFinset ↔ 2 ≤ lineCount Q j := hf.mem_toFinset
    exact ⟨_,⟨Q,hq,fun x _ => hs x,hf.toFinset,e,rfl⟩,use_recover hz e⟩
)

theorem Cross733.realize_pair {n k v : ℕ} (hv : 3 ≤ v) {A B : Multiset ℕ}
    (ha : ∀ j ∈ A, j ≤ k) (hb : ∀ j ∈ B, j ≤ k) (hh : ∀ i, height B i ≤ height A i)
    (hn : bill k v A B ≤ n) :
    ∃ X ∈ boundedLists n, core X = small v B + big k A := (
  by
    obtain ⟨P,hp,hs,h⟩ := build_lines hv ha hb hh
    exact list_of_simple hs h (hp.le.trans hn)
)

theorem Cross733.sandwich (n : ℕ) :
    (boundedLists n).Finite ∧ 1 ≤ g n ∧ g n ≤ f n := (
  by
    have hs := subset_lists n
    have hf := (use_finite_both n).1
    have hn := list_of_simple Cross733.empty.1 Cross733.empty.2 (n := n) (by simp)
    exact ⟨hf.subset hs, (Set.ncard_pos (hf.subset hs)).mpr ⟨hn.choose, hn.choose_spec.1⟩,
      Set.ncard_le_ncard hs hf⟩
)

theorem Cross733.triangle (m : ℕ) :
    ∃ X ∈ boundedLists (m+12), core X = {5,5,m+5} ∧ X ∉ pencils (m+12) := (
  by
    let A := Multiset.replicate m 1
    have ha : ∀ j ∈ A, j ≤ 3 := by
      intro j hj
      rw [(Multiset.mem_replicate.mp hj).2]
      decide
    have hn : bill 3 3 A 0 ≤ m+12 := by
      simp only [bill,A, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.card_zero, mul_zero]
      have : Nat.choose 3 2 = 3 := by decide
      omega
    obtain ⟨X,hX,he⟩ := realize_pair (by decide) ha (by simp) (fun i => by simp [height]) hn
    have e : core X = {5,5,m+5} := by
      rw [he]
      have f (i : ℕ) (hi : 0 < i) : A.filter (i < ·) = 0 := by
        exact Multiset.filter_eq_nil.mpr fun j hj => by
          rw [(Multiset.mem_replicate.mp hj).2]
          omega
      have e0 : A.filter (0 < ·) = A :=
        Multiset.filter_eq_self.mpr fun j hj => by rw [(Multiset.mem_replicate.mp hj).2]; decide
      simp only [small, big, columns, Multiset.range_succ, Multiset.range_zero,
        Multiset.map_cons, Multiset.map_zero, zero_add, height, f 2 (by decide), f 1 (by decide),
        Multiset.card_zero, e0, show A.card = m from Multiset.card_replicate _ _]
      rfl
    refine ⟨X,hX,e,fun h => ?_⟩
    have b := use_core_bound (n := m+11) h
    rw [e] at b
    simp [cost] at b
    omega
)

theorem Cross733.upper (n : ℕ) : g n ≤ Fintype.card (2*n).Partition := (
  by
    letI := (sandwich n).1.fintype
    choose q hq using fun X : boundedLists n => list_partition X.property
    have hinj : Function.Injective q := by
      intro X Y he
      apply Subtype.ext
      apply use_core_inj n (subset_lists n X.property) (subset_lists n Y.property)
      rw [← hq X, ← hq Y, he]
    simpa only [g, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
      Fintype.card_le_of_injective q hinj
)

theorem Cross733.pair_count {T : Type} [Fintype T] {n k v : ℕ} (hv : 3 ≤ v)
    (A B : T → Multiset ℕ)
    (ha : ∀ t, ∀ j ∈ A t, j ≤ k) (hb : ∀ t, ∀ j ∈ B t, j ≤ k)
    (hh : ∀ t i, height (B t) i ≤ height (A t) i)
    (hn : ∀ t, bill k v (A t) (B t) ≤ n)
    (hi : Function.Injective fun t => small v (B t) + big k (A t)) : Fintype.card T ≤ g n := (
  by
    letI := (sandwich n).1.fintype
    choose X hx he using fun t => realize_pair hv (ha t) (hb t) (hh t) (hn t)
    let code : T → boundedLists n := fun t => ⟨X t,hx t⟩
    have hinj : Function.Injective code := by
      intro t u htu
      apply hi
      change small v (B t) + big k (A t) = small v (B u) + big k (A u)
      rw [← he, ← he u, show X t = X u from congrArg Subtype.val htu]
    simpa only [g, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
      Fintype.card_le_of_injective code hinj
)

theorem Cross733.strict_pencil {n : ℕ} (hn : 12 ≤ n) :
    (pencils n).ncard < f n ∧ Fintype.card (n-1).Partition < f n := (
  by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+12 := ⟨n-12,by omega⟩
    obtain ⟨X,hX,_,h⟩ := triangle m
    have hs : pencils (m+12) ⊂ allLinesSequences (m+12) :=
      ⟨use_subset_full _, fun e => h (e (subset_lists _ hX))⟩
    have he := Set.ncard_lt_ncard hs (use_finite_both _).1
    exact ⟨he, by rw [show m+12-1=m+11 by omega, ← (use_pencil_count (m+11)).2]; exact he⟩
)
