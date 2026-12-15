import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733 Join733
open scoped Topology Classical

theorem Join733.shift_mem (v x : Point) (l : Line) :
    v + x ∈ (shifted v l).val ↔ x ∈ l.val := (
  by
    rw [shifted,AffineSubspace.mem_map]
    change (∃ y ∈ l.val, v+y = v+x) ↔ _
    simp
)

theorem Join733.path_inj (a : ℝ) : Function.Injective (path a) := (
  by
    intro u t h
    have := congrArg (fun p : Point => p 0) h
    simpa [path] using this
)

theorem Join733.path_neg (a u : ℝ) : path a (-u) = -path a u := (
  by
    ext i
    fin_cases i <;> simp [path]
)

theorem Join733.free {P Q : Finset Point} {a t : ℝ} (h : t ∉ forbidden P Q a)
    (j : Line) (hj : 2 ≤ lineCount P j) : lineCount (shift (path a t) Q) j = 0 := (
  by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hpj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact h ⟨x,hx,j,hj,hpj⟩
)

theorem Join733.union_count {P Q : Finset Point} (h : Disjoint P Q) (l : Line) :
    lineCount (P ∪ Q) l = lineCount P l + lineCount Q l := (
  by
    unfold lineCount
    rw [Finset.filter_union,Finset.card_union_of_disjoint]
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h
)

theorem Join733.core_realized {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences n) :
    ∃ P : Finset Point, P.card = n ∧ Realizes P (core X) := (
  by
    obtain ⟨P,hp,L,hl,rfl⟩ := hx
    refine ⟨P,hp,L.filter (fun j => 3 ≤ lineCount P j),fun j => ?_,?_⟩
    · simp only [Finset.mem_filter,hl]
      omega
    · rw [core,lineSizeSequence_toMultiset,lineSizeMultiset,Multiset.filter_map,← Finset.filter_val]
      rfl
)

theorem Join733.weigh (n m : ℕ) :
    weight (n+m) = weight n + weight m + 2*(n*m) := (
  by
    simp only [weight,Nat.mul_sub,mul_one]
    have h1 : n ≤ n*n := Nat.le_mul_self n
    have h2 : m ≤ m*m := Nat.le_mul_self m
    rw [show (n+m)*(n+m) = n*n + m*m + 2*(n*m) by ring]
    omega
)

theorem Join733.div_scale (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n/d : ℕ) : ℝ) / n) atTop (𝓝 (1/(d:ℝ))) := (
  by
    have hr : 0 < (d:ℝ) := by exact_mod_cast hd
    have hn : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hl := hn.const_sub (1/(d:ℝ))
    rw [sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn'
      have hh : (n:ℝ) ≤ ((n/d : ℕ) : ℝ)*d + d := by
        exact_mod_cast (show n ≤ n/d*d+d from by
          rw [mul_comm (n/d)]
          have := Nat.div_add_mod n d
          have := Nat.mod_lt n hd
          omega)
      have hs : 0 < (n:ℝ) := by positivity
      field_simp
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn'
      rw [div_le_div_iff₀ (by positivity) hr,one_mul]
      exact_mod_cast Nat.div_mul_le_self n d
)

theorem Join733.unique {n m : ℕ} {X Y Z Z' : List ℕ}
    (hz : augmented n m X Y Z) (hz' : augmented n m X Y Z') : Z = Z' := (
  by
    exact use_core_inj (n+m) hz.1 hz'.1 (hz.2.trans hz'.2.symm)
)

theorem Join733.cancel {n m : ℕ} {X X' Y Z : List ℕ}
    (hx : X ∈ allLinesSequences n) (hx' : X' ∈ allLinesSequences n)
    (hz : augmented n m X Y Z) (hz' : augmented n m X' Y Z) : X = X' := (
  by
    exact use_core_inj n hx hx' (add_right_cancel (hz.2.symm.trans hz'.2))
)

theorem Join733.core_sum {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences n)
    {t : ℕ} (ht : 2 ≤ t) :
    mass X t = ((core X).map (·-t)).sum := (
  by
    change ((X : Multiset ℕ).map (·-t)).sum = _
    rw [← use_split_core hx,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,
      Multiset.sum_replicate,smul_eq_mul,Nat.sub_eq_zero_of_le ht,mul_zero,add_zero]
)

theorem Join733.twos {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences n) :
    total (core X) + (X : Multiset ℕ).count 2 * 2 = weight n := (
  by
    have ht := use_pair_total hx
    rw [← use_split_core hx,total,Multiset.map_add,Multiset.sum_add,
      Multiset.map_replicate,Multiset.sum_replicate,smul_eq_mul] at ht
    exact ht
)

theorem Join733.g_scale {s : ℕ → ℕ} {q : ℝ} (hs : Tendsto s atTop atTop)
    (hq : Tendsto (fun n : ℕ => (s n : ℝ)/n) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => Real.log (g (s n)) / Real.sqrt n)
      atTop (𝓝 (2*Real.pi/Real.sqrt 3 * Real.sqrt q)) := (
  by
    apply ((use_value.comp hs).mul hq.sqrt).congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hx hn
    change Real.log (g (s n)) / Real.sqrt (s n) * Real.sqrt ((s n:ℝ)/n) = _
    rw [Real.sqrt_div (by positivity)]
    field_simp
)

theorem Join733.large_profile {r k t : ℕ} (hr : r ≤ k^2) (ht : 2 ≤ t) :
    ∃ Y ∈ allLinesSequences r, 4*r ≤ mass Y t + t*(6*k) := (
  by
    obtain ⟨P,hp,rfl⟩ := use_place hr
    have hf := (use_all_rich_lines P 2 le_rfl).1
    have hl : ∀ l : Line, l ∈ hf.toFinset ↔ 2 ≤ lineCount P l := fun _ => hf.mem_toFinset
    exact ⟨_,⟨P,rfl,_,hl,rfl⟩,use_grid_mass ht hp hl⟩
)

theorem Join733.undo (v x : Point) (l : Line) :
    x ∈ (shifted v l).val ↔ -v + x ∈ l.val := (
  by
    simpa using shift_mem v (-v+x) l
)

theorem Join733.shift_count (v : Point) (P : Finset Point) (l : Line) :
    lineCount (shift v P) (shifted v l) = lineCount P l := (
  by
    rw [shift,lineCount,Finset.filter_image,Finset.card_image_of_injective _ (add_right_injective v)]
    unfold lineCount
    congr 1
    ext x
    simp only [Finset.mem_filter,shift_mem]
)

theorem Join733.fiber_small {P : Finset Point} {a : ℝ} (ha : Set.InjOn (slopeCoord a) P)
    (x : Point) (l : Line) (hl : 2 ≤ lineCount P l) :
    {u : ℝ | path a u + x ∈ l.val}.Finite := (
  by
    obtain ⟨j,_,hj⟩ := use_graph_fiber a (slopeCoord a x)
    have hne : l ≠ j := by
      rintro rfl
      obtain ⟨p,hp,q,hq,hn⟩ := Finset.one_lt_card.mp hl
      obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq₁,hq₂⟩ := Finset.mem_filter.mp hq
      exact hn (ha hp₁ hq₁ (((hj p).mp hp₂).trans ((hj q).mp hq₂).symm))
    let f := fun t => path a t + x
    have hi : Function.Injective f := fun _ _ h => path_inj a (add_right_cancel h)
    refine ((use_meet_finite hne).preimage hi.injOn).subset ?_
    intro t ht
    refine ⟨(hj _).mpr ?_,ht⟩
    simp [slopeCoord,f,path]
    ring
)

theorem Join733.combine {P Q : Finset Point} {A B : Multiset ℕ}
    (h : separate P Q) (ha : Realizes P A) (hb : Realizes Q B) :
    Realizes (P ∪ Q) (A+B) := (
  by
    obtain ⟨L,hL,rfl⟩ := ha
    obtain ⟨R,hR,rfl⟩ := hb
    obtain ⟨hd,hp,hq⟩ := h
    have hz : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro l hl hr
      have h1 := (hL l).mp hl
      have h2 := (hR l).mp hr
      have := hp l (by omega)
      omega
    have hU : ∀ l : Line, l ∈ L ∪ R ↔ 3 ≤ lineCount (P ∪ Q) l := by
      intro l
      rw [Finset.mem_union,hL,hR,union_count hd]
      have h1 := hp l
      have h2 := hq l
      omega
    refine ⟨L ∪ R,hU,?_⟩
    have hu : (L ∪ R).val = L.val + R.val := by
      rw [← Finset.disjUnion_eq_union L R hz]
      rfl
    rw [hu,Multiset.map_add]
    congr 1
    · apply Multiset.map_congr rfl
      intro l hl
      have he := (hL l).mp hl
      rw [union_count hd,hp l (by omega),add_zero]
    · apply Multiset.map_congr rfl
      intro l hl
      have he := (hR l).mp hl
      rw [union_count hd,hq l (by omega),zero_add]
)

theorem Join733.mass_add {n m : ℕ} {X Y Z : List ℕ}
    (hx : X ∈ allLinesSequences n) (hy : Y ∈ allLinesSequences m) (hz : augmented n m X Y Z)
    {t : ℕ} (ht : 2 ≤ t) : mass Z t = mass X t + mass Y t := (
  by
    rw [core_sum hx ht,core_sum hy ht,core_sum hz.1 ht,hz.2,Multiset.map_add,Multiset.sum_add]
)

theorem Join733.ordinary_count {n m : ℕ} {X Y Z : List ℕ}
    (hx : X ∈ allLinesSequences n) (hy : Y ∈ allLinesSequences m) (hz : augmented n m X Y Z) :
    (Z : Multiset ℕ).count 2 = (X : Multiset ℕ).count 2 + (Y : Multiset ℕ).count 2 + n*m := (
  by
    have hh := twos hz.1
    have ha : total (core Z) = total (core X) + total (core Y) := by
      rw [hz.2,total,Multiset.map_add,Multiset.sum_add]
      rfl
    rw [ha,weigh,← twos hx,← twos hy] at hh
    omega
)

theorem Join733.quarter_rate :
    Tendsto (fun n : ℕ => Real.log (g (n/4)) / Real.sqrt n)
      atTop (𝓝 (Real.pi/Real.sqrt 3)) := (
  by
    have ht : Tendsto (fun n : ℕ => n/4) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (4*b)] with n hn
      omega
    have h := g_scale ht (div_scale 4 (by decide))
    rw [show 2*Real.pi/Real.sqrt 3 * Real.sqrt (1/(↑(4:ℕ):ℝ)) = Real.pi/Real.sqrt 3 by
      rw [Real.sqrt_div (by norm_num)]
      norm_num
      ring] at h
    exact h
)

theorem Join733.inverse (v : Point) (l : Line) : shifted (-v) (shifted v l) = l := (
  by
    apply Subtype.ext
    ext x
    rw [undo,neg_neg,shift_mem]
)

theorem Join733.finite_forbidden {P Q : Finset Point} {a : ℝ}
    (ha : Set.InjOn (slopeCoord a) P) : (forbidden P Q a).Finite := (
  by
    let R := {l : Line | 2 ≤ lineCount P l}
    have hr : R.Finite := (use_all_rich_lines P 2 le_rfl).1
    have h : (⋃ x ∈ (Q : Set Point), ⋃ l ∈ R, {t | path a t + x ∈ l.val}).Finite :=
      Q.finite_toSet.biUnion fun x _ => hr.biUnion fun l hl => fiber_small ha x l hl
    apply h.subset
    rintro t ⟨x,hx,l,hl,ht⟩
    exact Set.mem_biUnion hx (Set.mem_biUnion hl ht)
)

theorem Join733.complete {n m : ℕ} {X Y Z : List ℕ}
    (hx : X ∈ allLinesSequences n) (hy : Y ∈ allLinesSequences m) (hz : augmented n m X Y Z) :
    (Z : Multiset ℕ) = (X : Multiset ℕ) + (Y : Multiset ℕ) + Multiset.replicate (n*m) 2 := (
  by
    calc
      _ = _ := (use_split_core hz.1).symm
      _ = _ := by
        rw [hz.2,ordinary_count hx hy hz,Multiset.replicate_add,Multiset.replicate_add]
        conv_rhs => rw [← use_split_core hx,← use_split_core hy]
        ac_rfl
)

theorem Join733.shift_inj (v : Point) : Function.Injective (shifted v) := (
  by
    exact Function.LeftInverse.injective (inverse v)
)

theorem Join733.unshift_count (v : Point) (P : Finset Point) (l : Line) :
    lineCount (shift v P) l = lineCount P (shifted (-v) l) := (
  by
    have h := shift_count v P (shifted (-v) l)
    rw [show shifted v (shifted (-v) l) = l by simpa using inverse (-v) l] at h
    exact h
)

theorem Join733.move {P : Finset Point} {M : Multiset ℕ} (h : Realizes P M) (v : Point) :
    Realizes (shift v P) M := (
  by
    obtain ⟨R,hR,rfl⟩ := h
    let f : Line ↪ Line := ⟨shifted v,shift_inj v⟩
    refine ⟨R.map f,fun l => ?_,?_⟩
    · constructor
      · intro hl
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hl
        change 3 ≤ lineCount (shift v P) (shifted v j)
        rw [shift_count]
        exact (hR j).mp hj
      · intro hl
        rw [unshift_count] at hl
        refine Finset.mem_map.mpr ⟨_,(hR _).mpr hl,?_⟩
        change shifted v (shifted (-v) l) = l
        simpa using inverse (-v) l
    · change (R.val.map (shifted v)).map (lineCount (shift v P)) = _
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      exact fun l _ => shift_count v P l
)

theorem Join733.translate_apart (P Q : Finset Point) :
    ∃ v : Point, separate P (shift v Q) := (
  by
    obtain ⟨a,ha⟩ := use_separating (P ∪ Q)
    have hp : Set.InjOn (slopeCoord a) P := ha.mono (by simp)
    have hq : Set.InjOn (slopeCoord a) Q := ha.mono (by simp)
    let S := {v : Point | ∃ x ∈ P, ∃ y ∈ Q, v = x-y}
    have hs : S.Finite := by
      refine ((P.finite_toSet.prod Q.finite_toSet).image (fun z => z.1 - z.2)).subset ?_
      rintro v ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    obtain ⟨t,ht⟩ := (((hs.preimage (path_inj a).injOn).union (finite_forbidden (Q:=Q) hp)).union
      ((finite_forbidden (Q:=P) hq).preimage (neg_injective (G:=ℝ)).injOn)).exists_notMem
    have h1 : t ∉ forbidden P Q a := fun h => ht (Or.inl (Or.inr h))
    have h2 : -t ∉ forbidden Q P a := fun h => ht (Or.inr h)
    refine ⟨path a t, Finset.disjoint_left.mpr ?_,free h1,?_⟩
    · intro x hx hy
      obtain ⟨y,hyQ,rfl⟩ := Finset.mem_image.mp hy
      exact ht (Or.inl (Or.inl ⟨_,hx,y,hyQ,(add_sub_cancel_right _ _).symm⟩))
    · intro j hj
      rw [unshift_count] at hj
      have hz := free h2 _ hj
      rw [path_neg,shift_count] at hz
      exact hz
)

theorem Join733.adjoin {n m : ℕ} {X Y : List ℕ}
    (hx : X ∈ allLinesSequences n) (hy : Y ∈ allLinesSequences m) :
    ∃ Z, augmented n m X Y Z := (
  by
    obtain ⟨P,hp,ha⟩ := core_realized hx
    obtain ⟨Q,hq,hb⟩ := core_realized hy
    obtain ⟨v,hv⟩ := translate_apart P Q
    let U := P ∪ shift v Q
    have hu : U.card = n+m := by
      rw [show U = _ from rfl,Finset.card_union_of_disjoint hv.1,shift,
        Finset.card_image_of_injective _ (add_right_injective v),hp,hq]
    have hf := (use_all_rich_lines U 2 le_rfl).1
    have hl : ∀ j : Line, j ∈ hf.toFinset ↔ 2 ≤ lineCount U j := fun _ => hf.mem_toFinset
    exact ⟨_,⟨U,hu,_,hl,rfl⟩,use_recover (combine hv ha (move hb v)) hl⟩
)

theorem Join733.inject_grid {n r k t b e : ℕ} {S : Set (List ℕ)}
    (hs : S ⊆ allLinesSequences n) (hmin : ∀ X ∈ S, b ≤ mass X t)
    (hr : r ≤ k^2) (ht : 2 ≤ t) (he : e ≤ t^2)
    (hb : 2*(n+r) + t*(6*k) < b + 4*r) :
    S.ncard ≤ (missed (n+r) e).ncard := (
  by
    obtain ⟨Y,hY,hv⟩ := large_profile hr ht
    have hX : ∀ X : S, X.val ∈ allLinesSequences n := fun X => hs X.property
    choose Z hZ using fun X : S => adjoin (hX X) hY
    have hmiss : ∀ X, Z X ∈ missed (n+r) e := by
      intro X
      refine ⟨(hZ X).1,fun h => ?_⟩
      have h1 := use_mass_upper ht he h
      rw [mass_add (hX X) hY (hZ X) ht] at h1
      have h2 : b ≤ mass X.val t := hmin _ X.property
      omega
    let I : S → missed (n+r) e := fun X => ⟨Z X,hmiss X⟩
    have hi : Function.Injective I := by
      intro X X' hh
      apply Subtype.ext
      apply cancel (hX X) (hX X') (hZ X)
      rw [show Z X = Z X' from congrArg Subtype.val hh]
      exact hZ X'
    have hf : (missed (n+r) e).Finite := (use_finite_both _).1.diff
    letI : Finite (missed (n+r) e) := hf
    simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective I hi
)

theorem Join733.boost {n r k t b e : ℕ} (hr : r ≤ k^2) (ht : 2 ≤ t) (he : e ≤ t^2)
    (hb : 2*(n+r) + t*(6*k) < b + 4*r) :
    (saturated n t b).ncard ≤ (missed (n+r) e).ncard := (
  by
    exact inject_grid (fun _ h => use_subset_lists n h.1) (fun _ h => h.2) hr ht he hb
)

theorem Join733.every_list {n r t e : ℕ} (ht : 2 ≤ t) (he : e ≤ t^2)
    (hr : 2*(n+r)+t*(6*(r.sqrt+1)) < 4*r) :
    f n ≤ (missed (n+r) e).ncard := (
  by
    exact inject_grid (n:=n) (k:=r.sqrt+1) (b:=0) (Set.Subset.refl _)
      (fun _ _ => Nat.zero_le _) (by rw [sq]; exact (Nat.lt_succ_sqrt r).le) ht he (by omega)
)

theorem Join733.transfer {n r t e : ℕ} (ht : 2 ≤ t) (he : e ≤ t^2)
    (hr : t*(6*(r.sqrt+1)) < r) :
    (saturated n t (2*n-r)).ncard ≤ (missed (n+r) e).ncard := (
  by
    refine boost (k:=r.sqrt+1) ?_ ht he ?_
    · rw [sq]
      exact (Nat.lt_succ_sqrt r).le
    · omega
)

theorem Join733.quarter {N t e : ℕ} (ht : 2 ≤ t) (he : e ≤ t^2)
    (hs : t*(6*(N.sqrt+1)) < N) : f (N/4) ≤ (missed N e).ncard := (
  by
    let r := N-N/4
    have h : N/4 + r = N := by unfold r; omega
    have hr : r.sqrt ≤ N.sqrt := Nat.sqrt_le_sqrt (by unfold r; omega)
    have hv : t * (6*(r.sqrt+1)) < N := lt_of_le_of_lt (by gcongr) hs
    have hh := every_list (n:=N/4) (r:=r) ht he (by omega)
    rwa [h] at hh
)

theorem Join733.quarter_eventually {c : ℝ} (hc : c < 1/36) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, (e : ℝ) ≤ c*N → f (N/4) ≤ (missed N e).ncard := (
  by
    have hs : Tendsto (fun N : ℕ => ((threshold N / 2 : ℕ) : ℝ)/Real.sqrt N)
        atTop (𝓝 (1/6:ℝ)) := by
      have hv : Tendsto (fun N : ℕ => (1:ℝ)/Real.sqrt N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hu := use_threshold_scale.div_const 2
      rw [show (1:ℝ)/3/2=1/6 by norm_num] at hu
      have hl := hu.sub hv
      rw [sub_zero] at hl
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hm : (threshold n : ℝ) ≤ 2 * ((threshold n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast
          (by omega : threshold n ≤ 2*(threshold n / 2)+1)
        have hh : 0 < Real.sqrt (n:ℝ) := by positivity
        field_simp
        linarith
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hm : 2*((threshold n/2 : ℕ) : ℝ) ≤ (threshold n : ℝ) := by exact_mod_cast
          (by omega : 2*(threshold n / 2) ≤ threshold n)
        have hh : 0 < Real.sqrt (n:ℝ) := by positivity
        field_simp
        linarith
    have hh := hs.pow 2
    norm_num [div_pow,Real.sq_sqrt] at hh
    filter_upwards [hh.eventually (lt_mem_nhds hc),eventually_ge_atTop 169] with n hn hn'
    intro e he
    have hx : 13 ≤ n.sqrt := Nat.le_sqrt.mpr hn'
    have hq : 2 ≤ threshold n / 2 := by unfold threshold; omega
    apply quarter hq
    · rw [lt_div_iff₀ (by positivity : (0:ℝ) < n)] at hn
      exact_mod_cast (he.trans hn.le)
    · have h₁ := (use_threshold_bounds (n:=n) (by omega)).2
      calc
        _ = 3*(n.sqrt+1) * (2*(threshold n/2)) := by ring
        _ ≤ 3*(n.sqrt+1) * threshold n := by gcongr; omega
        _ < n := h₁
)

theorem Join733.abundant {a c : ℝ} (ha : a < Real.pi / Real.sqrt 3) (hc : c < 1/36) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, (e : ℝ) ≤ c*N →
      Real.exp (a * Real.sqrt N) < ((missed N e).ncard : ℝ) := (
  by
    filter_upwards [quarter_eventually hc,quarter_rate.eventually (lt_mem_nhds ha),
      eventually_gt_atTop 0] with n hn hh hp
    intro e he
    have hg : 1 ≤ (g (n/4) : ℝ) := by exact_mod_cast (use_sandwich _).2.1
    have hx : (g (n/4) : ℝ) ≤ (missed n e).ncard := by
      exact_mod_cast ((use_sandwich (n/4)).2.2.trans (hn e he))
    apply lt_of_lt_of_le _ hx
    rw [← Real.lt_log_iff_exp_lt (lt_of_lt_of_le zero_lt_one hg)]
    exact (lt_div_iff₀ (by positivity : (0:ℝ) < Real.sqrt n)).mp hh
)
