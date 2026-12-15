import Reuse

open Finset Real Filter Erdos664BlockDesign Design664
open scoped Classical Topology

theorem Design664.miss_sub {α : Type} [Fintype α] [DecidableEq α]
    {k : ℕ} {S : Finset α} {X : Samples α k} (h : X ∈ badLine k S) :
    X ∈ (S.powerset.filter (fun T => S.card ≤ k*T.card)).biUnion
      (fun T => ((univ : Samples α k) \ (T ×ˢ univ)).powerset) := (
  by
    refine mem_biUnion.mpr ⟨S \ proj X, mem_filter.mpr
      ⟨mem_powerset.mpr sdiff_subset, (mem_filter.mp h).2⟩, mem_powerset.mpr ?_⟩
    intro p hp
    refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
    exact (mem_sdiff.mp (mem_product.mp hm).1).2 (mem_image.mpr ⟨p, hp, rfl⟩)
)

theorem Design664.plane_exp {q : ℕ} (hq : 6 ≤ q) : planeN q < 2 ^ q := (
  by
    unfold planeN
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ 2]; nlinarith
)

theorem Design664.proj_meets {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β]
    {X : Finset (α × β)} {S : Finset α} (h : (proj X ∩ S).Nonempty) :
    (X ∩ (S ×ˢ univ)).Nonempty := (
  by
    obtain ⟨x, hx⟩ := h
    obtain ⟨a, b⟩ := mem_inter.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp a
    exact ⟨p, mem_inter.mpr ⟨hp, mem_product.mpr ⟨b, mem_univ _⟩⟩⟩
)

theorem Design664.lift_disjoint {α ι : Type} [DecidableEq α]
    {I : Finset ι} {S : ι → Finset α} (h : Set.PairwiseDisjoint (I : Set ι) S) (k : ℕ) :
    Set.PairwiseDisjoint (I : Set ι) (fun i => S i ×ˢ (univ : Finset (Fin (2*k)))) := (
  by
    intro i hi j hj hij
    exact disjoint_product.mpr (Or.inl (h hi hj hij))
)

theorem Design664.escape_le (k : ℕ) :
    0 < escape k ∧ escape k ≤ 1 := (
  by
    unfold escape
    exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
)

theorem Design664.cap_lower {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 1 ≤ C) :
    8 * (r : ℝ) * C ≤ cap r C := (
  by
    have h : 8*r ≤ 2^(4*r^2) := calc
      _ ≤ 2^3 * 2^r := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(3+r) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by nlinarith)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
)

theorem Design664.cap_step {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 1 ≤ C) :
    2 * cap r (containerCNext (r+1) C) ≤ cap (r+1) C := (
  by
    have h : 2^(r+3)*(r+1) + 1 ≤ 2^(r+3) * 2^(r+1) := by
      have h1 : 1 ≤ (2:ℕ)^(r+3) := one_le_pow₀ (by decide)
      have h2 := Nat.mul_le_mul_left (2^(r+3)) (Nat.lt_two_pow_self (n := r+1))
      nlinarith only [h1,h2]
    have hn : 2 * 2^(4*r^2) * (2 * (2^(r+3)*(r+1)+1)) ≤ 2^(4*(r+1)^2) := by
      calc
        _ ≤ 2^1 * 2^(4*r^2) * (2^1 * (2^(r+3) * 2^(r+1))) := by
          rw [pow_one]; gcongr
        _ = 2^(1+4*r^2+(1+(r+3+(r+1)))) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        _ ≤ _ := pow_le_pow_right₀ (by decide) (by nlinarith)
    unfold cap containerCNext
    simp only [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [mul_assoc _ 2]
    exact_mod_cast hn
)

theorem Design664.scale_large {k : ℕ} (hk : 2 ≤ k) :
    (100 : ℝ) * k ≤ scale k := (
  by
    have h : 100 * k ≤ 2^(32*k^2) := calc
      _ ≤ 2^7 * 2^k := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
      _ = 2^(7+k) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by nlinarith)
    unfold scale
    exact_mod_cast h
)

theorem Design664.root_power {q k : ℕ} (hk : 2 ≤ k) :
    root q k ^ (4*k) = (q : ℝ) ∧ root q k ^ 4 = (q : ℝ) ^ (1 / (k:ℝ)) := (
  by
    have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    unfold root
    constructor
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      field_simp
)

theorem Design664.dense_line {α : Type} [DecidableEq α] {R S : Finset α}
    {k : ℕ} (hk : 2 ≤ k) (h : large k R S) : (k-1)*S.card < k * (R ∩ S).card := (
  by
    unfold large at h
    rw [inter_comm]
    have he := card_inter_add_card_sdiff S R
    cases k with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; nlinarith
)

theorem Design664.size_sqrt {q n x k : ℕ} (hq : 0 < q) (hk : 2 ≤ k)
    (hn : n ≤ planeN q) (hx : (k-1)*(q+1) < k*x) :
    (1 - 1/(k:ℝ)) * √(n:ℝ) < x := (
  by
    have hq' : (n:ℝ) < ((q:ℝ)+1)^2 := by
      have : n < (q+1)^2 := by unfold planeN at hn; nlinarith
      exact_mod_cast this
    have hs : √(n:ℝ) < (q:ℝ)+1 := (Real.sqrt_lt' (by positivity)).mpr hq'
    have hk1 : 1 ≤ k := by omega
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hx' : ((k:ℝ)-1)*(q+1) < (k:ℝ)*x := by
      exact_mod_cast (show (((k-1 : ℕ):ℝ))*((q:ℝ)+1) < (k:ℝ)*x from by exact_mod_cast hx)
    rw [show 1 - 1 / (k:ℝ) = ((k:ℝ) - 1) / k by rw [sub_div, div_self (by positivity)]]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
)

theorem Design664.log_plane {q k : ℕ} (hk : 2 ≤ k) (hq : q ≤ 2 * threshold k) :
    log (planeN q : ℝ) < 10000 * (k:ℝ)^3 := (
  by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 1 ≤ threshold k := Nat.one_le_pow _ _ (by decide)
    have hq' : planeN q ≤ (2 ^ (4096*k^3+2))^2 := by
      rw [pow_add, show (2:ℕ)^2 = 4 by decide]
      change planeN q ≤ (threshold k * 4)^2
      unfold planeN
      nlinarith
    have hle : (planeN q:ℝ) ≤ ((2:ℝ) ^ (4096*k^3+2))^2 := by exact_mod_cast hq'
    have hh := Real.log_le_log (by unfold planeN; positivity) hle
    rw [Real.log_pow, Real.log_pow] at hh
    push_cast at hh
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hc : (1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ (by linarith)
    nlinarith
)

theorem Design664.choose_k {c : ℝ} (hc : c < 1) (N : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ N ≤ k ∧ c < 1 - 1/(k:ℝ) := (
  by
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-c))
    refine ⟨max 2 (max k N), le_max_left _ _, (le_max_right k N).trans (le_max_right _ _), ?_⟩
    have h1 : (1/(1-c)) < (max 2 (max k N) : ℕ) := hk.trans_le
      (Nat.cast_le.mpr ((le_max_left k N).trans (le_max_right _ _)))
    have hp := sub_pos.mpr hc
    have hh := one_div_lt_one_div_of_lt (by positivity) h1
    rw [one_div_one_div] at hh
    linarith
)

theorem Design664.partial_of_balanced {n m : ℕ} {A : Fin m → Finset (Fin n)} (h : balanced A) :
    ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1 := (
  by
    intro i j hij
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    obtain ⟨hxi,hxj⟩ := mem_inter.mp hx
    obtain ⟨hyi,hyj⟩ := mem_inter.mp hy
    exact hij ((h x y hxy).unique ⟨hxi,hyi⟩ ⟨hxj,hyj⟩)
)

theorem Design664.induced {q k : ℕ} [Fact q.Prime] (R : Finset (PG q))
    (hblock : ∀ B : Finset (PG q), B ⊆ R → (∀ l, (B ∩ linePts l).Nonempty) →
        ∃ l, k < (B ∩ linePts l).card) :
    ∃ A : Fin (planeN q) → Finset (Fin R.card), balanced A ∧ blocked A k ∧
      ∀ i, ∃ l, (A i).card = (R ∩ linePts l).card := (
  by
    let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let u : Fin (planeN q) ≃ PG q := (Fintype.equivFinOfCardEq (use_card_PG q)).symm
    let v := fun x : Fin R.card => (e x).val
    have hinj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
    let A := fun i => univ.filter (fun x : Fin R.card => v x ∈ linePts (u i))
    have hm (i) (x) : x ∈ A i ↔ v x ∈ linePts (u i) := by simp [A]
    have hi (B : Finset (Fin R.card)) (i) :
        (B ∩ A i).image v = B.image v ∩ linePts (u i) := by
      ext p
      simp only [mem_image, mem_inter, hm]
      constructor
      · rintro ⟨x, ⟨hx,hxl⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,hxl⟩
      · rintro ⟨⟨x,hx,rfl⟩,hxl⟩
        exact ⟨x,⟨hx,hxl⟩,rfl⟩
    refine ⟨A, ?_, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨l,⟨hx,hy⟩,huniq⟩ := use_existsUnique_line (hinj.ne hxy)
      refine ⟨u.symm l, by simpa only [hm,u.apply_symm_apply,use_mem_linePts] using And.intro hx hy, ?_⟩
      rintro i ⟨hxi,hyi⟩
      exact u.injective ((huniq (u i) ⟨use_mem_linePts.mp ((hm i x).mp hxi),
        use_mem_linePts.mp ((hm i y).mp hyi)⟩).trans (u.apply_symm_apply l).symm)
    · intro B hB
      have hsub : B.image v ⊆ R := by
        intro p hp
        obtain ⟨x,_,rfl⟩ := mem_image.mp hp
        exact (e x).property
      have hits (l) : (B.image v ∩ linePts l).Nonempty := by
        obtain ⟨i,rfl⟩ := u.surjective l
        rw [← hi]
        exact (hB i).image _
      obtain ⟨l,hl⟩ := hblock (B.image v) hsub hits
      obtain ⟨i,rfl⟩ := u.surjective l
      rw [← hi,card_image_of_injective _ hinj] at hl
      exact ⟨i,hl⟩
    · intro i
      have hu : univ.image v = R := by
        ext p
        constructor
        · intro hp
          obtain ⟨x,_,rfl⟩ := mem_image.mp hp
          exact (e x).property
        · intro hp
          obtain ⟨x,hx⟩ := e.surjective ⟨p,hp⟩
          exact mem_image.mpr ⟨x,mem_univ _,congrArg Subtype.val hx⟩
      refine ⟨u i, ?_⟩
      have he := hi univ i
      rw [univ_inter,hu] at he
      rw [← he,card_image_of_injective _ hinj]
)

theorem Design664.miss_count {α : Type} [Fintype α] [DecidableEq α]
    (k : ℕ) (S : Finset α) :
    (badLine k S).card * 2 ^ S.card ≤ 2 ^ (univ : Samples α k).card := (
  by
    let U := (univ : Samples α k)
    let J := S.powerset.filter (fun T => S.card ≤ k*T.card)
    let F := fun T : Finset α => (U \ (T ×ˢ univ)).powerset
    have hJ : J.card ≤ 2 ^ S.card := (card_filter_le _ _).trans (card_powerset S).le
    have hle (T : Finset α) (hT : T ∈ J) : (F T).card ≤ 2 ^ (U.card - 2*S.card) := by
      have hsub : T ×ˢ (univ : Finset (Fin (2*k))) ⊆ U := subset_univ _
      unfold F
      rw [card_powerset, card_sdiff_of_subset hsub, card_product, card_univ (α := Fin (2*k)), Fintype.card_fin]
      apply pow_le_pow_right₀ (by decide)
      exact Nat.sub_le_sub_left (by nlinarith [(mem_filter.mp hT).2]) _
    by_cases hk : k = 0
    · subst k
      by_cases hs : S.card = 0
      · rw [hs, pow_zero, mul_one]
        exact (card_filter_le _ _).trans (card_powerset _).le
      have hz : badLine 0 S = ∅ := by ext; simp [badLine, hs]
      simp [hz]
    have hsize : 2 * S.card ≤ U.card := by
      simp only [U, card_univ, Fintype.card_prod, Fintype.card_fin]
      nlinarith [card_le_univ S, Nat.mul_le_mul_left (Fintype.card α) (show 1 ≤ k by omega)]
    calc
      _ ≤ (J.biUnion F).card * 2 ^ S.card :=
        Nat.mul_le_mul_right _ (card_le_card fun _ h => miss_sub h)
      _ ≤ J.card * 2 ^ (U.card-2*S.card) * 2 ^ S.card :=
        Nat.mul_le_mul_right _ (card_biUnion_le_card_mul J F _ hle)
      _ ≤ 2 ^ S.card * 2 ^ (U.card-2*S.card) * 2 ^ S.card := by gcongr
      _ = 2 ^ U.card := by rw [← pow_add, ← pow_add]; congr 1; omega
)

theorem Design664.samples_hit {q k : ℕ} [Fact q.Prime] (hk : 2 ≤ k) (C : Finset (PG q))
    (hC : C.card ≤ 6 * k * q) :
    ((badCover k C).card : ℝ) ≤
      (1 - escape k) ^ (q / (50*k)) * 2 ^ (univ : Samples (PG q) k).card := (
  by
    obtain ⟨I,hI,hL,hdis⟩ := use_exists_disjoint_light_lines hk C hC
    let F := fun l => (C ∩ linePts l) ×ˢ (univ : Finset (Fin (2*k)))
    let U := (univ : Samples (PG q) k)
    have hsub : badCover k C ⊆ U.powerset.filter (fun X => ∀ i ∈ I, (X ∩ F i).Nonempty) := by
      intro X hx
      obtain ⟨hX,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hX, fun i _ => proj_meets (h i)⟩
    have hl : ∀ i ∈ I, (F i).card ≤ 24 * k^2 := by
      intro i hi
      simp only [F, card_product, card_univ, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul_right k (hL i hi)]
    refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ?_
    have ht := use_card_powerset_hit_disjoint I F U (fun _ _ => subset_univ _) (lift_disjoint hdis k)
    refine le_trans (le_of_eq ?_) (le_trans ht.le ?_)
    · congr 2; ext; simp
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hI, ← prod_const]
    exact Finset.prod_le_prod
      (fun i _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
      (fun i hi => sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hl i hi)) _)
)

theorem Design664.cap_control {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 1 ≤ C) :
    1 / cap r C ≤ containerAlpha r C ∧ containerBeta r C ≤ cap r C ∧
    containerMinTauN r C ≤ cap r C ∧ 1 / (cap r C)^2 ≤ containerMaxTau r C := (
  by
    induction r, hr using Nat.le_induction generalizing C with
    | base =>
      simp only [containerAlpha,containerBeta,containerMinTauN,containerMaxTau,cap]
      norm_num1
      refine ⟨one_div_le_one_div_of_le (by positivity) (by linarith), by linarith,
        by linarith, one_div_le_one_div_of_le (by positivity) ?_⟩
      nlinarith
    | succ r hr ih =>
      have h' : 1 ≤ containerCNext (r+1) C := by
        unfold containerCNext
        have : (0:ℝ) ≤ 2^(r+1+2) * ((r+1 : ℕ) : ℝ) := by positivity
        nlinarith
      obtain ⟨ha,hb,hm,ht⟩ := ih h'
      have hu := cap_step hr hC
      have hv := cap_lower hr h'
      have hw := cap_lower (Nat.le_succ_of_le hr) hC
      have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
      have hprev : 2 ≤ cap r (containerCNext (r+1) C) := by nlinarith only [hv,h',rr]
      have hinc : cap r (containerCNext (r+1) C) ≤ cap (r+1) C := by linarith
      have hpos : 1 ≤ cap (r+1) C := by linarith
      have h4 : 4 * ((r+1 : ℕ) : ℝ) * C ≤ cap (r+1) C := by
        linarith only [hw, hpos]
      have h8 : 8 * ((r+1 : ℕ) : ℝ) * C ≤ (cap (r+1) C)^2 := by nlinarith only [hw,hpos]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hr
      rw [containerAlpha, containerBeta, containerMinTauN, containerMaxTau]
      refine ⟨le_min (one_div_le_one_div_of_le (by positivity) h4)
        ((one_div_le_one_div_of_le (by linarith) hinc).trans ha), by linarith,
        max_le ?_ (hm.trans hinc), le_min (one_div_le_one_div_of_le (by positivity) h8) ?_⟩
      · push_cast at h4
        nlinarith
      · exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hinc 2)).trans ht
)

theorem Design664.scale_pos {k : ℕ} (hk : 2 ≤ k) : (100 : ℝ) ≤ scale k := (
  by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith [scale_large hk]
)

theorem Design664.order_large {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    6 ≤ q ∧ 100*k ≤ q := (
  by
    have h : 100*k ≤ 2^(32*k^2) := by exact_mod_cast (show (100:ℝ)*k ≤ 2^(32*k^2) from scale_large hk)
    have h1 : 2^(32*k^2) ≤ threshold k :=
      pow_le_pow_right₀ (by decide) (by nlinarith [Nat.mul_le_mul_right (k^2) hk])
    omega
)

theorem Design664.root_lower {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    scale k ^ 32 ≤ root q k := (
  by
    refine le_of_pow_le_pow_left₀ (by omega : 4*k ≠ 0) (by unfold root; positivity) ?_
    rw [(root_power hk).1]
    unfold scale
    rw [← pow_mul, ← pow_mul, show 32*k^2*(32*(4*k)) = 4096*k^3 by ring]
    unfold threshold at hq
    exact_mod_cast hq
)

theorem Design664.dense_total {q k : ℕ} [Fact q.Prime] (hk : 2 ≤ k) (R : Finset (PG q))
    (h : ∀ l, large k R (linePts l)) :
    (k-1) * planeN q < k * R.card := (
  by
    have hn : (Finset.univ : Finset (PG q)).Nonempty := ⟨.apex,mem_univ _⟩
    apply Nat.lt_of_mul_lt_mul_right (a:=q+1)
    calc
      _ = ∑ _l : PG q, (k-1)*(q+1) := by simp [planeN,use_card_PG]; ring
      _ < ∑ l : PG q, k * (R ∩ linePts l).card :=
        sum_lt_sum_of_nonempty hn fun l _ => by simpa only [use_linePts_card] using dense_line hk (h l)
      _ = _ := by rw [← Finset.mul_sum, use_sum_linePts_inter_card, mul_assoc]
)

theorem Design664.line_error {q : ℕ} [Fact q.Prime] (hq : 6 ≤ q) (k : ℕ) :
    2 * (univ.biUnion (fun l : PG q => badLine k (linePts l))).card <
      2 ^ (univ : Samples (PG q) k).card := (
  by
    let U := (univ : Samples (PG q) k)
    let F := fun l : PG q => badLine k (linePts l)
    have hsum : (univ.biUnion F).card * 2 ^ (q+1) ≤ planeN q * 2 ^ U.card := by
      calc
        _ ≤ (∑ l : PG q, (F l).card) * 2 ^ (q+1) := Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ l : PG q, (F l).card * 2 ^ (q+1) := by rw [sum_mul]
        _ ≤ ∑ _l : PG q, 2 ^ U.card := by
          apply sum_le_sum
          intro l _
          simpa only [use_linePts_card] using miss_count k (linePts l)
        _ = planeN q * 2 ^ U.card := by simp [planeN, use_card_PG]
    have hh := hsum.trans_lt (Nat.mul_lt_mul_of_pos_right (plane_exp hq) (by positivity))
    rw [pow_succ] at hh
    exact Nat.lt_of_mul_lt_mul_right (a:=2^q) (by
      change 2 * (univ.biUnion F).card * 2^q < 2^U.card * 2^q
      nlinarith only [hh])
)

theorem Design664.bad_union {q k : ℕ} [Fact q.Prime] (hk : 2 ≤ k)
    (𝒞 : Finset (Finset (PG q))) (hsize : ∀ C ∈ 𝒞, C.card ≤ 6*k*q)
    (hnum : 𝒞.card ≤ cost q k)
    (hsmall : (cost q k : ℝ) * (1 - escape k) ^ (q / (50*k)) < 1 / 2) :
    2 * (𝒞.biUnion (badCover k)).card < 2 ^ (univ : Samples (PG q) k).card := (
  by
    let U := (univ : Samples (PG q) k)
    have hpos := sub_nonneg.mpr (escape_le k).2
    have hlt : ((𝒞.biUnion (badCover k)).card : ℝ) < 1/2 * 2^U.card := by
      calc
        _ ≤ ((∑ C ∈ 𝒞, (badCover k C).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
        _ = ∑ C ∈ 𝒞, ((badCover k C).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _C ∈ 𝒞, (1 - escape k) ^ (q/(50*k)) * (2:ℝ)^U.card :=
          sum_le_sum fun C hC => samples_hit hk C (hsize C hC)
        _ = (𝒞.card : ℝ) * (1 - escape k) ^ (q / (50*k)) * 2^U.card := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (cost q k : ℝ) * (1 - escape k) ^ (q / (50*k)) * 2^U.card := by gcongr
        _ < 1/2 * 2^U.card := mul_lt_mul_of_pos_right hsmall (by positivity)
    have r : 2 * ((𝒞.biUnion (badCover k)).card : ℝ) < 2 ^ U.card := by linarith
    exact_mod_cast r
)

theorem Design664.control_scaled {k : ℕ} (hk : 2 ≤ k) :
    1 / scale k ≤ containerAlpha (k+1) 2 ∧ containerBeta (k+1) 2 ≤ scale k ∧
    containerMinTauN (k+1) 2 ≤ scale k ∧
    1 / (scale k)^2 ≤ containerMaxTau (k+1) 2 := (
  by
    have hc : cap (k+1) 2 ≤ scale k := by
      unfold cap scale
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hpos : 0 < cap (k+1) 2 := by unfold cap; positivity
    obtain ⟨ha,hb,hm,ht⟩ := cap_control (show 2 ≤ k+1 by omega) (C:=2) (by norm_num)
    exact ⟨(one_div_le_one_div_of_le hpos hc).trans ha,hb.trans hc,hm.trans hc,
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le hc 2)).trans ht⟩
)

theorem Design664.light_floor {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    (q:ℝ) ≤ ((q / (50*k) : ℕ) : ℝ) * scale k := (
  by
    have hq1 := (order_large hk hq).2
    have h : q ≤ (q / (50*k)) * (100*k) := by
      have hdiv := Nat.lt_div_mul_add (a:=q) (show 0 < 50*k by omega)
      nlinarith
    calc
      _ ≤ ((q / (50*k) : ℕ) : ℝ) * (100 * (k:ℝ)) := by exact_mod_cast h
      _ ≤ _ := by gcongr; exact scale_large hk
)

theorem Design664.n_lower {q k n : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q)
    (hc : (k-1) * planeN q < k*n) :
    planeN q < 2*n ∧ k < n := (
  by
    have hh : k ≤ 2*(k-1) := by omega
    have hm : planeN q < 2*n := by
      apply Nat.lt_of_mul_lt_mul_left (a:=k)
      nlinarith only [hc,Nat.mul_le_mul_right (planeN q) hh]
    have hq1 := (order_large hk hq).2
    have h : q ≤ planeN q := by unfold planeN; omega
    omega
)

theorem Design664.root_order {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    1 ≤ scale k ∧ scale k ≤ root q k ∧ root q k ^ 5 ≤ (q:ℝ) := (
  by
    have hs : 1 ≤ scale k := by linarith [scale_pos hk]
    have hl : scale k ≤ root q k :=
      (le_self_pow₀ hs (by decide : 32 ≠ 0)).trans (root_lower hk hq)
    have h := pow_le_pow_right₀ (hs.trans hl) (show 5 ≤ 4*k by omega)
    exact ⟨hs,hl,h.trans_eq (root_power hk).1⟩
)

theorem Design664.digits_bound {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    (digits q k : ℝ) * root q k ^ 4 ≤ scale k ^ 3 * q := (
  by
    have hq6 : (6:ℝ) ≤ q := by exact_mod_cast (order_large hk hq).1
    have hw := scale_pos hk
    have hβ := use_containerBeta_nonneg (k+1) 2 (by norm_num)
    have hquota : 0 ≤ quota q k := by unfold quota; positivity
    have hk' : (6:ℝ) * k ≤ scale k := by linarith [scale_large hk, Nat.cast_nonneg (α:=ℝ) k]
    rw [(root_power hk).2]
    calc
      _ ≤ containerBeta (k+1) 2 * quota q k * (q:ℝ) ^ (1/(k:ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = containerBeta (k+1) 2 * (6 * k * (q:ℝ)) := by
        unfold quota
        rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
      _ ≤ scale k * (scale k * q) := by gcongr; exact (control_scaled hk).2.1
      _ = scale k ^ 2 * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
)

theorem Design664.light_cost {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    (q:ℝ) ≤ ((q / (50*k) : ℕ) : ℝ) * escape k * (scale k)^2 := (
  by
    have hs : 1 ≤ escape k * scale k := by
      unfold escape scale
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hw := scale_pos hk
    calc
      _ ≤ ((q / (50*k) : ℕ) : ℝ) * scale k := light_floor hk hq
      _ ≤ ((q / (50*k) : ℕ) : ℝ) * scale k * (escape k * scale k) :=
        le_mul_of_one_le_right (by positivity) hs
      _ = _ := by ring
)

theorem Design664.container_ready {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    containerMinTauN (k+1) 2 ≤ quota q k ∧
    1 / (q : ℝ) ^ (1/(k:ℝ)) ≤ containerMaxTau (k+1) 2 := (
  by
    obtain ⟨hs,hl,hr⟩ := root_order hk hq
    have hpos : 0 < root q k := by linarith
    have hkp : (2 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨_,_,hm,ht⟩ := control_scaled hk
    unfold quota
    rw [← (root_power hk).2]
    constructor
    · refine hm.trans (hl.trans ((le_div_iff₀ (by positivity)).mpr ?_))
      rw [← pow_succ']
      exact hr.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · refine (one_div_le_one_div_of_le (by positivity : 0 < scale k ^ 2) ?_).trans ht
      exact (pow_le_pow_left₀ (by linarith) hl 2).trans (pow_le_pow_right₀ (hs.trans hl) (by decide))
)

theorem Design664.log_order {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    log ((q:ℝ) + 1) ≤ 8 * k * root q k ∧ log ((planeN q : ℝ) + 1) ≤ 12 * k * root q k := (
  by
    have hq6 : (6:ℝ) ≤ q := by exact_mod_cast (order_large hk hq).1
    have hs := root_order hk hq
    have hr : 0 < root q k := by linarith [hs.1,hs.2.1]
    have hlog : log (q:ℝ) ≤ 4 * k * root q k := by
      rw [← (root_power (q:=q) hk).1, Real.log_pow]
      push_cast
      gcongr
      linarith [Real.log_le_sub_one_of_pos hr]
    constructor
    · have h : (q:ℝ)+1 ≤ (q:ℝ)^2 := by nlinarith
      have hh := Real.log_le_log (by positivity) h
      rw [Real.log_pow] at hh
      push_cast at hh
      linarith
    · have h : (planeN q:ℝ)+1 ≤ (q:ℝ)^3 := by
        unfold planeN
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hq6 (sq_nonneg (q:ℝ))]
      have hh := Real.log_le_log (by positivity) h
      rw [Real.log_pow] at hh
      push_cast at hh
      linarith
)

theorem Design664.steps_bound {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    (steps q k : ℝ) ≤ scale k ^ 3 * root q k := (
  by
    obtain ⟨hs,hl,_⟩ := root_order hk hq
    have hw := scale_pos hk
    have hα := (control_scaled hk).1
    have hr : 1 ≤ root q k := hs.trans hl
    have hk' : (k:ℝ) ≤ scale k := by linarith [scale_large hk, Nat.cast_nonneg (α:=ℝ) k]
    have hαpos : 0 < containerAlpha (k+1) 2 := lt_of_lt_of_le (by positivity) hα
    have hlog : 0 ≤ log ((q:ℝ)+1) := log_nonneg (by simp)
    unfold steps
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have hW : 1 ≤ scale k ^ 2 * root q k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) hr
    calc
      _ ≤ 2 * (8 * scale k * root q k) / (1 / scale k) + 1 := by
        have hlq : log ((q:ℝ)+1) ≤ 8 * scale k * root q k := (log_order hk hq).1.trans (by gcongr)
        gcongr
      _ = 16 * scale k ^ 2 * root q k + 1 := by rw [one_div, div_inv_eq_mul]; ring
      _ ≤ 17 * (scale k ^ 2 * root q k) := by linarith
      _ ≤ scale k * (scale k ^ 2 * root q k) := by gcongr; linarith
      _ = _ := by ring
)

theorem Design664.cost_log {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    log (cost q k : ℝ) * root q k ^ 4 ≤
      scale k ^ 7 * root q k ^ 2 * (q:ℝ) := (
  by
    obtain ⟨hs,hr,_⟩ := root_order hk hq
    have hR : 1 ≤ root q k := hs.trans hr
    have hbk : (12:ℝ)*k ≤ scale k := by linarith [scale_large hk, Nat.cast_nonneg (α:=ℝ) k]
    have hbase : 0 ≤ log ((planeN q:ℝ)+1) := log_nonneg (by simp)
    have hA := steps_bound hk hq
    have hB := digits_bound hk hq
    have hL : log ((planeN q:ℝ)+1) ≤ scale k * root q k :=
      (log_order hk hq).2.trans (by gcongr)
    unfold cost
    push_cast
    rw [Real.log_pow]
    push_cast
    calc
      _ = (steps q k:ℝ) * ((digits q k : ℝ) * root q k ^ 4) *
          log ((planeN q:ℝ)+1) := by ring
      _ ≤ (scale k ^ 3 * root q k) * (scale k ^ 3 * (q:ℝ)) *
          (scale k * root q k) := by gcongr
      _ = _ := by ring
)

theorem Design664.cost_small {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    log (cost q k : ℝ) * scale k ^ 4 ≤ q := (
  by
    obtain ⟨hs,hl,_⟩ := root_order hk hq
    have hR : 1 ≤ root q k := hs.trans hl
    have hp : scale k ^ 11 ≤ root q k ^ 2 :=
      (pow_le_pow_right₀ hs (by decide : 11 ≤ 32)).trans
        ((root_lower hk hq).trans (le_self_pow₀ hR (by decide)))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < root q k ^ 4)
    calc
      _ = log (cost q k : ℝ) * root q k ^ 4 * scale k ^ 4 := by ring
      _ ≤ scale k ^ 7 * root q k ^ 2 * (q:ℝ) * scale k ^ 4 := by
        exact mul_le_mul_of_nonneg_right (cost_log hk hq) (by positivity)
      _ = scale k ^ 11 * root q k ^ 2 * (q:ℝ) := by ring
      _ ≤ root q k ^ 2 * root q k ^ 2 * (q:ℝ) := by gcongr
      _ = _ := by ring
)

theorem Design664.error_log {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    log (cost q k : ℝ) - ((q / (50*k) : ℕ) : ℝ) * escape k ≤ -1 := (
  by
    obtain ⟨hs,hl,hr⟩ := root_order hk hq
    have hw := scale_pos hk
    have h4q : 4 * scale k ^ 4 ≤ (q:ℝ) := calc
      _ ≤ scale k * scale k ^ 4 := by gcongr; linarith
      _ = scale k ^ 5 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hl _).trans hr
    have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
    have hq2 : 2*(q:ℝ) ≤ ((q / (50*k) : ℕ) : ℝ) * escape k * scale k ^ 4 := calc
      _ ≤ scale k ^ 2 * (q:ℝ) := by gcongr; nlinarith
      _ ≤ scale k ^ 2 * (((q / (50*k) : ℕ) : ℝ) * escape k * scale k ^ 2) :=
        mul_le_mul_of_nonneg_left (light_cost hk hq) (sq_nonneg _)
      _ = _ := by ring
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (scale k)^4)
    linarith only [hq2, h4q, cost_small hk hq, hq0]
)

theorem Design664.error_small {q k : ℕ} (hk : 2 ≤ k) (hq : threshold k ≤ q) :
    (cost q k:ℝ) * (1 - escape k) ^ (q / (50*k)) < 1/2 := (
  by
    have hp : 0 < (cost q k:ℝ) := by unfold cost; positivity
    have he : 1 - escape k ≤ exp (-escape k) := by linarith [add_one_le_exp (-escape k)]
    calc
      _ ≤ (cost q k:ℝ) * exp (-escape k) ^ (q / (50*k)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (escape_le k).2) he _) hp.le
      _ = exp (log (cost q k:ℝ) - ((q / (50*k) : ℕ) : ℝ) * escape k) := by
        rw [← exp_nat_mul, mul_neg, sub_eq_add_neg, exp_add, exp_log hp]
      _ ≤ exp (-1) := exp_le_exp.mpr (error_log hk hq)
      _ < 1/2 := by
        rw [exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
)

theorem Design664.chosen_points {q k : ℕ} [Fact q.Prime] (hk : 2 ≤ k)
    (hq : threshold k ≤ q) :
    ∃ R : Finset (PG q), (∀ l, large k R (linePts l)) ∧
      ∀ B : Finset (PG q), B ⊆ R → (∀ l, (B ∩ linePts l).Nonempty) →
        ∃ l, k < (B ∩ linePts l).card := (
  by
    obtain ⟨hm,ht⟩ := container_ready hk hq
    obtain ⟨𝒞,hcov,hsz,hnum⟩ := use_iterated_containers (q:=q) hk hm ht
    let U := (univ : Samples (PG q) k)
    let A := univ.biUnion (fun l : PG q => badLine k (linePts l))
    let D := 𝒞.biUnion (badCover k)
    have hA : 2 * A.card < 2 ^ U.card := line_error (order_large hk hq).1 k
    have hD : 2 * D.card < 2 ^ U.card := bad_union hk 𝒞 hsz hnum (error_small hk hq)
    have hlt : (A ∪ D).card < U.powerset.card := by
      rw [card_powerset]
      have hh := card_union_le A D
      omega
    obtain ⟨X,_,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨proj X, ?_, ?_⟩
    · intro l
      by_contra hn
      have hbad : (linePts l).card ≤ k * (linePts l \ proj X).card := Nat.le_of_not_gt hn
      exact hout (mem_union_left _ (mem_biUnion.mpr ⟨l, mem_univ _,
        mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hbad⟩⟩))
    · intro B hBR hhit
      by_contra! hall
      obtain ⟨C,hC,hBC⟩ := hcov B hall
      apply hout
      apply mem_union_right
      refine mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩⟩
      intro l
      obtain ⟨x,hx⟩ := hhit l
      obtain ⟨hxB,hxl⟩ := mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨hBR hxB,mem_inter.mpr ⟨hBC hxB,hxl⟩⟩⟩
)

theorem Design664.prime_design {q k : ℕ} (hp : q.Prime) (hk : 2 ≤ k)
    (hq : threshold k ≤ q) :
    ∃ (n : ℕ) (A : Fin (planeN q) → Finset (Fin n)),
      n ≤ planeN q ∧ (k-1)*planeN q < k*n ∧ balanced A ∧ blocked A k ∧
      ∀ i, (1 - 1/(k:ℝ)) * √(n:ℝ) < (A i).card := (
  by
    letI : Fact q.Prime := ⟨hp⟩
    obtain ⟨R,hR,hb⟩ := chosen_points hk hq
    obtain ⟨A,hbal,hbad,hsize⟩ := induced R hb
    have hN : R.card ≤ planeN q := (card_le_univ R).trans_eq (use_card_PG q)
    refine ⟨R.card,A,hN,dense_total hk R hR,hbal,hbad,?_⟩
    intro i
    obtain ⟨l,hl⟩ := hsize i
    apply size_sqrt hp.pos hk hN
    rw [hl]
    simpa only [use_linePts_card] using dense_line hk (hR l)
)

theorem Design664.witness {k : ℕ} (hk : 2 ≤ k) :
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      k < n ∧ n ≤ m ∧ m < 2*n ∧ log (n:ℝ) < 10000*(k:ℝ)^3 ∧
      balanced A ∧ blocked A k ∧ ∀ i, (1 - 1/(k:ℝ)) * √(n:ℝ) < (A i).card := (
  by
    obtain ⟨q,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (threshold k)
      (by unfold threshold; positivity)
    obtain ⟨n,A,hn,hden,hbal,hbad,hcard⟩ := prime_design hp hk hlo.le
    obtain ⟨hm,hkn⟩ := n_lower hk hlo.le hden
    have hnpos : 0 < n := by omega
    exact ⟨n,planeN q,A,hkn,hn,hm,
      lt_of_le_of_lt (Real.log_le_log (by positivity) (by exact_mod_cast hn)) (log_plane hk hhi),
      hbal,hbad,hcard⟩
)

theorem Design664.all_density {c : ℝ} (hc : c < 1) (N : ℕ) :
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N < n ∧ n ≤ m ∧ m < 2*n ∧
      balanced A ∧ (∀ i, c * √(n:ℝ) < (A i).card) ∧
      ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, N < (B ∩ A i).card ∧ log (n:ℝ) < 10000 * ((B ∩ A i).card:ℝ)^3 := (
  by
    obtain ⟨k,hk,hN,hc'⟩ := choose_k hc N
    obtain ⟨n,m,A,hn,hm,h2,hlog,hbal,hbad,hcard⟩ := witness hk
    refine ⟨n,m,A,hN.trans_lt hn,hm,h2,hbal,fun i =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc'.le (by positivity)) (hcard i),?_⟩
    intro B hhit
    obtain ⟨i,hi⟩ := hbad B hhit
    exact ⟨i,hN.trans_lt hi,hlog.trans_le (by gcongr)⟩
)

theorem Design664.no_bound {c : ℝ} (hc : c < 1) :
    ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, c * √(n:ℝ) < (A i).card) → (∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i) →
      ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧ ∀ i, (B ∩ A i).card ≤ K := (
  by
    rintro ⟨K,hK⟩
    obtain ⟨n,m,A,_,_,_,hbal,hcard,hdense⟩ := all_density hc K
    obtain ⟨B,hB,hle⟩ := hK n m A hcard hbal
    obtain ⟨i,hgt,_⟩ := hdense B hB
    exact (hle i).not_gt hgt
)

theorem Design664.cube_bound {c : ℝ} (hc : c < 1) (n₀ : ℕ) :
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), n₀ < n ∧ n ≤ m ∧ m < 2*n ∧
      (∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i) ∧
      (∀ i, c * √(n:ℝ) < (A i).card) ∧
      ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, (log (n:ℝ) / 10000) ^ (1 / 3 : ℝ) < (B ∩ A i).card := (
  by
    obtain ⟨n,m,A,hn,hm,hm',hbal,hcard,hbad⟩ := all_density hc n₀
    refine ⟨n,m,A,hn,hm,hm',hbal,hcard,?_⟩
    intro B hB
    obtain ⟨i,_,hi⟩ := hbad B hB
    have hnp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog := Real.log_nonneg hnp
    have hroot : ((log (n:ℝ) / 10000) ^ (1 / 3 : ℝ)) ^ (3:ℕ) = log (n:ℝ) / 10000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    refine ⟨i, ?_⟩
    by_contra! h
    have he := pow_le_pow_left₀ (by positivity) h 3
    rw [hroot] at he
    linarith
)

theorem Design664.block_design :
    ¬ (∀ c : ℝ, 0 < c → ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, c * √n < (A i).card) → (∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i) →
        ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
          ∀ i, (B ∩ A i).card ≤ K) := (
  by
    intro h
    exact no_bound (by norm_num : (3:ℝ)/5 < 1) (h _ (by norm_num))
)

theorem Design664.no_partial_bound {c : ℝ} (hc : c < 1) :
    ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, c * √n < (A i).card) → (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
      ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧ ∀ i, (B ∩ A i).card ≤ K := (
  by
    rintro ⟨K,hK⟩
    exact no_bound hc ⟨K,fun n m A hsize hbal => hK n m A hsize (partial_of_balanced hbal)⟩
)

theorem Design664.erdos_664 :
    ¬ ∀ c : ℝ, 0 < c → c < 1 → ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, c * √n < (A i).card) → (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
        ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧ ∀ i, (B ∩ A i).card ≤ K := (
  by
    intro h
    exact no_partial_bound (by norm_num : (2:ℝ)/5 < 1) (h _ (by norm_num) (by norm_num))
)
