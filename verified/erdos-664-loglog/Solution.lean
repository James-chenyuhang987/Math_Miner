import Reuse

open Finset Real Filter Erdos664BlockDesign Design664 LineBox HC CubeHit
open scoped Classical Topology
open Log664

theorem Log664.start {s k : ℕ} (hs : 2 ≤ s) (he : 2^(8*s) ≤ k) :
    256 ≤ k ∧ s ≤ k := (
  by
    constructor
    · exact le_trans (show 256 ≤ 2^(8*s) from
        (show 256 ≤ 2^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))) he
    exact (Nat.lt_two_pow_self (n:=s)).le.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans he)
)

theorem Log664.order_large {k q : ℕ} (hk : 256 ≤ k) (hq : orderMin k ≤ q) :
    k^8 ≤ q ∧ k ≤ q ∧ 6 ≤ q := (
  by
    have b : k^8 ≤ q :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ 24*k)) hq
    have c : k ≤ q := le_trans (by simpa using
      (Nat.pow_le_pow_right (n:=k) (by omega) (by decide : 1 ≤ 8))) b
    exact ⟨b,c,by omega⟩
)

theorem Log664.z_range {k q : ℕ} (hk : 256 ≤ k) (hq : orderMin k ≤ q) :
    8 * ((k+1:ℕ):ℝ)^2 ≤ zeta k ∧ 2 * ((k+1:ℕ):ℝ) * (zeta k)^(k+1) ≤ q := (
  by
    have a : 8 * (k+1)^2 ≤ k^20 := by
      calc
        _ ≤ 8 * (2*k)^2 := by gcongr; omega
        _ = 32 * k^2 := by ring
        _ ≤ k * k^2 := by gcongr; omega
        _ = k^3 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    have b : 2 * (k+1) * (k^20)^(k+1) ≤ q := by
      calc
        _ ≤ k^2 * (k^20)^(k+1) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = k^(2+20*(k+1)) := by rw [pow_add k 2,pow_mul k 20]
        _ ≤ orderMin k := Nat.pow_le_pow_right (by omega) (by omega : 2+20*(k+1) ≤ 24*k)
        _ ≤ _ := hq
    unfold zeta
    constructor
    · exact_mod_cast a
    exact_mod_cast b
)

theorem Log664.plane_range {k q : ℕ} (hk : 256 ≤ k) (hub : q ≤ 2 * orderMin k) :
    planeN q + 1 ≤ k^(50*k) := (
  by
    have h : 1 ≤ orderMin k := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ (4 * orderMin k)^2 := by unfold planeN; nlinarith
      _ ≤ (k * k^(24*k))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = k^((1+24*k)*2) := by rw [pow_mul k (1+24*k),pow_add k 1,pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
)

theorem Log664.memory_cap {k : ℕ} (hk : 256 ≤ k) (q : ℕ) :
    (memory q k:ℝ) ≤ 512 * (k:ℝ)^3 * q / (k:ℝ)^20 := (
  by
    unfold memory width zeta
    refine le_trans (Nat.floor_le (by positivity)) ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e : ((k+1:ℕ):ℝ) ≤ 2 * (k:ℝ) := by exact_mod_cast (show k+1 ≤ 2*k by omega)
    calc
      _ ≤ 64 * (2 * (k:ℝ))^3 * q := by gcongr
      _ = _ := by ring
)

theorem Log664.tag_size {q k : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q))
    {i : PG q} (hi : i ∈ lightLines k C) :
    (tags s C i).card ≤ 64*k*(2*s) := (
  by
    unfold tags
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (mem_filter.mp hi).2
)

theorem Log664.mem_hits {α ι : Type} [DecidableEq α] {U X : Finset α}
    {I : Finset ι} {S : ι → Finset α} (hu : X ∈ U.powerset)
    (h : ∀ j ∈ I, ¬ Disjoint X (S j)) : X ∈ CubeHit.hits U S I := (
  by
    exact mem_filter.mpr ⟨hu,h⟩
)

theorem Log664.dimensions {q n s : ℕ} (hs : 2 ≤ s) (hq : 6 ≤ q)
    (h : (s-1) * planeN q < s*n) :
    q < n ∧ planeN q < 2*n := (
  by
    have m : planeN q < 2*n := by
      apply Nat.lt_of_mul_lt_mul_left (a:=s)
      nlinarith only [h,Nat.mul_le_mul_right (planeN q) (show s ≤ 2*(s-1) by omega)]
    refine ⟨?_, m⟩
    unfold planeN at m
    nlinarith
)

theorem Log664.index_limit (s : ℕ) :
    3 * log ((2^(8*s):ℕ):ℝ) ≤ 17 * (s:ℝ) := (
  by
    push_cast
    rw [Real.log_pow]
    push_cast
    have a : log 2 ≤ 17/24 := by linarith [Real.log_two_lt_d9]
    nlinarith [show 0 ≤ (s:ℝ) by positivity]
)

theorem Log664.coefficients {n m s : ℕ} (hs : 2 ≤ s) (hm : (s-1)*m < s*n)
    (h0 : 0 < log (log (n:ℝ))) (h : log (log (n:ℝ)) ≤ 17 * (s:ℝ)) :
    (1 - 1/(s:ℝ)) * (m:ℝ) < n ∧
    1 - 17 / log (log (n:ℝ)) ≤ 1 - 1/(s:ℝ) := (
  by
    constructor
    · have hv : ((s:ℝ) - 1) * m < s * (n:ℝ) := by
        have hw : (((s-1:ℕ):ℝ)) * m < s * (n:ℝ) := by exact_mod_cast hm
        rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hw
        exact hw
      field_simp
      linarith
    · apply sub_le_sub_left
      rw [div_le_div_iff₀ (by positivity) h0, one_mul]
      exact h
)

theorem Log664.straight {q : ℕ} [Fact q.Prime] :
    LineBox.linear (univ : Finset (PG q)) linePts := (
  by
    intro i _ j _ hij
    apply card_le_one.mpr
    intro x hx y hy
    by_contra e
    obtain ⟨hxi,hxj⟩ := mem_inter.mp hx
    obtain ⟨hyi,hyj⟩ := mem_inter.mp hy
    exact hij ((join_line e).unique
      ⟨belongs.mp hxi,belongs.mp hyi⟩ ⟨belongs.mp hxj,belongs.mp hyj⟩)
)

theorem Log664.through {q : ℕ} [Fact q.Prime] (x : PG q) :
    (univ.filter fun l => x ∈ linePts l).card = q + 1 := (
  by
    have e : ∀ l : PG q, (({x} : Finset (PG q)) ∩ linePts l).card =
        if x ∈ linePts l then 1 else 0 := by
      intro l
      by_cases h : x ∈ linePts l
      · simp [inter_eq_left.mpr (singleton_subset_iff.mpr h),h]
      · have b : Disjoint ({x} : Finset (PG q)) (linePts l) :=
          disjoint_left.mpr fun y hy => by rwa [mem_singleton.mp hy]
        simp [disjoint_iff_inter_eq_empty.mp b,h]
    have h := sum_lines ({x} : Finset (PG q))
    simp_rw [e] at h
    rw [card_filter]
    simpa only [card_singleton,one_mul] using h
)

theorem Log664.light_many {q k : ℕ} [Fact q.Prime] (hk : 256 ≤ k) (C : Finset (PG q))
    (hc : C.card ≤ 16*k*q) : q^2 ≤ 2 * (lightLines k C).card := (
  by
    let J := lightLines k C
    let K := (univ : Finset (PG q)) \ J
    have e : K.card * (64*k) ≤ C.card * (q+1) := by
      calc
        _ = ∑ _l ∈ K, 64*k := by simp
        _ ≤ ∑ l ∈ K, (C ∩ linePts l).card := by
          apply sum_le_sum
          intro l hl
          exact le_of_not_ge fun he => (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
        _ ≤ ∑ l : PG q, (C ∩ linePts l).card := sum_le_sum_of_subset (subset_univ _)
        _ = _ := sum_lines C
    have q1 : 1 ≤ q := Nat.Prime.pos Fact.out
    have h : 2 * K.card ≤ q^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*k by positivity)
      have v := Nat.mul_le_mul hc (show q+1 ≤ 2*q by omega)
      nlinarith only [v,e]
    have hh : K.card + J.card = q^2 + q + 1 := by
      rw [show K = univ \ J from rfl,card_sdiff_add_card_eq_card (subset_univ _),card_univ,pg_size]
    change q^2 ≤ 2 * J.card
    omega
)

theorem Log664.enough {q k : ℕ} (hk : 256 ≤ k) (hq : orderMin k ≤ q) :
    (q:ℝ) / (k:ℝ)^8 + 1 ≤ penalty q k := (
  by
    have a : (k:ℝ)^8 ≤ q := by exact_mod_cast (Log664.order_large hk hq).1
    have b : 1 ≤ (q:ℝ)/(k:ℝ)^8 := (one_le_div (by positivity)).mpr a
    have h : (8:ℝ) ≤ (k:ℝ)^4 := by
      have h1 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      exact (by norm_num : (8:ℝ) ≤ 2^4).trans (by gcongr)
    calc
      _ ≤ (q:ℝ) / (k:ℝ)^8 * 2 := by linarith
      _ ≤ (q:ℝ) / (k:ℝ)^8 * ((k:ℝ)^4 / 4) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by unfold penalty; field_simp
)

theorem Log664.rate_size {q k s : ℕ} (hk : 256 ≤ k) (he : 2^(8*s) ≤ k)
    (hq : orderMin k ≤ q) : rate q k * 2^(64*k*(2*s)) ≤ 1 := (
  by
    have hq' := (Log664.order_large hk hq).2.2
    have b : 2^(64*k*(2*s)) ≤ q := by
      calc
        _ = (2^(8*s))^(16*k) := by rw [← pow_mul,show 64*k*(2*s)=8*s*(16*k) by ring]
        _ ≤ k^(16*k) := Nat.pow_le_pow_left he _
        _ ≤ orderMin k := Nat.pow_le_pow_right (by omega) (by omega : 16*k ≤ 24*k)
        _ ≤ _ := hq
    unfold rate
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_trans (by exact_mod_cast b) (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))))
)

theorem Log664.rate_degree {q k s : ℕ} (hk : 256 ≤ k) (he : 2^(8*s) ≤ k)
    (hq : orderMin k ≤ q) :
    ((64*k*(q+1) : ℕ):ℝ) * (rate q k * 2^(2*s)) ≤ 1/2 := (
  by
    have hq' := (Log664.order_large hk hq).2.2
    have b : 2^(2*s) ≤ k := (Nat.pow_le_pow_right (by decide) (by omega : 2*s ≤ 8*s)).trans he
    have e : 2 * (64*k*(q+1)) * 2^(2*s) ≤ q*k^4 := by
      calc
        _ ≤ 2 * (64*k*(2*q)) * k := by gcongr; omega
        _ = 256 * q * k^2 := by ring
        _ ≤ k^2 * q * k^2 := by gcongr; nlinarith
        _ = _ := by ring
    have h : 2 * ((64*k*(q+1) : ℕ):ℝ) * (2:ℝ)^(2*s) ≤ q*(k:ℝ)^4 := by exact_mod_cast e
    unfold rate
    field_simp
    linarith
)

theorem Log664.plane_steps {k q : ℕ} (hk : 256 ≤ k) (hub : q ≤ 2 * orderMin k) :
    planeN q + 1 ≤ 2^stop k := (
  by
    calc
      _ ≤ k^(50*k) := plane_range hk hub
      _ ≤ (2^k)^(50*k) := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=k)).le _
      _ = 2^(k*(50*k)) := by rw [pow_mul 2 k]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        unfold stop
        nlinarith [Nat.mul_le_mul_right (k^2) (show 50 ≤ k by omega)])
)

theorem Log664.bad_sub {q k : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q)) :
    badCover s C ⊆ CubeHit.hits univ (tags s C) (lightLines k C) := (
  by
    intro X hx
    obtain ⟨hu,hh⟩ := mem_filter.mp hx
    refine mem_hits hu ?_
    intro i _
    obtain ⟨x,hx⟩ := lift_hit (hh i)
    exact Finset.not_disjoint_iff.mpr ⟨x,mem_inter.mp hx⟩
)

theorem Log664.tag_pair {q : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q))
    {i j : PG q} (hij : i ≠ j) : (tags s C i ∩ tags s C j).card ≤ 2*s := (
  by
    have h : tags s C i ∩ tags s C j ⊆
        (linePts i ∩ linePts j) ×ˢ (univ : Finset (Fin (2*s))) := by
      intro x hx
      obtain ⟨hi,hj⟩ := mem_inter.mp hx
      exact mem_product.mpr ⟨mem_inter.mpr
        ⟨(mem_inter.mp (mem_product.mp hi).1).2,(mem_inter.mp (mem_product.mp hj).1).2⟩,
        mem_univ _⟩
    refine (card_le_card h).trans ?_
    rw [card_product,card_univ,Fintype.card_fin]
    simpa using Nat.mul_le_mul_right (2*s) (straight i (mem_univ _) j (mem_univ _) hij)
)

theorem Log664.tag_neighbors {q k : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q))
    {i : PG q} (hi : i ∈ lightLines k C) :
    (CubeHit.near (tags s C) ((lightLines k C).erase i) i).card ≤ 64*k*(q+1) := (
  by
    let D := C ∩ linePts i
    let F := fun x : PG q => univ.filter fun l => x ∈ linePts l
    have h : CubeHit.near (tags s C) ((lightLines k C).erase i) i ⊆ D.biUnion F := by
      intro j hj
      obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
      exact mem_biUnion.mpr ⟨x.1,(mem_product.mp hx).1,mem_filter.mpr
        ⟨mem_univ _,(mem_inter.mp (mem_product.mp hy).1).2⟩⟩
    refine (card_le_card h).trans (card_biUnion_le.trans ?_)
    calc
      _ = ∑ _x ∈ D, (q+1) := sum_congr rfl fun x _ => through x
      _ = D.card * (q+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (mem_filter.mp hi).2
)

theorem Log664.plane_log {k q : ℕ} (hk : 256 ≤ k) (hub : q ≤ 2 * orderMin k) :
    log ((planeN q:ℝ)+1) ≤ 50 * (k:ℝ) * log k ∧
    log ((planeN q:ℝ)+1) ≤ (k:ℝ)^3 := (
  by
    have a : (planeN q:ℝ)+1 ≤ (k:ℝ)^(50*k) := by exact_mod_cast plane_range hk hub
    have b : (planeN q:ℝ)+1 ≤ (2:ℝ)^stop k := by exact_mod_cast plane_steps hk hub
    have ha := log_le_log (by positivity) a
    have hb := log_le_log (by positivity) b
    rw [Real.log_pow] at ha hb
    have e : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    unfold stop at hb
    push_cast at ha hb
    exact ⟨ha,hb.trans (mul_le_of_le_one_right (by positivity) e)⟩
)

theorem Log664.small_family {q k : ℕ} [Fact q.Prime] (hk : 256 ≤ k)
    (hq : orderMin k ≤ q) (hub : q ≤ 2 * orderMin k) :
    ∃ A : Finset (Finset (PG q)), A.card ≤ num q k ∧
      (∀ C ∈ A, C.card ≤ 16*k*q) ∧
      ∀ I : Finset (PG q), (∀ l, (I ∩ linePts l).card ≤ k) → ∃ C ∈ A, I ⊆ C := (
  by
    have q6 := (Log664.order_large hk hq).2.2
    have b := z_range hk hq
    let U := (univ : Finset (PG q))
    have h : U.card = planeN q := by simp [U,planeN,pg_size]
    have hj : U.card ≤ 2 * q^2 := by rw [h]; unfold planeN; nlinarith
    have hu : U.card ≤ 8 * (k+1) * q * 2^stop k := by
      rw [h]
      exact le_trans ((Nat.le_succ _).trans (plane_steps hk hub))
        (Nat.le_mul_of_pos_left _ (by positivity))
    have hd : dense q U U linePts := by
      intro X _
      rw [show U = univ from rfl,sum_lines]
      nlinarith
    obtain ⟨A,ha,hc,hi⟩ := iterate_boxes (by omega : 1 ≤ k+1) b.1 (by omega : 0 < q)
      b.2 hu hj straight hd
    rw [h] at ha
    refine ⟨A,ha,fun C hC => (hc C hC).2.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
    exact fun I hit => hi I (subset_univ _) fun l _ => Nat.lt_succ_of_le (hit l)
)

theorem Log664.hit_small {q k s : ℕ} [Fact q.Prime]
    (hk : 256 ≤ k) (he : 2^(8*s) ≤ k) (hq : orderMin k ≤ q)
    (C : Finset (PG q)) (hc : C.card ≤ 16*k*q) :
    ((badCover s C).card : ℝ) ≤ exp (-penalty q k) * 2^(univ : Samples (PG q) s).card := (
  by
    have hq' := (Log664.order_large hk hq).2.2
    have rp : 0 < rate q k := by unfold rate; positivity
    have h := estimate (U:=univ) (S:=tags s C) (I:=lightLines k C)
      rp.le (fun _ _ => subset_univ _) (fun _ hi => tag_size s C hi)
      (fun _ _ _ _ e => tag_pair s C e) (fun _ hi => tag_neighbors s C hi)
      (rate_size hk he hq) (rate_degree hk he hq)
    refine (Nat.cast_le.mpr (card_le_card (bad_sub (k:=k) s C))).trans (h.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have a : (q:ℝ)^2 ≤ 2 * ((lightLines k C).card:ℝ) := by exact_mod_cast light_many hk C hc
    unfold penalty rate
    field_simp
    linarith
)

theorem Log664.log_count {q k : ℕ} (hk : 256 ≤ k) (hub : q ≤ 2 * orderMin k) :
    log (num q k : ℝ) ≤ (q:ℝ) / (k:ℝ)^8 := (
  by
    have h0 : 0 < (k:ℝ) := by positivity
    have h : 512 ≤ (k:ℝ)^3 := by
      have a : (8:ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
      exact (by norm_num : (512:ℝ) ≤ 8^3).trans (by gcongr)
    unfold num stop
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    have ha := (plane_log hk hub).2
    calc
      _ ≤ (memory q k:ℝ) * (k:ℝ)^3 * (k:ℝ)^3 := by gcongr
      _ ≤ (512 * (k:ℝ)^3 * q / (k:ℝ)^20) * (k:ℝ)^3 * (k:ℝ)^3 := by
        gcongr
        exact memory_cap hk q
      _ ≤ ((k:ℝ)^3 * (k:ℝ)^3 * q / (k:ℝ)^20) * (k:ℝ)^3 * (k:ℝ)^3 := by gcongr
      _ = _ := by field_simp
)

theorem Log664.log_interval {k q n : ℕ} (hk : 256 ≤ k) (hq : orderMin k ≤ q)
    (hub : q ≤ 2 * orderMin k) (hn : q < n) (hm : n ≤ planeN q) :
    0 < log (log (n:ℝ)) ∧
    log (n:ℝ) / (50 * log (log n)) ≤ k ∧ log (log (n:ℝ)) ≤ 3 * log k := (
  by
    have ha : 1 ≤ log (k:ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have e : (256:ℝ) ≤ k := by exact_mod_cast hk
      linarith [Real.exp_one_lt_d9]
    have h1 : (k:ℝ) ≤ log (n:ℝ) := by
      have h : ((k:ℝ)^(24*k)) ≤ n := by exact_mod_cast hq.trans hn.le
      have b := Real.log_le_log (by positivity) h
      rw [Real.log_pow] at b
      push_cast at b
      nlinarith [show 0 ≤ (k:ℝ) by positivity]
    have b := log_le_log (by positivity) h1
    have c : 0 < log (log (n:ℝ)) := by linarith
    have hn' : 0 < n := by omega
    have hl : (n:ℝ) ≤ (planeN q:ℝ)+1 := by exact_mod_cast (show n ≤ planeN q + 1 by omega)
    have e := log_le_log (by positivity) hl
    obtain ⟨h2,h3⟩ := plane_log hk hub
    refine ⟨c,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]
      calc
        _ ≤ 50 * (k:ℝ) * log k := e.trans h2
        _ ≤ 50 * (k:ℝ) * log (log (n:ℝ)) := by gcongr
        _ = _ := by ring
    · have h4 := log_le_log (lt_of_lt_of_le (by positivity) h1) (e.trans h3)
      rw [Real.log_pow] at h4
      norm_num at h4
      exact h4
)

theorem Log664.errors {q k : ℕ} (hk : 256 ≤ k) (hq : orderMin k ≤ q)
    (hub : q ≤ 2 * orderMin k) :
    2 * (num q k:ℝ) * exp (-penalty q k) < 1 := (
  by
    have h := log_count hk hub
    have b := enough hk hq
    have hp : 0 < (num q k:ℝ) := by unfold num; positivity
    have h2 : 2 < exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      _ = 2 * exp (log (num q k:ℝ) - penalty q k) := by rw [sub_eq_add_neg,exp_add,exp_log hp,mul_assoc]
      _ ≤ 2 * exp (-1) := by gcongr; linarith
      _ < 1 := by rw [exp_neg,← div_eq_mul_inv]; exact (div_lt_one (by positivity)).mpr h2
)

theorem Log664.family_error {q k s : ℕ} [Fact q.Prime] (hk : 256 ≤ k) (he : 2^(8*s) ≤ k)
    (hq : orderMin k ≤ q) (hub : q ≤ 2 * orderMin k) {A : Finset (Finset (PG q))}
    (ha : A.card ≤ num q k) (hc : ∀ C ∈ A, C.card ≤ 16*k*q) :
    2 * (A.biUnion (badCover s)).card < 2^(univ : Samples (PG q) s).card := (
  by
    let n := (univ : Samples (PG q) s).card
    have hc' : ((A.biUnion (badCover s)).card : ℝ) ≤
        A.card * (exp (-penalty q k) * (2:ℝ)^n) := by
      calc
        _ ≤ ((∑ C ∈ A, (badCover s C).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _C ∈ A, exp (-penalty q k) * (2:ℝ)^n := by
          rw [Nat.cast_sum]
          exact sum_le_sum fun C hC => hit_small hk he hq C (hc C hC)
        _ = _ := by simp
    have b : 2 * ((A.biUnion (badCover s)).card : ℝ) < (2:ℝ)^n := by
      calc
        _ ≤ 2 * (A.card * (exp (-penalty q k) * (2:ℝ)^n)) := by gcongr
        _ ≤ 2 * (num q k * (exp (-penalty q k) * (2:ℝ)^n)) := by gcongr
        _ = 2 * (num q k:ℝ) * exp (-penalty q k) * (2:ℝ)^n := by ring
        _ < _ := mul_lt_of_lt_one_left (by positivity) (errors hk hq hub)
    exact_mod_cast b
)

theorem Log664.select {q k s : ℕ} [Fact q.Prime] (hk : 256 ≤ k) (he : 2^(8*s) ≤ k)
    (hq : orderMin k ≤ q) (hub : q ≤ 2 * orderMin k) :
    ∃ R : Finset (PG q), (∀ l, large s R (linePts l)) ∧
      ∀ B : Finset (PG q), B ⊆ R → (∀ l, (B ∩ linePts l).Nonempty) →
        ∃ l, k < (B ∩ linePts l).card := (
  by
    obtain ⟨A,ha,hc,hcover⟩ := small_family hk hq hub
    let U := (univ : Samples (PG q) s)
    let D := univ.biUnion (fun l : PG q => badLine s (linePts l))
    let T := A.biUnion (badCover s)
    have hd : 2 * D.card < 2^U.card := line_fail (Log664.order_large hk hq).2.2 s
    have ht : 2 * T.card < 2^U.card := family_error hk he hq hub ha hc
    have hlt : (D ∪ T).card < U.powerset.card := by
      rw [card_powerset]
      have h := card_union_le D T
      omega
    obtain ⟨X,hX,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨proj X,?_,?_⟩
    · intro l
      by_contra hn
      have b : (linePts l).card ≤ s * (linePts l \ proj X).card := Nat.le_of_not_gt hn
      exact hout (mem_union_left _ (mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨hX,b⟩⟩))
    intro B hb hhit
    by_contra! hi
    obtain ⟨C,hc,hbc⟩ := hcover B hi
    apply hout
    apply mem_union_right
    refine mem_biUnion.mpr ⟨C,hc,mem_filter.mpr ⟨hX,?_⟩⟩
    intro l
    obtain ⟨x,hx⟩ := hhit l
    obtain ⟨hxb,hxl⟩ := mem_inter.mp hx
    exact ⟨x,mem_inter.mpr ⟨hb hxb,mem_inter.mpr ⟨hbc hxb,hxl⟩⟩⟩
)

theorem Log664.build {q k s : ℕ} (hp : q.Prime) (hs : 2 ≤ s) (he : 2^(8*s) ≤ k)
    (hq : orderMin k ≤ q) (hub : q ≤ 2 * orderMin k) :
    ∃ (n : ℕ) (A : Fin (planeN q) → Finset (Fin n)),
      n ≤ planeN q ∧ (s-1)*planeN q < s*n ∧ balanced A ∧ blocked A k ∧
      ∀ i, (1 - 1/(s:ℝ)) * √(n:ℝ) < (A i).card := (
  by
    letI : Fact q.Prime := ⟨hp⟩
    obtain ⟨R,hR,hb⟩ := Log664.select (start hs he).1 he hq hub
    obtain ⟨A,hbal,hbad,hsize⟩ := relabel R hb
    have hn : R.card ≤ planeN q := (card_le_univ R).trans_eq (pg_size q)
    refine ⟨R.card,A,hn,total_size hs R hR,hbal,hbad,?_⟩
    intro i
    obtain ⟨l,hl⟩ := hsize i
    apply from_density hp.pos hs hn
    rw [hl]
    simpa only [line_size] using preserve hs (hR l)
)

theorem Log664.witness (s : ℕ) (hs : 2 ≤ s) :
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), s < n ∧ n ≤ m ∧ m < 2*n ∧
      (s-1)*m < s*n ∧ 0 < log (log (n:ℝ)) ∧ log (log (n:ℝ)) ≤ 17 * (s:ℝ) ∧
      balanced A ∧ (∀ i, (1 - 1/(s:ℝ)) * √(n:ℝ) < (A i).card) ∧
      ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, s < (B ∩ A i).card ∧
          log (n:ℝ) / (50 * log (log n)) < ((B ∩ A i).card:ℝ) := (
  by
    let k := 2^(8*s)
    obtain ⟨hk,hsk⟩ := start hs (le_rfl : 2^(8*s) ≤ k)
    obtain ⟨q,hp,hq,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (orderMin k)
      (by unfold orderMin; positivity)
    obtain ⟨n,A,hn,hsize,hb,hbad,ha⟩ := build hp hs (le_rfl : 2^(8*s) ≤ k) hq.le hu
    have a := (Log664.order_large hk hq.le).2
    obtain ⟨hqn,hm⟩ := dimensions hs a.2 hsize
    obtain ⟨hll,hx,hy⟩ := log_interval hk hq.le hu hqn hn
    refine ⟨n,planeN q,A,(hsk.trans a.1).trans_lt hqn,hn,hm,hsize,hll,
      hy.trans (index_limit s),hb,ha,?_⟩
    intro B hh
    obtain ⟨i,hi⟩ := hbad B hh
    exact ⟨i,hsk.trans_lt hi,hx.trans_lt (by exact_mod_cast hi)⟩
)

theorem Log664.near_full {c : ℝ} (hc : c < 1) (N : ℕ) :
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N < n ∧ n ≤ m ∧ m < 2*n ∧
      0 < log (log (n:ℝ)) ∧ balanced A ∧
      max c (1 - 17 / log (log (n:ℝ))) * m < n ∧
      (∀ i, max c (1 - 17 / log (log (n:ℝ))) * √(n:ℝ) < (A i).card) ∧
      ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, N < (B ∩ A i).card ∧
          log (n:ℝ) / (50 * log (log n)) < ((B ∩ A i).card:ℝ) := (
  by
    obtain ⟨s,hs,hsN,hcs⟩ := adjust hc N
    obtain ⟨n,m,A,hn,hm,h2,hsize,h0,h,hb,ha,ht⟩ := Log664.witness s hs
    obtain ⟨hmn,hcoef⟩ := coefficients hs hsize h0 h
    have b := max_le hcs.le hcoef
    refine ⟨n,m,A,hsN.trans_lt hn,hm,h2,h0,hb,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (by positivity)) hmn,?_,?_⟩
    · intro i
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (by positivity)) (ha i)
    intro B hit
    obtain ⟨i,hi,hx⟩ := ht B hit
    exact ⟨i,hsN.trans_lt hi,hx⟩
)

theorem Log664.fixed {c : ℝ} (hc : c < 1) (N : ℕ) :
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N < n ∧ n ≤ m ∧ m < 2*n ∧
      0 < log (log (n:ℝ)) ∧ balanced A ∧
      (∀ i, c * √(n:ℝ) < (A i).card) ∧
      ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, N < (B ∩ A i).card ∧
          log (n:ℝ) / (50 * log (log n)) < ((B ∩ A i).card:ℝ) := (
  by
    obtain ⟨n,m,A,hn,hm,h2,h0,hb,_,ha,ht⟩ := near_full hc N
    exact ⟨n,m,A,hn,hm,h2,h0,hb,fun i =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (ha i),ht⟩
)

theorem Log664.nie (N : ℕ) :
    ∃ (n m : ℕ) (A : Fin m → Finset (Fin n)), N ≤ n ∧
      (∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i) ∧
      (∀ i, (0.6:ℝ) * √(n:ℝ) < (A i).card) ∧
      ∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, log (n:ℝ) / (100 * log (log n)) ≤ ((B ∩ A i).card:ℝ) := (
  by
    obtain ⟨n,m,A,hn,_,_,h0,hb,ha,ht⟩ := fixed (c:=0.6) (by norm_num) N
    refine ⟨n,m,A,hn.le,hb,ha,?_⟩
    intro B hit
    obtain ⟨i,_,hi⟩ := ht B hit
    refine ⟨i,le_trans ?_ hi.le⟩
    have e : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_le_div_of_nonneg_left (Real.log_nonneg e) (by positivity) (by linarith)
)
