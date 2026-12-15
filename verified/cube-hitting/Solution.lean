import Reuse

open Finset Real
open scoped Classical
open CubeHit

theorem CubeHit.fibres {α : Type} [DecidableEq α] {U F : Finset α} (h : F ⊆ U)
    (f : Finset α → ℝ) :
    ∑ X ∈ U.powerset, f X =
      ∑ Y ∈ (U \ F).powerset, ∑ Z ∈ F.powerset, f (Y ∪ Z) := (
  by
    rw [← sum_product' ]
    refine sum_bij' (fun X _ => (X \ F, X ∩ F)) (fun W _ => W.1 ∪ W.2) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      simp only [mem_powerset] at hX
      simp only [mem_product, mem_powerset]
      exact ⟨sdiff_subset_sdiff hX Subset.rfl, inter_subset_right⟩
    · rintro ⟨Y,Z⟩ hW
      simp only [mem_product, mem_powerset] at hW
      exact mem_powerset.mpr (union_subset (hW.1.trans sdiff_subset) (hW.2.trans h))
    · intro X _
      exact sdiff_union_inter _ _
    · rintro ⟨Y,Z⟩ hW
      simp only [mem_product, mem_powerset, subset_iff, mem_sdiff] at hW
      apply Prod.ext <;> ext x <;> simp <;> grind
    · intro X _
      simp [sdiff_union_inter]
)

theorem CubeHit.sum_miss {α : Type} [DecidableEq α] (p : ℝ) (U F : Finset α)
    (f : Finset α → ℝ) :
    ∑ X ∈ U.powerset, miss p F X * f X =
      p * (2:ℝ) ^ F.card * ∑ Y ∈ (U \ F).powerset, f Y := (
  by
    have e : U.powerset.filter (fun X => Disjoint X F) = (U \ F).powerset := by
      ext X
      simp only [mem_filter, mem_powerset, disjoint_left, subset_iff, mem_sdiff]
      grind
    rw [← e, sum_filter, mul_sum]
    exact sum_congr rfl fun X _ => by simp [miss, ite_mul, mul_ite]
)

theorem CubeHit.pair_value {α : Type} [DecidableEq α] (p : ℝ) (F G X : Finset α) :
    miss p F X * miss p G X =
      miss (p * (p * 2 ^ (F ∩ G).card)) (F ∪ G) X := (
  by
    unfold miss
    simp only [Finset.disjoint_union_right]
    by_cases a : Disjoint X F <;> by_cases b : Disjoint X G <;> simp [a,b]
    have e := congrArg (fun n : ℕ => (2 : ℝ) ^ n) (card_union_add_card_inter F G)
    simp only [pow_add] at e
    linear_combination -p^2 * e
)

theorem CubeHit.miss_bounds {α : Type} {p : ℝ} (hp : 0 ≤ p) {F : Finset α}
    (h : p * 2 ^ F.card ≤ 1) (X : Finset α) :
    0 ≤ miss p F X ∧ miss p F X ≤ 1 := (
  by
    unfold miss
    split
    · exact ⟨by positivity, h⟩
    exact ⟨le_rfl, zero_le_one⟩
)

theorem CubeHit.weight_far {α ι : Type} [DecidableEq α] (p : ℝ)
    (S : ι → Finset α) (I : Finset ι) (F : Finset α)
    (h : ∀ j ∈ I, Disjoint F (S j)) (Y Z : Finset α) (hZ : Z ⊆ F) :
    weight p S I (Y ∪ Z) = weight p S I Y := (
  by
    apply prod_congr rfl
    intro j hj
    simp [miss, disjoint_union_left, (h j hj).mono_left hZ]
)

theorem CubeHit.weight_split {α ι : Type} [DecidableEq α] (p : ℝ) (S : ι → Finset α)
    (I : Finset ι) (i : ι) (X : Finset α) :
    weight p S I X = weight p S (I.filter fun j => Disjoint (S i) (S j)) X *
      weight p S (near S I i) X := (
  by
    exact (prod_filter_mul_prod_filter_not I (fun j => Disjoint (S i) (S j))
      (fun j => 1 - miss p (S j) X)).symm
)

theorem CubeHit.mean_equal {α : Type} [DecidableEq α] (p : ℝ) {U F : Finset α}
    (h : F ⊆ U) (f : Finset α → ℝ)
    (hf : ∀ Y Z, Z ⊆ F → f (Y ∪ Z) = f Y) :
    ∑ X ∈ U.powerset, miss p F X * f X = p * ∑ X ∈ U.powerset, f X := (
  by
    rw [sum_miss, fibres h, mul_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro Y _
    rw [sum_congr (s₂:=F.powerset) (g:=fun _ => f Y) rfl
      (fun Z hZ => hf Y Z (mem_powerset.mp hZ))]
    simp
)

theorem CubeHit.mean_le {α : Type} [DecidableEq α] {p : ℝ} (hp : 0 ≤ p)
    {U F : Finset α} (h : F ⊆ U) {f : Finset α → ℝ} (hf : Monotone f) :
    ∑ X ∈ U.powerset, miss p F X * f X ≤ p * ∑ X ∈ U.powerset, f X := (
  by
    rw [sum_miss, fibres h, mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun Y _ => ?_) hp
    calc
      _ = ∑ _Z ∈ F.powerset, f Y := by simp
      _ ≤ _ := sum_le_sum fun Z _ => hf subset_union_left
)

theorem CubeHit.weight_bounds {α ι : Type} {p : ℝ} (hp : 0 ≤ p)
    {S : ι → Finset α} {I : Finset ι} (h : ∀ i ∈ I, p * 2 ^ (S i).card ≤ 1)
    (X : Finset α) : 0 ≤ weight p S I X ∧ weight p S I X ≤ 1 := (
  by
    have a : ∀ i ∈ I, 0 ≤ 1 - miss p (S i) X :=
      fun i hi => sub_nonneg.mpr (miss_bounds hp (h i hi) X).2
    exact ⟨prod_nonneg a, prod_le_one a fun i hi =>
      sub_le_self _ (miss_bounds hp (h i hi) X).1⟩
)

theorem CubeHit.weight_mono {α ι : Type} {p : ℝ} (hp : 0 ≤ p)
    {S : ι → Finset α} {I : Finset ι} (h : ∀ i ∈ I, p * 2 ^ (S i).card ≤ 1) :
    Monotone (weight p S I) := (
  by
    intro X Y hXY
    refine prod_le_prod (fun i hi => sub_nonneg.mpr (miss_bounds hp (h i hi) X).2) ?_
    intro i hi
    refine sub_le_sub_left ?_ _
    by_cases d : Disjoint Y (S i)
    · simp [miss, d, d.mono_left hXY]
    · simpa [miss, d] using (miss_bounds hp (h i hi) X).1
)

theorem CubeHit.pair_mean {α : Type} [DecidableEq α] {p : ℝ} (hp : 0 ≤ p)
    {U F G : Finset α} (hF : F ⊆ U) (hG : G ⊆ U)
    {f : Finset α → ℝ} (hf : Monotone f) :
    ∑ X ∈ U.powerset, miss p F X * miss p G X * f X ≤
      p * (p * 2 ^ (F ∩ G).card) * ∑ X ∈ U.powerset, f X := (
  by
    simp_rw [pair_value]
    exact mean_le (by positivity) (union_subset hF hG) hf
)

theorem CubeHit.union_loss {α ι : Type} {p : ℝ} (hp : 0 ≤ p)
    {S : ι → Finset α} {I : Finset ι} (h : ∀ i ∈ I, p * 2 ^ (S i).card ≤ 1)
    (X : Finset α) : 1 - weight p S I X ≤ ∑ i ∈ I, miss p (S i) X := (
  by
    induction I using Finset.induction_on with
    | empty => simp [weight]
    | @insert i I hi ih =>
      have hI : ∀ j ∈ I, p * 2 ^ (S j).card ≤ 1 :=
        fun j hj => h j (mem_insert_of_mem hj)
      have a := (miss_bounds hp (h i (mem_insert_self i I)) X).1
      have b := (weight_bounds hp hI X).2
      have e : weight p S (insert i I) X = (1 - miss p (S i) X) * weight p S I X :=
        prod_insert hi
      rw [sum_insert hi, e]
      nlinarith [ih hI]
)

theorem CubeHit.neighbor_sum {α ι : Type} [DecidableEq α] {p : ℝ} (hp : 0 ≤ p)
    {U F : Finset α} (hF : F ⊆ U) {S : ι → Finset α} {N : Finset ι}
    (hU : ∀ j ∈ N, S j ⊆ U) {f : Finset α → ℝ} (hf : Monotone f)
    (hn : ∀ X, 0 ≤ f X) (hN : ∑ j ∈ N, p * 2 ^ (F ∩ S j).card ≤ 1/2) :
    ∑ X ∈ U.powerset, (miss p F X * f X) * (∑ j ∈ N, miss p (S j) X) ≤
      p / 2 * ∑ X ∈ U.powerset, f X := (
  by
    simp_rw [mul_sum N]
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ N, p * (p * 2 ^ (F ∩ S j).card) * (∑ X ∈ U.powerset, f X) := by
        refine sum_le_sum fun j hj => ?_
        simp_rw [mul_right_comm (miss p F _) (f _) (miss p (S j) _)]
        exact pair_mean hp hF (hU j hj) hf
      _ ≤ _ := by
        rw [← sum_mul, ← mul_sum]
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun X _ => hn X)
        calc
          _ ≤ p * (1 / 2) := mul_le_mul_of_nonneg_left hN hp
          _ = p / 2 := by ring
)

theorem CubeHit.increment {α ι : Type} [DecidableEq α] {p : ℝ} (hp : 0 ≤ p)
    {U : Finset α} {S : ι → Finset α} {I : Finset ι} (i : ι) (hi : S i ⊆ U)
    (hU : ∀ j ∈ I, S j ⊆ U) (hs : ∀ j ∈ I, p * 2 ^ (S j).card ≤ 1)
    (hN : ∑ j ∈ near S I i, p * 2 ^ (S i ∩ S j).card ≤ 1/2) :
    p / 2 * (∑ X ∈ U.powerset, weight p S I X) ≤
      ∑ X ∈ U.powerset, miss p (S i) X * weight p S I X := (
  by
    let D := I.filter fun j => Disjoint (S i) (S j)
    let N := near S I i
    let f := weight p S D
    have d : D ⊆ I := filter_subset _ _
    have n : N ⊆ I := filter_subset _ _
    have hsD := fun j (hj : j ∈ D) => hs j (d hj)
    have hsN := fun j (hj : j ∈ N) => hs j (n hj)
    have hn : ∀ X, 0 ≤ f X := fun X => (weight_bounds hp hsD X).1
    have he := mean_equal p hi f (weight_far p S D (S i)
      (fun j hj => (mem_filter.mp hj).2))
    have hsum := neighbor_sum hp hi (S:=S) (N:=N)
      (fun j hj => hU j (n hj)) (weight_mono hp hsD) hn hN
    calc
      _ ≤ p / 2 * ∑ X ∈ U.powerset, f X := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro X _
        rw [weight_split p S I i]
        exact mul_le_of_le_one_right (hn X) (weight_bounds hp hsN X).2
      _ ≤ ∑ X ∈ U.powerset, (miss p (S i) X * f X -
            miss p (S i) X * f X * (∑ j ∈ N, miss p (S j) X)) := by
        rw [sum_sub_distrib, he]
        linarith
      _ ≤ _ := by
        apply sum_le_sum
        intro X _
        have hm : 0 ≤ miss p (S i) X := by unfold miss; split <;> positivity
        have t := mul_le_mul_of_nonneg_left (union_loss hp hsN X) (mul_nonneg hm (hn X))
        rw [weight_split p S I i]
        change _ ≤ miss p (S i) X * (f X * weight p S N X)
        linarith
)

theorem CubeHit.total {α ι : Type} [DecidableEq α] [DecidableEq ι] {p : ℝ} (hp : 0 ≤ p)
    {U : Finset α} {S : ι → Finset α} {I : Finset ι}
    (hU : ∀ j ∈ I, S j ⊆ U) (hs : ∀ j ∈ I, p * 2 ^ (S j).card ≤ 1)
    (hN : ∀ i ∈ I, ∑ j ∈ near S (I.erase i) i, p * 2 ^ (S i ∩ S j).card ≤ 1/2) :
    ∑ X ∈ U.powerset, weight p S I X ≤ (1 - p / 2) ^ I.card * 2 ^ U.card := (
  by
    induction I using Finset.induction_on with
    | empty => simp [weight]
    | @insert i I hi ih =>
      have a := fun j (hj : j ∈ I) => hU j (mem_insert_of_mem hj)
      have b := fun j (hj : j ∈ I) => hs j (mem_insert_of_mem hj)
      have hn := hN i (mem_insert_self i I)
      rw [erase_insert hi] at hn
      have dec := increment hp i (hU i (mem_insert_self i I)) a b hn
      have ih' := ih a b (fun j hj => le_trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset_erase _ (subset_insert i I)))
          (fun l _ _ => by positivity))
        (hN j (mem_insert_of_mem hj)))
      have h1 : p ≤ 1 :=
        (le_mul_of_one_le_right hp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
          (hs i (mem_insert_self i I))
      have eq : ∀ X, weight p S (insert i I) X =
          weight p S I X - miss p (S i) X * weight p S I X := by
        intro X
        simp only [weight, prod_insert hi, sub_mul, one_mul]
      simp_rw [eq]
      rw [sum_sub_distrib, card_insert_of_notMem hi, pow_succ', mul_assoc]
      linarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0:ℝ) ≤ 1 - p / 2)]
)

theorem CubeHit.count {α ι : Type} [DecidableEq α] [DecidableEq ι] {p : ℝ} (hp : 0 ≤ p)
    {U : Finset α} {S : ι → Finset α} {I : Finset ι}
    (hU : ∀ j ∈ I, S j ⊆ U) (hs : ∀ j ∈ I, p * 2 ^ (S j).card ≤ 1)
    (hN : ∀ i ∈ I, ∑ j ∈ near S (I.erase i) i, p * 2 ^ (S i ∩ S j).card ≤ 1/2) :
    ((hits U S I).card : ℝ) ≤ (1 - p / 2) ^ I.card * 2 ^ U.card := (
  by
    apply le_trans _ (total hp hU hs hN)
    have hh : ∀ X ∈ hits U S I, weight p S I X = 1 := by
      intro X hX
      apply prod_eq_one
      intro j hj
      simp [miss, (mem_filter.mp hX).2 j hj]
    calc
      _ = ∑ X ∈ hits U S I, weight p S I X := by
        rw [sum_congr rfl hh]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun X _ _ => (weight_bounds hp hs X).1)
)

theorem CubeHit.exp_count {α ι : Type} [DecidableEq α] [DecidableEq ι] {p : ℝ}
    (hp : 0 ≤ p) {U : Finset α} {S : ι → Finset α} {I : Finset ι}
    (hU : ∀ j ∈ I, S j ⊆ U) (hs : ∀ j ∈ I, p * 2 ^ (S j).card ≤ 1)
    (hN : ∀ i ∈ I, ∑ j ∈ near S (I.erase i) i, p * 2 ^ (S i ∩ S j).card ≤ 1/2) :
    ((hits U S I).card : ℝ) ≤ exp (-(I.card : ℝ) * p / 2) * 2 ^ U.card := (
  by
    by_cases h : I.Nonempty
    · obtain ⟨i,hi⟩ := h
      have h1 : p ≤ 1 :=
        (le_mul_of_one_le_right hp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (hs i hi)
      refine (count hp hU hs hN).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [show -(I.card : ℝ) * p / 2 = I.card * (-(p / 2)) by ring, exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(p / 2))]) _
    · have he := not_nonempty_iff_eq_empty.mp h
      subst I
      simpa using count hp hU hs hN
)

theorem CubeHit.degree_bound {α ι : Type} [DecidableEq α] [DecidableEq ι] {p : ℝ}
    (hp : 0 ≤ p) {U : Finset α} {S : ι → Finset α} {I : Finset ι}
    {t d D : ℕ} (hU : ∀ j ∈ I, S j ⊆ U)
    (ht : ∀ j ∈ I, (S j).card ≤ t)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ d)
    (hD : ∀ i ∈ I, (near S (I.erase i) i).card ≤ D)
    (hs : p * 2 ^ t ≤ 1) (hb : D * (p * 2 ^ d) ≤ 1/2) :
    ((hits U S I).card : ℝ) ≤ exp (-(I.card : ℝ) * p / 2) * 2 ^ U.card := (
  by
    refine exp_count hp hU (fun j hj => le_trans ?_ hs) ?_
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (ht j hj)) hp
    intro i hi
    calc
      _ ≤ ∑ _j ∈ near S (I.erase i) i, p * 2 ^ d := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hji,hj'⟩ := mem_erase.mp (mem_filter.mp hj).1
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (hd i hi j hj' hji.symm)) hp
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD i hi) (by positivity)) hb
)
