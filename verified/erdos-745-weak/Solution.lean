import Reuse

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745
open scoped Topology BigOperators Classical ENNReal

theorem Weak745.project_measure {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : Finset ℕ)
    (μ : Law p) : (project J μ : Measure (J → ℝ)) =
      (μ : Measure (Seq p)).map (fun x ↦ fun i : J ↦ x i) := (
  by
    exact ProbabilityMeasure.toMeasure_map _ _
)

theorem Weak745.paired_eligible {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : ℝ} {n : ℕ} {μ : Law p} {ν : Law q} (h : paired p q A n μ ν) :
    eligible p A n μ ∧ eligible q A n ν := (
  by
    rcases h with ⟨lam,hl,hp,hq⟩|⟨m,hc,hm,hp,hq⟩
    · exact ⟨Or.inl ⟨lam,hl,hp⟩,Or.inl ⟨lam,hl,hq⟩⟩
    exact ⟨Or.inr ⟨m,hc,hm,hp⟩,Or.inr ⟨m,hc,hm,hq⟩⟩
)

theorem Weak745.paired_symm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : ℝ} {n : ℕ} {μ : Law p} {ν : Law q} (h : paired p q A n μ ν) :
    paired q p A n ν μ := (
  by
    rcases h with ⟨lam,hl,hp,hq⟩|⟨m,hc,hm,hp,hq⟩
    · exact Or.inl ⟨lam,hl,hq,hp⟩
    exact Or.inr ⟨m,hc,hm,hq,hp⟩
)

theorem Weak745.power_cont {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) :
    Continuous (fun x : Seq p ↦ ∑' i, ‖x i‖ ^ p.toReal) := (
  by
    simp_rw [← lp.norm_rpow_eq_tsum hp]
    exact continuous_norm.rpow_const (fun _ ↦ Or.inr hp.le)
)

theorem Weak745.project_cont {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : Finset ℕ) :
    Continuous (project (p := p) J) := (
  by
    exact ProbabilityMeasure.continuous_map (f := fun x : Seq p ↦ fun i : J ↦ x i)
      (continuous_pi fun i : J ↦ ref_coord_continuous p i)
)

theorem Weak745.subproject {p : ℝ≥0∞} [Fact (1 ≤ p)] {J K : Finset ℕ} (h : J ⊆ K)
    (μ : Law p) : (project J μ : Measure (J → ℝ)) =
      (project K μ : Measure (K → ℝ)).map
        (fun x : K → ℝ ↦ fun i : J ↦ x ⟨i.val,h i.property⟩) := (
  by
    have hc : Continuous (fun x : K → ℝ ↦ fun i : J ↦ x ⟨i.val,h i.property⟩) :=
      continuous_pi fun i ↦ continuous_apply _
    have hk : Continuous (fun x : Seq p ↦ fun i : K ↦ x i) :=
      continuous_pi fun i : K ↦ ref_coord_continuous p i
    rw [project_measure,project_measure,Measure.map_map hc.measurable hk.measurable]
    rfl
)

theorem Weak745.sequence_map {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Continuous (fun x : Seq p ↦ fun i ↦ x i) := (
  by
    exact continuous_pi fun i ↦ ref_coord_continuous p i
)

theorem Weak745.paired_projection {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : ℝ} {n : ℕ} {μ : Law p} {ν : Law q} (h : paired p q A n μ ν)
    (J : Finset ℕ) : project J μ = project J ν := (
  by
    apply ProbabilityMeasure.toMeasure_injective
    rw [project_measure,project_measure]
    let fp := fun x : Seq p ↦ fun i : J ↦ x i
    let fq := fun x : Seq q ↦ fun i : J ↦ x i
    have hp : Measurable fp := (continuous_pi fun i : J ↦ ref_coord_continuous p i).measurable
    have hq : Measurable fq := (continuous_pi fun i : J ↦ ref_coord_continuous q i).measurable
    have ht (G : SimpleGraph (Fin n)) : fp (path p G) = fq (path q G) := by
      funext i
      simp only [fp,fq,ref_path_apply]
    ext K hK
    rw [Measure.map_apply hp hK,Measure.map_apply hq hK]
    rcases h with ⟨lam,hl,hp',hq'⟩|⟨m,hc,hm,hp',hq'⟩
    · rw [hp',hq',pathLaw,pathLaw,Measure.map_apply (ref_measurable_path p n) (hp hK),
        Measure.map_apply (ref_measurable_path q n) (hq hK)]
      congr 1
      ext G
      simp only [Set.mem_preimage,ht]
    rw [hp',hq',ref_layer_apply _ _ _ (hp hK),ref_layer_apply _ _ _ (hq hK)]
    simp only [Set.mem_preimage,ht]
)

theorem Weak745.prefix_cont {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    Continuous (first (p := p) k) := (
  by
    exact project_cont _
)

theorem Weak745.extend_prefix {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {μ : Law p} {ν : Law q} (h : ∀ k, first k μ = first k ν) (J : Finset ℕ) :
    project J μ = project J ν := (
  by
    obtain ⟨n,hn⟩ := J.finite_toSet.bddAbove
    have hsub : J ⊆ Finset.range (n+1) :=
      fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hn hi))
    apply ProbabilityMeasure.toMeasure_injective
    rw [subproject hsub,subproject hsub]
    have he : project (Finset.range (n+1)) μ = project (Finset.range (n+1)) ν := h (n+1)
    rw [he]
)

theorem Weak745.projective {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Law p) :
    IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ)
      ((μ : Measure (Seq p)).map (fun x ↦ fun i ↦ x i))
      (fun J : Finset ℕ ↦ (project J μ : Measure (J → ℝ))) := (
  by
    intro J; dsimp only
    rw [project_measure,Measure.map_map J.continuous_restrict.measurable sequence_map.measurable]
    rfl
)

theorem Weak745.prefix_limit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : ℕ → Law p} {ν : Law p} (h : Tendsto μ atTop (𝓝 ν)) (k : ℕ) :
    Tendsto (first k ∘ μ) atTop (𝓝 (first k ν)) := (
  by
    exact ((prefix_cont k).tendsto ν).comp h
)

theorem Weak745.same_sequence_law {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {μ : Law p} {ν : Law q} (h : ∀ k, first k μ = first k ν) :
    (μ : Measure (Seq p)).map (fun x ↦ fun i ↦ x i) =
      (ν : Measure (Seq q)).map (fun x ↦ fun i ↦ x i) := (
  by
    have he : (fun J : Finset ℕ ↦ (project J μ : Measure (J → ℝ))) =
        (fun J : Finset ℕ ↦ (project J ν : Measure (J → ℝ))) := funext fun J ↦ congrArg ProbabilityMeasure.toMeasure (extend_prefix h J)
    have hm := projective μ
    rw [he] at hm
    exact hm.unique (projective ν)
)

theorem Weak745.law_ext {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ ν : Law p} (h : ∀ k, first k μ = first k ν) : μ = ν := (
  by
    haveI := ref_separable hp
    have he : MeasurableEmbedding (fun x : Seq p ↦ fun i ↦ x i) :=
      sequence_map.measurableEmbedding fun _ _ he ↦ Subtype.ext he
    exact ProbabilityMeasure.toMeasure_injective (he.map_injective (same_sequence_law h))
)

theorem Weak745.prefix_converse {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ)
    (μ : ℕ → Law p) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    (ν : Law p) (hν : ∀ k, Tendsto (first k ∘ μ) atTop (𝓝 (first k ν))) :
    Tendsto μ atTop (𝓝 ν) := (
  by
    refine tendsto_of_subseq_tendsto ?_
    intro φ hφ
    have hn : ∀ᶠ n in atTop, eligible p A ((s ∘ φ) n) ((μ ∘ φ) n) := hφ.eventually h
    obtain ⟨ρ,ψ,hψ,ht⟩ := ref_subsequence hp A hA _ _ hn
    have hf : p ≠ ⊤ := by intro he; rw [he,ENNReal.toReal_top] at hp; linarith
    have he : ρ = ν := by
      apply law_ext hf
      intro k
      exact tendsto_nhds_unique (prefix_limit ht k) ((hν k).comp (hφ.comp hψ.tendsto_atTop))
    exact ⟨ψ,he ▸ ht⟩
)

theorem Weak745.weak_iff_prefix {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ)
    (μ : ℕ → Law p) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    (ν : Law p) :
    Tendsto μ atTop (𝓝 ν) ↔ ∀ k, Tendsto (first k ∘ μ) atTop (𝓝 (first k ν)) := (
  by
    exact ⟨fun ht ↦ prefix_limit ht,prefix_converse hp A hA s μ h ν⟩
)

theorem Weak745.exists_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ)
    (μ : ℕ → Law p) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    (hl : hasFiniteLimits μ) :
    ∃! ν : Law p, Tendsto μ atTop (𝓝 ν) := (
  by
    obtain ⟨ν,φ,hφ,ht⟩ := ref_subsequence hp A hA s μ h
    have hu : Tendsto μ atTop (𝓝 ν) := by
      apply prefix_converse hp A hA s μ h ν
      intro k
      obtain ⟨β,hβ⟩ := hl k
      have he : first k ν = β := tendsto_nhds_unique (prefix_limit ht k) (hβ.comp hφ.tendsto_atTop)
      rw [he]; exact hβ
    exact ⟨ν,hu,fun _ hρ ↦ tendsto_nhds_unique hρ hu⟩
)

theorem Weak745.existence_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (μ : ℕ → Law p) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n)) :
    (∃! ν : Law p, Tendsto μ atTop (𝓝 ν)) ↔ 3/2 < p.toReal ∧ hasFiniteLimits μ := (
  by
    constructor
    · rintro ⟨ν,ht,_⟩
      exact ⟨(ref_subseq_iff hp A hA s hs μ h).mp ⟨ν,id,strictMono_id,ht⟩,
        fun k ↦ ⟨_,prefix_limit ht k⟩⟩
    exact fun h' ↦ exists_limit h'.1 A hA s μ h h'.2
)

theorem Weak745.transfer {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq : 3/2 < q.toReal) {A : ℝ} (hA : 0 ≤ A) {s : ℕ → ℕ}
    {μ : ℕ → Law p} {ν : ℕ → Law q} (h : ∀ᶠ n in atTop, paired p q A (s n) (μ n) (ν n))
    {ρ : Law p} (hρ : Tendsto μ atTop (𝓝 ρ)) :
    ∃ σ : Law q, Tendsto ν atTop (𝓝 σ) ∧
      (ρ : Measure (Seq p)).map (fun x ↦ fun i ↦ x i) =
      (σ : Measure (Seq q)).map (fun x ↦ fun i ↦ x i) := (
  by
    have he : ∀ k, Tendsto (first k ∘ ν) atTop (𝓝 (first k ρ)) := by
      intro k
      refine (prefix_limit hρ k).congr' ?_
      filter_upwards [h] with i hi
      exact paired_projection hi (Finset.range k)
    have hν := h.mono fun n hn ↦ (paired_eligible hn).2
    obtain ⟨σ,hσ,_⟩ := exists_limit hq A hA s ν hν (fun k ↦ ⟨_,he k⟩)
    exact ⟨σ,hσ,same_sequence_law fun k ↦ tendsto_nhds_unique (he k) (prefix_limit hσ k)⟩
)

theorem Weak745.power_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (A : ℝ) (hA : 0 ≤ A) (s : ℕ → ℕ)
    (μ : ℕ → Law p) (h : ∀ᶠ n in atTop, eligible p A (s n) (μ n))
    (hl : hasFiniteLimits μ) :
    ∃ ρ : Law p, Tendsto μ atTop (𝓝 ρ) ∧
      ∀ (f : ℝ → ℝ), Continuous f → (∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) →
      Tendsto (fun n ↦ ∫ x, f (∑' i, ‖x i‖ ^ p.toReal) ∂(μ n : Measure (Seq p)))
        atTop (𝓝 (∫ x, f (∑' i, ‖x i‖ ^ p.toReal) ∂(ρ : Measure (Seq p)))) := (
  by
    obtain ⟨ρ,hρ,_⟩ := exists_limit hp A hA s μ h hl
    refine ⟨ρ,hρ,?_⟩
    rintro f hf ⟨C,hC⟩
    let g := fun x : Seq p ↦ f (∑' i, ‖x i‖ ^ p.toReal)
    have hg : Continuous g := hf.comp (power_cont (by linarith : 0 < p.toReal))
    let g' := BoundedContinuousFunction.ofNormedAddCommGroup g hg C (fun _ ↦ hC _)
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ g'
)

theorem Weak745.transfer_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 3/2 < p.toReal) (hq : 3/2 < q.toReal) {A : ℝ} (hA : 0 ≤ A) {s : ℕ → ℕ}
    {μ : ℕ → Law p} {ν : ℕ → Law q} (h : ∀ᶠ n in atTop, paired p q A (s n) (μ n) (ν n)) :
    (∃ ρ : Law p, Tendsto μ atTop (𝓝 ρ)) ↔ (∃ σ : Law q, Tendsto ν atTop (𝓝 σ)) := (
  by
    constructor
    · rintro ⟨ρ,hρ⟩
      obtain ⟨σ,hσ,_⟩ := transfer hq hA h hρ
      exact ⟨σ,hσ⟩
    rintro ⟨σ,hσ⟩
    obtain ⟨ρ,hρ,_⟩ := transfer hp hA (h.mono fun _ hn ↦ paired_symm hn) hσ
    exact ⟨ρ,hρ⟩
)

theorem Weak745.shared_subsequence {A : ℝ} (hA : 0 ≤ A) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) (μ : ℕ → Law 2)
    (h : ∀ᶠ n in atTop, eligible 2 A (s n) (μ n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Law 2, Tendsto (μ ∘ φ) atTop (𝓝 ρ) ∧
      (∀ᵐ x ∂(ρ : Measure (Seq 2)), ∀ q : ℝ, 0 < q →
        ((Summable fun i ↦ ‖x i‖ ^ q) ↔ 3/2 < q)) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 3/2 < q.toReal →
        ∀ ν : ℕ → Law q, (∀ᶠ n in atTop, paired 2 q A (s n) (μ n) (ν n)) →
        ∃ σ : Law q, Tendsto (ν ∘ φ) atTop (𝓝 σ) ∧
          (ρ : Measure (Seq 2)).map (fun x ↦ fun i ↦ x i) =
            (σ : Measure (Seq q)).map (fun x ↦ fun i ↦ x i) := (
  by
    obtain ⟨ρ,φ,hφ,ht⟩ := ref_subsequence (by norm_num) A hA s μ h
    have hn : ∀ᶠ n in atTop, eligible 2 A ((s ∘ φ) n) ((μ ∘ φ) n) := hφ.tendsto_atTop.eventually h
    refine ⟨φ,hφ,ρ,ht,ref_limit_index A hA _ (hs.comp hφ.tendsto_atTop) _ hn ht,?_⟩
    intro q inst hq ν hν
    exact transfer hq hA (s := s ∘ φ) (ν := ν ∘ φ) (hφ.tendsto_atTop.eventually hν) ht
)

theorem Weak745.critical_all :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : Measure (ℕ → ℝ), IsProbabilityMeasure η ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 3/2 < q.toReal →
        ∃ ν : ℕ → Law q, (∀ n, (ν n : Measure (Seq q)) = pathLaw q 1 n) ∧
          ∃ σ : Law q, Tendsto (ν ∘ φ) atTop (𝓝 σ) ∧
            η = (σ : Measure (Seq q)).map (fun x ↦ fun i ↦ x i) := (
  by
    let F := fun (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) ↦
      (⟨pathLaw p 1 n,ref_law_prob _ _ _⟩ : Law p)
    have h (n : ℕ) : admissible 0 n 1 := by simp [admissible]
    have he : ∀ᶠ n in atTop, eligible 2 0 (id n) (F 2 n) :=
      Eventually.of_forall fun n ↦ Or.inl ⟨1,h n,rfl⟩
    obtain ⟨φ,hφ,ρ,_,_,hall⟩ := shared_subsequence le_rfl tendsto_id (F 2) he
    refine ⟨φ,hφ,(ρ : Measure (Seq 2)).map (fun x ↦ fun i ↦ x i),
      Measure.isProbabilityMeasure_map sequence_map.measurable.aemeasurable,?_⟩
    intro q inst hq
    exact ⟨F q,fun _ ↦ rfl,hall q hq (F q) (Eventually.of_forall fun n ↦ Or.inl ⟨1,h n,rfl,rfl⟩)⟩
)
