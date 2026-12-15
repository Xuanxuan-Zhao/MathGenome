import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MOptimal
import Mathlib.Topology.MetricSpace.Isometry

/-! Isometric embeddings preserve quadratic transport and allow laws on their images to be
pulled back uniquely. -/

open MeasureTheory

namespace Geo05

private theorem probabilityMap_injective_of_measurableEmbedding
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : A → B}
    (hf : MeasurableEmbedding f) :
    Function.Injective (fun μ : ProbabilityMeasure A => μ.map f) := by
  intro μ ν h
  exact ProbabilityMeasure.toMeasure_injective
    (hf.map_injective (congrArg ProbabilityMeasure.toMeasure h))

private theorem probabilityMap_null_compl_range
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : A → B}
    (hf : MeasurableEmbedding f) (μ : ProbabilityMeasure A) :
    (μ.map f).toMeasure (Set.range f)ᶜ = 0 := by
  rw [ProbabilityMeasure.toMeasure_map, hf.map_apply]
  have : f ⁻¹' (Set.range f)ᶜ = ∅ := by ext x; simp
  rw [this, measure_empty]

private theorem probabilityMap_existsUnique_of_measurableEmbedding
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : A → B}
    (hf : MeasurableEmbedding f) (ρ : ProbabilityMeasure B) :
    ρ.toMeasure (Set.range f)ᶜ = 0 ↔ ∃! μ : ProbabilityMeasure A, μ.map f = ρ := by
  constructor
  · intro hρ
    have hmap : (ρ.toMeasure.comap f).map f = ρ.toMeasure := by
      rw [hf.map_comap]
      exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hρ)
    have hprob : IsProbabilityMeasure (ρ.toMeasure.comap f) := by
      rw [isProbabilityMeasure_iff, ← Set.preimage_univ (f := f), ← hf.map_apply, hmap,
        measure_univ]
    let μ : ProbabilityMeasure A := ⟨ρ.toMeasure.comap f, hprob⟩
    have hμ : μ.map f = ρ := ProbabilityMeasure.toMeasure_injective hmap
    exact ⟨μ, hμ, fun ν hν =>
      probabilityMap_injective_of_measurableEmbedding hf (hν.trans hμ.symm)⟩
  · rintro ⟨μ, rfl, _⟩
    exact probabilityMap_null_compl_range hf μ

variable {X Z : Type*}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
  {i : X → Z}

omit [CompactSpace Z] in
/-- Pushforward along an isometric embedding of a compact space is injective on laws. -/
theorem probabilityMap_injective (hi : Isometry i) :
    Function.Injective (fun μ : ProbabilityMeasure X => μ.map i) :=
  probabilityMap_injective_of_measurableEmbedding hi.isClosedEmbedding.measurableEmbedding

omit [CompactSpace Z] in
/-- A law pulls back uniquely exactly when it gives zero mass to the complement of the image. -/
theorem probabilityMap_existsUnique_iff (hi : Isometry i) (ρ : ProbabilityMeasure Z) :
    ρ.toMeasure (Set.range i)ᶜ = 0 ↔ ∃! μ : ProbabilityMeasure X, μ.map i = ρ :=
  probabilityMap_existsUnique_of_measurableEmbedding hi.isClosedEmbedding.measurableEmbedding ρ

theorem probabilityMap_prod_existsUnique_iff (hi : Isometry i)
    (ρ : ProbabilityMeasure (Z × Z)) :
    ρ.toMeasure (Set.range i ×ˢ Set.range i)ᶜ = 0 ↔
      ∃! π : ProbabilityMeasure (X × X), π.map (Prod.map i i) = ρ := by
  rw [← Set.range_prodMap]
  exact probabilityMap_existsUnique_iff (hi.prodMap hi) ρ

private theorem probabilityMap_map
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

omit [CompactSpace Z] in
private theorem couplings_map_iff (hi : Isometry i) (μ ν : ProbabilityMeasure X)
    (π : ProbabilityMeasure (X × X)) :
    π.map (Prod.map i i) ∈ couplings (μ.map i) (ν.map i) ↔ π ∈ couplings μ ν := by
  have hprod := hi.continuous.measurable.prodMap hi.continuous.measurable
  have hfst : (π.map (Prod.map i i)).map Prod.fst = (π.map Prod.fst).map i := by
    rw [probabilityMap_map π hprod measurable_fst,
      probabilityMap_map π measurable_fst hi.continuous.measurable]
    rfl
  have hsnd : (π.map (Prod.map i i)).map Prod.snd = (π.map Prod.snd).map i := by
    rw [probabilityMap_map π hprod measurable_snd,
      probabilityMap_map π measurable_snd hi.continuous.measurable]
    rfl
  change ((π.map (Prod.map i i)).map Prod.fst = μ.map i ∧
    (π.map (Prod.map i i)).map Prod.snd = ν.map i) ↔
    (π.map Prod.fst = μ ∧ π.map Prod.snd = ν)
  rw [hfst, hsnd, (probabilityMap_injective hi).eq_iff, (probabilityMap_injective hi).eq_iff]

/-- Every coupling of the pushed-forward marginals is the pushforward of a unique coupling. -/
theorem couplings_map_bijOn (hi : Isometry i) (μ ν : ProbabilityMeasure X) :
    Set.BijOn (fun π : ProbabilityMeasure (X × X) => π.map (Prod.map i i))
      (couplings μ ν) (couplings (μ.map i) (ν.map i)) := by
  refine ⟨fun π hπ => (couplings_map_iff hi μ ν π).2 hπ,
    (probabilityMap_injective (hi.prodMap hi)).injOn, ?_⟩
  intro ρ hρ
  have hfst : ρ.map Prod.fst = μ.map i := hρ.1
  have hsnd : ρ.map Prod.snd = ν.map i := hρ.2
  have hrange := hi.isClosedEmbedding.isClosed_range.measurableSet
  have hμ := probabilityMap_null_compl_range hi.isClosedEmbedding.measurableEmbedding μ
  have hν := probabilityMap_null_compl_range hi.isClosedEmbedding.measurableEmbedding ν
  have h₁ : ρ.toMeasure (Prod.fst ⁻¹' (Set.range i)ᶜ) = 0 := by
    rw [← (ρ.map_apply' measurable_fst.aemeasurable hrange.compl), hfst]
    exact hμ
  have h₂ : ρ.toMeasure (Prod.snd ⁻¹' (Set.range i)ᶜ) = 0 := by
    rw [← (ρ.map_apply' measurable_snd.aemeasurable hrange.compl), hsnd]
    exact hν
  have hρ' : ρ.toMeasure (Set.range i ×ˢ Set.range i)ᶜ = 0 := by
    rw [Set.compl_prod_eq_union]
    exact measure_union_null (measure_mono_null (Set.prod_subset_preimage_fst _ _) h₁)
      (measure_mono_null (Set.prod_subset_preimage_snd _ _) h₂)
  obtain ⟨π, hπ, _⟩ := (probabilityMap_prod_existsUnique_iff hi ρ).1 hρ'
  exact ⟨π, (couplings_map_iff hi μ ν π).1 (hπ.symm ▸ hρ), hπ⟩

theorem transportCost_map_isometry (hi : Isometry i) (π : ProbabilityMeasure (X × X)) :
    transportCost (π.map (Prod.map i i)) = transportCost π := by
  unfold transportCost
  rw [ProbabilityMeasure.toMeasure_map, (hi.prodMap hi).isClosedEmbedding.integral_map]
  simp only [Prod.map_fst, Prod.map_snd, hi.dist_eq]

private theorem optimalCost_map_isometry (hi : Isometry i) (μ ν : ProbabilityMeasure X) :
    optimalCost (μ.map i) (ν.map i) = optimalCost μ ν := by
  unfold optimalCost
  congr 1
  have hb := couplings_map_bijOn hi μ ν
  ext c
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨π, hπ, rfl⟩ := hb.2.2 hρ
    exact ⟨π, hπ, (transportCost_map_isometry hi π).symm⟩
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π.map (Prod.map i i), hb.1 hπ, transportCost_map_isometry hi π⟩

theorem w2_map_isometry (hi : Isometry i) (μ ν : ProbabilityMeasure X) :
    W2 (μ.map i) (ν.map i) = W2 μ ν := by
  rw [W2, W2, optimalCost_map_isometry hi]

theorem isOptimalCoupling_map_iff (hi : Isometry i) (μ ν : ProbabilityMeasure X)
    (π : ProbabilityMeasure (X × X)) :
    IsOptimalCoupling (μ.map i) (ν.map i) (π.map (Prod.map i i)) ↔
      IsOptimalCoupling μ ν π := by
  simp only [IsOptimalCoupling, couplings_map_iff hi, transportCost_map_isometry hi,
    optimalCost_map_isometry hi]

end Geo05
