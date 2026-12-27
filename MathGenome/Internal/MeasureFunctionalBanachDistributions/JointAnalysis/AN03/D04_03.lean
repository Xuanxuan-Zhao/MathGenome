import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_02

universe u v w

namespace JointAnalysis.AN03.D04_03

open D04_01 D04_02

private theorem analytic_range_measurable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : (ℕ → ℕ) → Y} (hf : Measurable f) :
    analyticSet (Set.range f) := by
  apply (analyticSet_iff_mathlib _).mpr
  rw [← Set.image_univ]
  exact MeasurableSet.univ.analyticSet_image hf

theorem analytic_iUnion :
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {ι : Type w} [Countable ι]
    {A : ι → Set X}, (∀ i, analyticSet (A i)) → analyticSet (⋃ i, A i) := by
  intro X _ _ ι _ A h
  exact (analyticSet_iff_mathlib _).mpr (MeasureTheory.AnalyticSet.iUnion
    fun i => (analyticSet_iff_mathlib _).mp (h i))

theorem analytic_iInter :
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {ι : Type w} [Countable ι]
    {A : ι → Set X}, (∀ i, analyticSet (A i)) → analyticSet (⋂ i, A i) := by
  intro X _ _ ι _ A h
  apply (analyticSet_iff_mathlib _).mpr
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    rw [Set.iInter_of_empty]
    exact isClosed_univ.analyticSet
  | inr hi =>
    exact MeasureTheory.AnalyticSet.iInter fun i => (analyticSet_iff_mathlib _).mp (h i)

theorem analytic_preimage :
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {f : X → Y} {A : Set Y},
    Continuous f → analyticSet A → analyticSet (f ⁻¹' A) := by
  intro X _ _ Y _ _ f A hf hA
  exact (analyticSet_iff_mathlib _).mpr (((analyticSet_iff_mathlib _).mp hA).preimage hf)

theorem analytic_of_borel :
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X}, MeasurableSet A → analyticSet A := by
  intro X _ _ _ _ A hA
  exact (analyticSet_iff_mathlib _).mpr hA.analyticSet

theorem analytic_projection :
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {A : Set (X × Y)},
    analyticSet A → analyticSet (Prod.fst '' A) := by
  intro X _ _ Y _ _ A hA
  exact (analyticSet_iff_mathlib _).mpr
    (((analyticSet_iff_mathlib _).mp hA).image_of_continuous continuous_fst)

theorem analytic_image :
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {A : Set X}, Measurable f → analyticSet A → analyticSet (f '' A) := by
  intro X _ _ Y _ _ _ _ _ _ f A hf hA
  rcases A.eq_empty_or_nonempty with rfl | h
  · rw [Set.image_empty]
    exact analytic_of_borel MeasurableSet.empty
  obtain ⟨p, hp, rfl⟩ := (analyticSet_iff_range h).mp hA
  rw [← Set.range_comp]
  exact analytic_range_measurable (hf.comp hp.measurable)

theorem analytic_image_subspace :
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {D A : Set X} {g : D → Y}, analyticSet D → Measurable g → A ⊆ D →
    analyticSet A → analyticSet (g '' (Subtype.val ⁻¹' A)) := by
  intro X _ _ Y _ _ _ _ _ _ D A g _ hg hAD hA
  rcases A.eq_empty_or_nonempty with rfl | h
  · rw [Set.preimage_empty, Set.image_empty]
    exact analytic_of_borel MeasurableSet.empty
  obtain ⟨p, hp, rfl⟩ := (analyticSet_iff_range h).mp hA
  let q : (ℕ → ℕ) → D := fun u => ⟨p u, hAD (Set.mem_range_self u)⟩
  have hq : Continuous q := hp.subtype_mk _
  have he : Subtype.val ⁻¹' Set.range p = Set.range q := by
    ext x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
    · rintro ⟨u, rfl⟩
      exact Set.mem_range_self u
  rw [he, ← Set.range_comp]
  exact analytic_range_measurable (hg.comp hq.measurable)

end JointAnalysis.AN03.D04_03
