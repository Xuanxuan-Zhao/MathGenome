import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData

noncomputable section
open MeasureTheory Topology
open scoped ENNReal
namespace A056
namespace RadonData
universe u v

abbrev rcOpen : ∀ (X : Type u) [TopologicalSpace X],
    Type u := @A056.RCOpen

abbrev isRadon : ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X],
    Measure X → Prop := @A056.IsRadon

abbrev compatible : ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] {V : Type v} [NormedAddCommGroup V],
    (RCOpen X → VectorMeasure X V) → Prop := @A056.CompatibleRestrictions

abbrev localVectorMeasure : ∀ (X : Type u) (V : Type v) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    Type (max u v) := @A056.LocalVectorMeasure

abbrev coordinate : ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    LocalVectorMeasure X V → RCOpen X → (V →L[ℝ] ℝ) → SignedMeasure X := @A056.LocalVectorMeasure.coordinate

abbrev variation : ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    LocalVectorMeasure X V → Measure X := @A056.LocalVectorMeasure.variation

abbrev vectorVague : ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*},
    Filter ι → (ι → LocalVectorMeasure X V) → LocalVectorMeasure X V → Prop := @A056.LocalVectorMeasure.VaguelyConverges

abbrev vague : ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] {ι : Type*},
    Filter ι → (ι → Measure X) → Measure X → Prop := @A056.VaguelyConverges

abbrev dualNorm : ∀ {A B : Type*},
    (A → ℝ) → (A → B → ℝ) → B → ℝ := @A056.pairingDualNorm

end RadonData

namespace LocalVectorMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (μ : LocalVectorMeasure X V)

theorem variation_iSup (s : Set X) (hs : MeasurableSet s) :
    μ.variation s = ⨆ U, (μ.val U).variation s :=
  Measure.ofMeasurable_apply s hs

theorem variation_apply (s : Set X) (hs : MeasurableSet s) :
    μ.variation s = ⨆ U : RCOpen X,
      ⨆ P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet), ∑ p ∈ P.parts, ‖μ.val U p.val‖ₑ := by
  rw [variation_iSup μ s hs]
  simp only [VectorMeasure.variation_apply, preVariation_apply,
    VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply, preVariationFun_apply _ hs]

theorem variation_restrict (U : RCOpen X) :
    μ.variation.restrict U.val = (μ.val U).variation := by
  have h (W : RCOpen X) (hUW : U.val ⊆ W.val) :
      (μ.val W).variation.restrict U.val = (μ.val U).variation := by
    rw [← VectorMeasure.variation_restrict U.property.1.measurableSet, μ.property.2 U W hUW]
  ext s hs
  rw [Measure.restrict_apply hs, variation_iSup μ _ (hs.inter U.property.1.measurableSet)]
  refine le_antisymm (iSup_le fun W => ?_) ?_
  · let Z : RCOpen X := ⟨U.val ∪ W.val, U.property.1.union W.property.1, by
      rw [closure_union]
      exact U.property.2.union W.property.2⟩
    have hw : (μ.val W).variation ≤ (μ.val Z).variation := by
      rw [← μ.property.2 W Z Set.subset_union_right,
        VectorMeasure.variation_restrict W.property.1.measurableSet]
      exact Measure.restrict_le_self
    exact (hw _).trans_eq (by rw [← Measure.restrict_apply hs, h Z Set.subset_union_left])
  · exact le_iSup_of_le U (by rw [← Measure.restrict_apply hs, h U Set.Subset.rfl])

theorem variation_radon [LocallyCompactSpace X] [SecondCountableTopology X] (μ : LocalVectorMeasure X V) :
    IsRadon μ.variation := by
  have : IsLocallyFiniteMeasure μ.variation := by
    constructor
    intro x
    obtain ⟨s, ho, hx, hc⟩ := exists_isOpen_mem_isCompact_closure x
    let U : RCOpen X := ⟨s, ho, hc⟩
    have := μ.property.1 U
    refine ⟨s, ho.mem_nhds hx, ?_⟩
    rw [← Measure.restrict_apply_univ, variation_restrict μ U]
    exact measure_lt_top _ _
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem coordinate_restrict (l : V →L[ℝ] ℝ) (U W : RCOpen X) (h : U.val ⊆ W.val) :
    (μ.coordinate W l).restrict U.val = μ.coordinate U l := by
  ext s hs
  rw [VectorMeasure.restrict_apply _ U.property.1.measurableSet hs]
  change l (μ.val W (s ∩ U.val)) = l (μ.val U s)
  rw [← μ.property.2 U W h, VectorMeasure.restrict_apply _ U.property.1.measurableSet hs]

end LocalVectorMeasure
end A056
