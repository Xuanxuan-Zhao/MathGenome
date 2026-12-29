import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CompactHaar
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.GroupProbability

open MeasureTheory AN06.Groups.Haar

namespace JointExpansions.AN16

universe u

/-- The left coset projection carries normalized Haar to an invariant probability.
The same normalization applies on the closed subgroup with its induced topology. -/
theorem compactCosetProbability (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (L : Subgroup G) (hL : IsClosed (L : Set G))
    [MeasurableSpace (G ⧸ L)] [BorelSpace (G ⧸ L)] :
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
    let π : G → G ⧸ L := QuotientGroup.mk
    let ν := (compactHaar G).map π
    CompactSpace L ∧ CompactSpace (G ⧸ L) ∧ T2Space (G ⧸ L) ∧
    IsProbabilityMeasure (compactHaar L) ∧
    (∀ l : L, MeasurePreserving (fun x => l * x) (compactHaar L) (compactHaar L)) ∧
    MeasurePreserving π (compactHaar G) ν ∧ IsProbabilityMeasure ν ∧
    ∀ a : G, MeasurePreserving (fun x : G ⧸ L => a • x) ν ν := by
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  let π : G → G ⧸ L := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  obtain ⟨hprob, _, _, _, hleft, _, _⟩ := groupProbability G
  obtain ⟨hlprob, _, _, _, hlleft, _, _⟩ := groupProbability L
  refine ⟨inferInstance, inferInstance, inferInstance, hlprob, hlleft, ⟨hπ, rfl⟩,
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr hprob, ?_⟩
  intro a
  have ha : Measurable (fun x : G ⧸ L => a • x) := (continuous_const_smul a).measurable
  refine ⟨ha, ?_⟩
  -- Acting on a coset is definitionally projecting the left translate.
  change ((compactHaar G).map π).map (fun x => a • x) = (compactHaar G).map π
  rw [Measure.map_map ha hπ]
  change (compactHaar G).map (π ∘ (fun x => a * x)) = (compactHaar G).map π
  rw [← Measure.map_map hπ (hleft a).measurable, (hleft a).map_eq]

end JointExpansions.AN16
