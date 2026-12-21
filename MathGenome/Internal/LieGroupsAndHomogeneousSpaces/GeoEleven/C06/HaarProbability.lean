import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import Mathlib.Topology.Metrizable.Urysohn

namespace GeoEleven.C06.HaarProbability

open MeasureTheory Set
open AN06.Groups.Haar (compactHaar modularFunction)
open D11.Ch21 (isLeftHaarMeasure isRightHaarMeasure)

universe u

section Borel

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

/-- The two Haar predicates coincide on second countable locally compact groups. -/
theorem isLeftHaarMeasure_iff_isHaarMeasure
    {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : @Measure G (borel G)) : isLeftHaarMeasure μ ↔ μ.IsHaarMeasure := by
  constructor
  · intro h
    let : NeZero μ := ⟨h.1⟩
    let : μ.Regular := (D11.Ch18.isRadon_iff_regular μ).mp h.2.1
    let : μ.IsMulLeftInvariant :=
      ⟨fun a => (AN06.Groups.Haar.haar_measurePreserving_mul_left μ h a).map_eq⟩
    exact { toIsFiniteMeasureOnCompacts := inferInstance
            toIsMulLeftInvariant := inferInstance
            toIsOpenPosMeasure := inferInstance }
  · intro h
    let : μ.IsHaarMeasure := h
    refine ⟨NeZero.ne μ, (D11.Ch18.isRadon_iff_regular μ).mpr inferInstance, ?_⟩
    intro a E _
    let e := Homeomorph.mulLeft a
    change μ (e.toEquiv '' E) = μ E
    rw [e.toEquiv.image_eq_preimage_symm E]
    exact measure_preimage_mul μ a⁻¹ E

theorem isLeftHaarMeasure_compactHaar
    (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] : isLeftHaarMeasure (compactHaar G) :=
  AN06.Groups.Haar.compactHaar_leftHaar G

/-- The compact Haar measure is the unique left Haar measure of mass one. -/
theorem eq_compactHaar_iff
    {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (μ : @Measure G (borel G)) :
    μ = compactHaar G ↔ isLeftHaarMeasure μ ∧ μ univ = 1 := by
  have hcompact : isLeftHaarMeasure (compactHaar G) ∧ compactHaar G univ = 1 :=
    ⟨isLeftHaarMeasure_compactHaar G, measure_univ⟩
  constructor
  · rintro rfl
    exact hcompact
  · intro hμ
    exact (AN06.Groups.Haar.unique_haar_probability G).unique hμ hcompact

theorem isRightHaarMeasure_compactHaar
    (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] : isRightHaarMeasure (compactHaar G) :=
  (AN06.Groups.Haar.compact_haar_invariance _ (isLeftHaarMeasure_compactHaar G)).2.1

theorem compact_modularFunction_eq_one
    {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (μ : @Measure G (borel G)) (hμ : isLeftHaarMeasure μ)
    (a : G) : modularFunction μ a = 1 :=
  (AN06.Groups.Haar.compact_haar_invariance μ hμ).1 a

end Borel

section Compact

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem compactHaar_measurePreserving_mul_left (a : G) :
    MeasurePreserving (fun x => a * x) (compactHaar G) (compactHaar G) :=
  AN06.Groups.Haar.compactHaar_measurePreserving_mul_left G a

theorem compactHaar_measurePreserving_mul_right (a : G) :
    MeasurePreserving (fun x => x * a) (compactHaar G) (compactHaar G) :=
  AN06.Groups.Haar.compactHaar_measurePreserving_mul_right G a

theorem compactHaar_measurePreserving_inv :
    MeasurePreserving (fun x : G => x⁻¹) (compactHaar G) (compactHaar G) :=
  AN06.Groups.Haar.compactHaar_measurePreserving_inv G

theorem compactHaar_support : (compactHaar G).support = univ :=
  Measure.support_eq_univ

end Compact

end GeoEleven.C06.HaarProbability
