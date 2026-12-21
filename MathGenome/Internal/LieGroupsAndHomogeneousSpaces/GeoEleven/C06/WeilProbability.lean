import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilProbability
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn

open MeasureTheory Set
open scoped CompactlySupported Manifold ContDiff

namespace GeoEleven.C06.WeilProbability

open Specs.GeoEleven.C06.WeilProbability
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X :=
  ⟨rfl⟩

theorem eq_map_of_weilFormula : eq_map_of_weilFormulaType := by
  intro G _ _ _ _ _ _ H hH μG _ μH ν _ hmass hWeil
  let : IsClosed (H : Set G) := hH
  let : SecondCountableTopology (G ⧸ H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (QuotientGroup.isOpenQuotientMap_mk (N := H))
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ : Continuous π := QuotientGroup.continuous_mk
  obtain ⟨T, _, hT, _, hIntegral, _⟩ := hWeil
  change ν = μG.map π
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  let f : C_c(G, ℝ) :=
    ⟨⟨fun g => φ (π g), φ.continuous.comp hπ⟩, HasCompactSupport.of_compactSpace _⟩
  have hLift : (T f : G ⧸ H → ℝ) = φ := by
    funext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hT.1]
    have hcoset (h : H) : π (g * (h : G)) = π g := by
      exact (QuotientGroup.eq.mpr (by simp)).symm
    change (∫ h : H, φ (π (g * (h : G))) ∂μH) = φ (π g)
    simp only [hcoset, integral_const, measureReal_def, hmass, ENNReal.toReal_one, one_smul]
  calc
    (∫ x, φ x ∂ν) = ∫ x, T f x ∂ν := by rw [hLift]
    _ = ∫ g, f g ∂μG := (hIntegral f).symm
    _ = ∫ x, φ x ∂μG.map π :=
      (integral_map hπ.measurable.aemeasurable φ.continuous.aestronglyMeasurable).symm

theorem weilProbability : weilProbabilityType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ H hH
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  let : IsClosed (H : Set G) := hH
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : CompactSpace H := isCompact_iff_compactSpace.mp (hH.isCompact)
  intro μG μH hG hHaar hmassG hmassH
  let : IsProbabilityMeasure μG := ⟨hmassG⟩
  have hmod (h : H) : modularFunction_value μG (h : G) = modularFunction_value μH h :=
    (HaarProbability.compact_modularFunction_eq_one μG hG (h : G)).trans
      (HaarProbability.compact_modularFunction_eq_one μH hHaar h).symm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIntegration⟩ :=
    WeilIntegration.weilIntegration (E := E) H hH
  obtain ⟨ν, hν, _, hWeil, _, _⟩ := (hIntegration μG μH hG hHaar).2 hmod
  let : ν.Regular := (D11.Ch18.isRadon_iff_regular ν).mp hν.2.1
  have heq := eq_map_of_weilFormula H hH μG μH ν hmassH hWeil
  subst ν
  exact ⟨inferInstance, hν.2, hWeil⟩

end GeoEleven.C06.WeilProbability
