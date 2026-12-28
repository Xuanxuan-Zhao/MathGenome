import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C01_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PenalizedMinimum
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Proximal.LargeParameterMinimizers

universe u
namespace FourVolumeAnalysis.AN17
open Filter ExpandedFA
open scoped Topology

theorem quadraticPenaltySelection : Specs.quadraticPenaltySelection.{u} := by
  intro H _ _ _ J hj hc hl S hs z F nearest
  obtain ⟨_, _, hnear, hmin⟩ := penalizedMinimum J hj hc hl hs z
  refine ⟨fun ε hε => (hmin ε hε).1, hnear, ?_⟩
  intro p hp a ha
  have hj' : P1.ExtendedConvexFunctions.Spec.ProperValue H J := by
    obtain ⟨w, hw⟩ := hj
    exact ⟨w, ne_of_lt hw⟩
  have hc' : P1.ExtendedConvexFunctions.Spec.ExtendedConvexValue H J :=
    (P1.ExtendedConvexFunctions.convex_iff_convex_epigraph H J).mpr hc
  have hl' : P1.ExtendedConvexFunctions.Spec.LowerSemicontinuousValue H J :=
    (VariationalNotes.ConvexAnalysis.lowerSemicontinuous_iff_closed_sublevels J).mp hl
  obtain ⟨hclosed, hconv, ht⟩ :=
    Proximal.proximalMap_largeParameter_limit H J hj' hc' hl' hs
  let q := Hilbert.Projection.Spec.ConvexProjectionValue ℝ H S hs hclosed hconv z
  have hq : nearest q := by
    obtain ⟨hqS, hdist⟩ := Hilbert.Projection.convexProjection_spec ℝ H S hs hclosed hconv z
    refine ⟨hqS, fun v hv => ?_⟩
    rw [norm_sub_rev q, norm_sub_rev v]
    exact hdist v hv
  rw [hnear.unique hp hq]
  -- The reciprocal parameter tends to infinity through positive values.
  apply ((ht z).comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hu := Proximal.proximalMap_minimizes H J hj' hc' hl' ε⁻¹ (inv_pos.mpr hε) z
  have eqF (v : H) : F ε v = Proximal.Spec.ProximalObjectiveValue H J ε⁻¹ z v := by
    change _ = J v + ((‖z - v‖ ^ 2 / (2 * ε⁻¹) : ℝ) : WithTop ℝ)
    rw [norm_sub_rev z v, show ‖v - z‖ ^ 2 / (2 * ε⁻¹) = ε / 2 * ‖v - z‖ ^ 2 by
      rw [div_eq_mul_inv, mul_inv_rev, inv_inv, div_eq_mul_inv]
      ring]
  apply (hmin ε hε).1.unique _ (ha ε hε)
  intro y
  change F ε _ ≤ F ε y
  rw [eqF, eqF]
  exact hu.2 y

end FourVolumeAnalysis.AN17
