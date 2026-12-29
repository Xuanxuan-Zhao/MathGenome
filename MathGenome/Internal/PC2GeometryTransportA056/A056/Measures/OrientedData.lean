import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorBounds

noncomputable section
open MeasureTheory TopologicalSpace
namespace A056

namespace OrientedData
abbrev OrientsPlane := @A056.OrientsPlane
abbrev OrientedCarrier := @A056.OrientedCarrier
abbrev orientedCurrent := @A056.orientedCurrent
abbrev orientedMassMeasure := @A056.orientedMassMeasure
abbrev IsPointSum := @A056.IsPointSum
abbrev IsRectifiableCurrent := @A056.IsRectifiableCurrent
abbrev IsIntegerRectifiable := @A056.IsIntegerRectifiable
abbrev IsRealRectifiable := @A056.IsRealRectifiable
abbrev IsLocallyIntegral := @A056.IsLocallyIntegral
abbrev IsIntegralCurrent := @A056.IsIntegralCurrent
end OrientedData

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInst (ExteriorVector N m)

private theorem scalar_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : ℝ) {v : F} (h : ‖v‖ = 1) : ‖t • v‖ ≤ ‖t‖ := by
  rw [norm_smul, h, mul_one]

set_option maxHeartbeats 1000000 in
theorem orientedCurrent_apply : OrientedDataSpec.orientedCurrent_apply := by
  intro N U m M θ ξ integer h α
  obtain ⟨_, _, hM, _, _, hθ, hξ, _, P, _, hP⟩ := h
  have hm := hθ.aestronglyMeasurable
  rw [Measure.restrict_restrict U.isOpen.measurableSet, Set.inter_eq_self_of_subset_right hM] at hm
  have hi : LocallyIntegrableOn (fun x => θ x • ξ x) U
      ((H (exteriorArity N m)).restrict M) := by
    refine hθ.mono (g := fun x => θ x • ξ x) (hm.smul (g := ξ) hξ) ?_
    filter_upwards [hP] with x hx
    have hu : ‖ξ x‖ = 1 :=
      (massNorm_eq_norm (m := m) (ξ x)).symm.trans (unit_mass (m := m) hx.1)
    exact scalar_bound (F := ExteriorVector N m) (v := ξ x) (θ x) hu
  unfold orientedCurrent
  rw [TestFunction.integralAgainstBilinCLM_eq_integral hi]
  rfl

end A056
