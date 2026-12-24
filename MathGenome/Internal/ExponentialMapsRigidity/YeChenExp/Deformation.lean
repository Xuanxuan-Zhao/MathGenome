import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Deformation
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterImage
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.AttractingBasin
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoAttraction

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterImage
noncomputable section

open Set Function D12Complex

namespace YeChenExp

private theorem finiteCoordinate_apply_eq (H : Sphere ≃ₜ Sphere)
    (hInfty : H sphereInfty = sphereInfty) (z : ℂ) :
    sphereFinite (finiteCoordinate (H (sphereFinite z))) = H (sphereFinite z) := by
  have hne : H (sphereFinite z) ≠ sphereInfty := fun he =>
    OnePoint.coe_ne_infty z (H.injective (he.trans hInfty.symm))
  generalize H (sphereFinite z) = p at hne ⊢
  induction p using OnePoint.rec with
  | infty => exact (hne rfl).elim
  | coe w => rfl

private theorem continuous_finite_coordinate (H : Sphere ≃ₜ Sphere)
    (hInfty : H sphereInfty = sphereInfty) :
    Continuous fun z => finiteCoordinate (H (sphereFinite z)) := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
  change Continuous fun z => sphereFinite (finiteCoordinate (H (sphereFinite z)))
  rw [show (fun z => sphereFinite (finiteCoordinate (H (sphereFinite z)))) =
      (H : Sphere → Sphere) ∘ sphereFinite from funext (finiteCoordinate_apply_eq H hInfty)]
  exact H.continuous.comp (OnePoint.continuous_coe : Continuous sphereFinite)

private def restrictToPlane (H : Sphere ≃ₜ Sphere)
    (hInfty : H sphereInfty = sphereInfty) : ℂ ≃ₜ ℂ := by
  have hSymmInfty : H.symm sphereInfty = sphereInfty :=
    (congrArg H.symm hInfty).symm.trans (H.symm_apply_apply sphereInfty)
  exact
    { toFun := fun z => finiteCoordinate (H (sphereFinite z))
      invFun := fun z => finiteCoordinate (H.symm (sphereFinite z))
      left_inv := fun z => by
        change finiteCoordinate (H.symm (sphereFinite (finiteCoordinate (H (sphereFinite z))))) = z
        rw [finiteCoordinate_apply_eq H hInfty, H.symm_apply_apply]
        rfl
      right_inv := fun z => by
        change finiteCoordinate (H (sphereFinite (finiteCoordinate (H.symm (sphereFinite z))))) = z
        rw [finiteCoordinate_apply_eq H.symm hSymmInfty, H.apply_symm_apply]
        rfl
      continuous_toFun := continuous_finite_coordinate H hInfty
      continuous_invFun := continuous_finite_coordinate H.symm hSymmInfty }

theorem deforming_invariant_line_field_conditional
    (parameterImage : Specs.YeChenExp.ParameterImage.parameter_image_type) :
    Specs.YeChenExp.Deformation.deforming_invariant_line_field_type := by
  intro c μ hμ
  let D := Metric.ball (0 : ℂ) 1
  obtain ⟨H, V, _, _, hmotion, _, _, _, _, _, _, _, _, _, _, hopen, hmem⟩ :=
    parameterImage (c : ℂ) μ c.property hμ
  let c' := fun t => finiteCoordinate (H t (sphereFinite (c : ℂ)))
  change IsOpen (c' '' D) at hopen
  change (c : ℂ) ∈ c' '' D at hmem
  have hn : ¬ Hyperbolic c := fun hc =>
    no_invariant_line_field_of_hyperbolic c hc μ hμ
  refine ⟨Subtype.val ⁻¹' (c' '' D), hopen.preimage continuous_subtype_val, hmem, ?_⟩
  intro d hd
  change (d : ℂ) ∈ c' '' D at hd
  obtain ⟨t, ht, heq⟩ := hd
  obtain ⟨hsol, _, hconj⟩ := hmotion t ht
  let h := restrictToPlane (H t) hsol.2.1
  have hh : Semiconj h (f c) (f d) := by
    intro z
    change finiteCoordinate (H t (sphereFinite (f c z))) =
      f d (finiteCoordinate (H t (sphereFinite z)))
    rw [← heq]
    exact hconj z
  exact fun hd => hn ((hyperbolic_conjugacy c d h hh).mpr hd)

end YeChenExp

theorem _root_.«YeChenExp».«deforming_invariant_line_field» : _root_.«Specs».«YeChenExp».«Deformation».«deforming_invariant_line_field_type» :=
  @_root_.«YeChenExp».«deforming_invariant_line_field_conditional» (@_root_.«YeChenExp».«parameter_image»)
