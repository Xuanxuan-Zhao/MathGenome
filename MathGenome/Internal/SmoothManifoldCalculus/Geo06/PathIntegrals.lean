import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.PathIntegrals
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PathIntegration

/-! Integration along paths, using the intrinsic tangent velocities and exterior one-forms. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.PathIntegrals

open SmoothManifolds (ModelKind manifoldContDiff_id)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.CovectorData SmoothManifolds.ExteriorData
open Specs.Geo06.PathIntegrals
open scoped Topology

universe u

abbrev covector : covectorType.{u} := @covectorValue
abbrev coefficient : coefficientType.{u} := @coefficientValue
abbrev pathIntegral : pathIntegralType.{u} := @pathIntegralValue
abbrev pieceIntegral : pieceIntegralType.{u} := @pieceIntegralValue
abbrev subdivisionIntegral : subdivisionIntegralType.{u} := @subdivisionIntegralValue

theorem evaluate_one : evaluate_oneType.{u} := by
  intro n k M _ S ω p v
  have hw : ω p = exteriorPower.ιMulti ℝ 1 (fun _ => covector S ω p) := by
    apply (exteriorPower.oneEquiv ℝ (CotangentFiber S p)).injective
    rw [exteriorPower.oneEquiv_ιMulti]
    rfl
  conv_lhs => rw [hw]
  rw [SmoothManifolds.ExteriorAlgebraResults.determinant_normalization, Matrix.det_fin_one]
  rfl

theorem smooth_covector_iff : smooth_covector_iffType.{u} := by
  intro n k M _ S C B ω
  constructor
  · intro hω
    let := (cotangentSpace C).topology
    let := B.space.topology
    intro p
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    let i : TangentIndex S := ⟨c, hc⟩
    let cot := (cotangentSpace C).bundle
    have hpc : p ∈ cot.baseSet i := by
      rw [SmoothManifolds.Covectors.cotangent_baseSet]
      exact hp
    have hpB : p ∈ B.space.bundle.baseSet i := (B.baseSet i).symm ▸ hpc
    have hv := SmoothManifolds.FrameData.VectorSmoothAt.comp
      (g := fun q : M => (⟨q, ω q⟩ :
        Bundle.TotalSpace (Euclidean (n.choose 1)) (fun x => Fiber (TangentSpace S x) 1)))
      B.space.bundle.totalManifold.smoothStructure.property.1.1
      (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B.space.bundle i ⟨p, ω p⟩ hpB)
      (hω p)
    let L : Euclidean (n.choose 1) →ₗ[ℝ] Euclidean n :=
      (exteriorPower.oneEquiv ℝ (Euclidean n)).toLinearMap.comp B.modelEquiv.symm.toLinearMap
    apply SmoothManifolds.Frames.smoothAt_from_trivialization cot S.smoothStructure.property.1 i
      hpc ((manifoldContDiff_id _ _ S.smoothStructure.property.1) p)
      (hv.postcomp L.toContinuousLinearMap.contDiff) (fun _ => rfl)
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    have hqc : q ∈ cot.baseSet i := by
      rw [SmoothManifolds.Covectors.cotangent_baseSet]
      exact hq
    have hqB : q ∈ B.space.bundle.baseSet i := (B.baseSet i).symm ▸ hqc
    change cot.fiberCoordinates i q hqc (covector S ω q) =
      L (B.space.bundle.fiberCoordinates i q hqB (ω q))
    rw [SmoothManifolds.ExteriorAlgebraResults.exterior_coordinates cot B i q hqc]
    have h := LinearMap.congr_fun (exteriorPower.oneEquiv_naturality
      (R := ℝ) (cot.fiberCoordinates i q hqc).toLinearMap) (ω q)
    simpa only [L, covector, covectorValue, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using h.symm
  · intro hω
    simpa only [covectorValue, LinearEquiv.symm_apply_apply] using
      SmoothManifolds.ExteriorDerivativeResults.oneForm_isForm C B (covectorValue S ω) hω

theorem velocity_spec : velocity_specType.{u} :=
  SmoothManifolds.PathIntegration.velocity_spec

section Manifold

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}

private def toOneForm (ω : Form B) : OneForm C :=
  ⟨covector S ω.field, (smooth_covector_iff C B ω.field).mp ω.smooth⟩

end Manifold

theorem coefficient_integrable : coefficient_integrableType.{u} := by
  intro n k M _ S C B ω γ a b hγ
  exact SmoothManifolds.PathIntegration.coefficient_integrable S C (toOneForm ω) γ a b hγ

theorem integral_eq_sum : integral_eq_sumType.{u} := by
  intro n k M _ S C B ω γ a b s hs
  exact SmoothManifolds.PathIntegration.integral_eq_sum S C (toOneForm ω) γ s hs

theorem subdivision_independent : subdivision_independentType.{u} := by
  intro n k M _ S C B ω γ a b s r hs hr
  exact (integral_eq_sum ω γ s hs).symm.trans (integral_eq_sum ω γ r hr)

theorem concatenation : concatenationType.{u} := by
  intro n k M _ S C B ω γ η a b c hγ hη hjoin
  exact SmoothManifolds.PathIntegration.concatenation S C (toOneForm ω) γ η a b c hγ hη hjoin

theorem reversal : reversalType.{u} := by
  intro n k M _ S C B ω γ a b hγ
  exact SmoothManifolds.PathIntegration.reversal S C (toOneForm ω) γ a b hγ

theorem reparametrization : reparametrizationType.{u} := by
  intro n k M _ S C B ω γ φ a b c d hγ hφ
  exact SmoothManifolds.PathIntegration.reparametrization S C (toOneForm ω) γ φ a b c d hγ hφ

theorem integral_dFunction : integral_dFunctionType.{u} := by
  intro n k M _ S C f hf γ a b hγ
  let ω := Geo06.ExteriorDerivative.exteriorDerivative C 0
    (SmoothManifolds.FormPullbackData.scalarField S f)
  have hω : covector S ω = dFunction S f hf := by
    funext p
    let h := S.smoothStructure.property.1.1 p
    have he := SmoothManifolds.ExteriorDerivativeResults.function_derivative C f hf
      (Classical.choose h) (Classical.choose_spec h).1 p (Classical.choose_spec h).2
    have hp : ω p = (exteriorPower.oneEquiv ℝ (CotangentFiber S p)).symm (dFunction S f hf p) :=
      he.symm
    simp only [covector, covectorValue, hp, LinearEquiv.apply_symm_apply]
  change SmoothManifolds.PathIntegrationData.pathIntegral S (covector S ω) γ a b = _
  rw [hω]
  exact SmoothManifolds.PathIntegration.integral_dFunction S f hf γ a b hγ

theorem integral_same : integral_sameType.{u} := by
  intro n k M _ S ω γ a
  exact SmoothManifolds.PathIntegration.pathIntegral_same S (covector S ω) γ a

theorem integral_congr : integral_congrType.{u} := by
  intro n k M _ S ω γ η a b hab heq
  exact SmoothManifolds.PathIntegration.pathIntegral_congr S (covector S ω) γ η hab heq

end Geo06.PathIntegrals
