import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OneFormPeriods
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.PathIntegrals
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PeriodCriterion

/-! The period criterion for smooth exterior one-forms. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.OneFormPeriods

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.PartitionData
  SmoothManifolds.BundleOperationsData SmoothManifolds.CovectorData SmoothManifolds.ExteriorData
open SmoothManifolds.FormPullbackData (scalarField)
open Specs.Geo06.OneFormPeriods

universe u

abbrev IsExact : IsExactType.{u} := @IsExactValue
abbrev ZeroPeriods : ZeroPeriodsType.{u} := @ZeroPeriodsValue
abbrev PathIndependent : PathIndependentType.{u} := @PathIndependentValue

section

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}

private def toOneForm (ω : Form B) : OneForm C :=
  ⟨PathIntegrals.covector S ω.field, (PathIntegrals.smooth_covector_iff C B ω.field).mp ω.smooth⟩

private theorem covector_injective (S : SmoothManifold n k M) :
    Function.Injective (PathIntegrals.covector S) := by
  intro ω η h
  funext p
  exact (exteriorPower.oneEquiv ℝ (CotangentFiber S p)).injective (congrFun h p)

/-- The exterior differential of a smooth scalar function is its intrinsic covector
differential under the degree-one identification. -/
private theorem covector_exteriorDerivative (C : CotangentBundle S) (f : M → ℝ)
    (hf : ScalarSmooth S.smoothStructure.val f) :
    PathIntegrals.covector S (ExteriorDerivative.exteriorDerivative C 0 (scalarField S f)) =
      dFunction S f hf := by
  funext p
  let hchart := S.smoothStructure.property.1.1 p
  have h := SmoothManifolds.ExteriorDerivativeResults.function_derivative C f hf
    (Classical.choose hchart) (Classical.choose_spec hchart).1 p (Classical.choose_spec hchart).2
  have he :
      ExteriorDerivative.exteriorDerivative C 0 (scalarField S f) p =
        (exteriorPower.oneEquiv ℝ (CotangentFiber S p)).symm (dFunction S f hf p) := h.symm
  exact (congrArg (exteriorPower.oneEquiv ℝ (CotangentFiber S p)) he).trans
    (LinearEquiv.apply_symm_apply _ _)

end

theorem exact_iff_zero_periods : exact_iff_zero_periodsType.{u} := by
  intro n k M _ S C B ω
  constructor
  · rintro ⟨f, hf, he⟩ γ a b hγ hclosed
    rw [← he, PathIntegrals.integral_dFunction C f hf γ a b hγ, hclosed, sub_self]
  · intro hz
    obtain ⟨f, hf, he⟩ := SmoothManifolds.PeriodCriterion.zero_periods_exact S C (toOneForm ω) hz
    refine ⟨f, hf, covector_injective S ?_⟩
    exact (covector_exteriorDerivative C f hf).trans he

theorem zero_periods_iff_path_independent : zero_periods_iff_path_independentType.{u} := by
  intro n k M _ S C B ω
  exact SmoothManifolds.PeriodCriterion.zero_periods_iff_path_independent S C (toOneForm ω)

theorem primitive_difference : primitive_differenceType.{u} := by
  intro n k M _ S C f g hf hg
  rw [← (covector_injective S).eq_iff, covector_exteriorDerivative C f hf,
    covector_exteriorDerivative C g hg]
  exact SmoothManifolds.PeriodCriterion.primitive_difference S f g hf hg

theorem locally_constant_components : locally_constant_componentsType.{u} :=
  SmoothManifolds.PeriodCriterion.locally_constant_components

end Geo06.OneFormPeriods
