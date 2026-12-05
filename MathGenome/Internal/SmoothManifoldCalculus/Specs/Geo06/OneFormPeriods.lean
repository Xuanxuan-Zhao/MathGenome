import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.PathIntegrals
import Mathlib.Topology.LocallyConstant.Basic

/-! The period criterion and uniqueness of primitives (GEO-06 C04.06). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.OneFormPeriods

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.PartitionData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
open _root_.SmoothManifolds.FormPullbackData (scalarField)
open _root_.SmoothManifolds.PathIntegrationData (PiecewiseSmoothOn)

universe u

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]

/-- Exactness uses the exterior derivative of an actual smooth function. -/
def IsExactValue {S : SmoothManifold n k M} (C : CotangentBundle S)
    (ω : Field S 1) : Prop :=
  ∃ f : M → ℝ, ScalarSmooth S.smoothStructure.val f ∧
    ExteriorDerivative.exteriorDerivativeValue C 0 (scalarField S f) = ω

def ZeroPeriodsValue (S : SmoothManifold n k M) (ω : Field S 1) : Prop :=
  ∀ (γ : ℝ → M) (a b : ℝ), PiecewiseSmoothOn S γ a b → γ a = γ b →
    PathIntegrals.pathIntegralValue S ω γ a b = 0

/-- The two paths may have distinct parameter intervals. -/
def PathIndependentValue (S : SmoothManifold n k M) (ω : Field S 1) : Prop :=
  ∀ (γ η : ℝ → M) (a b c d : ℝ),
    PiecewiseSmoothOn S γ a b → PiecewiseSmoothOn S η c d →
    γ a = η c → γ b = η d →
    PathIntegrals.pathIntegralValue S ω γ a b = PathIntegrals.pathIntegralValue S ω η c d

abbrev IsExactType := type_of% @IsExactValue
abbrev ZeroPeriodsType := type_of% @ZeroPeriodsValue
abbrev PathIndependentType := type_of% @PathIndependentValue

def exact_iff_zero_periodsType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B), IsExactValue C ω.field ↔ ZeroPeriodsValue S ω.field

def zero_periods_iff_path_independentType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B), ZeroPeriodsValue S ω.field ↔ PathIndependentValue S ω.field

/-- Two smooth functions have the same exterior differential precisely when their
difference is locally constant. -/
def primitive_differenceType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} (C : CotangentBundle S) (f g : M → ℝ),
    ScalarSmooth S.smoothStructure.val f → ScalarSmooth S.smoothStructure.val g →
    (ExteriorDerivative.exteriorDerivativeValue C 0 (scalarField S f) =
      ExteriorDerivative.exteriorDerivativeValue C 0 (scalarField S g) ↔
      IsLocallyConstant (fun p => f p - g p))

def locally_constant_componentsType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n k M) (f : M → ℝ),
    IsLocallyConstant f ↔
      ScalarSmooth S.smoothStructure.val f ∧
      ∀ p q, q ∈ connectedComponent p → f q = f p

end Specs.Geo06.OneFormPeriods
