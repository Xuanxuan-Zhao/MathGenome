import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DifferentialForms
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProductOrientations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.Global

/-! Integration of compactly supported continuous top forms (GEO-06 C05.03).
The coordinate integral is the ambient Lebesgue integral of the signed top
coefficient, extended by zero outside the chart image and model. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Specs.Geo06.OrientedIntegration

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationProductData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.GlobalIntegrationData Set

universe u v

abbrev CompactTopFormValue := @_root_.SmoothManifolds.LocalIntegrationData.CompactTopForm.{u}
abbrev CompactTopFormType := type_of% @CompactTopFormValue.{u}

abbrev coordinateIntegralValue := @_root_.SmoothManifolds.LocalIntegrationData.coordinateIntegral.{u}
abbrev coordinateIntegralType := type_of% @coordinateIntegralValue.{u}

abbrev IsIntegralValue := @_root_.SmoothManifolds.GlobalIntegrationData.IsIntegral.{u}
abbrev IsIntegralType := type_of% @IsIntegralValue.{u}

abbrev IsLocalizationValue := @_root_.SmoothManifolds.GlobalIntegrationData.IsLocalization.{u, v}
abbrev IsLocalizationType := type_of% @IsLocalizationValue.{u, v}

/-- The integral, characterized uniquely by linearity and agreement with signed
coordinates. Its existence, including for the empty manifold, is a theorem. -/
def integralValue {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (o : Orientation S) : CompactTopForm S → ℝ :=
  Classical.epsilon (IsIntegral o)

abbrev integralType := type_of% @integralValue.{u}

def integral_specType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (o : Orientation S), IsIntegral o (integralValue o)

/-- Top-degree continuity agrees with the coefficient definition for all
forms in C04.01 on the same intrinsic fibers. -/
def continuous_top_form_iffType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (ω : Field S n),
    IsContinuousTopForm ω ↔ IsContinuousField C n ω

abbrev exists_integralType := Specs.SmoothManifolds.Integration.Global.exists_integralType.{u}

def integral_uniqueType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (o : Orientation S) (I J : CompactTopForm S → ℝ),
    IsIntegral o I → IsIntegral o J → I = J

abbrev coordinate_formulaType := Specs.SmoothManifolds.Integration.LocalSigned.coordinate_formulaType.{u}
abbrev coordinate_integrableType := Specs.SmoothManifolds.Integration.LocalSigned.integrableType.{u}
abbrev chart_independenceType := Specs.SmoothManifolds.Integration.LocalSigned.chart_independenceType.{u}
abbrev boundary_nullType := Specs.SmoothManifolds.Integration.LocalSigned.boundary_nullType.{u}
abbrev localizationType := Specs.SmoothManifolds.Integration.Global.localizationType.{u, v}

/-- One finite set of terms works for the whole form and the formula holds for
continuous weights summing to one near its closed support. -/
def finite_localizationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (o : Orientation S) (I : CompactTopForm S → ℝ),
    IsIntegral o I → ∀ (s : SignedCharts S), RepresentsSignedCharts o.val s →
    ∀ (K : FiberCoordinates S) {ι : Type v} (c : ι → ModelChart n a M)
      (hc : ∀ i, c i ∈ S.smoothStructure.val) (ρ : ι → M → ℝ) (ω : CompactTopForm S),
      IsLocalization c ρ ω →
        let term := fun i => coordinateIntegral s K (c i) (hc i) (fun p => ρ i p • ω.field p)
        ∃ t : Finset ι, (∀ i ∉ t, term i = 0) ∧ I ω = ∑ i ∈ t, term i

abbrev reversalType := Specs.SmoothManifolds.Integration.Global.reversalType.{u}

/-- A smooth diffeomorphism supplies its genuine tangent isomorphisms, with
no additional nondegeneracy hypothesis on the map. -/
def diffeomorphism_differentialType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (F : Diffeomorph S.smoothStructure.val T.smoothStructure.val),
    ∃! E : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace T (F.toEquiv p),
      ∀ p, IsDifferential S T F.toEquiv p (E p).toLinearMap

abbrev diffeomorphism_formType := Specs.SmoothManifolds.Integration.Global.diffeomorphism_formType.{u}
abbrev component_signType := Specs.SmoothManifolds.Integration.Global.component_signType.{u}
abbrev substitutionType := Specs.SmoothManifolds.Integration.Global.substitutionType.{u}
abbrev constant_sign_substitutionType :=
  Specs.SmoothManifolds.Integration.Global.constant_sign_substitutionType.{u}

/-- The pullback entering substitution agrees with the existing smooth
pullback of C04.01 when applied to a compactly supported continuous top form. -/
def diffeomorphism_pullback_eqType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (F : Diffeomorph S.smoothStructure.val T.smoothStructure.val)
    (E : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace T (F.toEquiv p)),
    (∀ p, IsDifferential S T F.toEquiv p (E p).toLinearMap) →
    ∀ (hf : IsSmoothMap S T F.toEquiv) (η : CompactTopForm T),
      FormPullback.smoothPullbackValue S T F.toEquiv hf η.field =
        _root_.SmoothManifolds.FormPullbackData.pullbackField S T F.toEquiv
          (fun p => (E p).toLinearMap) η.field

abbrev zero_finite_sumType := Specs.SmoothManifolds.Integration.Global.zero_finite_sumType.{u}

def empty_integralType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [IsEmpty M]
    (S : SmoothManifold n a M) (o : Orientation S) (I : CompactTopForm S → ℝ),
    IsIntegral o I → ∀ ω, I ω = 0

end Specs.Geo06.OrientedIntegration
