import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Forms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.SmoothParameterIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
open scoped ContDiff Manifold

namespace Specs.GeoEleven.FormIntegrals

open _root_.GeoEleven
open Specs.GeoEleven.Forms

noncomputable section

section Definitions

variable {P E B H L M R V : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace L]
  [TopologicalSpace M] [TopologicalSpace R]
  [ChartedSpace H M] [ChartedSpace L R]
  (D : ModelWithCorners ℝ B L) (I : ModelWithCorners ℝ E H) {q : ℕ}

variable [TopologicalSpace P] [MeasurableSpace P] (μ : Measure P)

/-- Express a single tangent fiber in the model space using the defining tangent-space
identification. No choice of chart at the point is needed. -/
def fiberCoordinatesValue (η : FormValue (M := M) I q V) (x : M) :
    E [⋀^Fin q]→L[ℝ] V :=
  (η x).compContinuousLinearMap (tangentSpaceCastModel I x).symm.toContinuousLinearMap

/-- Integrate in the fixed alternating cotangent fiber over each base point. -/
def integralFormValue (η : P → FormValue (M := M) I q V) : FormValue (M := M) I q V :=
  fun x => (∫ p, fiberCoordinatesValue I (η p) x ∂μ).compContinuousLinearMap
    (tangentSpaceCastModel I x).toContinuousLinearMap

/-- Smoothness in the base coordinates with continuous dependence of all base derivatives
on the integration parameter, expressed using local ambient extensions. -/
def HasPartialSmoothFormFamilyValue (η : P → FormValue (M := M) I q V) : Prop :=
  ∀ x : M, HasLocalPartialSmoothExtensions (fun p z => coefficientsValue I (η p) x z)
    (extChartAt I x).target

/-- Smoothness of form coefficients jointly in the remaining parameters and the base. -/
def IsSmoothFormFamilyValue (η : R → FormValue (M := M) I q V) : Prop :=
  ∀ (b : R) (x : M) (z : B × E),
    z ∈ (extChartAt D b).target ×ˢ (extChartAt I x).target →
    HasSmoothExtensionAt
      (fun w : B × E => coefficientsValue I (η ((extChartAt D b).symm w.1)) x w.2)
      ((extChartAt D b).target ×ˢ (extChartAt I x).target) z

/-- The closed unit time interval with the measure induced by Lebesgue measure. -/
abbrev FormTime := Icc (0 : ℝ) 1

def formTimeMeasureValue : Measure FormTime := volume.comap Subtype.val

def integralTimeFormValue (η : FormTime → FormValue (M := M) I q V) : FormValue (M := M) I q V :=
  integralFormValue (M := M) I formTimeMeasureValue η

set_option linter.checkUnivs false in
def fiberCoordinatesType := type_of% @fiberCoordinatesValue
set_option linter.checkUnivs false in
def integralFormType := type_of% @integralFormValue
set_option linter.checkUnivs false in
def HasPartialSmoothFormFamilyType := type_of% @HasPartialSmoothFormFamilyValue
set_option linter.checkUnivs false in
def IsSmoothFormFamilyType := type_of% @IsSmoothFormFamilyValue
set_option linter.checkUnivs false in
def formTimeMeasureType := type_of% @formTimeMeasureValue
set_option linter.checkUnivs false in
def integralTimeFormType := type_of% @integralTimeFormValue

end Definitions


/-- Joint smooth extensions in parameter and base coordinates give the partial extensions
required for integration. The parameter coordinate can also be the inclusion of a closed interval. -/
def partialSmooth_of_jointExtensionsType : Prop :=
  ∀ {P A X W : Type*} [TopologicalSpace P] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : P → X → W} {s : Set X},
    (∀ p : P, ∀ x ∈ s, ∃ (U : Set P) (b : P → A) (O : Set (A × X)) (g : A × X → W),
      IsOpen U ∧ p ∈ U ∧ ContinuousOn b U ∧ IsOpen O ∧ (b p, x) ∈ O ∧
      ContDiffOn ℝ ∞ g O ∧
      ∀ r ∈ U, ∀ y ∈ s, (b r, y) ∈ O → g (b r, y) = f r y) →
    HasLocalPartialSmoothExtensions f s

/-- Smoothness in manifold parameter coordinates implies partial smoothness in the base. -/
def hasPartialSmoothFormFamily_of_isSmoothFormFamilyType : Prop :=
  ∀ {P E H M A K V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
    {D : ModelWithCorners ℝ A K} {I : ModelWithCorners ℝ E H} {q : ℕ}
    {η : P → FormValue (M := M) I q V},
    IsSmoothFormFamilyValue D I η → HasPartialSmoothFormFamilyValue I η

/-- Evaluation of the integrated form on any tuple is the integral of the evaluations. -/
def integralForm_applyType : Prop :=
  ∀ {P E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [MeasurableSpace P] {μ : Measure P}
    (η : P → FormValue (M := M) I q V) (x : M) (v : Fin q → TangentSpace I x),
    Integrable (fun p => fiberCoordinatesValue I (η p) x) μ →
    integralFormValue I μ η x v = ∫ p, η p x v ∂μ

def integrable_formFamilyType : Prop :=
  ∀ {P E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    {μ : Measure P} [IsFiniteMeasure μ]
    {η : P → FormValue (M := M) I q V}, HasPartialSmoothFormFamilyValue (M := M) I η →
    ∀ x, Integrable (fun p => fiberCoordinatesValue I (η p) x) μ

/-- The coefficients of the integrated form equal the coefficient integrals in every chart. -/
def coefficients_integralFormType : Prop :=
  ∀ {P E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [MeasurableSpace P] {μ : Measure P}
    (η : P → FormValue (M := M) I q V) (x : M) (z : E),
    Integrable (fun p => fiberCoordinatesValue I (η p) ((extChartAt I x).symm z)) μ →
    coefficientsValue I (integralFormValue (M := M) I μ η) x z =
      ∫ p, coefficientsValue I (η p) x z ∂μ

def isSmooth_integralFormType : Prop :=
  ∀ {P E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    {μ : Measure P} [IsFiniteMeasure μ]
    {η : P → FormValue (M := M) I q V}, HasPartialSmoothFormFamilyValue (M := M) I η →
    IsSmoothValue I (integralFormValue (M := M) I μ η)

def integralForm_addType : Prop :=
  ∀ {P E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    {μ : Measure P} [IsFiniteMeasure μ]
    {η θ : P → FormValue (M := M) I q V},
    HasPartialSmoothFormFamilyValue (M := M) I η → HasPartialSmoothFormFamilyValue (M := M) I θ →
    integralFormValue (M := M) I μ (η + θ) = integralFormValue (M := M) I μ η + integralFormValue (M := M) I μ θ

def integralForm_smulType : Prop :=
  ∀ {P E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ}
    [MeasurableSpace P] {μ : Measure P}
    (c : ℝ) (η : P → FormValue (M := M) I q V),
    integralFormValue (M := M) I μ (c • η) = c • integralFormValue (M := M) I μ η

def pullback_integralFormType : Prop :=
  ∀ {P E H M V F K N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    {μ : Measure P} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K}
    (f : N → M) {η : P → FormValue (M := M) I q V}, HasPartialSmoothFormFamilyValue (M := M) I η →
    pullbackValue J I f (integralFormValue (M := M) I μ η) =
      integralFormValue (M := N) J μ (fun p => pullbackValue J I f (η p))

def exteriorDerivative_integralFormType : Prop :=
  ∀ {P E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    {μ : Measure P} [IsFiniteMeasure μ]
    {η : P → FormValue (M := M) I q V}, HasPartialSmoothFormFamilyValue (M := M) I η →
    (∀ x, Integrable (fun p => fiberCoordinatesValue I (exteriorDerivativeValue I (η p)) x) μ) ∧
    exteriorDerivativeValue I (integralFormValue (M := M) I μ η) =
      integralFormValue (M := M) I μ (fun p => exteriorDerivativeValue I (η p))

def isSmoothFamily_integralFormType : Prop :=
  ∀ {P E H M V B L R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    {μ : Measure P} [IsFiniteMeasure μ]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {D : ModelWithCorners ℝ B L}
    {η : P → R → FormValue (M := M) I q V},
    (∀ (b : R) (x : M), HasLocalPartialSmoothExtensions
      (fun p (w : B × E) => coefficientsValue I (η p ((extChartAt D b).symm w.1)) x w.2)
      ((extChartAt D b).target ×ˢ (extChartAt I x).target)) →
    IsSmoothFormFamilyValue (M := M) D I (fun r => integralFormValue (M := M) I μ (fun p => η p r))

def integralTimeForm_applyType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ}
    (η : ℝ → FormValue (M := M) I q V) (x : M),
    fiberCoordinatesValue I (integralTimeFormValue I (fun t => η t)) x =
      ∫ t in (0 : ℝ)..1, fiberCoordinatesValue I (η t) x

def integralTimeForm_smooth_and_exteriorDerivativeType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    {η : FormTime → FormValue (M := M) I q V}, HasPartialSmoothFormFamilyValue (M := M) I η →
    IsSmoothValue I (integralTimeFormValue (M := M) I η) ∧
    exteriorDerivativeValue I (integralTimeFormValue (M := M) I η) =
      integralTimeFormValue (M := M) I (fun t => exteriorDerivativeValue I (η t))

end
end Specs.GeoEleven.FormIntegrals
