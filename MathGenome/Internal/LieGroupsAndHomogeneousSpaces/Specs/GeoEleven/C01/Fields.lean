import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.Fields

/-! The definitions are uniform in the real manifold model. The boundaryless case
in the source uses the identity model on a finite-dimensional real normed space. -/

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

set_option linter.checkUnivs false in
def SmoothFieldType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M],
    ((x : M) → TangentSpace I x) → Prop

/-- A field is smooth when its associated section of the tangent bundle is smooth. -/
def SmoothFieldValue (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))

set_option linter.checkUnivs false in
def SmoothFieldOnType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M],
    ((x : M) → TangentSpace I x) → Set M → Prop

/-- Smoothness of the tangent section restricted to a domain, in particular an open domain. -/
def SmoothFieldOnValue (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (X : (x : M) → TangentSpace I x) (s : Set M) : Prop :=
  ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) s

set_option linter.checkUnivs false in
def fieldBracketType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H),
    ((x : M) → TangentSpace I x) → ((x : M) → TangentSpace I x) →
    ((x : M) → TangentSpace I x)

/-- The intrinsic bracket, with coordinate sign `DY(X) - DX(Y)`. -/
noncomputable def fieldBracketValue (I : ModelWithCorners ℝ E H)
    (X Y : (x : M) → TangentSpace I x) : (x : M) → TangentSpace I x :=
  VectorField.mlieBracket I X Y

set_option linter.checkUnivs false in
def fieldBracketWithinType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H),
    ((x : M) → TangentSpace I x) → ((x : M) → TangentSpace I x) → Set M →
    ((x : M) → TangentSpace I x)

/-- The intrinsic bracket for fields restricted to a domain. -/
noncomputable def fieldBracketWithinValue (I : ModelWithCorners ℝ E H)
    (X Y : (x : M) → TangentSpace I x) (s : Set M) : (x : M) → TangentSpace I x :=
  VectorField.mlieBracketWithin I X Y s

set_option linter.checkUnivs false in
def IntegralCurveType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H),
    (ℝ → M) → ((x : M) → TangentSpace I x) → Prop

/-- A curve whose derivative at each real time is the field at the current point. -/
def IntegralCurveValue (I : ModelWithCorners ℝ E H)
    (γ : ℝ → M) (X : (x : M) → TangentSpace I x) : Prop :=
  IsMIntegralCurve (I := I) γ X

set_option linter.checkUnivs false in
def IntegralCurveOnType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H),
    (ℝ → M) → ((x : M) → TangentSpace I x) → Set ℝ → Prop

/-- The integral curve equation with the derivative taken within the time domain. -/
def IntegralCurveOnValue (I : ModelWithCorners ℝ E H)
    (γ : ℝ → M) (X : (x : M) → TangentSpace I x) (s : Set ℝ) : Prop :=
  IsMIntegralCurveOn (I := I) γ X s

set_option linter.checkUnivs false in
def CompleteFieldType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H),
    ((x : M) → TangentSpace I x) → Prop

/-- A field is complete if a global integral curve starts at each point at time zero. -/
def CompleteFieldValue (I : ModelWithCorners ℝ E H)
    (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IntegralCurveValue I γ X

end

set_option linter.checkUnivs false in
def FieldsRelatedType : Type _ :=
  ∀ {E H M F K N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K),
    (M → N) → ((x : M) → TangentSpace I x) → ((y : N) → TangentSpace J y) → Prop

/-- The differential of `f` sends the first field to the second over `f`. -/
def FieldsRelatedValue
    {E H M F K N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (f : M → N) (X : (x : M) → TangentSpace I x) (Y : (y : N) → TangentSpace J y) : Prop :=
  ∀ x : M, mfderiv I J f x (X x) = Y (f x)

end Specs.GeoEleven.Fields
