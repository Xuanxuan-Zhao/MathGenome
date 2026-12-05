import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral

/-! The ordered determinant-ray criterion and the compact scalar Fubini
identity used in D04.05. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.OrientedSubmersionFubini

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.OrientedIntegration (integralValue)

universe u v w

/-- The quotient wedge comes before the kernel wedge. The two scalars
also record the chosen signs of degree-zero determinant vectors. -/
def RespectsOrderedWedgeRays {K : Type u} {L : Type v} {Q : Type w}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] {r s t : ℕ}
    (i : K →ₗ[ℝ] L) (j : L →ₗ[ℝ] Q) (h : s + r = t)
    (kernelRay : Module.Ray ℝ (⋀[ℝ]^r K))
    (quotientRay : Module.Ray ℝ (⋀[ℝ]^s Q))
    (totalRay : Module.Ray ℝ (⋀[ℝ]^t L)) : Prop :=
  ∀ (v : Fin s → Q) (w : Fin r → K) (lift : Fin s → L) (a b : ℝ),
    (∀ k, j (lift k) = v k) →
    IsPositive quotientRay (a • exteriorPower.ιMulti ℝ s v) →
    IsPositive kernelRay (b • exteriorPower.ιMulti ℝ r w) →
    IsPositive totalRay (cast (congrArg (fun d => ↥(⋀[ℝ]^d L)) h)
      ((a * b) • exteriorPower.ιMulti ℝ (s + r) (Fin.append lift (fun k => i (w k)))))

/-- The base-first orientation uses the actual kernel inclusion and
the full intrinsic tangent differential, including at boundary points. -/
def HasBaseFirstFiberOrientation
    {m s : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold s b B}
    {f : E → B} {hf : IsSmoothMap S T f} {V : VerticalTangentBundle S T f hf}
    (h : s + (m - s) = m) (totalOrientation : Orientation S)
    (baseOrientation : Orientation T) (verticalOrientation : VerticalOrientation V) : Prop :=
  ∀ x : E, RespectsOrderedWedgeRays (verticalSpace S T f hf x).subtype
    (differentialValue S T f hf x) h
    (verticalOrientation.val x) (baseOrientation.val (f x)) (totalOrientation.val x)

set_option linter.checkUnivs false in
abbrev RespectsOrderedWedgeRaysType := type_of% @RespectsOrderedWedgeRays
abbrev RespectsOrderedWedgeRaysValue := @RespectsOrderedWedgeRays
abbrev HasBaseFirstFiberOrientationType := type_of% @HasBaseFirstFiberOrientation
abbrev HasBaseFirstFiberOrientationValue := @HasBaseFirstFiberOrientation

/-- Integrating a smooth top form by the actual oriented fibers and then
over the base gives its integral with the base-first total orientation. -/
def integral_fiberIntegralType : Prop :=
  ∀ {m s : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [CompactSpace E] [CompactSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold s b B}
    {f : E → B} {hf : IsSmoothMap S T f} {V : VerticalTangentBundle S T f hf},
    IsFiberSubmersion S T f → Function.Surjective f →
    ∀ (h : s + (m - s) = m) (totalOrientation : Orientation S)
      (baseOrientation : Orientation T) (verticalOrientation : VerticalOrientation V),
    HasBaseFirstFiberOrientation h totalOrientation baseOrientation verticalOrientation →
    ∀ (η : CompactTopForm S) (α : CompactTopForm T),
    IsRegularField V.source ⊤ m η.field →
    α.field = fiberIntegralInDegree verticalOrientation (l := s) (h.symm ▸ η.field) →
    integralValue totalOrientation η = integralValue baseOrientation α

end Specs.Geo06.OrientedSubmersionFubini
