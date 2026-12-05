import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralStokes
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactFormComplex

/-! The closed-fiber pushforward in GEO-06 D04.04. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.ClosedFiberIntegration

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.BoundaryOrientationData _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.FiberIntegralStokes (degreeZero degreeDerivative)
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)
open Specs.Geo06.CompactFormComplex (compactFormsValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

/-- The source and base are boundaryless in their actual smooth structures. -/
structure IsClosedFiberSubmersion (S : SmoothManifold m a E) (T : SmoothManifold n b B)
    (p : E → B) : Prop where
  source_boundary : intrinsicBoundary S = ∅
  base_boundary : intrinsicBoundary T = ∅
  submersion : IsSubmersion S T p
  proper : IsProper p
  surjective : Function.Surjective p

/-- The target is the entire compactly supported smooth-form submodule in
degree l, and the map acts by the intrinsic base-first operator. -/
def compact_fiber_integralType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ {ES : ∀ k, FormBundle V.source k} {BS : ∀ k, FormBundle V.target k}
    (K : CanonicalCalculus V.source ES) (J : CanonicalCalculus V.target BS) (l : ℕ),
    ∃ F : compactFormsValue K (l + (m - n)) →ₗ[ℝ] compactFormsValue J l,
      ∀ ω, (F ω).val.val = fiberIntegralInDegree o ω.val.val

/-- The zero vector space used in negative degrees is the one appearing in
the compact complex. The shared field-valued operator also vanishes there. -/
def closed_fiber_integral_below_rankType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ {ES : ∀ k, FormBundle V.source k} (K : CanonicalCalculus V.source ES)
    {k : ℕ}, k < m - n →
    ∃ F : compactFormsValue K k →ₗ[ℝ] (ULift.{u} (Fin 0) → ℝ),
      ∀ ω, F ω = 0 ∧ fiberIntegral o ω.val.val = degreeZero T _

/-- The same value is obtained in every canonical fiber geometry, with any
horizontal lifts. The pointwise integral uniquely determines the base form. -/
def closed_fiber_integral_intrinsicType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
    IsFiberIntegralInDegree o ω (fiberIntegralInDegree o ω) ∧
    ∀ β, IsFiberIntegralInDegree o ω β → β = fiberIntegralInDegree o ω

def closed_fiber_integral_supportType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
    IsCompact (sectionSupport ω) →
    IsRegularField V.target ⊤ l (fiberIntegralInDegree o ω) ∧
    sectionSupport (fiberIntegralInDegree o ω) ⊆ p '' sectionSupport ω ∧
    IsCompact (sectionSupport (fiberIntegralInDegree o ω))

def closed_fiber_integral_projectionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ {j l : ℕ} (β : Field T j) (ω : Field S (l + (m - n))),
    IsRegularField V.target ⊤ j β → IsRegularField V.source ⊤ (l + (m - n)) ω →
    IsCompact (sectionSupport ω) →
    fiberIntegralInDegree o
        ((Nat.add_assoc j l (m - n)).symm ▸ fieldWedge (smoothPullbackValue S T p hp β) ω) =
      fieldWedge β (fiberIntegralInDegree o ω)

def closed_fiber_integral_projection_below_rankType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ {j k l : ℕ} (β : Field T j) (ω : Field S k),
    IsRegularField V.target ⊤ j β → IsRegularField V.source ⊤ k ω →
    IsCompact (sectionSupport ω) → k < (m - n) → ∀ h : j + k = l + (m - n),
      fiberIntegralInDegree o (h ▸ fieldWedge (smoothPullbackValue S T p hp β) ω) = 0

theorem derivative_degree (k r : ℕ) :
    ((k + 1 : ℕ) : ℤ) - (r : ℤ) = (k : ℤ) - (r : ℤ) + 1 := by omega

/-- Commutation uses the actual exterior derivative, also from degree -1 to 0. -/
def closed_fiber_integral_commutesType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ {k : ℕ} (ω : Field S k), IsRegularField V.source ⊤ k ω →
    IsCompact (sectionSupport ω) →
    fiberIntegral o (exteriorDerivativeValue V.source k ω) =
      (derivative_degree k (m - n)).symm ▸ degreeDerivative V.target (fiberIntegral o ω)

def closed_fiber_integral_rank_zeroType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p → ∀ hr : m - n = 0,
  ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
    IsCompact (sectionSupport ω) →
    ∀ (y : B) (G : FiberGeometry V y) (v : Fin l → TangentSpace T y)
      (q : Orientation G.manifold) (η : CompactTopForm G.manifold),
      q.val = fiberRay G o → IsFiberForm G ω v η.field →
      Finite (Specs.Geo06.RegularLevelSubmanifolds.fiber p y) ∧
      evaluate (TangentSpace T y) l (fiberIntegralInDegree o ω y) v = signedZeroSum hr q η

/-- Transport the base determinant first, followed by the vertical determinant.
The exterior product retains the sign of a zero-dimensional orientation. -/
def IsBaseFirstOrientation (o : VerticalOrientation V) (oB : Orientation T)
    (oE : Orientation S) : Prop :=
  ∀ (h : n + (m - n) = m) (x : E)
    (L : TangentSpace T (p x) →ₗ[ℝ] TangentSpace S x),
    (∀ v, differentialValue S T p hp x (L v) = v) →
    ∀ v w, IsPositive (oB.val (p x)) v → IsPositive (o.val x) w →
      IsPositive (oE.val x)
        (castExterior h
          (exteriorPower.wedge ℝ (TangentSpace S x) n (m - n)
            (exteriorPower.map n L v)
            (exteriorPower.map (m - n) (verticalSpace S T p hp x).subtype w)))

/-- The top-degree output, with the empty-base case included even for
dimension choices for the empty manifolds that do not satisfy n ≤ m. -/
def topDegreeField (o : VerticalOrientation V) (ω : Field S m) : Field T n :=
  if h : n + (m - n) = m then fiberIntegralInDegree o (h.symm ▸ ω) else 0

def closed_fiber_integral_topType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
  ∀ (o : VerticalOrientation V), IsClosedFiberSubmersion S T p →
  ∀ (oB : Orientation T) (oE : Orientation S), IsBaseFirstOrientation o oB oE →
  ∀ (ω : CompactTopForm S), IsRegularField V.source ⊤ m ω.field →
    ∃ β : CompactTopForm T, β.field = topDegreeField o ω.field ∧
      integralValue oE ω = integralValue oB β

end Specs.Geo06.ClosedFiberIntegration
