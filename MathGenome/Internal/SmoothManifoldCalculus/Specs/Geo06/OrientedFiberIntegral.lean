import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundarySubmersionFibers
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration

/-! The intrinsic pointwise pushforward of D04.04 and D04.05. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Specs.Geo06.OrientedFiberIntegral

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryRegularLevelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationProductData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.FormPullbackData
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle
open Specs.Geo06.BoundarySubmersionFibers (HasFiberSmoothnessTest)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Set

universe u v

/-- The negative degree denotes a zero space. Nonnegative degrees are the
original fields, so a degree-zero scalar field is retained. -/
def DegreeField {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (j : ℤ) : Type u :=
  if 0 ≤ j then Field S j.toNat else PUnit

/-- The exterior power of a linear equivalence, with the genuine exterior
power of its underlying linear map as its forward map. -/
def exteriorEquiv {E : Type u} {F : Type v} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (r : ℕ) (e : E ≃ₗ[ℝ] F) :
    (⋀[ℝ]^r E) ≃ₗ[ℝ] (⋀[ℝ]^r F) :=
  LinearEquiv.ofBijective (exteriorPower.map r e.toLinearMap)
    ⟨exteriorPower.map_injective_field e.injective, exteriorPower.map_surjective e.surjective⟩

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p}


/-- A smooth choice of positive ray in the actual vertical determinant line.
The ray is tested in the top exterior power of each vertical trivialization. -/
def VerticalOrientation (V : VerticalTangentBundle S T p hp) :=
  {o : (x : E) → Module.Ray ℝ (⋀[ℝ]^(m - n) ↥(verticalSpace S T p hp x)) //
    letI := V.space.topology
    ∀ i, IsLocallyConstant (fun x : V.space.bundle.baseSet i =>
      letI := V.space.bundle.linear i
      Module.Ray.map (exteriorEquiv (m - n)
        ((V.space.bundle.trivialization i).linearEquivAt ℝ x.val
          ((V.space.bundle.trivialization_baseSet i).symm ▸ x.property))) (o x.val))}

/-- The submersion hypothesis on the actual boundary, with its natural atlas.
It is vacuous when the boundary is empty. -/
def BoundarySubmersion (S : SmoothManifold m a E) (T : SmoothManifold n b B)
    (p : E → B) : Prop :=
  ∃ D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S),
    IsNaturalBoundaryStructure S D ∧ IsSubmersion D T (fun x => p x.val)

/-- The hypotheses for the pointwise operation also allow empty fibers. -/
structure IsFiberSubmersion (S : SmoothManifold m a E) (T : SmoothManifold n b B)
    (p : E → B) : Prop where
  base_boundary : intrinsicBoundary T = ∅
  submersion : IsSubmersion S T p
  boundary_submersion : BoundarySubmersion S T p
  proper : IsProper p

/-- The canonical smooth subspace geometry and its identification with the
restriction of the given vertical bundle. -/
structure FiberGeometry (V : VerticalTangentBundle S T p hp) (y : B) where
  manifold : SmoothManifold (m - n) a (fiber p y)
  tangent : FiberTangentIdentification S T p hp V y manifold
  compact : IsCompact (fiber p y)
  boundary : intrinsicBoundary manifold = Subtype.val ⁻¹' intrinsicBoundary S
  smoothness : HasFiberSmoothnessTest.{u,u,u} S p y manifold

def fiber_geometryType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    (hp : IsSmoothMap S T p), IsFiberSubmersion S T p →
    ∀ (V : VerticalTangentBundle S T p hp) y, Nonempty (FiberGeometry V y)

/-- The inclusion identifies the induced fiber ray with the vertical ray. -/
def fiberRay {V : VerticalTangentBundle S T p hp} {y : B}
    (G : FiberGeometry V y) (o : VerticalOrientation V) : RayField G.manifold :=
  fun x => Module.Ray.map (exteriorEquiv (m - n) (G.tangent.equiv x).symm) (o.val x.val)

def fiber_ray_continuousType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {y : B} (G : FiberGeometry V y)
    (o : VerticalOrientation V), IsContinuousRayField (fiberRay G o)

/-- The actual differential to the fixed tangent space of the base point. -/
def fiberDifferential {y : B} (x : fiber p y) :
    TangentSpace S x.val →ₗ[ℝ] TangentSpace T y :=
  Eq.rec (motive := fun z _ => TangentSpace S x.val →ₗ[ℝ] TangentSpace T z)
    (differentialValue S T p hp x.val) (x.property : p x.val = y)

/-- Evaluate in base-first order. Any lift in each slot is allowed. -/
def IsFiberForm {V : VerticalTangentBundle S T p hp} {y : B}
    (G : FiberGeometry V y) {l : ℕ} (ω : Field S (l + (m - n)))
    (v : Fin l → TangentSpace T y) (η : Field G.manifold (m - n)) : Prop :=
  ∀ (x : fiber p y) (lift : Fin l → TangentSpace S x.val)
    (w : Fin (m - n) → TangentSpace G.manifold x),
    (∀ i, fiberDifferential (hp := hp) x (lift i) = v i) →
    evaluate (TangentSpace G.manifold x) (m - n) (η x) w =
      evaluate (TangentSpace S x.val) (l + (m - n)) (ω x.val)
        (Fin.append lift (fun j => (G.tangent.equiv x (w j)).val))

def lift_independentType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {y : B} (G : FiberGeometry V y)
    {l : ℕ} (ω : Field S (l + (m - n))) (x : fiber p y)
    (lift lift' : Fin l → TangentSpace S x.val) (w : Fin (m - n) → TangentSpace G.manifold x),
    (∀ i, fiberDifferential (hp := hp) x (lift i) = fiberDifferential (hp := hp) x (lift' i)) →
    evaluate (TangentSpace S x.val) (l + (m - n)) (ω x.val)
        (Fin.append lift (fun j => (G.tangent.equiv x (w j)).val)) =
      evaluate (TangentSpace S x.val) (l + (m - n)) (ω x.val)
        (Fin.append lift' (fun j => (G.tangent.equiv x (w j)).val))

/-- The contracted top form on the fiber exists, is unique, and is smooth in
the intrinsic coefficient sense, for every fixed tuple of base vectors. -/
def smooth_fiber_formType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {y : B} (G : FiberGeometry V y)
    {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
    ∀ v : Fin l → TangentSpace T y, ∃! η : Field G.manifold (m - n),
      IsFiberForm G ω v η ∧
      ∀ C : CotangentBundle G.manifold, IsRegularField C ⊤ (m - n) η

/-- Characterization of the single pointwise integral by intrinsic evaluations.
Quantifying over the canonical fiber structures makes independence of such
choices part of the specification. -/
def IsFiberIntegralInDegree {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V)
    {l : ℕ} (ω : Field S (l + (m - n))) (β : Field T l) : Prop :=
  ∀ (y : B) (G : FiberGeometry V y) (v : Fin l → TangentSpace T y),
    ∃ (q : Orientation G.manifold) (η : CompactTopForm G.manifold),
      q.val = fiberRay G o ∧ IsFiberForm G ω v η.field ∧
      evaluate (TangentSpace T y) l (β y) v = integralValue q η

/-- The output in nonnegative degree. Its specification and uniqueness on
smooth inputs under the proper submersion hypotheses are theorems. -/
def fiberIntegralInDegree {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V)
    {l : ℕ} (ω : Field S (l + (m - n))) : Field T l :=
  Classical.epsilon (IsFiberIntegralInDegree o ω)

def fiber_integral_specType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V),
    IsFiberSubmersion S T p →
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
      IsFiberIntegralInDegree o ω (fiberIntegralInDegree o ω) ∧
      ∀ β, IsFiberIntegralInDegree o ω β → β = fiberIntegralInDegree o ω

/-- Scalar evaluation in an oriented fiber model gives the same pointwise answer. -/
def fiber_integral_substitutionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V),
    IsFiberSubmersion S T p →
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
    ∀ (y : B) (G : FiberGeometry V y) (v : Fin l → TangentSpace T y)
      (q : Orientation G.manifold) (η : CompactTopForm G.manifold),
    q.val = fiberRay G o → IsFiberForm G ω v η.field →
    ∀ {c : ModelKind} {F : Type u} [TopologicalSpace F] (R : SmoothManifold (m - n) c F)
      (f : Diffeomorph R.smoothStructure.val G.manifold.smoothStructure.val) (t : Orientation R)
      (A : ∀ z, TangentSpace R z ≃ₗ[ℝ] TangentSpace G.manifold (f.toEquiv z)),
    (∀ z, _root_.SmoothManifolds.DifferentialData.IsDifferential
      R G.manifold f.toEquiv z (A z).toLinearMap) →
    (∀ z, orientationSign t q A z = true) →
    ∃ ξ : CompactTopForm R,
      ξ.field = pullbackField R G.manifold f.toEquiv (fun z => (A z).toLinearMap) η.field ∧
      evaluate (TangentSpace T y) l (fiberIntegralInDegree o ω y) v = integralValue t ξ

/-- Signed degree subtraction. The branch below rank is the unique element of
the negative-degree space, and the branch at rank takes values in scalar fields. -/
def fiberIntegral {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V)
    {k : ℕ} (ω : Field S k) : DegreeField T ((k : ℤ) - ((m - n : ℕ) : ℤ)) := by
  classical
  unfold DegreeField
  split
  · rename_i h
    have hdeg : ((k : ℤ) - ((m - n : ℕ) : ℤ)).toNat + (m - n) = k := by omega
    exact fiberIntegralInDegree o (hdeg.symm ▸ ω)
  · exact PUnit.unit

def fiber_integral_emptyType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V),
    IsFiberSubmersion S T p →
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
      ∀ y : B, IsEmpty (fiber p y) → fiberIntegralInDegree o ω y = 0

/-- At rank zero the top form is a scalar and the orientation is the
sign of the chosen ray in degree zero. -/
def signedZeroSum {d : ℕ} {c : ModelKind} {F : Type u} [TopologicalSpace F]
    {R : SmoothManifold d c F} (hd : d = 0)
    (q : Orientation R) (η : CompactTopForm R) : ℝ := by
  subst d
  exact ∑ᶠ x, zeroSign q x * zeroCoefficient η.field x

def fiber_integral_rank_zeroType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V),
    IsFiberSubmersion S T p → ∀ hr : (m - n) = 0,
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
    ∀ (y : B) (G : FiberGeometry V y) (v : Fin l → TangentSpace T y)
      (q : Orientation G.manifold) (η : CompactTopForm G.manifold),
      q.val = fiberRay G o → IsFiberForm G ω v η.field →
      Finite (fiber p y) ∧
      evaluate (TangentSpace T y) l (fiberIntegralInDegree o ω y) v = signedZeroSum hr q η

end

abbrev VerticalOrientationType := type_of% @VerticalOrientation
abbrev VerticalOrientationValue := @VerticalOrientation
abbrev fiberRayType := type_of% @fiberRay
abbrev fiberRayValue := @fiberRay
abbrev DegreeFieldType := type_of% @DegreeField
abbrev DegreeFieldValue := @DegreeField
abbrev fiberIntegralInDegreeType := type_of% @fiberIntegralInDegree
abbrev fiberIntegralInDegreeValue := @fiberIntegralInDegree
abbrev fiberIntegralType := type_of% @fiberIntegral
abbrev fiberIntegralValue := @fiberIntegral

end Specs.Geo06.OrientedFiberIntegral
