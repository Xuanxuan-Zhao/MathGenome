import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedFormsOnOrientationCover
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace Specs.Geo06.TwistedBoundaryCover

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationCoverData
  _root_.SmoothManifolds.OrientationProductData
open _root_.SmoothManifolds.TangentBundleData (FiberCoordinates)
open Specs.Geo06.TwistedFormsOnOrientationCover Set

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold (n + 1) a M}
variable {B : SmoothManifold n .euclidean (intrinsicBoundary S)}

/-- Outward-first transport of the two possible determinant rays at each boundary point. -/
structure OutwardRayEquiv (B : SmoothManifold n .euclidean (intrinsicBoundary S)) where
  ray : ∀ p : intrinsicBoundary S, DeterminantRay S p.val ≃ DeterminantRay B p
  neg : ∀ p r, ray p (-r) = -(ray p r)
  positive : ∀ p r (L : TangentSpace B p →ₗ[ℝ] TangentSpace S p.val),
    IsDifferential B S Subtype.val p L →
    ∀ v, IsOutward S p v → ∀ η,
      IsPositive (ray p r) η ↔ IsPositive r (normalWedge L v η)

/-- The line comparison evaluates an odd function on the corresponding ambient ray. -/
def lineComparison (R : OutwardRayEquiv B) (p : intrinsicBoundary S) :
    ↥(orientationLineValue S p.val) ≃ₗ[ℝ] ↥(orientationLineValue B p) where
  toFun t := ⟨t.val ∘ (R.ray p).symm, fun r => by
    have h : (R.ray p).symm (-r) = -(R.ray p).symm r :=
      (R.ray p).injective (by simp [R.neg])
    exact (congrArg t.val h).trans (t.property _)⟩
  invFun t := ⟨t.val ∘ R.ray p, fun r => (congrArg t.val (R.neg p r)).trans (t.property _)⟩
  left_inv t := Subtype.ext (funext fun r => by simp [Function.comp_def])
  right_inv t := Subtype.ext (funext fun r => by simp [Function.comp_def])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mapOdd {R T V W : Type u} [Neg R] [Neg T]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (g : T → R) (hg : ∀ t, g (-t) = -g t)
    (L : V →ₗ[ℝ] W) (f : ↥(oddFiber R V)) : ↥(oddFiber T W) :=
  ⟨fun t => L (f.val (g t)), fun t =>
    (congrArg (fun r => L (f.val r)) (hg t)).trans
      ((congrArg L (f.property (g t))).trans (L.map_neg _))⟩

/-- Restriction uses the actual inclusion differential and the inverse ray correspondence. -/
def restrictValue (hB : IsNaturalBoundary S B)
    (R : OutwardRayEquiv B) {k : ℕ} (β : TwistedField S k) : TwistedField B k :=
  fun p =>
    let L : TangentSpace B p →ₗ[ℝ] TangentSpace S p.val :=
      @TangentDifferential.differentialValue n (n + 1) .euclidean a _ _ _ _ B S Subtype.val hB.1 p
    let A := _root_.SmoothManifolds.FormPullbackData.fiberPullback
      (V := TangentSpace B p) (W := TangentSpace S p.val) k L
    mapOdd (R.ray p).symm
      (fun r => (R.ray p).injective (by simp [R.neg])) A (β p.val)

/-- A point on the boundary upstairs lies over a boundary point downstairs. -/
def boundaryProjection (P : Cover S)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (z : intrinsicBoundary P.manifold) : intrinsicBoundary S :=
  ⟨z.val.1, (congrArg (fun T => z.val ∈ T) h).mp z.property⟩

/-- Transport the ray of the point upstairs by outward-first. -/
def coverBoundaryMap (P : Cover S)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (R : OutwardRayEquiv B) (z : intrinsicBoundary P.manifold) : Space B :=
  ⟨boundaryProjection P h z, R.ray (boundaryProjection P h z) z.val.2⟩

abbrev OutwardRayEquivValue := @OutwardRayEquiv.{u}
def OutwardRayEquivType := type_of% @OutwardRayEquivValue
abbrev lineComparisonValue := @lineComparison.{u}
def lineComparisonType := type_of% @lineComparisonValue
abbrev restrictValueValue := @restrictValue.{u}
def restrictValueType := type_of% @restrictValueValue
abbrev boundaryProjectionValue := @boundaryProjection.{u}
def boundaryProjectionType := type_of% @boundaryProjectionValue
abbrev coverBoundaryMapValue := @coverBoundaryMap.{u}
def coverBoundaryMapType := type_of% @coverBoundaryMapValue

/-- The outward-first comparison exists independently of any choice of global orientation. -/
def outwardRayEquiv_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) a M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S)),
    IsNaturalBoundary S B → Nonempty (OutwardRayEquiv B)

/-- In the bulk chart and its boundary face chart the line comparison is
multiplication by the constant outward-first sign. -/
def lineComparison_in_chartType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S)),
  ∀ (_hB : IsNaturalBoundary S B) (R : OutwardRayEquiv B)
    (K : FiberCoordinates S) (H : FiberCoordinates B)
    (c : ModelChart (n + 1) .halfSpace M) (hc : c ∈ S.smoothStructure.val)
    (b : ModelChart n .euclidean (intrinsicBoundary S)) (hb : b ∈ B.smoothStructure.val)
    (hface : IsFaceRestriction S c b) (p : b.source)
    (t : orientationLineValue S p.val.val),
    (lineComparison R p.val t).val (chartRay H b hb p) =
      (-1 : ℝ) ^ (n + 1) *
        t.val (chartRay K c hc ⟨p.val.val, (congrArg (fun T : Set (intrinsicBoundary S) => p.val ∈ T) hface.1).mp p.property⟩)

/-- The comparison is characterized fiberwise and intertwines projections, deck maps,
canonical orientations and restriction of twisted forms. -/
def boundaryComparisonType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) a M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S)) (hB : IsNaturalBoundary S B),
  ∀ (P : Cover S) (Q : Cover B) (o : Orientation P.manifold) (q : Orientation Q.manifold),
  IsTautologicalOrientation P.manifold o → IsTautologicalOrientation Q.manifold q →
  ∀ (D : SmoothManifold n .euclidean (intrinsicBoundary P.manifold))
    (hD : IsNaturalBoundary P.manifold D) (t : Orientation D), IsInducedOrientation o t →
  ∃ (R : OutwardRayEquiv B)
    (F : Diffeomorph D.smoothStructure.val Q.manifold.smoothStructure.val),
    ∃ h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S,
    (∀ z, F.toEquiv z = coverBoundaryMap P h R z) ∧
    (∀ z, (F.toEquiv.symm (deck B (F.toEquiv z))).val = deck S z.val) ∧
    (∀ (E : ∀ z, TangentSpace D z ≃ₗ[ℝ] TangentSpace Q.manifold (F.toEquiv z)),
      (∀ z, IsDifferential D Q.manifold F.toEquiv z (E z).toLinearMap) →
      ∀ z, Module.Ray.map (determinantMap n (E z)) (t.val z) = q.val (F.toEquiv z)) ∧
    ∀ {k : ℕ} (β : TwistedField S k),
      FormPullback.smoothPullbackValue D Q.manifold F.toEquiv F.contDiff_toFun
        (liftValue Q (restrictValue hB R β)) =
      FormPullback.smoothPullbackValue D P.manifold Subtype.val hD.1 (liftValue P β)

end Specs.Geo06.TwistedBoundaryCover
