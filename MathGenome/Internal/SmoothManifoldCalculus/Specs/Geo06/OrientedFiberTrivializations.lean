import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProductOrientations

/-! The orientation-compatible local family used in GEO-06 D04.05. -/

set_option autoImplicit false

namespace Specs.Geo06.OrientedFiberTrivializations

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationProductData
open Specs.Geo06.OrientedFiberIntegral Specs.Geo06.VerticalBundle
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)

universe u

/-- A smooth family of fiber identifications centered at the given fiber.
Preservation of the actual determinant rays also imposes the sign in rank zero. -/
def exists_oriented_fiber_familyType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ (y : B) (G : FiberGeometry V y),
    ∃ (U : Set B) (hU : IsOpen U) (hy : y ∈ U) (R : SmoothManifold n b U),
      R.smoothStructure.val =
        maximalExtension (⊤ : ℕ∞) (openSubsetAtlas T.smoothStructure.val U hU) ∧
      ∃ (kind : ModelKind) (P : SmoothManifold (n + (m - n)) kind (U × fiber p y))
        (f : U × fiber p y → E) (q₀ : Orientation G.manifold),
        ProductMapProperty.{u,u,u} R G.manifold P ∧ IsSmoothMap P S f ∧
        (∀ w, p (f w) = w.1.val) ∧
        (∀ z, f (⟨y, hy⟩, z) = z.val) ∧ q₀.val = fiberRay G o ∧
        ∀ (t : U) (G' : FiberGeometry V t.val),
          ∃ (e : Diffeomorph G.manifold.smoothStructure.val G'.manifold.smoothStructure.val)
            (A : ∀ z, TangentSpace G.manifold z ≃ₗ[ℝ] TangentSpace G'.manifold (e.toEquiv z))
            (q : Orientation G'.manifold),
            (∀ z, f (t, z) = (e.toEquiv z).val) ∧
            (∀ z, IsDifferential G.manifold G'.manifold e.toEquiv z (A z).toLinearMap) ∧
            q.val = fiberRay G' o ∧
            ∀ z, orientationSign (f := e.toEquiv) q₀ q A z = true

end Specs.Geo06.OrientedFiberTrivializations
