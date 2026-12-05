import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts

/-! Vertical orientation in a centered product chart (D04.05). -/

set_option autoImplicit false

namespace Specs.Geo06.FiberStokesCenteredProductOrientation

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.TangentData
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle verticalSpace)
open Specs.Geo06.OrientedFiberIntegral
  (IsFiberSubmersion FiberGeometry VerticalOrientation fiberRay exteriorEquiv)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)

universe u

/-- The derivative of each slice of a centered smooth product chart
identifies the actual tangent of the central fiber with the oriented kernel. -/
def oriented_slicesType : Prop :=
  ∀ {m n : ℕ} {a k l : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n k B}
    {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {b : B}
    (G : FiberGeometry V b) (o : VerticalOrientation V),
    IsFiberSubmersion S T p →
    ∀ {U : Set B} (hU : IsOpen U) (_hb : b ∈ U) (hW : IsOpen (p ⁻¹' U))
      (U₀ : SmoothManifold n k U) (W₀ : SmoothManifold m a (p ⁻¹' U)),
      IsConnected U →
      U₀.smoothStructure.val =
        maximalExtension (⊤ : ℕ∞) (openSubsetAtlas T.smoothStructure.val U hU) →
      W₀.smoothStructure.val =
        maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW) →
      ∀ {P : SmoothManifold (n + (m - n)) l (U × fiber p b)},
        ProductMapProperty.{u,u,u} U₀ G.manifold P →
        ∀ (Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val),
          (∀ z, p (Φ.toEquiv z).val = z.1.val) →
          (∀ z, z.1.val = b → (Φ.toEquiv z).val = z.2.val) →
          ∀ x : U,
            let f : fiber p b → E := fun z => (Φ.toEquiv (x, z)).val
            ∃ hf : IsSmoothMap G.manifold S f, ∀ z : fiber p b,
              ∃ L : TangentSpace G.manifold z ≃ₗ[ℝ] verticalSpace S T p hp (f z),
                (∀ w, (L w).val = differentialValue G.manifold S f hf z w) ∧
                Module.Ray.map (exteriorEquiv (m - n) L) (fiberRay G o z) = o.val (f z)

end Specs.Geo06.FiberStokesCenteredProductOrientation
