import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundarySubmersionFibers
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts

/-! Ehresmann's theorem for ordinary manifolds with boundary (GEO-06 D02.06). -/

set_option autoImplicit false

namespace Specs.Geo06.EhresmannWithBoundary

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.BoundaryRegularLevelData
  _root_.SmoothManifolds.ProductData
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle FiberTangentIdentification)
open Specs.Geo06.BoundarySubmersionFibers (HasFiberSmoothnessTest)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Set

universe u

/-- A smooth pairing with the indicated strata, over the base and centered
at the given fiber. The open subsets carry the restrictions of the given
structures, and the product structure has the smooth product property. -/
def HasLocalTrivialization {m n : ℕ} {a k : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold m a E) (T : SmoothManifold n k B) (p : E → B) (b : B)
    (R : SmoothManifold (m - n) a (fiber p b)) : Prop :=
  ∃ (U : Set B) (hU : IsOpen U) (_hb : b ∈ U) (hW : IsOpen (p ⁻¹' U))
    (U₀ : SmoothManifold n k U) (W₀ : SmoothManifold m a (p ⁻¹' U)),
    U₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas T.smoothStructure.val U hU) ∧
    W₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW) ∧
    ∃ (l : ModelKind) (P : SmoothManifold (n + (m - n)) l (U × fiber p b)),
      ProductMapProperty.{u,u,u} U₀ R P ∧
      ∃ Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val,
        (∀ z, p (Φ.toEquiv z).val = z.1.val) ∧
        (∀ z, z.1.val = b → (Φ.toEquiv z).val = z.2.val) ∧
        (∀ z, (Φ.toEquiv z).val ∈ intrinsicBoundary S ↔ z.2 ∈ intrinsicBoundary R)

/-- The boundary submersion is tested in the induced boundary structure.
When the boundary is empty this pointwise condition is vacuous. -/
def ehresmann_with_boundaryType : Prop :=
  ∀ {m n : ℕ} {a k : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold m a E) (T : SmoothManifold n k B) (p : E → B)
    (hp : IsSmoothMap S T p),
    intrinsicBoundary T = ∅ → Function.Surjective p → IsProper p → IsSubmersion S T p →
    (∀ D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S),
      IsNaturalBoundaryStructure S D → IsSubmersion D T (fun x => p x.val)) →
    ∃ (V : VerticalTangentBundle S T p hp)
      (R : (b : B) → SmoothManifold (m - n) a (fiber p b)),
      (∀ b, IsCompact (fiber p b) ∧ IsSmoothEmbedding (R b) S Subtype.val ∧
        intrinsicBoundary (R b) = Subtype.val ⁻¹' intrinsicBoundary S ∧
        Nonempty (FiberTangentIdentification S T p hp V b (R b)) ∧
        HasFiberSmoothnessTest.{u,u,u} S p b (R b)) ∧
      (∀ b, HasLocalTrivialization S T p b (R b)) ∧
      ∀ b c, c ∈ connectedComponent b →
        Nonempty (Diffeomorph (R b).smoothStructure.val (R c).smoothStructure.val)

end Specs.Geo06.EhresmannWithBoundary
