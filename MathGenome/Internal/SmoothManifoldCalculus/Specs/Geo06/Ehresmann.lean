import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.RegularLevelSubmanifolds
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts

/-! Ehresmann's proper submersion theorem (GEO-06 D02.03). -/
namespace Specs.Geo06.Ehresmann

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.ProductData
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Set

universe u

/-- The fibers carry their inherited topology and embedded smooth structures.
The neighborhood and its inverse image carry the restricted smooth structures. -/
def proper_submersionType : Prop :=
  ∀ {n m : ℕ} {a k : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold n a E) (T : SmoothManifold m k B) (p : E → B),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    IsSmoothMap S T p → IsSubmersion S T p → IsProper p → Function.Surjective p →
    ∃ A : (b : B) → SmoothManifold (n - m) a (fiber p b),
      (∀ b, IsCompact (fiber p b) ∧ intrinsicBoundary (A b) = ∅ ∧
        IsSmoothEmbedding (A b) S Subtype.val) ∧
      (∀ b : B, ∃ (U : Set B) (hU : IsOpen U), b ∈ U ∧
        ∃ (hW : IsOpen (p ⁻¹' U)) (U₀ : SmoothManifold m k U)
          (W₀ : SmoothManifold n a (p ⁻¹' U))
          (l : ModelKind) (P : SmoothManifold (m + (n - m)) l (U × fiber p b)),
          U₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
            (openSubsetAtlas T.smoothStructure.val U hU) ∧
          W₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
            (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW) ∧
          ProductMapProperty.{u,u,u} U₀ (A b) P ∧
          ∃ Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val,
            (∀ z, p (Φ.toEquiv z).val = z.1.val) ∧
            (∀ z, z.1.val = b → (Φ.toEquiv z).val = z.2.val)) ∧
      (∀ b c : B, c ∈ connectedComponent b →
        Nonempty (Diffeomorph (A b).smoothStructure.val (A c).smoothStructure.val))

end Specs.Geo06.Ehresmann
