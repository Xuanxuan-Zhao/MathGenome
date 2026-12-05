import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldRelativeSmoothing
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation

/-! GEO-06 D04.01, relative smoothing in an open neighborhood of the graph. -/

set_option autoImplicit false

namespace Geo06.ManifoldRelativeSmoothing

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldRelativeSmoothing
open Geo06.ManifoldMaps (manifoldContDiff_comp manifoldContDiff_restrict_open)
open Set

universe u v

theorem relative_manifold_smoothing : relative_manifold_smoothingType.{u,v} := by
  classical
  intro n m a b X N _ _ S T hT A f hA hlocal F hF hFA W hW hgraph
  obtain ⟨E, hTE, hET⟩ :=
    OpenSubmanifoldsAndProducts.exists_boundaryless_euclidean_smoothManifold T hT
  have hlocalE : LocallySmoothOnSubsetToManifold S.smoothStructure.val E.smoothStructure.val
      A (fun x => F x.val) := by
    intro p
    obtain ⟨U, hU, hp, g, hg, hgA⟩ := hlocal p
    let extension : X → N := fun x => if hx : x ∈ U then g ⟨x, hx⟩ else F x
    have hgE : ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
        E.smoothStructure.val g :=
      manifoldContDiff_comp ⊤ _ _ _ T.smoothStructure.property.1.1 g id hg hTE
    have hrestrict : (fun x : U => extension x.val) = g := by
      funext x
      simp [extension, x.property]
    refine ⟨U, hU, hp, extension, ?_, ?_⟩
    · exact (manifoldContDiff_restrict_open ⊤ S.smoothStructure.val E.smoothStructure.val
        extension U hU).mpr (hrestrict.symm ▸ hgE)
    · intro x hx
      simpa only [extension, dite_eq_left hx, hFA x] using hgA x hx
  obtain ⟨G, hG, _, H, hH, hzero, hone, hfix, hcontrol, _⟩ :=
    _root_.SmoothManifolds.RelativeManifoldApproximation.relative_manifold_approximation
      S E A F W hA hF hlocalE hW hgraph
  have hGT : IsSmoothMap S T G :=
    manifoldContDiff_comp ⊤ _ _ _ E.smoothStructure.property.1.1 G id hG hET
  exact ⟨G, hGT, H, hH, hzero, hone, fun t x => (hfix t x.val x.property).trans (hFA x), hcontrol⟩

end Geo06.ManifoldRelativeSmoothing
