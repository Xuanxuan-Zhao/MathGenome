import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.VectorFieldDerivations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.MapClasses
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.CoveringStructure

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.BasedFibreRestriction

open Set
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.CoveringData _root_.SmoothManifolds.VectorFieldData

universe u

/-- A local diffeomorphism over a smooth covering restricts to a local
diffeomorphism between corresponding based fibres. The fibre manifolds use
the subtype topologies in the two total manifolds and their inclusions are
smooth embeddings, as provided by the regular fibre theorem. -/
def RestrictLocalDiffeomorphism : Prop :=
  ∀ {n k' k : ℕ} {N M Q' Q : Type u}
    [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace Q'] [TopologicalSpace Q]
    (T : SmoothManifold n .euclidean N) (S : SmoothManifold n .euclidean M)
    (R' : SmoothManifold k' .euclidean Q') (R : SmoothManifold k .euclidean Q)
    (π : N → M) (q' : Q' → N) (q : Q → M) (f : Q' → Q),
    IsSmoothCovering T S π →
    IsSmoothMap R' T q' → IsSubmersion R' T q' →
    IsSmoothMap R S q → IsSubmersion R S q →
    IsLocalDiffeomorphism R' R f →
    q ∘ f = π ∘ q' →
    ∀ (x : N)
      (F' : SmoothManifold (k' - n) .euclidean (q' ⁻¹' {x}))
      (F : SmoothManifold (k - n) .euclidean (q ⁻¹' {π x})),
      IsSmoothEmbedding F' R' Subtype.val →
      IsSmoothEmbedding F R Subtype.val →
      ∀ hMaps : MapsTo f (q' ⁻¹' {x}) (q ⁻¹' {π x}),
        let fF : (q' ⁻¹' {x}) → (q ⁻¹' {π x}) :=
          fun y => ⟨f y.val, hMaps y.property⟩
        IsLocalDiffeomorphism F' F fF ∧ IsOpenMap fF

end Specs.Geo0702.Holonomy.BasedFibreRestriction
