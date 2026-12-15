import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HBoundaryMap

/-! Identity, composition and invariance at bounded distance for the boundary map in D01.05. -/

namespace Geo05.BoundaryFunctorSpec

open BoundaryMapSpec (IsBoundaryMap)
open HSlimSpec (Hyperbolic)
open RayClassSpec (RayBoundary)
open Specs.Geo05 (AtBoundedDistance IsQuasiIsometricEmbedding)

universe u v w

/-- Pointwise bounded distance between maps gives equality of their induced boundary maps
at any common choice of origins. The ray characterization suffices here. -/
def boundaryMap_eq_of_boundedDistance : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {f g : X → Y} {F G : RayBoundary o → RayBoundary p},
    AtBoundedDistance f g → IsBoundaryMap f F → IsBoundaryMap g G → F = G

/-- At the same origin the map induced by the identity is the identity. -/
def boundaryMap_id : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {F : RayBoundary o → RayBoundary o},
    IsBoundaryMap (id : X → X) F ↔ F = id

/-- At a shared intermediate origin the composite satisfies the ray characterization. -/
def isBoundaryMap_comp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {o : X} {p : Y} {q : Z} {f : X → Y} {g : Y → Z}
    {F : RayBoundary o → RayBoundary p} {G : RayBoundary p → RayBoundary q},
    IsQuasiIsometricEmbedding g → IsBoundaryMap f F → IsBoundaryMap g G →
      IsBoundaryMap (g ∘ f) (G ∘ F)

/-- For composable quasi-isometric embeddings the unique induced boundary map of the
composite is the composite of the induced maps. -/
def boundaryMap_comp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [ProperSpace X] [ProperSpace Y] [ProperSpace Z]
    {o : X} {p : Y} {q : Z} {f : X → Y} {g : Y → Z}
    {F : RayBoundary o → RayBoundary p} {G : RayBoundary p → RayBoundary q},
    Hyperbolic X → Hyperbolic Y → Hyperbolic Z →
    IsQuasiIsometricEmbedding f → IsQuasiIsometricEmbedding g →
    IsBoundaryMap f F → IsBoundaryMap g G →
      ∀ H : RayBoundary o → RayBoundary q, IsBoundaryMap (g ∘ f) H ↔ H = G ∘ F

end Geo05.BoundaryFunctorSpec
