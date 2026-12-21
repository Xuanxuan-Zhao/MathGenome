import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GlobalSymmetryDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SymmetricBoundaryless

open _root_.GeoEleven Specs.GeoEleven.GlobalSymmetryDefs Specs.GeoEleven.RiemannianDefs

/-- Global point symmetries exclude any boundary in the ordinary half-space model. -/
def boundaryless_of_globallySymmetricType : Prop :=
  ∀ {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {g : RiemannianMetricData (M := M) (𝓡∂ n)},
    IsGloballySymmetricValue g → BoundarylessManifold (𝓡∂ n) M

/-- A globally symmetric half-space presentation admits an equivalent Euclidean
atlas on the same topological space with the metric carried by the identity. -/
def exists_boundarylessPresentationType : Prop :=
  ∀ {n : ℕ} [NeZero n] {M : Type*} [t : TopologicalSpace M]
    [c : ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {g : RiemannianMetricData (M := M) (𝓡∂ n)}, IsGloballySymmetricValue g →
    ∃ (d : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (hd : @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ M t d)
      (h : @RiemannianMetricData _ _ M _ _ _ t d (𝓡 n) hd)
      (e : @RiemannianIsometryValue _ _ M _ _ _ t d (𝓡 n)
        _ _ M _ _ _ t c (𝓡∂ n) hd _ h g),
      ∀ x, e.val x = x

end Specs.GeoEleven.SymmetricBoundaryless
