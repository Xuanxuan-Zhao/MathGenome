import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs

open scoped ContDiff Manifold

namespace GeoEleven

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- A global Riemannian isometry is a point symmetry at `p` when it fixes
`p` and its tangent map there is minus the identity. -/
def IsPointSymmetry (g : RiemannianMetric (M := M) I) (p : M)
    (s : RiemannianIsometry g g) : Prop :=
  ∃ hp : s.val p = p,
    cast (congrArg (fun q : M => TangentSpace I p →L[ℝ] TangentSpace I q) hp)
      (mfderiv I I s.val p) = -ContinuousLinearMap.id ℝ (TangentSpace I p)

/-- A Riemannian metric is globally symmetric when every point admits a
global point symmetry. -/
def IsGloballySymmetric (g : RiemannianMetric (M := M) I) : Prop :=
  ∀ p, ∃ s : RiemannianIsometry g g, IsPointSymmetry g p s

end GeoEleven
