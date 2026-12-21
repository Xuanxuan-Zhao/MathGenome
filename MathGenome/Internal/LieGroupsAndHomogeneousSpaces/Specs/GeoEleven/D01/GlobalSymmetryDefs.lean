import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.GlobalSymmetryDefs

open _root_.GeoEleven Specs.GeoEleven.RiemannianDefs

set_option linter.checkUnivs false in
abbrev IsPointSymmetryType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] (g : RiemannianMetricData (M := M) I) (_p : M),
    RiemannianIsometryValue g g → Prop

/-- A point symmetry is a global isometry whose first jet at the center is
the fixed point together with minus the identity on its full tangent space. -/
def IsPointSymmetryValue : IsPointSymmetryType := by
  intro E H M _ _ _ _ _ I _ g p s
  exact ∃ hp : s.val p = p,
    cast (congrArg (fun q : M => TangentSpace I p →L[ℝ] TangentSpace I q) hp)
      (mfderiv I I s.val p) = -ContinuousLinearMap.id ℝ (TangentSpace I p)

set_option linter.checkUnivs false in
abbrev IsGloballySymmetricType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M], RiemannianMetricData (M := M) I → Prop

/-- Every point admits a point symmetry. The model can be a half-space. -/
def IsGloballySymmetricValue : IsGloballySymmetricType :=
  fun g => ∀ p, ∃ s : RiemannianIsometryValue g g, IsPointSymmetryValue g p s

end Specs.GeoEleven.GlobalSymmetryDefs
