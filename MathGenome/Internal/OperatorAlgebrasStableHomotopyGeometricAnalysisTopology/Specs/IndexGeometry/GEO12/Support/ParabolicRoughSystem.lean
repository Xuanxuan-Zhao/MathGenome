import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic

open Set
namespace IndexGeometry.GEO12.Parabolic.Reference
open Systems

def roughSystemSpec : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K},
    0 < M.dim → 0 < E.rank → ∀ (G : Background E) (D : E.Connection) (α T : ℝ),
    0 < α → α < 1 → 0 < T →
    ∃ (A : LinearData E) (l L : ℝ), LinearSystem G (Icc 0 T) α l L A ∧
      ∀ z : Sobolev.Field E, E.SectionOn univ z → ∀ t ∈ Icc (0 : ℝ) T, ∀ c : K,
        linearOperator G A (fun _ => c • z) t = c • (-Geometry.roughLaplacian G.metric D z)

end IndexGeometry.GEO12.Parabolic.Reference
