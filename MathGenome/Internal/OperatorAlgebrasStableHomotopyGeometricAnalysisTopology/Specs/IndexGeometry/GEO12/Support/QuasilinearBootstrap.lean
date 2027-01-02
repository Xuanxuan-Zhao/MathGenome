import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity

open Set
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems

def expected_bootstrap : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E), QuasilinearSystem G Q →
    ∀ (α : ℝ), 0 < α → α < 1 → ∀ F : Slice E, LowerOrderOnScales G Q α F →
    ∀ a b : ℝ, a < b →
    let I := Icc a b
    ∀ v ∈ Holder G.atlas I 2 α, E.SectionOn univ (v a) →
      (∀ t ∈ I, admissible G Q t (v t)) →
      (∀ t ∈ I, timeDerivative I v t = evolution G Q F v t) →
      (∀ m, v ∈ Holder G.atlas I m α) ∧ SmoothPath I v

end IndexGeometry.GEO12.Parabolic.C06_05
