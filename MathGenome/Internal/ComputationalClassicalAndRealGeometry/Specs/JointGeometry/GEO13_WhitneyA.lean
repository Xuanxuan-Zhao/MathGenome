import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FaultCharts

namespace Specs.JointGeometry.GEO13_WhitneyA

open Set GEO13_OMin GEO13_Dimension GEO13_Strata

universe v w

/-- The Whitney (a) fault locus of an incident pair has dimension strictly
smaller than that of the lower manifold. -/
def whitneyAFaultDimensionStatement : Prop :=
  ∀ {n dS dT p : ℕ} (E : Expansion.{0,v,w} ℝ) {S T : Set (Fin n → ℝ)},
    IsOMinimal E → IsDefinableManifold E p dS S → IsDefinableManifold E p dT T →
    Disjoint S T → T ⊆ closure S → T.Nonempty →
    intrinsicDimension E {y | WhitneyAFault S T y} < (dT : WithBot ℕ)

end Specs.JointGeometry.GEO13_WhitneyA
