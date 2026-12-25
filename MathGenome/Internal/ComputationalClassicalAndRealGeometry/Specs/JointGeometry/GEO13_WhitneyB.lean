import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WhitneyA
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RadialError

namespace Specs.JointGeometry.GEO13_WhitneyB

open Set GEO13_OMin GEO13_Dimension GEO13_Strata

universe v w

/-- The Whitney (b) fault locus of an incident pair has dimension strictly
smaller than that of the lower manifold. -/
def whitneyBFaultDimensionStatement : Prop :=
  ∀ {n dS dT p : ℕ} (E : Expansion.{0,v,w} ℝ) {S T : Set (Fin n → ℝ)},
    IsOMinimal E → IsDefinableManifold E p dS S → IsDefinableManifold E p dT T →
    Disjoint S T → T ⊆ closure S → T.Nonempty →
    intrinsicDimension E {y | WhitneyBFault S T y} < (dT : WithBot ℕ)

end Specs.JointGeometry.GEO13_WhitneyB
