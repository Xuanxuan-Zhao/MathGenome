import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Complexes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CoverDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace Specs.JointGeometry.CoverComplex

open Set GEO13_Complexes CoverDimension

/-- A finite real complex has compact realization in the coordinate topology. -/
theorem realization_isCompact {n : ℕ} (K : FiniteSimplicialComplex ℝ n) :
    IsCompact K.realization :=
  K.finite_faces.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- The largest dimension of a face of the complex. -/
noncomputable def maxFaceDimension {n : ℕ} (K : FiniteSimplicialComplex ℝ n) : ℕ := by
  classical
  exact K.finite_faces.toFinset.sup fun s ↦ s.card - 1

def maxFaceDimensionType := ∀ {n : ℕ}, FiniteSimplicialComplex ℝ n → ℕ

/-- The covering dimension of a nonempty finite real complex is its largest face dimension. -/
def dimensionStatement : Prop :=
  ∀ {n : ℕ} (K : FiniteSimplicialComplex ℝ n) [Nonempty K.realization],
    letI : CompactSpace K.realization := isCompact_iff_compactSpace.mp (realization_isCompact K)
    dimensionValue K.realization = (maxFaceDimension K : ℕ∞)

end Specs.JointGeometry.CoverComplex
