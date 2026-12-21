import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHPolynomials
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Filter Set
open scoped BigOperators ContDiff Manifold Topology

namespace Specs.GeoEleven.C02.ConvergentBCH

set_option linter.overlappingInstances false in
/-- The universal homogeneous BCH terms sum absolutely and uniformly near zero.
Their sum is the product in exponential coordinates, with the displayed cubic
truncation and a uniform fourth-order bound. Here (E) is the identity tangent
fiber in the model-space presentation used for the group exponential. -/
def convergentBCHType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI : LieRing E := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ E := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let expG : E → G := Exponential.expValue (G := G)
    ∃ d : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E G ∞,
      0 ∈ d.source ∧ (1 : G) ∈ d.target ∧ EqOn expG d d.source ∧
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
        let U : Set (E × E) := {p | ‖p.1‖ + ‖p.2‖ < r}
        let term (n : ℕ) (p : E × E) : E := BCHPolynomials.B n p.1 p.2
        TendstoUniformlyOn (fun N p => ∑ n ∈ Finset.range N, term n p)
          (fun p => ∑' n, term n p) atTop U ∧
        TendstoUniformlyOn (fun N p => ∑ n ∈ Finset.range N, ‖term n p‖)
          (fun p => ∑' n, ‖term n p‖) atTop U ∧
        ∀ p ∈ U,
          p.1 ∈ d.source ∧ p.2 ∈ d.source ∧ expG p.1 * expG p.2 ∈ d.target ∧
          Summable (fun n => ‖term n p‖) ∧
          d.symm (expG p.1 * expG p.2) = (∑' n, term n p) ∧
          ‖d.symm (expG p.1 * expG p.2) -
            (p.1 + p.2 + (1 / 2 : ℝ) • ⁅p.1, p.2⁆ +
              (1 / 12 : ℝ) • ⁅p.1, ⁅p.1, p.2⁆⁆ +
              (1 / 12 : ℝ) • ⁅p.2, ⁅p.2, p.1⁆⁆)‖ ≤
            C * (‖p.1‖ + ‖p.2‖) ^ 4

end Specs.GeoEleven.C02.ConvergentBCH
