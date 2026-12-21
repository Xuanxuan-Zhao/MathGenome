import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitTheorem
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ProperOrbit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.TransitiveOrbit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.FundamentalFields

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.OrbitTheorem

/-- Closed stabilizers, smooth orbit immersions and the infinitesimal action. -/
theorem orbitTheorem : orbitTheoremType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
  refine ⟨?_, ?_, ?_, leftFundamentalField_bracket hs,
    (negLeftFundamentalField_hom hs).2.2.2, ?_⟩
  · intro X
    exact (leftFundamentalField_contMDiff 𝓘(ℝ, F) hs).comp
      (contMDiff_const.prodMk contMDiff_id)
  · intro X Y
    funext x
    exact (leftFundamentalField_linear 𝓘(ℝ, F) x).1 X Y
  · intro r X
    funext x
    exact (leftFundamentalField_linear 𝓘(ℝ, F) x).2 r X
  intro x
  let H := leftStabilizerValue (G := G) x
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπsurj : Surjective π := QuotientGroup.mk_surjective
  obtain ⟨hausdorff, secondCountable, A, B, hA, hAB, chart, manifold,
    hπ, j, hfactor, hjInjective, hjImmersion, hjEquivariant, _⟩ :=
    exists_leftOrbitImmersion hs x
  let := hausdorff
  let := secondCountable
  let := chart
  let := manifold
  refine ⟨leftStabilizer_isClosed hs x, leftOrbitMap_constantRank hs x,
    fun X => leftOrbitCurve_velocity_zero 𝓘(ℝ, F) hs X x,
    leftOrbitDifferential_ker hs x, hausdorff, secondCountable,
    A, B, hA, hAB, chart, manifold, hπ, j, hfactor, hjInjective,
    hjImmersion, hjEquivariant, ?_, ?_⟩
  · intro proper
    obtain ⟨_, _, _, _, _, _, _, _, _, k, hkfactor, _, hkProper, _, _, _, _, _⟩ :=
      exists_properLeftOrbitEmbedding hs proper x
    -- Factoring through the surjective projection fixes the underlying orbit map.
    have hjk : j = k := by
      funext q
      obtain ⟨g, rfl⟩ := hπsurj q
      exact (congrFun hfactor g).trans (congrFun hkfactor g).symm
    have hjProper : IsProperMap j := hjk.symm ▸ hkProper
    have hjClosed := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hjProper.continuous hjInjective hjProper.isClosedMap
    exact ⟨properLeftStabilizer_isCompact proper x, ⟨hjImmersion, hjClosed.isEmbedding⟩,
      hjProper, hjProper.isClosed_range⟩
  · intro transitive
    let := transitive
    have hjSurjective : Surjective j := by
      intro y
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨π g, (congrFun hfactor g).trans hg⟩
    exact ⟨(transitiveOrbit hs x).1, bijectiveImmersion hjImmersion ⟨hjInjective, hjSurjective⟩⟩

end GeoEleven
