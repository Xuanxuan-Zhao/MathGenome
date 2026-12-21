import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.TransitiveOrbit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitImmersion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SurjectiveImmersion

open Function
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.TransitiveOrbit

theorem transitiveOrbit : transitiveOrbitType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h x
  obtain ⟨hausdorff, secondCountable, A, B, hA, hAB, chart, manifold,
    hπ, j, hfactor, hjInjective, hjImmersion, hjEquivariant, hrange⟩ :=
    exists_leftOrbitImmersion h x
  let := hausdorff
  let := secondCountable
  let := chart
  let := manifold
  let : Nonempty M := ⟨x⟩
  let π : G → G ⧸ leftStabilizerValue (G := G) x := QuotientGroup.mk
  have hjSurjective : Surjective j := by
    intro y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨π g, (congrFun hfactor g).trans hg⟩
  have hjLocal := (surjectiveImmersion hjImmersion hjSurjective).2
  refine ⟨⟨leftOrbitMap_contMDiff 𝓘(ℝ, F) h x, ?_⟩, hausdorff, secondCountable,
    A, B, hA, hAB, chart, manifold, hπ,
    hjLocal.diffeomorphOfBijective ⟨hjInjective, hjSurjective⟩,
    fun g => congrFun hfactor g, hjEquivariant⟩
  intro g y
  have hDerivative : Surjective (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) j (π g)) :=
    (hjLocal.mfderivToContinuousLinearEquiv (by simp) (π g)).surjective
  have hy : (show F from y) ∈
      Set.range (fun v : B => (show F from mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) j (π g) v)) :=
    hDerivative (show TangentSpace 𝓘(ℝ, F) (j (π g)) from y)
  rw [hrange g] at hy
  exact hy

end GeoEleven
