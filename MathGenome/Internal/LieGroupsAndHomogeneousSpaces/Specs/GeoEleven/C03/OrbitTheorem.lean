import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitImmersion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.FundamentalFields

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.OrbitTheorem

open _root_.GeoEleven
open SmoothActions

/-- The orbit theorem for smooth left actions, with the positive exponential
convention for fundamental fields. The proper and transitive conclusions
concern the same smooth quotient and induced map as the immersion conclusion.
The stabilizer Lie algebra is identified inside the ambient algebra by its
exponential directions, as in the closed subgroup theorem. -/
def orbitTheoremType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    let X_M := leftFundamentalFieldValue (E := E) (G := G) (M := M) 𝓘(ℝ, F)
    (∀ X, Fields.SmoothFieldValue 𝓘(ℝ, F) (X_M X)) ∧
    (∀ X Y, X_M (X + Y) = X_M X + X_M Y) ∧
    (∀ (r : ℝ) X, X_M (r • X) = r • X_M X) ∧
    (∀ X Y, Fields.fieldBracketValue 𝓘(ℝ, F) (X_M X) (X_M Y) = -X_M ⁅X, Y⁆) ∧
    (∀ X Y, -X_M ⁅X, Y⁆ = Fields.fieldBracketValue 𝓘(ℝ, F) (-X_M X) (-X_M Y)) ∧
    ∀ x : M,
      let H := leftStabilizerValue (G := G) x
      let π : G → G ⧸ H := QuotientGroup.mk
      IsClosed (H : Set G) ∧
      (∀ g : G,
        Module.finrank ℝ (LinearMap.range
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue x) g).toLinearMap) =
        Module.finrank ℝ (LinearMap.range
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue x) (1 : G)).toLinearMap)) ∧
      (∀ X, tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
        (fun t : ℝ => Exponential.expValue (G := G) (t • X) • x) ⟨0, (1 : ℝ)⟩ =
          (⟨x, X_M X x⟩ : TangentBundle 𝓘(ℝ, F) M)) ∧
      ({X | X_M X x = 0} : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) =
        ClosedDirections.directionsValue H ∧
      T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
      ∃ A B : Submodule ℝ E,
        (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
        ∃ c : ChartedSpace B (G ⧸ H),
          letI := c
          IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
          SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) π ∧
          ∃ j : G ⧸ H → M,
            j ∘ π = leftOrbitMapValue x ∧ Injective j ∧
            SmoothImmersion 𝓘(ℝ, B) 𝓘(ℝ, F) j ∧
            (∀ (g : G) (q : G ⧸ H), j (g • q) = g • j q) ∧
            (ProperLeftActionValue G M →
              IsCompact (H : Set G) ∧ SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, F) j ∧
                IsProperMap j ∧ IsClosed (range j)) ∧
            (MulAction.IsPretransitive G M →
              SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue (G := G) x) ∧
                ∃ e : Diffeomorph 𝓘(ℝ, B) 𝓘(ℝ, F) (G ⧸ H) M ∞, ∀ q, e q = j q)

end Specs.GeoEleven.OrbitTheorem
