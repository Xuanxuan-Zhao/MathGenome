import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.OrbitImmersion

open _root_.GeoEleven
open SmoothActions


/-- The stabilizer of a point of a smooth left action is closed. -/
def leftStabilizer_isClosedType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [T2Space M]
    (_ : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F)) (x : M),
    IsClosed (leftStabilizerValue (G := G) x : Set G)

/-- The kernel at the identity is the embedded stabilizer Lie algebra, expressed
by its exponential directions in the ambient Lie algebra. -/
def leftOrbitDifferential_kerType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [IsManifold 𝓘(ℝ, F) ∞ M]
    (_ : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F)) (x : M),
    (LinearMap.ker (leftOrbitDifferentialValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) x).toLinearMap :
      Set (TangentSpace 𝓘(ℝ, E) (1 : G))) =
      ClosedDirections.directionsValue (leftStabilizerValue (G := G) x)

/-- The orbit differential has the same rank at every group element as at the identity. -/
def leftOrbitMap_constantRankType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [IsManifold 𝓘(ℝ, F) ∞ M]
    (_ : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F)) (x : M) (g : G),
    Module.finrank ℝ (LinearMap.range
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue x) g).toLinearMap) =
    Module.finrank ℝ (LinearMap.range
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue x) (1 : G)).toLinearMap)

/-- The smooth left-coset quotient by the stabilizer carries the induced
injective immersion. Its tangent image at each coset is the image of the
orbit differential at any representative. -/
def exists_leftOrbitImmersionType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M]
    (_ : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F)) (x : M),
    let H := leftStabilizerValue (G := G) x
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ A B : Submodule ℝ E,
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ c : ChartedSpace B (G ⧸ H),
        letI := c
        let π : G → G ⧸ H := QuotientGroup.mk
        IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
        SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) π ∧
        ∃ j : G ⧸ H → M,
          j ∘ π = leftOrbitMapValue x ∧ Injective j ∧
          SmoothImmersion 𝓘(ℝ, B) 𝓘(ℝ, F) j ∧
          (∀ (g : G) (q : G ⧸ H), j (g • q) = g • j q) ∧
          ∀ g : G,
            Set.range (fun v : B => (show F from mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) j (π g) v)) =
            Set.range (fun v : E => (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue x) g v))

end Specs.GeoEleven.OrbitImmersion
