import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.OperatorD

open scoped ContDiff Manifold Interval

namespace Specs.GeoEleven.ExpDerivative

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G

/-- The operator `Y ↦ [X,Y]` on the identity tangent space, equipped with the model norm. -/
noncomputable def ad (X : E) : E →L[ℝ] E := by
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let bracketWith (v w : 𝔤) : 𝔤 := ⁅v, w⁆
  let A : 𝔤 →ₗ[ℝ] 𝔤 :=
    { toFun := bracketWith X
      map_add' := fun Y Z => LieRing.lie_add (L := 𝔤) X Y Z
      map_smul' := fun r Y => LieAlgebra.lie_smul (L := 𝔤) r X Y }
  exact (A : E →ₗ[ℝ] E).toContinuousLinearMap

end

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "I" => 𝓘(ℝ, E)

/-- Translate the differential of the Lie group exponential back to the identity. -/
noncomputable def leftTrivializedDifferential (X Y : E) : E :=
  let expG : E → G := Exponential.expValue (G := G)
  mfderiv I I (LieGroups.leftTranslationValue (expG (-X))) (expG X)
    (mfderiv I I expG X Y)

end

def integralType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ X Y : E, leftTrivializedDifferential (G := G) X Y =
      ∫ t in (0 : ℝ)..1, NormedSpace.exp ((-t) • ad (G := G) X) Y

def seriesType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ X Y : E, leftTrivializedDifferential (G := G) X Y =
      Specs.GeoEleven.C02.OperatorD.value (ad (G := G) X) Y

end Specs.GeoEleven.ExpDerivative
