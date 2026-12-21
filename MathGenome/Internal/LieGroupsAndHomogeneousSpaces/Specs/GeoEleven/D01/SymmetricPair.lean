import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricPairIsometries
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SymmetricPair

open _root_.GeoEleven AffineDefs GlobalSymmetryDefs LeviCivitaBasic
  ReductiveDefs ReductiveTensors SymmetricEigenspaces

/-- Every invariant metric on the smooth quotient of a symmetric pair is globally
symmetric. The quotient differential identifies the negative eigenspace with the
tangent space at the identity coset and carries the stated curvature formula. -/
def symmetricPairType.{u,v} : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (σ : G ≃* G), Function.Involutive σ → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ →
    ∀ (H : Subgroup G), ContainsFixedIdentityComponent σ H → H ≤ fixedSubgroupValue σ →
      let I := 𝓘(ℝ, E)
      letI := TangentLie.tangentLieRingValue (E := E) (G := G)
      T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
      subgroupLieSubmoduleValue (E := E) H = eigenspaceValue (E := E) σ 1 ∧
      ∃ P : ReductivePresentationValue (E := E) H,
        P.m = eigenspaceValue (E := E) σ (-1) ∧
        ∃ (B : Submodule ℝ E) (c : ChartedSpace B (G ⧸ H)),
          letI := c
          ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
            letI := m
            let J := 𝓘(ℝ, B)
            let π : G → G ⧸ H := QuotientGroup.mk
            let o := π 1
            SmoothSubmersion I J π ∧
            ∃ (hs : SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) J)
              (e : P.m ≃ₗ[ℝ] TangentSpace J o),
              (∀ x : P.m, e x = mfderiv I J π (1 : G) x.val) ∧
              ∀ g : InvariantMetric (F := B) hs,
                IsGloballySymmetricValue g.val ∧
                ∃ C : AffineConnectionValue (M := G ⧸ H) J,
                  IsLeviCivitaValue g.val C ∧
                  ∀ (x y z : P.m) (X Y Z : SmoothVectorFieldValue (M := G ⧸ H) J),
                    X o = e x → Y o = e y → Z o = e z →
                    ((e.symm (affineCurvatureValue C X Y Z o) : P.m) : GroupLieAlgebra I G) =
                      -⁅⁅x.val, y.val⁆, z.val⁆

end Specs.GeoEleven.SymmetricPair
