import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricPair
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricDualAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieIIIExistence

open scoped ContDiff Manifold

namespace Specs.GeoEleven.DualRealization

open _root_.GeoEleven AffineDefs CurvatureDefs EffectiveSymmetricAlgebra GlobalSymmetryDefs
  LeviCivitaBasic LieGroups MarkedIntegration ReductiveTensors SymmetricEigenspaces

/-- The effective dual at a point of a manifold with parallel curvature integrates to
a simply connected symmetric quotient. The quotient differential on the marked
negative summand preserves the original inner product and reverses the curvature. -/
def realizationType.{u,v} : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
    IsLeviCivitaValue g C → RepresentsAffineCurvatureValue C R →
    HasParallelCurvatureValue C R → ∀ p : M,
      let V := TangentSpace 𝓘(ℝ, E) p
      let b : V → V → ℝ := fun x y ↦ g.inner p x y
      ∃ (original : Model (R.val p) b) (dual : Model (-R.val p) b),
        dual.isotropy = original.isotropy ∧
        letI := dual.lieRing
        letI := dual.lieAlgebra
        letI : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ E)
        ∃ (F G : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
          (_ : FiniteDimensional ℝ F) (_ : Group G) (_ : TopologicalSpace G)
          (_ : T2Space G) (_ : SecondCountableTopology G) (_ : SimplyConnectedSpace G)
          (_ : ChartedSpace F G) (_ : IsManifold 𝓘(ℝ, F) ∞ G)
          (_ : LieGroup 𝓘(ℝ, F) ∞ G),
          let I := 𝓘(ℝ, F)
          letI := TangentLie.tangentLieRingValue (E := F) (G := G)
          letI := TangentLie.tangentLieAlgebraValue (E := F) (G := G)
          ∃ (mark : LieGroupMarkingValue F G (dual.isotropy × V))
            (σ : G ≃* G),
            Function.Involutive σ ∧ ContMDiff I I ∞ σ ∧
            (∀ a, mark (groupHomDifferentialValue σ.toMonoidHom a) = dual.involution (mark a)) ∧
            ∃ H : Subgroup G,
              (H : Set G) = Subtype.val '' connectedComponent (1 : fixedSubgroupValue σ) ∧
              IsClosed (H : Set G) ∧ SimplyConnectedSpace (G ⧸ H) ∧
              T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
              ∃ (B : Submodule ℝ F) (c : ChartedSpace B (G ⧸ H)),
                letI := c
                ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
                  letI := m
                  let J := 𝓘(ℝ, B)
                  let π : G → G ⧸ H := QuotientGroup.mk
                  let o := π 1
                  SmoothSubmersion I J π ∧
                  ∃ (hs : SmoothActions.SmoothLeftActionValue (E := F) (G := G) (M := G ⧸ H) J)
                    (metric : InvariantMetric (F := B) hs)
                    (t : V ≃ₗ[ℝ] TangentSpace J o),
                    (∀ x, t x = mfderiv I J π (1 : G) (mark.symm (0, x))) ∧
                    (∀ x y, metric.val.inner o (t x) (t y) = b x y) ∧
                    IsGloballySymmetricValue metric.val ∧
                    ∃ D : AffineConnectionValue (M := G ⧸ H) J,
                      IsLeviCivitaValue metric.val D ∧
                      ∀ (x y z : V) (X Y Z : SmoothVectorFieldValue (M := G ⧸ H) J),
                        X o = t x → Y o = t y → Z o = t z →
                        affineCurvatureValue D X Y Z o = t (-(R.val p x y z))

end Specs.GeoEleven.DualRealization
