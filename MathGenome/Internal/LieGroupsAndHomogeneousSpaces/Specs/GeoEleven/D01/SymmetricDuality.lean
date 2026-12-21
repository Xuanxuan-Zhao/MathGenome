import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.DualRealization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureHolonomy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricTypeSigns

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SymmetricDuality

open _root_.GeoEleven AffineDefs CurvatureDefs EffectiveSymmetricAlgebra GlobalSymmetryDefs
  HolonomyDefs LeviCivitaBasic LieGroups MarkedIntegration ReductiveTensors SymmetricEigenspaces
  D01.SymmetricTypeSigns

/-- The marked dual quotient of a simply connected nonflat irreducible symmetric
space is complete and irreducible. It has the opposite Ricci scalar and type,
and the tangent identification induces an isomorphism of effective symmetric
algebras with the sign-changed model. -/
def dualityType.{u,v} : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
    ∀ (hC : IsLeviCivitaValue g C), RepresentsAffineCurvatureValue C R →
    IsGloballySymmetricValue g → ¬ IsFlatValue R →
    ∀ p : M, HolonomyIrreducibleAtValue g C hC p →
      let V := TangentSpace 𝓘(ℝ, E) p
      let b : V → V → ℝ := fun x y ↦ g.inner p x y
      ∃ c₀ : ℝ, c₀ ≠ 0 ∧ (∀ q x y, ricciValue R q x y = c₀ * g.inner q x y) ∧
      ∃ (original : Model (R.val p) b) (dual : Model (-R.val p) b),
        PointwiseSigns g R p c₀ original ∧ dual.isotropy = original.isotropy ∧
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
                    LengthDistance.completeValue metric.val ∧
                    ∃ (D : AffineConnectionValue (M := G ⧸ H) J)
                      (S : CurvatureTensorData (M := G ⧸ H) J)
                      (hD : IsLeviCivitaValue metric.val D),
                      RepresentsAffineCurvatureValue D S ∧
                      HasParallelCurvatureValue D S ∧
                      ¬ IsFlatValue S ∧
                      HolonomyIrreducibleAtValue metric.val D hD o ∧
                      (∀ x y z : V, S.val o (t x) (t y) (t z) = t (-(R.val p x y z))) ∧
                      (∀ q x y, ricciValue S q x y = -c₀ * metric.val.inner q x y) ∧
                      (∀ q, ∃ A : Model (S.val q) (fun x y ↦ metric.val.inner q x y),
                        PointwiseSigns metric.val S q (-c₀) A) ∧
                      ∃ A : Model (S.val o) (fun x y ↦ metric.val.inner o x y),
                        PointwiseSigns metric.val S o (-c₀) A ∧
                        letI := A.lieRing
                        letI := A.lieAlgebra
                        ∃ e : (dual.isotropy × V) ≃ₗ⁅ℝ⁆ (A.isotropy × TangentSpace J o),
                          (∀ a, (e a).2 = t a.2) ∧
                          (∀ a x, (e a).1.val (t x) = t (a.1.val x)) ∧
                          (∀ a, e (dual.involution a) = A.involution (e a))

end Specs.GeoEleven.SymmetricDuality
