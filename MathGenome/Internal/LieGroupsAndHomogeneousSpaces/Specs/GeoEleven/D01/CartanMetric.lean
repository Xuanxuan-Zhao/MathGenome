import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NaturalGeodesics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GlobalSymmetryDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureDefs

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.CartanMetric

open _root_.GeoEleven
open AutomorphismLie CartanData AdjointPolar
open ReductiveTensors GlobalSymmetryDefs AffineDefs LeviCivitaBasic
open GeodesicBasic NomizuConstruction CurvatureDefs

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false

/-- The invariant Killing metric on the Cartan quotient, including its geodesics
and curvature. The adjoint homomorphism specifies the Cartan subgroup. -/
def cartanMetricType.{u,v} : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
    let I := 𝓘(ℝ, E)
    let L := GroupLieAlgebra I G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    let P : Submodule ℝ E := pValue L d
    let H := identityComponentValue L
    let Kbar := (compactSubgroupValue d).comap H.subtype
    ∃ a : G →* H,
      (∀ g (x : L), (a g).val.val x =
        (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) ∧
      let K := Kbar.comap a
      let q : G → G ⧸ K := QuotientGroup.mk
      let o := q 1
      ∃ (_ : T2Space (G ⧸ K)) (_ : SecondCountableTopology (G ⧸ K))
        (F : Submodule ℝ E) (c : ChartedSpace F (G ⧸ K)),
        letI := c
        let J := 𝓘(ℝ, F)
        ∃ m : IsManifold J ∞ (G ⧸ K),
          letI := m
          SmoothSubmersion I J q ∧
          (∃ polar : P ≃ₘ⟮𝓘(ℝ, P), J⟯ (G ⧸ K),
            ∀ x : P, polar x = q (Exponential.expValue (E := E) (G := G) x.val)) ∧
          ∃ (hs : ContMDiffSMul I J ∞ G (G ⧸ K))
            (e : P ≃ₗ[ℝ] TangentSpace J o)
            (g : InvariantMetric (F := F) hs)
            (C : AffineConnectionValue (M := G ⧸ K) J)
            (R : CurvatureTensorData (M := G ⧸ K) J),
            (∀ x : P, e x = mfderiv I J q (1 : G) x.val) ∧
            (∀ x y : P, g.val.inner o (e x) (e y) = killingFormValue L x.val y.val) ∧
            IsGloballySymmetricValue g.val ∧
            IsLeviCivitaValue g.val C ∧
            RepresentsAffineCurvatureValue C R ∧
            (∀ x : P, ∃ T : D13Unified.OpenTimeInterval, T.carrier = univ ∧
              IsMaximalThroughValue C ⟨o, e x⟩ T (fun t =>
                let s := Exponential.expValue (E := E) (G := G) (t • x.val)
                ⟨q s, frameValue (E := E) (H := K) (B := F) s x.val⟩)) ∧
            (∀ x y z : P,
              (show L from (e.symm (R.val o (e x) (e y) (e z))).val) =
                -(⁅(⁅(show L from x.val), (show L from y.val)⁆ : L), (show L from z.val)⁆ : L)) ∧
            (∀ x y : P,
              let b : L := ⁅(show L from x.val), (show L from y.val)⁆
              curvatureFormValue g.val R o (e x) (e y) (e y) (e x) = killingFormValue L b b ∧
                killingFormValue L b b ≤ 0 ∧ (killingFormValue L b b = 0 ↔ b = 0)) ∧
            ∀ (p : G ⧸ K) (x y : TangentSpace J p) (hxy : LinearIndependent ℝ ![x, y]),
              sectionalCurvatureValue g.val R p x y hxy ≤ 0

end Specs.GeoEleven.D01.CartanMetric
