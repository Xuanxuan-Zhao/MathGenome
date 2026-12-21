import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FlatGeometry

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.CartanFlats

open _root_.GeoEleven
open AutomorphismLie CartanData AdjointPolar
open ReductiveTensors GlobalSymmetryDefs AffineDefs LeviCivitaBasic
open CurvatureDefs LengthDistance TotallyGeodesicCurvature GeodesicDefs

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false

/-- Exponential parametrizations of abelian subspaces and the converse
classification of connected complete totally geodesic flats through the origin. -/
def cartanFlatsType.{u,v} : Prop :=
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
          ∃ (hs : ContMDiffSMul I J ∞ G (G ⧸ K))
            (e : P ≃ₗ[ℝ] TangentSpace J o)
            (g : InvariantMetric (F := F) hs)
            (C : AffineConnectionValue (M := G ⧸ K) J)
            (R : CurvatureTensorData (M := G ⧸ K) J),
            (∀ x : P, e x = mfderiv I J q (1 : G) x.val) ∧
            (∀ x y : P, g.val.inner o (e x) (e y) = killingFormValue L x.val y.val) ∧
            IsLeviCivitaValue g.val C ∧ RepresentsAffineCurvatureValue C R ∧
            let abelian := fun b : Submodule ℝ P =>
              ∀ x y : b, (⁅(show L from x.val.val), (show L from y.val.val)⁆ : L) = 0
            let φ := fun b : Submodule ℝ P => fun x : b =>
              q (Exponential.expValue (E := E) (G := G) x.val.val)
            (∀ b : Submodule ℝ P, abelian b →
              let IB := 𝓘(ℝ, b)
              SmoothEmbedding IB J (φ b) ∧ IsConnected (range (φ b)) ∧ o ∈ range (φ b) ∧
              ∃ (gb : RiemannianMetricData (M := b) IB)
                (Cb : AffineConnectionValue (M := b) IB)
                (Rb : CurvatureTensorData (M := b) IB),
                (∀ x v w, gb.inner x v w =
                  g.val.inner (φ b x) (mfderiv IB J (φ b) x v) (mfderiv IB J (φ b) x w)) ∧
                IsLeviCivitaValue gb Cb ∧ RepresentsAffineCurvatureValue Cb Rb ∧
                completeDef gb ∧ IsFlatValue Rb ∧
                ∀ (γ : ℝ → b) (V : ∀ t, TangentSpace IB (γ t)) (s : Set ℝ),
                  IsOpen s → IsGeodesicOnValue Cb γ V s →
                  IsGeodesicOnValue C (φ b ∘ γ)
                    (fun t => mfderiv IB J (φ b) (γ t) (V t)) s) ∧
            (∀ {D : Type u} {M : Type v}
              [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
              [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
              [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [ConnectedSpace M],
              let ID := 𝓘(ℝ, D)
              ∀ (i : M → G ⧸ K), SmoothEmbedding ID J i →
                ∀ (gi : RiemannianMetricData (M := M) ID)
                  (Ci : AffineConnectionValue (M := M) ID)
                  (Ri : CurvatureTensorData (M := M) ID),
                  (∀ x v w, gi.inner x v w =
                    g.val.inner (i x) (mfderiv ID J i x v) (mfderiv ID J i x w)) →
                  IsLeviCivitaValue gi Ci → RepresentsAffineCurvatureValue Ci Ri →
                  completeDef gi → IsFlatValue Ri → TotallyGeodesicValue Ci C i →
                  ∀ p : M, i p = o →
                    ∃ b : Submodule ℝ P, abelian b ∧
                      b.map e.toLinearMap = LinearMap.range (mfderiv ID J i p).toLinearMap ∧
                      range i = range (φ b))

end Specs.GeoEleven.D01.CartanFlats
