import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanFlats
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanConjugacy

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.RestrictedRank

open _root_.GeoEleven
open AutomorphismLie CartanData AdjointPolar CartanConjugacy RestrictedRootDefs RestrictedRoots
open ReductiveTensors AffineDefs LeviCivitaBasic CurvatureDefs LengthDistance GeodesicDefs

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false

section Geometry

variable {D M F N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- A smooth parametrization of an intrinsically complete, flat, totally
geodesic submanifold, with the induced metric. -/
def FlatEmbedding (g : RiemannianMetricData (M := N) 𝓘(ℝ, F))
    (C : AffineConnectionValue (M := N) 𝓘(ℝ, F)) (i : M → N) : Prop :=
  let I := 𝓘(ℝ, D)
  let J := 𝓘(ℝ, F)
  SmoothEmbedding I J i ∧
  ∃ (gi : RiemannianMetricData (M := M) I) (Ci : AffineConnectionValue (M := M) I)
    (Ri : CurvatureTensorData (M := M) I),
    (∀ p v w, gi.inner p v w = g.inner (i p) (mfderiv I J i p v) (mfderiv I J i p w)) ∧
    IsLeviCivitaValue gi Ci ∧ RepresentsAffineCurvatureValue Ci Ri ∧
    completeDef gi ∧ IsFlatValue Ri ∧
    ∀ (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (s : Set ℝ),
      IsOpen s → IsGeodesicOnValue Ci γ V s →
      IsGeodesicOnValue C (i ∘ γ) (fun t => mfderiv I J i (γ t) (V t)) s

end Geometry

/-- Inclusion maximality of the underlying subsets of a family. -/
def IsMaximalFlat {N : Type*} (flat : Set N → Prop) (S : Set N) : Prop :=
  flat S ∧ ∀ T, flat T → S ⊆ T → T ⊆ S

/-- Restricted root decomposition and conjugacy, and the classification and
dimension of maximal connected complete totally geodesic flats through the origin. -/
def restrictedRankType.{u,v} : Prop :=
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
    ∀ (a : Submodule ℝ L) (ha : isMaximalAbelianValue L d a),
    let P : Submodule ℝ E := pValue L d
    let H := identityComponentValue L
    let Kbar := (compactSubgroupValue d).comap H.subtype
    ∃ A : G →* H,
      (∀ g (x : L), (A g).val.val x = adjointMap g x) ∧
      let K := Kbar.comap A
      let q : G → G ⧸ K := QuotientGroup.mk
      let o := q 1
      (letI := Classical.decEq (a →ₗ[ℝ] ℝ)
       DirectSum.IsInternal (rootSpaceValue L a)) ∧
      (restrictedRootsValue L a).Finite ∧
      (let z := rootSpaceValue L a 0
       let c := kValue L d ⊓ z
       Disjoint a c ∧ a ⊔ c = z) ∧
      (∀ χ : a →ₗ[ℝ] ℝ,
        (rootSpaceValue L a χ).map d.theta.toLinearEquiv.toLinearMap = rootSpaceValue L a (-χ)) ∧
      (∀ (χ ψ : a →ₗ[ℝ] ℝ) (x y : L),
        x ∈ rootSpaceValue L a χ → y ∈ rootSpaceValue L a ψ →
        ⁅x, y⁆ ∈ rootSpaceValue L a (χ + ψ)) ∧
      (∀ b : Submodule ℝ L, isMaximalAbelianValue L d b →
        ∃ k : K, b.map (adjointMap k.val) = a) ∧
      ∃ (_ : T2Space (G ⧸ K)) (_ : SecondCountableTopology (G ⧸ K))
        (F : Submodule ℝ E) (c : ChartedSpace F (G ⧸ K)),
        letI := c
        let J := 𝓘(ℝ, F)
        ∃ m : IsManifold J ∞ (G ⧸ K),
          letI := m
          ∃ (hs : ContMDiffSMul I J ∞ G (G ⧸ K))
            (e : P ≃ₗ[ℝ] TangentSpace J o)
            (g : InvariantMetric (F := F) hs)
            (C : AffineConnectionValue (M := G ⧸ K) J),
            (∀ x : P, e x = mfderiv I J q (1 : G) x.val) ∧
            (∀ x y : P, g.val.inner o (e x) (e y) = killingFormValue L x.val y.val) ∧
            IsLeviCivitaValue g.val C ∧
            let expAtOrigin := fun x : P => q (Exponential.expValue (E := E) (G := G) x.val)
            let φ := fun b : Submodule ℝ P => fun x : b => expAtOrigin x.val
            let abelian := fun b : Submodule ℝ P => isAbelianSubspaceValue L (b.map P.subtype)
            -- Include the canonical models in the model-space universe and arbitrary
            -- embedded presentations in the quotient universe.
            let flat := fun S : Set (G ⧸ K) =>
              (∃ b : Submodule ℝ P, abelian b ∧ FlatEmbedding (D := b) g.val C (φ b) ∧
                o ∈ range (φ b) ∧ S = range (φ b)) ∨
              (∃ (D : Type u) (M : Type v)
                (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D)
                (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
                (_ : ChartedSpace D M) (_ : IsManifold 𝓘(ℝ, D) ∞ M) (_ : ConnectedSpace M)
                (i : M → G ⧸ K),
                FlatEmbedding (D := D) g.val C i ∧ o ∈ range i ∧ S = range i)
            (∀ S, IsMaximalFlat flat S ↔
              ∃ b : Submodule ℝ P, isMaximalAbelianValue L d (b.map P.subtype) ∧
                S = range (φ b)) ∧
            (∀ b : Submodule ℝ P, isMaximalAbelianValue L d (b.map P.subtype) →
              Module.finrank ℝ b = rankValue L d a ha) ∧
            (∀ {D : Type u} {M : Type v}
              [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
              [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
              [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [ConnectedSpace M]
              (i : M → G ⧸ K), FlatEmbedding (D := D) g.val C i →
              IsMaximalFlat flat (range i) → Module.finrank ℝ D = rankValue L d a ha)

end Specs.GeoEleven.D01.RestrictedRank
