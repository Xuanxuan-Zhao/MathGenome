import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaLift

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.IwasawaProduct

open AutomorphismLie RestrictedRootDefs
open _root_.GeoEleven (SmoothEmbedding)

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false

universe e g

/-- Global Iwasawa multiplication for the Cartan subgroup and the closed,
simply connected analytic subgroups of the split and positive-root algebras. -/
def iwasawaProductType : Prop :=
  ∀ {E : Type e} {G : Type g} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
    let I := 𝓘(ℝ, E)
    let L := GroupLieAlgebra I G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : CartanData.Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ (H₀ : a), isRegularValue L a H₀ → (Subgroup.center G : Set G).Finite →
    let B := identityComponentValue L
    let Kbar := AdjointPolar.compactSubgroupValue d
    let n := IwasawaAlgebra.positiveSubspaceValue L a H₀
    ∃ p : G →* B,
      (∀ (x : G) (v : L), (p x).val.val v =
        (show L from Adjoint.adjointLinearValue (E := E) x (show E from v))) ∧
      let K := Kbar.comap (B.subtype.comp p)
      IsCompact (K : Set G) ∧ ConnectedSpace K ∧
      ∃ A N : Subgroup G,
        IsClosed (A : Set G) ∧ ConnectedSpace A ∧ SimplyConnectedSpace A ∧
        IsClosed (N : Set G) ∧ ConnectedSpace N ∧ SimplyConnectedSpace N ∧
        ∃ (WK WA WN : Submodule ℝ E) (cK : ChartedSpace WK K)
          (cA : ChartedSpace WA A) (cN : ChartedSpace WN N),
          letI := cK
          letI := cA
          letI := cN
          let IK := 𝓘(ℝ, WK)
          let IA := 𝓘(ℝ, WA)
          let IN := 𝓘(ℝ, WN)
          ∃ (_ : IsManifold IK ∞ K) (_ : IsManifold IA ∞ A) (_ : IsManifold IN ∞ N)
            (_ : LieGroup IK ∞ K) (_ : LieGroup IA ∞ A) (_ : LieGroup IN ∞ N),
            SmoothEmbedding IK I (K.subtype : K → G) ∧
            SmoothEmbedding IA I (A.subtype : A → G) ∧
            SmoothEmbedding IN I (N.subtype : N → G) ∧
            (LieGroups.groupHomDifferentialValue (E := WK) (F := E) K.subtype).toLinearMap.range =
              CartanData.kValue L d ∧
            (LieGroups.groupHomDifferentialValue (E := WA) (F := E) A.subtype).toLinearMap.range =
              a ∧
            (LieGroups.groupHomDifferentialValue (E := WN) (F := E) N.subtype).toLinearMap.range =
              n ∧
            ∃ f : Diffeomorph (IK.prod (IA.prod IN)) I (K × A × N) G ∞,
              ∀ z, f z = z.1.val * z.2.1.val * z.2.2.val

end Specs.GeoEleven.D01.IwasawaProduct
