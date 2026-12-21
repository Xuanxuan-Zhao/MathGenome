import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.UniversalCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DiscreteQuotient

open scoped ContDiff Manifold Pointwise Topology
open Filter

namespace Specs.GeoEleven.D02.LeviCoverFactors

open Specs.GeoEleven.TangentLie
open _root_.GeoEleven (SmoothEmbedding SmoothSubmersion)
open Specs.GeoEleven.LieGroups (SmoothGroupHomValue groupHomDifferentialValue)

universe u v

/-- Descent of the simply connected Levi splitting along the universal covering.
The quotient of the semidirect product uses the pullback of the covering kernel
under the product isomorphism. The smooth quotient is expressed on the
canonically identified coset space of the covering group. -/

def leviCoverFactorsType : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    let I := 𝓘(ℝ, E)
    letI := tangentLieRingValue (E := E) (G := G)
    letI := tangentLieAlgebraValue (E := E) (G := G)
    let V := GroupLieAlgebra I G
    let rad := LieAlgebra.radical ℝ V
    ∀ (L : LieSubalgebra ℝ V) (e : L ≃ₗ⁅ℝ⁆ (V ⧸ rad)),
      (∀ v : L, e v = LieSubmodule.Quotient.mk (N := rad) (v : V)) →
      ∃ (U : Type v) (_ : Group U) (_ : TopologicalSpace U) (_ : T2Space U)
        (_ : SecondCountableTopology U) (_ : ChartedSpace E U) (_ : IsManifold I ∞ U)
        (_ : LieGroup I ∞ U) (_ : SimplyConnectedSpace U),
        letI := tangentLieRingValue (E := E) (G := U)
        letI := tangentLieAlgebraValue (E := E) (G := U)
        let W := GroupLieAlgebra I U
        ∃ (π : U →* G) (D : W ≃ₗ⁅ℝ⁆ V),
          GeoElevenSpecs.D02.BasedUniversalCover π 1 1 ∧
          IsLocalDiffeomorph I I ∞ π ∧
          (∀ v, D v = groupHomDifferentialValue π v) ∧
          DiscreteTopology π.ker ∧ π.ker ≤ Subgroup.center U ∧
          (∃ (B : Submodule ℝ E) (c : ChartedSpace B (U ⧸ π.ker)),
            letI := c
            ∃ (_ : IsManifold 𝓘(ℝ, B) ∞ (U ⧸ π.ker))
              (_ : LieGroup 𝓘(ℝ, B) ∞ (U ⧸ π.ker))
              (q : (U ⧸ π.ker) ≃* G) (d : Diffeomorph 𝓘(ℝ, B) I (U ⧸ π.ker) G ∞),
              IsLocalDiffeomorph I 𝓘(ℝ, B) ∞ (QuotientGroup.mk : U → U ⧸ π.ker) ∧
              (∀ x, q (QuotientGroup.mk x) = π x) ∧ ∀ x, d x = q x) ∧
          ∃ (F S : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
            (_ : FiniteDimensional ℝ F) (_ : Group S) (_ : TopologicalSpace S) (_ : T2Space S)
            (_ : SecondCountableTopology S) (_ : ConnectedSpace S) (_ : SimplyConnectedSpace S)
            (_ : ChartedSpace F S) (_ : IsManifold 𝓘(ℝ, F) ∞ S)
            (_ : LieGroup 𝓘(ℝ, F) ∞ S),
            let J := 𝓘(ℝ, F)
            letI := tangentLieRingValue (E := F) (G := S)
            letI := tangentLieAlgebraValue (E := F) (G := S)
            ∃ (p : SmoothGroupHomValue (E := E) (F := F) U S)
              (i : SmoothGroupHomValue (E := F) (F := E) S U)
              (mS : GroupLieAlgebra J S ≃ₗ⁅ℝ⁆ L),
              (∀ v, e (mS (groupHomDifferentialValue p.val v)) =
                LieSubmodule.Quotient.mk (N := rad) (D v)) ∧
              (∀ v, D (groupHomDifferentialValue i.val v) = (mS v : V)) ∧
              LieAlgebra.radical ℝ (GroupLieAlgebra J S) = ⊥ ∧
              Function.RightInverse i.val p.val ∧
              SmoothSubmersion I J (p.val : U → S) ∧
              SmoothEmbedding J I (i.val : S → U) ∧ IsClosed (i.val.range : Set U) ∧
              let R := p.val.ker
              let Δ := π.ker.map p.val
              let RG := R.map π
              Δ ≤ Subgroup.center S ∧ IsClosed (Δ : Set S) ∧ DiscreteTopology Δ ∧
              (RG.comap π : Set U) = (R : Set U) * (π.ker : Set U) ∧
              RG.comap π = Δ.comap p.val ∧
              (RG.comap π : Set U) =ᶠ[nhds (1 : U)] (R : Set U) ∧
              IsClosed (RG : Set G) ∧ ConnectedSpace RG ∧ RG.Normal ∧ Group.IsSolvable RG ∧
              (let A : Submodule ℝ E := rad.toSubmodule
               ∃ (c : ChartedSpace A RG),
                 letI := c
                 ∃ (_ : IsManifold 𝓘(ℝ, A) ∞ RG) (_ : LieGroup 𝓘(ℝ, A) ∞ RG),
                   letI := tangentLieRingValue (E := A) (G := RG)
                   letI := tangentLieAlgebraValue (E := A) (G := RG)
                   SmoothEmbedding 𝓘(ℝ, A) I (RG.subtype : RG → G) ∧
                   ∃ mR : GroupLieAlgebra 𝓘(ℝ, A) RG ≃ₗ⁅ℝ⁆ rad,
                     ∀ v, (mR v : V) = groupHomDifferentialValue RG.subtype v) ∧
              let K : Submodule ℝ E := (LieAlgebra.radical ℝ W).toSubmodule
              let H := 𝓘(ℝ, K)
              IsClosed (R : Set U) ∧ R.Normal ∧
              ∃ (_ : ConnectedSpace R) (_ : SimplyConnectedSpace R) (_ : Group.IsSolvable R)
                (_ : ChartedSpace K R) (_ : IsManifold H ∞ R) (_ : LieGroup H ∞ R),
                SmoothEmbedding H I (R.subtype : R → U) ∧
                ∃ (α : S →* MulAut R) (d : Diffeomorph (H.prod J) I (R × S) U ∞)
                  (f : (R ⋊[α] S) ≃* U),
                  (∀ s r, (α s r : U) = i.val s * (r : U) * (i.val s)⁻¹) ∧
                  ContMDiff (J.prod H) H ∞ (fun x : S × R => α x.1 x.2) ∧
                  (∀ x, d x = (x.1 : U) * i.val x.2) ∧
                  (∀ x, f x = d (SemidirectProduct.equivProd x)) ∧
                  let u := π.comp f.toMonoidHom
                  u.ker ≤ Subgroup.center (R ⋊[α] S) ∧
                  ∃ q : ((R ⋊[α] S) ⧸ u.ker) ≃* G,
                    ∀ x, q (QuotientGroup.mk x) = u x

end Specs.GeoEleven.D02.LeviCoverFactors
