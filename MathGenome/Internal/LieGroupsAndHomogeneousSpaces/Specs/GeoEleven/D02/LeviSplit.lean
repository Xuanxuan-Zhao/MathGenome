import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviProjection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieIIIExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SplitKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SolvableIntegration
import Mathlib.GroupTheory.SemidirectProduct

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.LeviSplit

open _root_.GeoEleven (SmoothEmbedding SmoothSubmersion)

/-- The global splitting of a simply connected Lie group for any chosen Levi subalgebra.
The simply connected Levi factor is realized as a subgroup by the embedding `i`.
The smooth structure on the semidirect product is expressed in its product coordinates. -/
def leviSplitType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G],
    let I := 𝓘(ℝ, E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let V := GroupLieAlgebra I G
    let rad := LieAlgebra.radical ℝ V
    ∀ (L : LieSubalgebra ℝ V) (e : L ≃ₗ⁅ℝ⁆ (V ⧸ rad)),
      (∀ v : L, e v = LieSubmodule.Quotient.mk (N := rad) (v : V)) →
      ∃ (F S : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
        (_ : FiniteDimensional ℝ F) (_ : Group S) (_ : TopologicalSpace S) (_ : T2Space S)
        (_ : SecondCountableTopology S) (_ : ConnectedSpace S) (_ : SimplyConnectedSpace S)
        (_ : ChartedSpace F S) (_ : IsManifold 𝓘(ℝ, F) ∞ S) (_ : LieGroup 𝓘(ℝ, F) ∞ S),
        let J := 𝓘(ℝ, F)
        letI := TangentLie.tangentLieRingValue (E := F) (G := S)
        letI := TangentLie.tangentLieAlgebraValue (E := F) (G := S)
        ∃ (mS : GroupLieAlgebra J S ≃ₗ⁅ℝ⁆ L)
          (p : LieGroups.SmoothGroupHomValue (E := E) (F := F) G S)
          (i : LieGroups.SmoothGroupHomValue (E := F) (F := E) S G),
          (∀ v : V, e (mS (LieGroups.groupHomDifferentialValue p.val v)) =
            LieSubmodule.Quotient.mk (N := rad) v) ∧
          (∀ v, LieGroups.groupHomDifferentialValue i.val v = (mS v : V)) ∧
          LieAlgebra.radical ℝ (GroupLieAlgebra J S) = ⊥ ∧
          Function.RightInverse i.val p.val ∧
          SmoothSubmersion I J (p.val : G → S) ∧
          SmoothEmbedding J I (i.val : S → G) ∧
          IsClosed (i.val.range : Set G) ∧
          (i.val.range : Set G) = {x | i.val (p.val x) = x} ∧
          let R := p.val.ker
          let K : Submodule ℝ E := rad.toSubmodule
          let B := 𝓘(ℝ, K)
          IsClosed (R : Set G) ∧ R.Normal ∧
          ∃ (_ : ConnectedSpace R) (_ : SimplyConnectedSpace R) (_ : Group.IsSolvable R)
            (_ : ChartedSpace K R) (_ : IsManifold B ∞ R) (_ : LieGroup B ∞ R),
            letI := TangentLie.tangentLieRingValue (E := K) (G := R)
            letI := TangentLie.tangentLieAlgebraValue (E := K) (G := R)
            SmoothEmbedding B I (R.subtype : R → G) ∧
            (∃ mR : GroupLieAlgebra B R ≃ₗ⁅ℝ⁆ rad,
              ∀ v, (mR v : V) = LieGroups.groupHomDifferentialValue R.subtype v) ∧
            ∃ (α : S →* MulAut R) (d : Diffeomorph (B.prod J) I (R × S) G ∞)
              (f : (R ⋊[α] S) ≃* G),
              (∀ s r, (α s r : G) = i.val s * (r : G) * (i.val s)⁻¹) ∧
              ContMDiff (J.prod B) B ∞ (fun x : S × R => α x.1 x.2) ∧
              (∀ x, d x = (x.1 : G) * i.val x.2) ∧
              (∀ x, ((d.symm x).1 : G) = x * (i.val (p.val x))⁻¹ ∧
                (d.symm x).2 = p.val x) ∧
              (∀ x, f x = d (SemidirectProduct.equivProd x))

end Specs.GeoEleven.D02.LeviSplit
