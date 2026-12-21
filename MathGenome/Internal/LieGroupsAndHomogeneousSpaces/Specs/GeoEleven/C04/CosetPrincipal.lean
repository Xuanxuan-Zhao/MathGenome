import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalCriterion

open MulOpposite Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.CosetPrincipal

open _root_.GeoEleven (SmoothEmbedding SmoothSubmersion IsSliceAtlas)
open Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.PrincipalShear (BaseCoordinates PairModel)

/-- Right multiplication by the subgroup, written as a left action of its opposite. -/
abbrev rightMulAction {G : Type*} [Group G] (H : Subgroup G) : MulAction Hᵐᵒᵖ G where
  smul h g := g * (unop h : H).val
  one_smul g := mul_one g
  mul_smul h k g := (mul_assoc g (unop k : H).val (unop h : H).val).symm

/-- For the embedded subgroup and the smooth coset quotient, the projection is
principal, its shear has the indicated inverse, and left translations are
principal bundle maps. The right action is proper. -/
def cosetPrincipalBundleType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ (A B : Submodule ℝ E) (cH : ChartedSpace A H) (cQ : ChartedSpace B (G ⧸ H)),
      letI := cH
      letI := cQ
      letI := rightMulAction H
      let π : G → G ⧸ H := QuotientGroup.mk
      IsManifold 𝓘(ℝ, A) ∞ H ∧ LieGroup 𝓘(ℝ, A) ∞ H ∧
      SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
      IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧ SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) π ∧
      SmoothPrincipalBundleValue (EB := B) (EP := E) (EH := A) H π ∧
      (letI : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
       let S : Set (G × G) := {z | π z.1 = π z.2}
       ∃ c : ChartedSpace (PairModel E B) S,
         IsSliceAtlas (E := E × E) (BaseCoordinates B) S c ∧
         letI := c
         IsManifold 𝓘(ℝ, PairModel E B) ∞ S ∧
         ∃ e : (G × H) ≃ₘ⟮𝓘(ℝ, E).prod 𝓘(ℝ, A), 𝓘(ℝ, PairModel E B)⟯ S,
           (∀ z : G × H, (e z).val = (z.1, z.1 * z.2.val)) ∧
           ∀ z : S, ((e.symm z).1, (e.symm z).2.val) =
             (z.val.1, z.val.1⁻¹ * z.val.2)) ∧
      SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) 𝓘(ℝ, B) ∧
      (∀ a : G, SmoothPrincipalBundleMapValue (EB := B) (EP := E) (EB' := B) (EP' := E)
        H π π (fun q : G ⧸ H => a • q) (fun g : G => a * g)) ∧
      SmoothActions.ProperRightActionValue H G

end Specs.GeoEleven.CosetPrincipal
