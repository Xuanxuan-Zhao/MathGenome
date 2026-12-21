import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.Reconstruction

namespace Specs.GeoEleven.D02.MatchedSerreTriples

open Specs.LieAlgebrasAndRepresentations
open Reconstruction SerreRelations RootForm RootDecomposition

universe u v

/-- A bijection of the simple systems preserving the ordered Cartan entries
extends to a complex Lie algebra isomorphism matching the supplied normalized
root vectors and their coroots. -/
def matchedSerreTriplesType : Prop :=
  ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
      [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M],
    SolvableRadical.IsSemisimple_value ℂ L → SolvableRadical.IsSemisimple_value ℂ M →
    ∀ (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M),
      MaximalTori.IsMaximalToral_value H → MaximalTori.IsMaximalToral_value K →
    ∀ (p : Module.Dual ℂ H →ₗ[ℝ] ℝ) (q : Module.Dual ℂ K →ₗ[ℝ] ℝ),
      (∀ a ∈ rootSet_value H, p a ≠ 0) → (∀ a ∈ rootSet_value K, q a ≠ 0) →
    ∀ s : simple H p ≃ simple K q,
      (∀ i j, j.val (coroot_value H i.val) =
        (s j).val (coroot_value K (s i).val)) →
    ∀ (E F : simple H p → L) (E' F' : simple K q → M),
      NormalizedSimpleVectors H p E F → NormalizedSimpleVectors K q E' F' →
      ∃ g : L ≃ₗ⁅ℂ⁆ M, ∀ i,
        g (E i) = E' (s i) ∧ g (F i) = F' (s i) ∧
        g (coroot_value H i.val : L) = (coroot_value K (s i).val : M)

end Specs.GeoEleven.D02.MatchedSerreTriples
