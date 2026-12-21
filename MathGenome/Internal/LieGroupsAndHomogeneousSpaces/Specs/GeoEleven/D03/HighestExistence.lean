import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.RootForm
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.SerreRelations

namespace Specs.GeoEleven.D03.HighestExistence

open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (positive simple)

universe u

/-- The complex Lie algebra existence theorem used in the converse of D03.07.
The sign of the regular functional specifies the positive root system. -/
def exists_simple_highest_weight_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L],
    LieAlgebra.radical ℂ L = ⊥ →
    ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (φ : Module.Dual ℂ H →ₗ[ℝ] ℝ),
      (∀ α ∈ rootSet_value H, φ α ≠ 0) →
      ∀ (lam : Module.Dual ℂ H),
        (∀ i : simple H φ, ∃ n : ℕ, lam (coroot_value H i.val) = (n : ℂ)) →
        ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
          (_ : LieRingModule L V) (_ : LieModule ℂ L V),
          FiniteDimensional ℂ V ∧ IsSimpleOrder (LieSubmodule ℂ L V) ∧
            ∃ v : V, v ≠ 0 ∧ (∀ h : H, ⁅(h : L), v⁆ = lam h • v) ∧
              (∀ α ∈ positive H φ, ∀ x ∈ rootSpace_value H α, ⁅x, v⁆ = 0)

end Specs.GeoEleven.D03.HighestExistence
