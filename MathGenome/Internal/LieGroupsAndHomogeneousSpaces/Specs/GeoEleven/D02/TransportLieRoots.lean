import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.RootForm

/-! Transport of the adjoint weights and Killing-normalized coroots used in D02.08. -/

namespace Specs.GeoEleven.D02.TransportLieRoots

open Specs.LieAlgebrasAndRepresentations
open MaximalTori (IsMaximalToral_value)
open SolvableRadical (IsSemisimple_value)
open RootDecomposition (rootSpace_value rootSet_value)
open RootForm (coroot_value)
open TraceCriterion (killingForm_value)

universe u v

section Complex

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
variable {M : Type v} [LieRing M] [LieAlgebra ℂ M]

/-- Transport a functional by pulling it back along the inverse Cartan isomorphism. -/
def transportWeight (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) : Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ K :=
  (e.ofSubalgebras H K h).symm.toLinearEquiv.dualMap

def transportWeight_type :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] {M : Type v} [LieRing M] [LieAlgebra ℂ M]
    (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M),
    H.map (e : L →ₗ⁅ℂ⁆ M) = K → (Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ K)

def rootSpace_map_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] {M : Type v} [LieRing M] [LieAlgebra ℂ M]
    (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) (α : Module.Dual ℂ H),
    (rootSpace_value H α).map e.toLinearEquiv.toLinearMap =
      rootSpace_value K (transportWeight e H K h α)

/-- The exact adjoint weight and coroot comparisons for a marked isomorphism. -/
structure TransportsRoots [FiniteDimensional ℂ L] [FiniteDimensional ℂ M]
    (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) : Prop where
  weightSpace : ∀ α : Module.Dual ℂ H,
    (rootSpace_value H α).map e.toLinearEquiv.toLinearMap =
      rootSpace_value K (transportWeight e H K h α)
  roots : ∃ F : rootSet_value H ≃ rootSet_value K,
    ∀ α : rootSet_value H, (F α).val = transportWeight e H K h α.val
  killing : ∀ x y : L,
    killingForm_value ℂ M (e x) (e y) = killingForm_value ℂ L x y
  coroot : ∀ α : Module.Dual ℂ H,
    (e.ofSubalgebras H K h) (coroot_value H α) = coroot_value K (transportWeight e H K h α)

def transportsRoots_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {M : Type v} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M],
    IsSemisimple_value ℂ L → IsSemisimple_value ℂ M →
    ∀ (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
      (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K),
      IsMaximalToral_value H → IsMaximalToral_value K → TransportsRoots e H K h

end Complex

open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.ComplexLieBaseChange (mapEquiv)

def transportsComplexifiedRoots_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M],
    IsSemisimple_value ℂ (space L) → IsSemisimple_value ℂ (space M) →
    ∀ (f : L ≃ₗ⁅ℝ⁆ M) (H : LieSubalgebra ℂ (space L)) (K : LieSubalgebra ℂ (space M))
      (h : H.map (mapEquiv f : space L →ₗ⁅ℂ⁆ space M) = K),
      IsMaximalToral_value H → IsMaximalToral_value K → TransportsRoots (mapEquiv f) H K h

end Specs.GeoEleven.D02.TransportLieRoots
