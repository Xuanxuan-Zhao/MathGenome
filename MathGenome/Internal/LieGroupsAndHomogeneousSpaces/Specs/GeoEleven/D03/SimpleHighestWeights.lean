import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient

/-! Lie algebra input to GEO-11, Result D03.07. -/

namespace Specs.GeoEleven.D03.SimpleHighestWeights

open LieAlgebrasAndRepresentations.RootDecomposition
open LieAlgebrasAndRepresentations.SolvableRadical (IsSemisimple_value)
open LieAlgebrasAndRepresentations.VermaModules (Direction Regular)
open LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient (IsDominant)

universe u v w

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

/-- The highest-weight equations, which also hold for the zero vector. -/
def HighestEquations (H : LieSubalgebra ℂ L) (φ : Direction H)
    {V : Type v} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (lam : Module.Dual ℂ H) (x : V) : Prop :=
  (∀ h : H, ⁅(h : L), x⁆ = lam h • x) ∧
  (∀ (α : Module.Dual ℂ H), 0 < φ α → ∀ z ∈ rootSpace_value H α, ⁅z, x⁆ = 0)

/-- The highest weight is unique among all weights admitting a nonzero solution
of the highest-weight equations. Its solution space is a complex line. -/
def simple_highest_weight_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L],
    IsSemisimple_value ℂ L → ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (φ : Direction H), Regular H φ →
    ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [FiniteDimensional ℂ V] [IsSimpleOrder (LieSubmodule ℂ L V)],
    ∃ (lam : Module.Dual ℂ H) (x : V), x ≠ 0 ∧ HighestEquations H φ lam x ∧
      IsDominant H φ lam ∧
      (∀ (mu : Module.Dual ℂ H) (y : V), y ≠ 0 → HighestEquations H φ mu y → mu = lam) ∧
      (∀ y : V, HighestEquations H φ lam y ↔ ∃ c : ℂ, y = c • x)

/-- Two finite-dimensional simple modules are isomorphic exactly when their
weights obtained from the highest-weight equations agree. -/
def simple_equiv_iff_highest_weight_eq_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L],
    IsSemisimple_value ℂ L → ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (φ : Direction H), Regular H φ →
    ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [FiniteDimensional ℂ V] [IsSimpleOrder (LieSubmodule ℂ L V)],
    ∀ (W : Type w) [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
      [FiniteDimensional ℂ W] [IsSimpleOrder (LieSubmodule ℂ L W)],
    ∀ (lam mu : Module.Dual ℂ H) (x : V) (y : W),
      x ≠ 0 → HighestEquations H φ lam x → y ≠ 0 → HighestEquations H φ mu y →
      (Nonempty (V ≃ₗ⁅ℂ,L⁆ W) ↔ lam = mu)

end Specs.GeoEleven.D03.SimpleHighestWeights
