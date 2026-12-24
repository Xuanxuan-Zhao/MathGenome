import Mathlib.Algebra.Module.ZLattice.Basic

namespace YeChenExp.Specs

/-- A full lattice in the time–displacement plane with injective displacement
has an integer basis bracketing the positive horizontal ray. -/
def latticeRayBasisType : Prop :=
  ∀ (L : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
    Function.Injective (fun v : L => v.val.2) →
    ∃ b : Module.Basis (Fin 2) ℤ L,
      0 < (b 0).val.1 ∧ 0 < (b 1).val.1 ∧
      0 < (b 0).val.2 ∧ (b 1).val.2 < 0

end YeChenExp.Specs
