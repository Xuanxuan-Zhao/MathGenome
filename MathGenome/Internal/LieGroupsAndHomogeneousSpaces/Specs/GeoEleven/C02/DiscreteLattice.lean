import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Specs.GeoEleven.C02

/-- The discrete additive subgroup clause of C02.07, using the usual norm topology
on a finite-dimensional real vector space. -/
def DiscreteLattice : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : AddSubgroup E) [DiscreteTopology Γ],
    let W := Submodule.span ℝ (Γ : Set E)
    Module.finrank ℤ Γ.toIntSubmodule = Module.finrank ℝ W ∧
      ∃ b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W,
        Submodule.span ℤ (Set.range fun i => (b i : E)) = Γ.toIntSubmodule

end Specs.GeoEleven.C02
