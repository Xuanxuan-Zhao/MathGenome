import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

namespace Specs.YeChenExp.JuliaPlane

/-- For a nonzero exponential parameter, if every periodic point is repelling,
the Julia set is the whole dynamical plane. -/
def julia_eq_univ_of_all_periodic_repelling_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 →
    (∀ (n : ℕ) (p : ℂ), Exp.PeriodicPoint c n p → Exp.Repelling c n p) →
    Julia.J c = Set.univ

end Specs.YeChenExp.JuliaPlane
