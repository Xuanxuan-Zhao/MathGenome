import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing

namespace Specs.YeChenExp.LocalEquivalence

/-- A Julia invariant line field exists exactly at the interior points
of the nonhyperbolic locus in the punctured parameter plane. -/
def invariant_line_field_iff_interior_nonhyperbolic_type : Prop :=
  ∀ c : Exp.Parameter,
    (∃ μ : ℂ → ℂ, Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ) ↔
      c ∈ interior {d : Exp.Parameter | ¬ Exp.Hyperbolic d}

/-- At every such interior point the Julia set is the plane, every
periodic point is repelling, and there is a Julia invariant line field. -/
def standing_of_interior_nonhyperbolic_type : Prop :=
  ∀ c : Exp.Parameter, c ∈ interior {d : Exp.Parameter | ¬ Exp.Hyperbolic d} →
    ∃ μ : ℂ → ℂ, Standing.Standing_value (c : ℂ) μ

/-- Absence of Julia invariant line fields throughout the family is
equivalent to density of the hyperbolic locus in the punctured plane. -/
def no_invariant_line_fields_iff_dense_hyperbolic_type : Prop :=
  (∀ (c : Exp.Parameter) (μ : ℂ → ℂ),
    ¬ Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ) ↔
      Dense {c : Exp.Parameter | Exp.Hyperbolic c}

end Specs.YeChenExp.LocalEquivalence
