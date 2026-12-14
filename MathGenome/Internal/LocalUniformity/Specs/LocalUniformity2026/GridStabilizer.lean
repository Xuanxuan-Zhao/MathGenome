import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD

namespace LocalUniformity.GridStabilizerSpec

open GridDSpec NewtonGridSpec

universe u v

/-- The normalized logarithmic coefficients are bounded in the common
coordinate basis of the Appendix D model. -/
def stabilizerStatement : Prop :=
  ∀ k d : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C →
    ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (H B : ℝ) (I : ShortInterval) (m : ℕ) (K g : ℝ → N.G),
      ControlledModel X Λ b H → 2 ≤ B → 0 < m →
      (∀ i, NormalizedCoefficientBound k I.v I.length B
        (fun t => b.repr (N.log (K t)) i)) →
      X.IsAdapted g →
      (∀ z : ℤ, (m : ℝ) * z ∈ I.points →
        (g ((m : ℝ) * z))⁻¹ * K ((m : ℝ) * z) * g ((m : ℝ) * z) ∈ Λ) →
      (m : ℝ) * (H * B) ^ C ≤ I.length →
      (∃ a ∈ Λ ⊓ Subgroup.center N.G, ∀ t, K t = a) ∨
        GridObstruction X b g I ((H * B) ^ C) m

end LocalUniformity.GridStabilizerSpec
