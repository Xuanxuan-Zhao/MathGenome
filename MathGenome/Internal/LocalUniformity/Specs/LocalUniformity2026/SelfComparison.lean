import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Coef

namespace LocalUniformity.SelfComparisonSpec

universe u v

/-- A comparison at distinct positive integral dilations gives a bounded
left polynomial and a right polynomial sampled on a controlled integer grid. -/
def statement : Prop :=
  ∀ k d : ℕ, ∃ C D : ℕ, ∀ {N : NilpotentLieGroup.{u,v}}
    (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (A U H : ℝ)
    (a b m₀ : ℕ) (g E R : ℝ → N.G),
    GridDSpec.ControlledModel X Λ basis A →
    2 ≤ U → A ≤ U → U ^ C ≤ H →
    0 < a → 0 < b → a ≠ b → (a : ℝ) ≤ U → (b : ℝ) ≤ U →
    0 < m₀ → (m₀ : ℝ) ≤ U →
    X.IsAdapted g → X.IsAdapted E → CoefSpec.height k basis H E ≤ U →
    X.OnGrid (m₀ : ℝ) Λ R →
    (∀ t : ℝ, g ((a : ℝ) * t) = E t * g ((b : ℝ) * t) * R t) →
    ∃ (T ρ : ℝ → N.G) (m : ℕ),
      X.IsAdapted T ∧ CoefSpec.height k basis H T ≤ U ^ D ∧
      0 < m ∧ (m : ℝ) ≤ U ^ D ∧ X.OnGrid (m : ℝ) Λ ρ ∧
      ∀ t : ℝ, g t = T t * ρ t

end LocalUniformity.SelfComparisonSpec
