import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loglaw

namespace LocalUniformity.CommonSlopeSpec

/-- Proposition 16.1, with the positive number of shifts indexed by `Fin (k + 1)`. -/
def commonSlopeStatement : Prop :=
  ∀ (k A : ℕ) (B : Fin (k + 1) → ℕ), 0 < A → (∀ i, 0 < B i) →
    Function.Injective B →
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖LoglawSpec.harmonicExpectation x.1 x.2
        (fun n => ∏ i, liouville (A * n + B i))‖)

end LocalUniformity.CommonSlopeSpec
