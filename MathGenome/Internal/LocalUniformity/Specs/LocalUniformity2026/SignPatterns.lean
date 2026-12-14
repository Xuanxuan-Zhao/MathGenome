import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loglaw

namespace LocalUniformity.SignPatternsSpec

/-- Every fixed sign word on the shifts (1,\ldots,J) has limiting probability
(2^{-J}) under the harmonic probability law on the closed logarithmic window.
The convergence is uniform in (X \ge \omega) as (\omega) tends to infinity. -/
def signPatternsStatement : Prop := by
  classical
  exact ∀ (J : ℕ), 0 < J → ∀ σ : Fin J → ℂ, (∀ j, σ j = 1 ∨ σ j = -1) →
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖LoglawSpec.harmonicExpectation x.1 x.2
        (fun n => if ∀ j, liouville (n + (j.val + 1)) = σ j then 1 else 0) -
        ((2 : ℂ) ^ J)⁻¹‖)

end LocalUniformity.SignPatternsSpec
