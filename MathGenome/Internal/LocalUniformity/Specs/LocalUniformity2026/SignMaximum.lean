import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace LocalUniformity.SignMaximumSpec

/-- A Boolean coordinate encodes a sign in the uniform product of two-point spaces. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Lemma 17.2, with (N) equal to the cardinality of the vector set. -/
def signMaximumStatement : Prop :=
  ∀ (J : ℕ), 0 < J →
    ∀ (V : Finset (Fin J → ℂ)) (hV : V.Nonempty),
      (∀ v ∈ V, ∀ j, ‖v j‖ ≤ 1) →
      finiteAverage (Finset.univ : Finset (Fin J → Bool))
        (fun σ => V.sup' hV (fun v =>
          ‖(∑ j : Fin J, (sign (σ j) : ℂ) * v j) / (J : ℂ)‖)) ≤
        2 * Real.sqrt (2 * Real.log (4 * (V.card : ℝ)) / (J : ℝ))

end LocalUniformity.SignMaximumSpec
