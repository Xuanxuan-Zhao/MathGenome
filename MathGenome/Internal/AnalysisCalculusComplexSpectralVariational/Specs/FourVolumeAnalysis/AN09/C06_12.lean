import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.TrotterKatoApproximation

open Filter Topology Set ExpandedFA ExpandedFA.Semigroups TrotterKatoSpec

namespace FourVolumeAnalysis.AN09.ApproximationSpec

/-- Strong approximation for the exact derivative generators. The inverse
existence clause ensures that the canonical resolvents are genuine inverses. -/
def trotterKatoFull : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (S : ℕ → C0Semigroup 𝕜 X) (T : C0Semigroup 𝕜 X) (M ω : ℝ),
    (∀ t, ‖T.operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) →
    (∀ n t, ‖(S n).operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) →
    (∀ r : ℝ, ω < r →
      Nonempty (Unbounded.ResolventInverse (C0SemigroupSpec.generatorValue T)
        (algebraMap ℝ 𝕜 r)) ∧
      ∀ n, Nonempty (Unbounded.ResolventInverse (C0SemigroupSpec.generatorValue (S n))
        (algebraMap ℝ 𝕜 r))) ∧
    ((∃ r : ℝ, ω < r ∧ StrongResolventConvergence S T r) ↔
      ∀ r : ℝ, ω < r → StrongResolventConvergence S T r) ∧
    ((∀ r : ℝ, ω < r → StrongResolventConvergence S T r) ↔
      ∀ (x : X) (b : ℝ), 0 ≤ b →
        Tendsto (fun n => sSup ((fun t : ℝ =>
          ‖(S n).operators t.toNNReal x - T.operators t.toNNReal x‖) '' Icc 0 b))
          atTop (𝓝 0))

end FourVolumeAnalysis.AN09.ApproximationSpec
