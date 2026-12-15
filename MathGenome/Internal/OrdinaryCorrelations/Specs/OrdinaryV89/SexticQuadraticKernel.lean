import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.QuadraticLargeSieve
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZGamma

namespace OrdinaryV89.SexticQuadraticKernel.Spec

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec SieveNormSpec

/-- The reflected test estimate on arbitrary subfamilies of two dyadic ideal bands. -/
def estimate : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
    ValidExclusions moduli S →
    ∀ (I : CompactRatios) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M N T : ℝ), 1 ≤ M → 1 ≤ N → 0 < T →
          ∀ (V : Test I), SexticRows.Spec.testBoundValue V →
          ∀ (ms : Finset (Band S M)) (ns : Finset (Band S N))
            (r : Band S M → ℂ) (a : Band S N → ℂ),
            ‖∑ m ∈ ms, ∑ n ∈ ns,
              r m * a n * residueSymbolPower 6 m.val 3 (normalizedGenerator n.val) *
                ZGammaSpec.sharp V.val
                  (T * ((idealNorm n.val : ℝ) / N) / ((idealNorm m.val : ℝ) / M) ^ 2)‖ ≤
              C * (2 * M * N) ^ ε * Real.sqrt (M + N) *
                (1 + T)⁻¹ ^ (6 : ℕ) *
                Real.sqrt (∑ m ∈ ms, ‖r m‖ ^ 2) * Real.sqrt (∑ n ∈ ns, ‖a n‖ ^ 2)

end OrdinaryV89.SexticQuadraticKernel.Spec
