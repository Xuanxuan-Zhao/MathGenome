import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticReflectedBlocks
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticQuadraticKernel

namespace OrdinaryV89.SexticDualTail.Spec

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec SieveNormSpec ZMaskSpec

noncomputable section

/-- The reflected block at a fixed unit, ramification exponent, cube ideal,
and excluded factor. Row phases may already be included in the row coefficients. -/
def blockEstimate : Prop :=
  ∀ {moduli S} (D₀ : ResidueData moduli S),
    ∀ (I : CompactRatios) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M N Y κ K F J : ℝ), 1 ≤ M → 1 ≤ N → 0 < Y → 0 < κ →
          κ ≤ K * F ^ 2 * J → 1 ≤ F → 1 ≤ J →
          ∀ (V : Test I), SexticRows.Spec.testBoundValue V →
          ∀ (u' : Integerˣ) (l : ℕ) (j e : NonzeroIdeal)
            (ms : Finset (Band S M)) (ns : Finset (Band S N))
            (r : Band S M → ℂ) (a : Band S N → ℂ),
            (∀ n ∈ ns, ‖a n‖ ≤
              Real.sqrt (F * Real.sqrt J) * 3 ^ (-(l : ℝ) / 3) /
                (Real.sqrt (idealNorm n.val : ℝ) * idealNorm j)) →
            let Z₀ := K * M ^ 2 * F ^ 2 * J / Y
            ‖∑ m ∈ ms, ∑ n ∈ ns,
              r m * a n * quadraticSymbol m.val
                ((u' : Integer) * ramifiedInteger ^ l *
                  (normalizedGenerator e * normalizedGenerator n.val) *
                  normalizedGenerator j ^ 3) *
                ZGammaSpec.sharp V.val
                  ((3 : ℝ) ^ l * idealNorm n.val * (idealNorm j : ℝ) ^ 3 * Y /
                    (κ * (idealNorm m.val : ℝ) ^ 2))‖ ≤
              C * (2 * M * N) ^ ε * Real.sqrt (F * Real.sqrt J) *
                (3 : ℝ) ^ (-(l : ℝ) / 3) / (idealNorm j : ℝ) *
                Real.sqrt (M + N) *
                (1 + (3 : ℝ) ^ l * N * (idealNorm j : ℝ) ^ 3 / Z₀)⁻¹ ^ (6 : ℕ) *
                Real.sqrt (∑ m ∈ ms, ‖r m‖ ^ 2)

/-- The rows with fixed unit, powerful part and exceptional squarefree part. -/
abbrev FixedRows {S : Set (Ideal Integer)} (f : NonzeroIdeal) (u : Integerˣ)
    (t d : NonzeroIdeal) (H : ℝ) :=
  {k : SexticRows.Spec.rowIndexValue H // ∃ m : NonzeroIdeal,
    SexticPowerfulRows.Spec.RowSplit S f
      (elementIdeal k.val.val k.val.property) k.val.val (u,t,d,m)}

/-- The completed reflected row pairing on one fixed group, with the original
small cube-factor range. Its estimate includes the entire dual expansion. -/
def totalEstimate : Prop :=
  ∀ {moduli S} (D₀ : ResidueData moduli S) (ξ : ResidueCharacter D₀)
    (ratios I : CompactRatios) (hUpper ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
    ∀ (f : SquarefreeGoodIdeal S) (D R F H : ℝ),
      SexticRows.Spec.rangeValue ratios hUpper f D R F H →
      R < D ^ (1 / 100 : ℝ) → F < D ^ (1 / 100 : ℝ) →
      ∀ (b : GoodIdeal S), (idealNorm b.val : ℝ) ≤ D ^ (1 / 50 : ℝ) →
      ∀ (u : Integerˣ) (t d : NonzeroIdeal) (J : ℝ), 1 ≤ J →
        t ∈ SexticPowerfulRows.Spec.powerfulBand J →
        ∀ (V : Test I), SexticRows.Spec.testBoundValue V →
        ∀ (Y : PositiveScale), Y.val = SexticRows.Spec.xValue D R F / (idealNorm b.val : ℝ) ^ 3 →
        ∀ c : FixedRows (S := S) f.val.val u t d H → ℂ,
        ‖∑' k, c k * SexticRows.Spec.tValue D₀ ξ k.val.val f.val V Y‖ ^ 2 ≤
          C * D ^ ε * (F * Real.sqrt J) * (H / J + H ^ 2 * F ^ 2 / (J * Y.val)) *
            ∑' k, ‖c k‖ ^ 2

end
end OrdinaryV89.SexticDualTail.Spec
