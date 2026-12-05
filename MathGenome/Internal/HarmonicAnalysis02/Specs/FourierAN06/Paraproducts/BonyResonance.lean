import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZLp
import Mathlib.Basic.ENNReal.Holder

/-! The neighboring-scale term of AN06-C06-11. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.Paraproducts

open Specs.AN06.Fourier
open Specs.AN06.FunctionSpaces
open P102.U2.CZLpData (Exponent)

noncomputable section

/-- Both dyadic indices are nonnegative and their absolute difference is less than four. -/
def ResonantPair := {jk : ℕ × ℕ // jk.1 < jk.2 + 4 ∧ jk.2 < jk.1 + 4}

def resonantTerm {d : ℕ} (χ : DyadicCutoff d) (u v : Tempered.Distribution d)
    (jk : ResonantPair) (x : Euclidean d) : ℂ :=
  dyadicPieceFun χ jk.1.1 u x * dyadicPieceFun χ jk.1.2 v x

/-- Absolute domination holds almost everywhere and the series converges over finite
subsets of all neighboring pairs. The limit is represented by the pointwise sum. -/
def bonyResonanceType : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (χ : DyadicCutoff d) (p₁ p₂ r : Exponent),
    p₁.val⁻¹ + p₂.val⁻¹ = r.val⁻¹ →
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (f : Lp ℂ p₁.val (volume : Measure (Euclidean d)))
        (g : Lp ℂ p₂.val (volume : Measure (Euclidean d))),
        let u := Tempered.regularLp f
        let v := Tempered.regularLp g
        let a := resonantTerm χ u v
        (∀ᵐ x ∂(volume : Measure (Euclidean d)),
          Summable (fun jk => ‖a jk x‖) ∧
          (∑' jk, ‖a jk x‖ₑ) ≤
            7 * triebelLizorkinSquare χ 0 u x * triebelLizorkinSquare χ 0 v x) ∧
        ∃ (terms : ResonantPair → Lp ℂ r.val (volume : Measure (Euclidean d)))
          (limit : Lp ℂ r.val (volume : Measure (Euclidean d))),
          (∀ jk, (terms jk : Euclidean d → ℂ) =ᵐ[volume] a jk) ∧
          HasSum terms limit ∧
          (limit : Euclidean d → ℂ) =ᵐ[volume] (fun x => ∑' jk, a jk x) ∧
          ‖limit‖ₑ ≤ (C : ℝ≥0∞) * ‖f‖ₑ * ‖g‖ₑ

end

end Specs.AN06.Paraproducts
