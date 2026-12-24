import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOppData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtStrip

open Filter Set

noncomputable section

namespace YeChenII.RtBalanceSpec

open DiskSpec (UnitPhase)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient)
open RtOppDataSpec
open LimitSpec (FreeUltrafilter freeFilter)
open RtStripSpec (PeriodicOn mean)

/-- The balancing construction of §11.3. On the working rectangle the opposite
power has a periodic displacement with constant period mean. A vertical trim
gives exponential decay of its oscillation. After appending exact steps, every
prefix still acts in the same chart and the residual step has length in
`[a, 2a]`, with absolute error at most `2a^6`. -/
def balanceOppositeSteps_type : Prop :=
  ∀ {deg : ℕ} {hd : 2 ≤ deg} {f : Rat deg} {μ : SphereCoefficient univ}
    (F : FreeUltrafilter) {ν : UnitPhase} {I : ℕ → OppositeInitialData}
    {A : ℕ → OppositeChoice},
    OppositeInitialSequence hd f μ (freeFilter F) ν I →
    (∀ᶠ n in freeFilter F, IsOppositeChoice f (I n) (A n)) →
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ᶠ n in freeFilter F,
      let a := (A n).a
      let b := (A n).b
      let σ := (A n).sign
      let r := Real.sqrt a
      let W := oppositeRectangle (A n) (-(4 * b + 3 * r))
      let Wv := {z ∈ W | (A n).zMinus.im - 20 * r - (4 * b + 3 * r) + r ≤ z.im ∧
        z.im ≤ (A n).zPlus.im + 20 * r + (4 * b + 3 * r) - r}
      let Wstart := oppositeRectangle (A n) (-(b + r))
      let U := oppositeChartDomain (I n) (A n)
      let P := oppositeChart (I n) (A n)
      ∃ (B : ℂ → ℂ) (dB : ℂ) (nB : ℕ) (b₁ : ℝ),
        ChartPowerOn f (A n).oppositeTime U P W B ∧
        DifferentiableOn ℂ B W ∧
        PeriodicOn a W (fun z => B z - z) ∧
        (∀ z ∈ W, z + (a : ℂ) ∈ W → mean a (fun w => B w - w) z = dB) ∧
        ‖dB + (σ * b : ℝ)‖ ≤ (I n).η * b ∧
        (∀ z ∈ Wv, ‖B z - z - dB‖ ≤ K * b * Real.exp (-c / r)) ∧
        |dB.im| ≤ a ^ 6 ∧
        (nB : ℤ) = ⌊|dB.re| / a⌋ - 1 ∧
        b₁ = |dB.re| - nB * a ∧ a ≤ b₁ ∧ b₁ ≤ 2 * a ∧
        (∀ k : ℕ, k ≤ nB →
          ChartPowerOn f ((A n).oppositeTime + k * (A n).exactTime) U P Wstart
            (fun z => B z + (k * (σ * a) : ℝ)) ∧
          ∀ z ∈ Wstart, B z + (k * (σ * a) : ℝ) ∈ W ∧
            ‖B z + (k * (σ * a) : ℝ) - z‖ < 3 * b) ∧
        ∀ z ∈ Wstart, ‖B z + (nB * (σ * a) : ℝ) - z + (σ * b₁ : ℝ)‖ ≤ 2 * a ^ 6

end YeChenII.RtBalanceSpec
