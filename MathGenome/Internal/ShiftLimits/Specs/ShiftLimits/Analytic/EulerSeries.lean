import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEulerLog
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPeriodic
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealInverse
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticTrivial
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticTruncation

namespace ShiftLimits.Analytic.EulerSeries.Spec

open OrdinaryV89 LocalUniformity.Eisenstein
open SexticSeriesSpec (characterSeries coeffNorm HasFiniteCoeffNorm)
open SexticInverseSeriesSpec (correctionSeries excludedPrimes mobiusSeries)
open scoped BigOperators

noncomputable section

def CoefficientEstimate : Prop := SexticPeriodicSpec.PeriodicCoefficientEstimate

def DiskIdentity : Prop := SexticEulerLogSpec.diskIdentityStatement

def CenterBound : Prop :=
  ∀ {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) (v : ℝ),
    SexticEulerLogSpec.characterSeriesValue η v 0 ≠ 0 ∧
      ‖(SexticEulerLogSpec.characterSeriesValue η v 0)⁻¹‖ ≤ (riemannZeta 2).re

def CharacterAbsoluteConvergence : Prop :=
  ∀ {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ), ‖z‖ < 1 →
    Summable (fun i : ℕ × ℕ =>
      let l := i.1 + 1
      let k := i.2
      ‖η (l : ZMod q) * LocalUniformity.archimedeanTwist v l *
        (Real.log (l : ℝ) : ℂ) ^ k / (l : ℂ) ^ 2 / (k.factorial : ℂ) * z ^ k‖)

def PrimePowerAbsoluteConvergence : Prop :=
  SexticAbsoluteSpec.summablePrimePowersStatement ∧ SexticAbsoluteSpec.jointSummableStatement

def FormalCoefficients : Prop := SexticEulerLogSpec.formalCoefficientsStatement

def VonMangoldtSeries : Prop := SexticAbsoluteSpec.vonMangoldtSeriesStatement

def PrincipalMajorant : Prop :=
  (∀ m : ℕ, 1 ≤ m →
    sexticCoefficient (1 : DirichletCharacter ℂ 1) 0 m =
      ((sexticCoefficient (1 : DirichletCharacter ℂ 1) 0 m).re : ℂ)) ∧
  SexticTrivialSpec.normLePrincipalStatement ∧ SexticTrivialSpec.principalBoundStatement

/-- Equality of the product character's values at its common positive level. -/
def TwistValues : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (n : ℕ),
    (ψ.mul epsilonThree) (n : ZMod (q.lcm 3)) = ψ (n : ZMod q) * epsilonThree (n : ZMod 3)

/-- Both weighted absolute coefficient sums are finite and bounded uniformly. -/
def NonexceptionalNorm : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    letI : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
    let A := characterSeries ψ v
    let B := characterSeries (ψ.mul epsilonThree) v
    HasFiniteCoeffNorm (3 / 2) A ∧ HasFiniteCoeffNorm (3 / 2) B ∧
      coeffNorm (3 / 2) A + coeffNorm (3 / 2) B ≤ K * sexticHeight ψ v

def CorrectionNorm : Prop := SexticTruncationSpec.correctionNormStatement

def MobiusAbsoluteConvergence : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v r : ℝ), 0 < r → r < 1 →
    let StarIdeals :=
      {I : NonzeroIdeal // SexticIdeals.Spec.starValue (SexticInverseSeriesSpec.excludedIdeals ψ) I}
    Summable (fun i : StarIdeals × ℕ =>
      let n := idealNorm i.1.val
      let k := i.2
      ‖(idealMobius i.1.val : ℂ) * characterSequence ψ n *
        LocalUniformity.archimedeanTwist v n * (Real.log (n : ℝ) : ℂ) ^ k /
        (n : ℂ) ^ 2 / (k.factorial : ℂ)‖ * r ^ k)

def MobiusBound : Prop := SexticIdealInverseSpec.uniformCoefficientBound

def FormalInverse : Prop := SexticIdealInverseSpec.inverseIdentity

def seriesValue (A : PowerSeries ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, PowerSeries.coeff k A * z ^ k

def AbsolutelyConvergentAt (A : PowerSeries ℂ) (z : ℂ) : Prop :=
  Summable (fun k : ℕ => ‖PowerSeries.coeff k A * z ^ k‖)

def DiskInverse : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ), ‖z‖ < 1 →
    let A := characterSeries ψ v
    let C := correctionSeries ψ v
    let U := mobiusSeries ψ v
    AbsolutelyConvergentAt A z ∧ AbsolutelyConvergentAt C z ∧
      AbsolutelyConvergentAt U z ∧ seriesValue A z * seriesValue C z * seriesValue U z = 1

/-- The finite correction retains one factor for each of the two character positions. -/
def CorrectionValue : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ), ‖z‖ < 1 →
    letI : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
    let η := ψ.mul epsilonThree
    let s : ℂ := 2 - (v : ℂ) * Complex.I - z
    seriesValue (correctionSeries ψ v) z =
      seriesValue (characterSeries η v) z *
        ∏ p ∈ excludedPrimes ψ, (1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s)) *
          (1 - η (p : ZMod (q.lcm 3)) * (p : ℂ) ^ (-s))

end

end ShiftLimits.Analytic.EulerSeries.Spec
