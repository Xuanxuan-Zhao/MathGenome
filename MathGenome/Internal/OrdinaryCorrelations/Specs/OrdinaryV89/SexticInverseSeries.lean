import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdeals
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeries
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.PowerSeries.Exp

/-! The exclusions and the series `U` and `C` in Appendix B, paper.tex 6054–6057
and 6077–6088. -/

namespace OrdinaryV89.SexticInverseSeriesSpec

open LocalUniformity.Eisenstein

noncomputable section

def excludedPrimesType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → Finset ℕ

/-- The rational primes dividing six times the conductor. -/
def excludedPrimes : excludedPrimesType :=
  fun ψ => (6 * ψ.conductor).primeFactors

def excludedIdealsType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → Set (Ideal Integer)

/-- The prime ideals lying over the excluded rational primes. -/
def excludedIdeals : excludedIdealsType :=
  fun ψ => SexticIdeals.Spec.coefficientExclusionsValue ψ.conductor

def mobiusCoefficientType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℕ → ℂ

/-- The coefficient `u_k`, summed over the nonzero squarefree ideals avoiding
all the excluded prime ideals. -/
def mobiusCoefficient : mobiusCoefficientType :=
  fun ψ v k =>
    (∑' I : {I : NonzeroIdeal // SexticIdeals.Spec.starValue (excludedIdeals ψ) I},
      let n := idealNorm I.val
      (idealMobius I.val : ℂ) * characterSequence ψ n *
        LocalUniformity.archimedeanTwist v n * (Real.log (n : ℝ) : ℂ) ^ k / (n : ℂ) ^ 2) /
      (k.factorial : ℂ)

def mobiusSeriesType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → PowerSeries ℂ

/-- The series `U(z)`. -/
def mobiusSeries : mobiusSeriesType :=
  fun ψ v => PowerSeries.mk (mobiusCoefficient ψ v)

def eulerFactorType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℕ → PowerSeries ℂ

/-- The factor `1 - η(p) p^(-2+iv) exp(z log p)`. -/
def eulerFactor : eulerFactorType :=
  fun η v p =>
    1 - PowerSeries.C (characterSequence η p * LocalUniformity.archimedeanTwist v p /
      (p : ℂ) ^ 2) * PowerSeries.rescale (Real.log (p : ℝ) : ℂ) (PowerSeries.exp ℂ)

def correctionSeriesType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → PowerSeries ℂ

/-- The series `C(z)`. Use the product character at the common level so its
values include the zeros of both characters. The factors retain both positions. -/
def correctionSeries : correctionSeriesType :=
  fun {q} _ ψ v =>
    letI : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
    let η := ψ.mul epsilonThree
    SexticSeriesSpec.characterSeries η v *
      ∏ p ∈ excludedPrimes ψ, eulerFactor ψ v p * eulerFactor η v p

end

end OrdinaryV89.SexticInverseSeriesSpec
