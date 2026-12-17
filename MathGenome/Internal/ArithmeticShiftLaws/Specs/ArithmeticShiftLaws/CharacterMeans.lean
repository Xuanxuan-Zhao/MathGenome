import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.FiniteFourier

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.CharacterMeansSpec

open CoreSpec ShiftLimits.FiniteFourierSpec

noncomputable section

/-- The joint law uses the same uniform integer in each phase coordinate. -/
def oneSiteLaw {m : ℕ} (g : Fin m → Phase) (N : ℕ) (hN : 0 < N) :
    ProbabilityMeasure (Fin m → Circle) :=
  (uniformPrefix N hN).map (fun n i => g i n)

/-- The signed character of the residual row, evaluated as an arithmetic function. -/
def characterValue {m : ℕ} (g : Fin m → Phase) (u : Fin m → ℤ) (n : ℕ) : ℂ :=
  monomial u (fun i => g i n)

/-- Here natural division is the floor of the quotient of positive integers. -/
def divisorMean {m : ℕ} (g : Fin m → Phase) (u : Fin m → ℤ) (N : ℕ) : ℂ :=
  (∑ d ∈ Finset.Icc 1 N, dirichletConvolution moebius (characterValue g u) d * (N / d : ℕ)) /
    (N : ℂ)

abbrev oneSiteLawType := type_of% @oneSiteLaw
abbrev characterValueType := type_of% @characterValue
abbrev divisorMeanType := type_of% @divisorMean

def moment_eq_divisorMean : Prop :=
  ∀ {m : ℕ} (g : Fin m → Phase) (u : Fin m → ℤ) (N : ℕ) (hN : 0 < N),
    moment (oneSiteLaw g N hN) u = divisorMean g u N

/-- Each summand's convolution coefficient is computable from prime values alone. -/
def convolution_eq_primeProduct : Prop :=
  ∀ {m : ℕ} (g : Fin m → Phase) (u : Fin m → ℤ)
    (_hg : ∀ i, IsCompletelyMultiplicative (g i)) (d : ℕ) (_hd : 0 < d),
    dirichletConvolution moebius (characterValue g u) d =
      ∏ p ∈ d.primeFactors,
        ((characterValue g u p) ^ (d.factorization p) -
         (characterValue g u p) ^ (d.factorization p - 1))

/-- Along a common extraction, convergence to a joint law is equivalent to convergence
of all divisor means to its signed Fourier moments. -/
def weakConverges_iff_divisorMeans : Prop :=
  ∀ {m : ℕ} (g : ℕ → Fin m → Phase) (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (ν : ProbabilityMeasure (Fin m → Circle)),
    ShiftLimits.ProcessSpec.WeakConverges atTop (fun j => oneSiteLaw (g j) (N j) (hN.1 j)) ν ↔
      ∀ u : Fin m → ℤ, Tendsto (fun j => divisorMean (g j) u (N j)) atTop (𝓝 (moment ν u))

/-- The limits of the divisor means specify at most one joint probability, even
when the two laws are compared using different common extractions. -/
def law_eq_of_common_divisorLimits : Prop :=
  ∀ {m : ℕ} (g g' : ℕ → Fin m → Phase) (N N' : ℕ → ℕ)
    (hN : IsCutoffSequence N) (hN' : IsCutoffSequence N')
    (ν ν' : ProbabilityMeasure (Fin m → Circle)) (a : (Fin m → ℤ) → ℂ),
    ShiftLimits.ProcessSpec.WeakConverges atTop (fun j => oneSiteLaw (g j) (N j) (hN.1 j)) ν →
    ShiftLimits.ProcessSpec.WeakConverges atTop (fun j => oneSiteLaw (g' j) (N' j) (hN'.1 j)) ν' →
    (∀ u, Tendsto (fun j => divisorMean (g j) u (N j)) atTop (𝓝 (a u))) →
    (∀ u, Tendsto (fun j => divisorMean (g' j) u (N' j)) atTop (𝓝 (a u))) →
    ν = ν'

end

end ArithmeticShiftLaws.CharacterMeansSpec
