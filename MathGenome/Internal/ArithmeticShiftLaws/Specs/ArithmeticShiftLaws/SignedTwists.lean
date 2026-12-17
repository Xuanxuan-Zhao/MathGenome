import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReduction
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterPhase

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.SignedTwistsSpec

noncomputable section

open CoreSpec CountRowsSpec ScaleReadingsSpec

/-- The additive band count, with all repetitions included. -/
def bandMultiplicity (θ : ℝ) (N n : ℕ) : ℕ :=
  ∑ p ∈ poissonPrimeBand θ N, primeExponent p n

/-- The extra completely multiplicative exponential in the signed Fourier test. -/
def countTwist (θ : ℝ) (N : ℕ) (v w : ℝ) : Phase :=
  fun n => Circle.exp (v * (CountingFunctionsSpec.bigOmega n : ℝ) /
    Real.sqrt (countPrimeReciprocalSum N) + w * bandMultiplicity θ N n)

def signedCountTwist (θ : ℝ) (N : ℕ) (e : Bool) (v w : ℝ) : Phase :=
  fun n => liouvillePhase n ^ e.toNat * countTwist θ N v w n

/-- Integer site on the common denominator grid. -/
def gridSite (q : ℕ) (s : ℚ) : ℤ :=
  ((q / s.den : ℕ) : ℤ) * s.num

def signedCountTest (θ : ℝ) (N : ℕ) (e : Bool) (v w : ℝ) (n : ℕ) : Circle :=
  liouvillePhase n ^ e.toNat *
    Circle.exp (v * centeredOmega N n + w * poissonPrimeCount θ N n)

/-- The phase from Gaussian centering and division by the fixed site multiplier. -/
def gridPhase (q : ℕ) (s : ℚ) (N : ℕ) (e : Bool) (v : ℝ) : Circle :=
  (liouvillePhase (q / s.den) ^ e.toNat)⁻¹ *
    Circle.exp (-(v * ((countPrimeReciprocalSum N) +
        CountingFunctionsSpec.bigOmega (q / s.den))) / Real.sqrt (countPrimeReciprocalSum N))

def CommonGrid (q : ℕ) (S : Finset ℚ) : Prop :=
  0 < q ∧ ∀ s ∈ S, s.den ∣ q

def commonGridExistsStatement : Prop :=
  ∀ S : Finset ℚ, ∃ q : ℕ, CommonGrid q S

def gridGeometryStatement : Prop :=
  ∀ (q : ℕ) (S : Finset ℚ), CommonGrid q S →
    Set.InjOn (gridSite q) (↑S : Set ℚ) ∧
      ∀ s ∈ S, ∀ n : ℕ,
        (q : ℤ) * n + gridSite q s = ((q / s.den : ℕ) : ℤ) * primitiveArgument s n

/-- Exact transport of a class and an interval under sampling on the zero class. -/
def gridTestsStatement : Prop :=
  ∀ (q d N : ℕ) (r : ℕ) (a b : ℝ), 0 < q → 0 < d → 0 < N →
    ∀ f : ℕ → ℂ,
      prefixAverage N
        (fun n => if n % d = r % d ∧ (n : ℝ) / N ∈ Set.Ioc a b then f (q * n) else 0) =
      (q : ℂ) * prefixAverage (q * N) (fun j =>
        if j % (q * d) = q * (r % d) ∧ (j : ℝ) / (q * N : ℕ) ∈ Set.Ioc a b
        then f j else 0)

def countTwistsMultiplicativeStatement : Prop :=
  ∀ (θ : ℝ) (N : ℕ) (e : Bool) (v w : ℝ),
    IsCompletelyMultiplicative (countTwist θ N v w) ∧
    IsCompletelyMultiplicative (signedCountTwist θ N e v w)

def fixedMultiplierCountsStatement : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ n : ℕ, 0 < n → ∀ e : Bool,
      liouvillePhase (m * n) ^ e.toNat =
          liouvillePhase m ^ e.toNat * liouvillePhase n ^ e.toNat ∧
      CountingFunctionsSpec.omega n ≤ CountingFunctionsSpec.omega (m * n) ∧
      CountingFunctionsSpec.omega (m * n) ≤
        CountingFunctionsSpec.omega n + CountingFunctionsSpec.omega m) ∧
    ∀ θ : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      0 < n → bandMultiplicity θ N (m * n) = bandMultiplicity θ N n ∧
        poissonPrimeCount θ N (m * n) = poissonPrimeCount θ N n

def excessMeanBoundStatement : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, ∀ N : ℕ,
    (∑ n ∈ Finset.Icc 1 (A * N), ((CountingFunctionsSpec.bigOmega n -
      CountingFunctionsSpec.omega n : ℕ) : ℝ)) / (N : ℝ) ≤ C

def repeatedBandPrime (θ : ℝ) (N n : ℕ) : Prop :=
  0 < n ∧ ∃ p ∈ poissonPrimeBand θ N, p ^ 2 ∣ n

open Classical in
def repeatedBandRareStatement : Prop :=
  ∀ (θ : ℝ) (A : ℕ), Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.Icc 1 (A * N), if repeatedBandPrime θ N n then (1 : ℝ) else 0) /
      (N : ℝ)) atTop (𝓝 0)

def signedFourierReductionStatement : Prop :=
  ∀ (θ : ℝ), 0 < θ → ∀ (S : Finset ℚ) (q : ℕ), CommonGrid q S →
    ∀ (e : ℚ → Bool) (v w : ℚ → ℝ),
      Tendsto (fun N : ℕ => prefixAverage N (fun n =>
        ‖((∏ s ∈ S, signedCountTest θ N (e s) (v s) (w s)
                (primitiveArgument s n).toNat : Circle) : ℂ) -
           ((∏ s ∈ S, gridPhase q s N (e s) (v s) *
              signedCountTwist θ N (e s) (v s) (w s)
                ((q : ℤ) * n + gridSite q s).toNat : Circle) : ℂ)‖))
        atTop (𝓝 0)

def countPrimeReciprocalRatioStatement : Prop :=
  ∀ q : ℕ, 0 < q →
    Tendsto (fun N : ℕ => countPrimeReciprocalSum (q * N) / countPrimeReciprocalSum N)
      atTop (𝓝 1)

def countTwistDistanceStatement : Prop :=
  ∀ (θ : ℝ), 0 < θ → ∀ (q : ℕ), 0 < q → ∀ v w : ℝ,
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      CharacterPhaseSpec.primeDistance (q * N) (countTwist θ N v w) (fun _ => 1) ≤
        v ^ 2 * countPrimeReciprocalSum (q * N) / countPrimeReciprocalSum N + 4 * θ + err N

abbrev bandMultiplicityType := type_of% @bandMultiplicity
abbrev countTwistType := type_of% @countTwist
abbrev signedCountTwistType := type_of% @signedCountTwist
abbrev gridSiteType := type_of% @gridSite
abbrev signedCountTestType := type_of% @signedCountTest
abbrev gridPhaseType := type_of% @gridPhase
abbrev CommonGridType := type_of% @CommonGrid
abbrev repeatedBandPrimeType := type_of% @repeatedBandPrime

end

end ArithmeticShiftLaws.SignedTwistsSpec
