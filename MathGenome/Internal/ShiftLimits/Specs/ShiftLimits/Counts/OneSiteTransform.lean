import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.ConditionalGaussian
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.CountTightness
import Mathlib.Data.Nat.Choose.Sum

open Filter MeasureTheory Matrix
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits.OneSiteTransformSpec

open MarksSpec

noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def gaussianFactor {d : ℕ} (v : MarkVector d) (cov : MarkCovariance d) : ℂ :=
  Complex.exp (-(↑(v ⬝ᵥ cov *ᵥ v) : ℂ) / 2)

def countAngle {r : ℕ} (B : Fin r → Finset ℕ) (θ : Fin r → ℝ) (n : ℕ) : ℝ :=
  ∑ a, θ a * (countVector B n a : ℝ)

def mixedFactorial {r : ℕ} (B : Fin r → Finset ℕ) (l : Fin r → ℕ) (n : ℕ) : ℂ :=
  ∏ a, ((primeCount (B a) n).descFactorial (l a) : ℂ)

def deletedMarkPhase {r d : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ)
    (b : ℕ → MarkVector d) (v : MarkVector d) (n : ℕ) : ℂ :=
  phase ⟪v, centeredMarkSum N
    (ConditionalGaussianSpec.deleteCountMarks (countBinsUnion B) b) n⟫

def mixedFactorialStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (counts : CountData N r) (data : MarkData N d)
    (l : Fin r → ℕ) (v : MarkVector d),
    Tendsto (fun j =>
      (∫ n, mixedFactorial (counts.bins j) l n *
        deletedMarkPhase (N j) (counts.bins j) (data.marks j) v n
          ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ)) -
      gaussianFactor v data.covariance *
        (∫ n, mixedFactorial (counts.bins j) l n
          ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ))) atTop (𝓝 0)

/-- In the total-degree binomial expansion, a term is indexed by a subset of
the count primes dividing the sample. Its weight is the product of the
corresponding bin parameters, one factor for each selected prime. -/
def degreeAbsoluteBoundStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r : ℕ} (counts : CountData N r)
    (C : ℝ) (_hC : ∀ j, reciprocalPrimeMass (countBinsUnion (counts.bins j)) ≤ C)
    (j k : ℕ) (s : ℕ → ℂ) (_hs : ∀ p, ‖s p‖ ≤ 2),
    (∫ n, ∑ S ∈ ((countBinsUnion (counts.bins j)).filter (· ∣ n)).powersetCard k,
      ∏ p ∈ S, ‖s p‖ ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ)) ≤
      (2 * C) ^ k / (k.factorial : ℝ)

/-- Factorization of the one-site characteristic function for the original marks. -/
def characteristicStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (counts : CountData N r) (data : MarkData N d)
    (θ : Fin r → ℝ) (v : MarkVector d),
    Tendsto (fun j =>
      (∫ n, phase (countAngle (counts.bins j) θ n +
        ⟪v, centeredMarkSum (N j) (data.marks j) n⟫)
          ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ)) -
      gaussianFactor v data.covariance *
        (∫ n, phase (countAngle (counts.bins j) θ n)
          ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ))) atTop (𝓝 0)

end

end ShiftLimits.OneSiteTransformSpec
