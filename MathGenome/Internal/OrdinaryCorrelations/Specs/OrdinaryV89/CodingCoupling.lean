import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueLaws
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApKernels
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingCoupling.Specs
open Classical

open ApDisintegration.Specs (UniformDomain uniform Disintegrates)
open LocalUniformity.Compatible (haar residue valuation)

abbrev Valuation := WithTop ℤ

/-- The one-position law, including the value at zero in the p-adic integers. -/
noncomputable def valuationLaw (p : Nat.Primes) : Measure Valuation :=
  (haar p.val).map (valuation p.val)

def isHit (v : Valuation) : Bool := decide (1 ≤ v)

def DistinctResidues {r : ℕ} (p : Nat.Primes) (a : Fin r → ℤ) : Prop :=
  Function.Injective (fun i => (a i : ZMod p.val))

noncomputable def rowValuations {r : ℕ} (p : Nat.Primes) (a : Fin r → ℤ) (z : PrimeIntegers p) :
    Fin r → Valuation :=
  fun i => valuation p.val (z + (a i : PrimeIntegers p))

noncomputable def errorBound (r : ℕ) (p : Nat.Primes) : ℝ≥0∞ :=
  (r : ℝ≥0∞)^2 * ((p.val : ℝ≥0∞)⁻¹)^2

/-- A maximal coupling of countable laws by common atom masses and the
normalized product of their remainders. -/
def MaximalCoupling : Prop :=
  ∀ {A : Type*} [Countable A] (u v : PMF A),
    let common := fun a => min (u a) (v a)
    let residual := 1 - ∑' a, common a
    ∃ w : PMF (A × A),
      w.map Prod.fst = u ∧ w.map Prod.snd = v ∧
      (∀ a b, w (a, b) =
        (if a = b then common a else 0) +
          (if residual = 0 then 0 else
            (u a - common a) * (v b - common b) / residual)) ∧
      (∑' x : A × A, if x.1 ≠ x.2 then w x else 0) = residual

def HitProbability : Prop :=
  ∀ p : Nat.Primes,
    (valuationLaw p).map isHit {true} = (p.val : ℝ≥0∞)⁻¹

def AffineDistinct : Prop :=
  ∀ (p : Nat.Primes) (r : ℕ) (start step : ℤ), r ≤ p.val →
    (step : ZMod p.val) ≠ 0 →
    DistinctResidues p (fun i : Fin r => start + step * (i.val : ℤ))

/-- A fresh uniform, the original p-adic coordinate and the row offsets
produce the replacement valuations for one prime. -/
def PrimeSampling : Prop :=
  IsProbabilityMeasure uniform ∧
  ∀ (p : Nat.Primes) (r : ℕ),
    ∃ S : (Fin r → ℤ) × (PrimeIntegers p × UniformDomain) → (Fin r → Valuation),
      Measurable S ∧
      ∀ a, DistinctResidues p a →
        ((haar p.val).prod uniform).map (fun z => S (a, z)) =
          Measure.pi (fun _ : Fin r => valuationLaw p) ∧
        ((haar p.val).prod uniform) {z | S (a, z) ≠ rowValuations p a z.1} ≤
          errorBound r p

/-- The conditional input law is the Haar product on the selected primes.
The original sample is retained by projection, including any code defined
on it. The replacement law conditional on the background is the product over
primes and positions. The bound holds on every background event. -/
def ConditionalSampling : Prop :=
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X)
    (F : Finset Nat.Primes) (r : ℕ)
    (z : Ω → ((p : F) → PrimeIntegers p.val)) (a : X → (Fin r → ℤ)),
    Measurable B → Measurable z → Measurable a →
    Disintegrates μ B z
      (Kernel.const X (Measure.pi fun p : F => haar p.val.val)) →
    (∀ᵐ x ∂μ.map B, ∀ p : F, DistinctResidues p.val (a x)) →
    let U := Measure.pi (fun _ : F => uniform)
    let P := μ.prod U
    ∃ Y : Ω × (F → UniformDomain) → ((p : F) → Fin r → Valuation),
      Measurable Y ∧
      P.map Prod.fst = μ ∧
      Disintegrates P (B ∘ Prod.fst) Y
        (Kernel.const X (Measure.pi fun _p : F =>
          Measure.pi fun _ : Fin r => valuationLaw _p.val)) ∧
      ∀ E : Set X, MeasurableSet E →
        P {w | B w.1 ∈ E ∧
            ∃ p : F, Y w p ≠ rowValuations p.val (a (B w.1)) (z w.1 p)} ≤
          (μ.map B) E * ∑ p : F, errorBound r p.val

end OrdinaryV89.CodingCoupling.Specs
