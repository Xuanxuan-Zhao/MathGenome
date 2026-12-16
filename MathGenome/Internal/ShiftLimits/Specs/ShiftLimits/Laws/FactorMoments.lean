import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory

namespace ShiftLimits.FactorMomentsSpec

open ProcessSpec MomentsSpec StructureSpec

universe u

/-- The two path projections have the prescribed laws and are independent.
The noise projection has mutually independent coordinates with the same one-site law. -/
def productRealizationLawsStatement : Prop :=
  ∀ (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
    let μ : Measure (Path Circle × Path Circle) := productRealization Y ν
    HasLaw Prod.fst (Y : Measure (Path Circle)) μ ∧
      HasLaw Prod.snd (iid ν : Measure (Path Circle)) μ ∧
      IndepFun Prod.fst Prod.snd μ ∧
      iIndepFun (fun i (p : Path Circle × Path Circle) => p.2 i) μ ∧
      ∀ i : ℤ, HasLaw (fun p : Path Circle × Path Circle => p.2 i) (ν : Measure Circle) μ

/-- Integrating over an iid path factors the moment over the distinct sites. -/
def processMomentIidStatement : Prop :=
  ∀ (ν : ProbabilityMeasure Circle) (H : Finset ℤ) (a : ℤ → ℤ),
    processMoment (iid ν) H a = ∏ i ∈ H, fourierMoment ν (a i)

/-- The mixed moment formula on the canonical product realization. -/
def processMomentRepresentedLawStatement : Prop :=
  ∀ (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle) (H : Finset ℤ) (a : ℤ → ℤ),
    processMoment (representedLaw Y ν) H a =
      processMoment Y H a * ∏ i ∈ H, fourierMoment ν (a i)

/-- The product realization determines the law of the product on any probability space. -/
def noiseProductLawStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y ξ : Ω → Path Circle} {backgroundLaw : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    HasLaw (fun ω => (Y ω, ξ ω)) (productRealization backgroundLaw ν : Measure _) μ →
    (X =ᵐ[μ] fun ω i => Y ω i * ξ ω i) →
    HasLaw X (representedLaw backgroundLaw ν : Measure _) μ

/-- Reading a correlation on an arbitrary realization of the independent product. -/
def integralCircleMonomialNoiseProductStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y ξ : Ω → Path Circle} {backgroundLaw : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    HasLaw (fun ω => (Y ω, ξ ω)) (productRealization backgroundLaw ν : Measure _) μ →
    (X =ᵐ[μ] fun ω i => Y ω i * ξ ω i) →
    ∀ (H : Finset ℤ) (a : ℤ → ℤ),
      (∫ ω, circleMonomial H a (X ω) ∂μ) =
        (∫ ω, circleMonomial H a (Y ω) ∂μ) * ∏ i ∈ H, fourierMoment ν (a i)

/-- A vanishing Fourier coefficient at any of the indicated sites kills the moment. -/
def processMomentEqZeroOfFourierMomentEqZeroStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle} {H : Finset ℤ} {a : ℤ → ℤ}
    {i : ℤ}, X = representedLaw Y ν → i ∈ H → fourierMoment ν (a i) = 0 →
    processMoment X H a = 0

/-- An equal process law has the same representation with the same background and noise. -/
def isNoiseRepresentationOfEqStatement : Prop :=
  ∀ {X X' Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν → X' = X → IsNoiseRepresentation X' Y ν

end ShiftLimits.FactorMomentsSpec
