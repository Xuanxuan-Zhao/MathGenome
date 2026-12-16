import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments

open MeasureTheory ProbabilityTheory Filter

namespace ShiftLimits.ErasureSpec

open ProcessSpec StructureSpec MomentsSpec

noncomputable section

abbrev Realization := Path Circle × Path Circle

/-- Use the strict past when `past` is true, and all sites other than `i` otherwise. -/
def observedSites (past : Bool) (i : ℤ) : Set ℤ :=
  if past then {j | j < i} else {j | j ≠ i}

/-- The conditional law evaluated at the observations on the product realization. -/
def erasureLaw (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    (past : Bool) (i : ℤ) (p : Realization) : Measure Circle :=
  let I := observedSites past i
  siteConditionalLaw (productRealization Y ν : Measure Realization) I multiplyPaths i
    (observedPath I multiplyPaths p)

def erasureLawStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν →
    ∀ᵐ p ∂(productRealization Y ν : Measure Realization), ∀ (i : ℤ) (past : Bool),
      erasureLaw Y ν past i p = (rotateLaw (p.1 i) ν : Measure Circle)

universe u

/-- Pull the erasure law back to any probability space carrying the independent pair. -/
def erasureLawOnRealizationStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle} {r : Ω → Realization},
    IsNoiseRepresentation X Y ν → MeasurePreserving r P.toMeasure
      (productRealization Y ν).toMeasure →
    ∀ᵐ ω ∂P.toMeasure, ∀ (i : ℤ) (past : Bool),
      let I := observedSites past i
      siteConditionalLaw P.toMeasure I (multiplyPaths ∘ r) i
        (observedPath I (multiplyPaths ∘ r) ω) =
        (rotateLaw ((r ω).1 i) ν : Measure Circle)

def erasureLawMeasurableStatement : Prop :=
  ∀ (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle) (past : Bool) (i : ℤ),
    Measurable[observationField (observedSites past i) multiplyPaths] (erasureLaw Y ν past i)

def erasureMomentsStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν →
    let μ := (productRealization Y ν : Measure Realization)
    ∀ᵐ p ∂μ, ∀ (i : ℤ) (past : Bool) (a : ℤ),
      siteConditionalExpectation μ (observedSites past i) multiplyPaths i
        (fun z : Circle => (z : ℂ) ^ a) p = (p.1 i : ℂ) ^ a * fourierMoment ν a

/-- The conditional mean of the complex phase given an observation field. -/
def phaseMean (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle) (past : Bool) (i : ℤ) :
    Realization → ℂ :=
  siteConditionalExpectation (productRealization Y ν : Measure Realization)
    (observedSites past i) multiplyPaths i (fun z : Circle => (z : ℂ))

def erasureMeanNormStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν →
    ∀ᵐ p ∂(productRealization Y ν : Measure Realization), ∀ (i : ℤ) (past : Bool),
      ‖phaseMean Y ν past i p‖ = ‖fourierMoment ν 1‖

def erasureSquaredErrorStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν →
    let μ := (productRealization Y ν : Measure Realization)
    ∀ᵐ p ∂μ, ∀ i : ℤ,
      MeasureTheory.condExp (otherField multiplyPaths i) μ
        (fun q => ‖(multiplyPaths q i : ℂ) - phaseMean Y ν false i q‖ ^ 2) p =
          1 - ‖fourierMoment ν 1‖ ^ 2

def erasurePredictionGainStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν →
    let μ := (productRealization Y ν : Measure Realization)
    ∀ i : ℤ,
      (∫ p, ‖(multiplyPaths p i : ℂ)‖ ^ 2 ∂μ) -
      (∫ p, ‖(multiplyPaths p i : ℂ) - phaseMean Y ν false i p‖ ^ 2 ∂μ) =
        ‖fourierMoment ν 1‖ ^ 2

def noiseRotationOrbitStatement : Prop :=
  ∀ {X Y Z : ProcessLaw Circle} {ν ρ : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν → IsNoiseRepresentation X Z ρ →
    Set.range (fun v : Circle => rotateLaw v ν) = Set.range (fun v : Circle => rotateLaw v ρ)

def erasureReadPhaseStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    IsNoiseRepresentation X Y ν →
    ∀ᵐ p ∂(productRealization Y ν : Measure Realization), ∀ (i : ℤ) (past : Bool) (v : Circle),
      erasureLaw Y ν past i p = (rotateLaw v ν : Measure Circle) ↔
        rotateLaw ((p.1 i)⁻¹ * v) ν = ν

abbrev observedSitesType := type_of% @observedSites
abbrev erasureLawType := type_of% @erasureLaw
abbrev phaseMeanType := type_of% @phaseMean

end

end ShiftLimits.ErasureSpec
