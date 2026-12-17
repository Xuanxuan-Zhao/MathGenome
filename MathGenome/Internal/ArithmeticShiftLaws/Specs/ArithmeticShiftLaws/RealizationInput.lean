import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Background
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UniformBits
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.RealizationInputSpec

noncomputable section
local instance : SecondCountableTopology Circle :=
  inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))

abbrev UnitInterval := Set.Icc (0 : ℝ) 1

abbrev Input (I : Type) :=
  ResidueSpecs.profiniteIntValue × UnitInterval × (I → Circle) × UnitInterval

def clip (x : ℝ) : UnitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The position and noise are represented in the closed unit interval. -/
def realizationInput {I : Type} (N : ℕ+) (J : ℕ) (t : I → ℝ) (n : ℕ) : Input I :=
  ((n : ResidueSpecs.profiniteIntValue), clip ((n : ℝ) / (N : ℕ)),
    (fun i => Circle.exp (t i * Real.log (n : ℝ))), clip (BitDataSpec.binaryRow N J n))

/-- The prescribed background path and the independent iid uniform path
are drawn from a product law, then recorded together at every shift. -/
def realizationInputLaw {I : Type} (μ : BackgroundSpec.Law I) :
    ShiftLawSpec.ProcessLaw (Input I) :=
  ((BackgroundSpec.expandedBackgroundLaw μ).prod
    (ShiftLimits.ProcessSpec.iid UniformBitsSpec.uniformLetter)).map
    (fun x h => ((x.1 h).1, clip (x.1 h).2.1, (x.1 h).2.2, clip (x.2 h)))

abbrev realizationInputType := type_of% @realizationInput
abbrev realizationInputLawType := type_of% @realizationInputLaw

def realizationInputPAStatement : Prop :=
  ∀ {I : Type} [Countable I] (N : ℕ → ℕ+) (J : ℕ → ℕ) (t : ℕ → I → ℝ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → Tendsto J atTop atTop →
    ∀ f : C(Input I, ℂ),
      PhaseClassSpec.IsPhaseApproximable (fun j => (N j : ℕ))
        (fun j n => f (realizationInput (N j) (J j) (t j) n))

def realizationInputLimitStatement : Prop :=
  ∀ {I : Type} [Countable I] (N : ℕ → ℕ+) (J : ℕ → ℕ) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I) (d : Input I),
    BackgroundSpec.IsBackgroundLimitAlong N t μ → Tendsto J atTop atTop →
    ShiftLawSpec.IsOrdinaryShiftLimitAlong d
      (fun j => realizationInput (N j) (J j) (t j)) N (realizationInputLaw μ)

/-- Reading the interval coordinates as reals recovers the original background
law and the independent uniform path law without any clipping in the limit. -/
def realizationInputLawProductStatement : Prop :=
  ∀ {I : Type} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    (realizationInputLaw μ).map (fun x =>
      ((fun h => ((x h).1, ((x h).2.1 : ℝ), (x h).2.2.1)),
        (fun h => ((x h).2.2.2 : ℝ)))) =
      (BackgroundSpec.expandedBackgroundLaw μ).prod
        (ShiftLimits.ProcessSpec.iid UniformBitsSpec.uniformLetter)

end
end ArithmeticShiftLaws.RealizationInputSpec
