import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod

open MeasureTheory ProbabilityTheory

namespace ShiftLimits.LiftingSpec

noncomputable section

/-- The principal-argument section of the positive power map on the circle. -/
def rootSection (r : ℕ+) (z : Circle) : Circle :=
  Circle.exp (Complex.arg (z : ℂ) / (r : ℕ))

theorem measurable_rootSection (r : ℕ+) : Measurable (rootSection r) :=
  Circle.exp.continuous.measurable.comp
    ((Complex.measurable_arg.comp measurable_subtype_coe).div_const _)

/-- Index the (r)th roots of unity by the powers of the first root. -/
def rootOfUnity (r : ℕ+) (j : Fin (r : ℕ)) : Circle :=
  Circle.exp (2 * Real.pi / (r : ℕ)) ^ (j : ℕ)

/-- Push the uniform law on the indices to the circle. -/
def uniformRoots (r : ℕ+) : ProbabilityMeasure Circle :=
  let s : Set (Fin (r : ℕ)) := Set.univ
  let ν : ProbabilityMeasure (Fin (r : ℕ)) :=
    ⟨uniformOn s, isProbabilityMeasure_uniformOn (Set.toFinite s) ⟨⟨0, r.pos⟩, trivial⟩⟩
  ν.map (rootOfUnity r)

private def withNoise {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : ProbabilityMeasure β) (f : α × β → γ) : Kernel α γ :=
  (Kernel.id ×ₖ Kernel.const α (ν : Measure β)).map f

private theorem withNoise_markov {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : ProbabilityMeasure β) {f : α × β → γ} (hf : Measurable f) :
    IsMarkovKernel (withNoise ν f) :=
  Kernel.IsMarkovKernel.map _ hf

/-- Given (z), multiply the chosen root of (z) by uniform root-of-unity noise. -/
def rootKernel (r : ℕ+) : Kernel Circle Circle :=
  withNoise (uniformRoots r) (fun p : Circle × Circle => rootSection r p.1 * p.2)

instance (r : ℕ+) : IsMarkovKernel (rootKernel r) :=
  withNoise_markov _ (((measurable_rootSection r).comp measurable_fst).mul measurable_snd)

/-- The law after sampling from the input and then sampling a root. -/
def liftLaw (r : ℕ+) (ρ : ProbabilityMeasure Circle) : ProbabilityMeasure Circle :=
  ⟨rootKernel r ∘ₘ (ρ : Measure Circle), inferInstance⟩

/-- The root kernel on two-sided paths uses independent uniform noise at each site. -/
def rootProcessKernel (r : ℕ+) :
    Kernel (ProcessSpec.Path Circle) (ProcessSpec.Path Circle) :=
  withNoise (ProcessSpec.iid (uniformRoots r))
    (fun p : ProcessSpec.Path Circle × ProcessSpec.Path Circle =>
      fun h => rootSection r (p.1 h) * p.2 h)

instance (r : ℕ+) : IsMarkovKernel (rootProcessKernel r) :=
  withNoise_markov _ (Measurable.of_eval fun h =>
    ((measurable_rootSection r).comp ((measurable_pi_apply h).comp measurable_fst)).mul
      ((measurable_pi_apply h).comp measurable_snd))

abbrev rootSectionType := type_of% @rootSection
abbrev rootOfUnityType := type_of% @rootOfUnity
abbrev uniformRootsType := type_of% @uniformRoots
abbrev rootKernelType := type_of% @rootKernel
abbrev liftLawType := type_of% @liftLaw
abbrev rootProcessKernelType := type_of% @rootProcessKernel

def rootSectionPowStatement : Prop :=
  ∀ (r : ℕ+) (z : Circle), rootSection r z ^ (r : ℕ) = z

def measurableRootSectionStatement : Prop :=
  ∀ r : ℕ+, Measurable (rootSection r)

def rootOfUnityInjectiveStatement : Prop :=
  ∀ r : ℕ+, Function.Injective (rootOfUnity r)

def rangeRootOfUnityStatement : Prop :=
  ∀ r : ℕ+, Set.range (rootOfUnity r) = {w : Circle | w ^ (r : ℕ) = 1}

def rootKernelApplyStatement : Prop :=
  ∀ (r : ℕ+) (z : Circle),
    rootKernel r z = (ProcessSpec.rotateLaw (rootSection r z) (uniformRoots r) : Measure Circle)

def rootProcessKernelApplyStatement : Prop :=
  ∀ (r : ℕ+) (z : ProcessSpec.Path Circle),
    rootProcessKernel r z =
      (ProcessSpec.iid (uniformRoots r) : Measure (ProcessSpec.Path Circle)).map
        (fun ε h => rootSection r (z h) * ε h)

end

end ShiftLimits.LiftingSpec
