import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MeanProjection
import Mathlib.Probability.Independence.InfinitePi

open Function MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.IidErgodicProduct.Specs

variable {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]

/-- The independent product of the base with the two-sided iid path. -/
noncomputable def law (μ : Measure B) (ν : Measure A) : Measure (B × (ℤ → A)) :=
  μ.prod (Measure.infinitePi (fun _ : ℤ => ν))

def shift (T : B → B) (x : B × (ℤ → A)) : B × (ℤ → A) :=
  (T x.1, fun i => x.2 (i + 1))

def BoundedMeasurable {X : Type*} [MeasurableSpace X] (f : X → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- A base coefficient times a tensor of centered one-site functions on the support. -/
def Tensor (μ : Measure B) (ν : Measure A) (s : Finset ℤ)
    (v : Lp ℂ 2 (law μ ν)) : Prop :=
  ∃ (b : B → ℂ) (g : ℤ → A → ℂ), BoundedMeasurable b ∧
    (∀ i ∈ s, BoundedMeasurable (g i) ∧ ∫ a, g i a ∂ν = 0) ∧
    (v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν]
      fun x => b x.1 * ∏ i ∈ s, g i (x.2 i)

/-- The closed subspace of tensors with prescribed finite support. -/
noncomputable def support (μ : Measure B) (ν : Measure A) (s : Finset ℤ) :
    ClosedSubmodule ℂ (Lp ℂ 2 (law μ ν)) :=
  (Submodule.span ℂ {v | Tensor μ ν s v}).closure

def Preserves : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    {μ : Measure B} {ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : B → B}, MeasurePreserving T μ μ →
    MeasurePreserving (shift T) (law μ ν) (law μ ν)

def OrthogonalSupports : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    (μ : Measure B) (ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s t : Finset ℤ}, s ≠ t → support μ ν s ≤ (support μ ν t)ᗮ

def SupportDecomposition : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    (μ : Measure B) (ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    (⨆ s : Finset ℤ, support μ ν s) = ⊤ ∧
    (⨆ s : {s : Finset ℤ // s.Nonempty}, support μ ν s.1) = (support μ ν ∅)ᗮ ∧
    (∀ v : Lp ℂ 2 (law μ ν), v ∈ support μ ν ∅ ↔
      ∃ b : Lp ℂ 2 μ, (v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν] fun x => b x.1)

def ShiftSupports : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    {μ : Measure B} {ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T R : B → B}, MeasurePreserving T μ μ → MeasurePreserving R μ μ →
    R ∘ T =ᵐ[μ] id →
    ∀ (h : MeasurePreserving (shift T) (law μ ν) (law μ ν)) (s : Finset ℤ),
    (support μ ν s : Submodule ℂ _).map (MeanProjection.Specs.koopmanValue h).toLinearMap =
      (support μ ν (s.map ((Equiv.addRight (1 : ℤ)).toEmbedding)) : Submodule ℂ _)

/-- A nonempty finite support has no nontrivial period under integer translation. -/
def SupportOrbitInjective : Prop :=
  ∀ {s : Finset ℤ}, s.Nonempty →
    Injective (fun n : ℤ => s.map (Equiv.addRight n).toEmbedding)

def Eigenfunctions : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    {μ : Measure B} {ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : B → B} (hT : MeasurePreserving T μ μ)
    (h : MeasurePreserving (shift T) (law μ ν) (law μ ν))
    (z : ℂ) (v : Lp ℂ 2 (law μ ν)),
    MeanProjection.Specs.koopmanValue h v = z • v ↔
    ∃ b : Lp ℂ 2 μ, MeanProjection.Specs.koopmanValue hT b = z • b ∧
      (v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν] fun x => b x.1

def ErgodicProduct : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    {μ : Measure B} {ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : B → B}, Ergodic T μ → Ergodic (shift T) (law μ ν)

def ErgodicFactor : Prop :=
  ∀ {B A Y : Type*} [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure B} {ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : B → B} {V : Y → Y} {observe : B × (ℤ → A) → Y} {ρ : Measure Y},
    Ergodic T μ → MeasurePreserving observe (law μ ν) ρ → Measurable V →
    observe ∘ shift T =ᵐ[law μ ν] V ∘ observe → Ergodic V ρ

/-- The mean square of the time average is bounded by the size of the overlap band
times the starting squared norm, divided by the averaging length. -/
def WindowAverageBound : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    {μ : Measure B} {ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : B → B} (h : MeasurePreserving (shift T) (law μ ν) (law μ ν))
    (a : ℤ) (w : ℕ) (b : B → ℂ) (g : (Finset.Icc a (a + w) → A) → ℂ),
    BoundedMeasurable b → Measurable g →
    (∫ x, g x ∂Measure.pi (fun _ : Finset.Icc a (a + w) => ν)) = 0 →
    ∀ (v : Lp ℂ 2 (law μ ν)),
      (v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν]
        (fun x => b x.1 * g ((Finset.Icc a (a + w)).restrict x.2)) →
      ∀ n : ℕ, 0 < n →
        ‖((n : ℂ)⁻¹ • ∑ j ∈ Finset.range n,
            (MeanProjection.Specs.koopmanValue h)^[j] v)‖ ^ 2 ≤
          (2 * (w : ℝ) + 1) * ‖v‖ ^ 2 / n

end ComplexShiftLimits.IidErgodicProduct.Specs
