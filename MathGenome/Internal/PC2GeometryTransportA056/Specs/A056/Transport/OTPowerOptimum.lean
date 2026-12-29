import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory
namespace A056.OT.Spec

def wp_nonneg : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ ν : Pp X p hp), 0 ≤ Wp μ ν

def wp_attained : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ ν : Pp X p hp), 
    ∃ π ∈ couplings μ.law ν.law, (∫ z, dist z.1 z.2 ^ p ∂(π : Measure (X × X))) ^ (1 / p) = Wp μ ν

def wp_rpow : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ ν : Pp X p hp), 
    ((Wp μ ν ^ p : ℝ) : EReal) = kantorovich (powerCost p) μ.law ν.law

def isPowerOptimal_iff : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ ν : Pp X p hp), 
    ∀ π : ProbabilityMeasure (X × X), IsPowerOptimal μ ν π ↔
      π ∈ couplings μ.law ν.law ∧ (∫ z, dist z.1 z.2 ^ p ∂(π : Measure (X × X))) ^ (1 / p) = Wp μ ν

def wp_symm : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ ν : Pp X p hp), Wp μ ν = Wp ν μ

def wp_eq_zero_iff : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ ν : Pp X p hp), Wp μ ν = 0 ↔ μ = ν

def wp_dirac : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ : Pp X p hp), ∀ o : X,
    ∃ δ : Pp X p hp, (δ.law : Measure X) = Measure.dirac o ∧
      Wp μ δ ^ p = ∫ x, dist o x ^ p ∂(μ.law : Measure X)

def isPowerOptimal_two_iff_half : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Pp X 2 (by norm_num)) (π : ProbabilityMeasure (X × X)),
    IsPowerOptimal μ ν π ↔
      IsOptimalPlan (fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)) μ.law ν.law π

end A056.OT.Spec
