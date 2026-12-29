import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory
namespace A056.OT.Spec

def momentPowerBound : Prop :=
  ∀ {p a b : ℝ}, 1 ≤ p → 0 ≤ a → 0 ≤ b →
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p)

def momentAtIff : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ},
    1 ≤ p → ∀ (μ : ProbabilityMeasure X) (o : X),
    HasFiniteMoment p μ ↔ Integrable (fun x => dist o x ^ p) (μ : Measure X)

def lowerMoment : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {p q : ℝ},
    1 ≤ q → q ≤ p → ∀ {μ : ProbabilityMeasure X}, HasFiniteMoment p μ → HasFiniteMoment q μ

def couplingMoment : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] {p : ℝ}, 1 ≤ p →
    ∀ {μ ν : ProbabilityMeasure X}, HasFiniteMoment p μ → HasFiniteMoment p ν →
    ∀ {π : ProbabilityMeasure (X × X)}, π ∈ couplings μ ν →
    Integrable (fun z => dist z.1 z.2 ^ p) (π : Measure (X × X))

def euclideanMomentIff : Prop :=
  ∀ {n : ℕ} {p : ℝ}, 1 ≤ p → ∀ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
    HasFiniteMoment p μ ↔ Integrable (fun x => ‖x‖ ^ p) (μ : Measure (EuclideanSpace ℝ (Fin n)))

def euclideanCouplingMoment : Prop :=
  ∀ {n : ℕ} {p : ℝ}, 1 ≤ p → ∀ {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))},
    HasFiniteMoment p μ → HasFiniteMoment p ν →
    ∀ {π : ProbabilityMeasure ((EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n)))}, π ∈ couplings μ ν →
    Integrable (fun z => ‖z.1 - z.2‖ ^ p) (π : Measure ((EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n))))

def realMomentIff : Prop :=
  ∀ {p : ℝ}, 1 ≤ p → ∀ μ : ProbabilityMeasure ℝ,
    HasFiniteMoment p μ ↔ Integrable (fun x => |x| ^ p) (μ : Measure ℝ)

def realCouplingMoment : Prop :=
  ∀ {p : ℝ}, 1 ≤ p → ∀ {μ ν : ProbabilityMeasure ℝ},
    HasFiniteMoment p μ → HasFiniteMoment p ν →
    ∀ {π : ProbabilityMeasure (ℝ × ℝ)}, π ∈ couplings μ ν →
    Integrable (fun z => |z.1 - z.2| ^ p) (π : Measure (ℝ × ℝ))

end A056.OT.Spec
