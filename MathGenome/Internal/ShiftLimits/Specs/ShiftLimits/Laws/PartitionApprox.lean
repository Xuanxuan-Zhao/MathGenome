import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process

open Filter MeasureTheory Set
open scoped Topology ENNReal symmDiff

namespace ShiftLimits.PartitionApproxSpec

/-- Finite Boolean expressions in measurable rectangular cylinders. -/
inductive CylinderEvent {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)] :
    Set (∀ i, E i) → Prop
  | rectangle {s} :
      s ∈ squareCylinders (fun i => {a : Set (E i) | MeasurableSet a}) → CylinderEvent s
  | compl {s} : CylinderEvent s → CylinderEvent sᶜ
  | union {s t} : CylinderEvent s → CylinderEvent t → CylinderEvent (s ∪ t)

def cylinderApproximationStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ProbabilityMeasure (∀ i, E i)) {s : Set (∀ i, E i)}, MeasurableSet s →
    ∀ {ε : ℝ≥0∞}, 0 < ε →
      ∃ t : Set (∀ i, E i), CylinderEvent t ∧ (μ : Measure _) (t ∆ s) < ε

/-- Each retained factor is quantized by finitely many bits. The decoding function
takes only the finite family of these quantizations as input. -/
def finiteCodingApproximationStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ProbabilityMeasure (∀ i, E i)) {b : ℕ} [NeZero b]
    (f : (∀ i, E i) → Fin b), Measurable f → ∀ {ε : ℝ≥0∞}, 0 < ε →
    ∃ (H : Finset ι) (n : ℕ) (q : ∀ i : H, E i → (Fin n → Bool))
      (decode : (H → Fin n → Bool) → Fin b),
      (∀ i : H, Measurable (q i)) ∧
      (μ : Measure _) {x | decode (fun i => q i (x i)) ≠ f x} < ε

def fineNullPartitionStatement : Prop :=
  ∀ {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : ProbabilityMeasure K) {δ : ℝ}, 0 < δ →
    ∃ (n : ℕ) (q : K → Fin n), Measurable q ∧
      (∀ i, (μ : Measure K) (frontier (q ⁻¹' {i})) = 0) ∧
      (∀ x y, q x = q y → dist x y < δ)

/-- Relabeling works uniformly over all finite Borel partitions of sufficiently small mesh,
in particular over the partitions with null boundaries. -/
def relabelFinePartitionStatement : Prop :=
  ∀ {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : ProbabilityMeasure K) {b : ℕ} [NeZero b]
    (f : K → Fin b), Measurable f → ∀ {ε : ℝ≥0∞}, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (q : K → Fin n), Measurable q →
      (∀ x y, q x = q y → dist x y < δ) →
      ∃ r : Fin n → Fin b, (μ : Measure K) {x | r (q x) ≠ f x} < ε

def fineCircleArcPartitionStatement : Prop :=
  ∀ (μ : ProbabilityMeasure Circle) {δ : ℝ}, 0 < δ →
    ∃ (n : ℕ) (_ : 0 < n) (t : ℝ) (q : Circle → Fin n), Measurable q ∧
      (∀ i : Fin n, q ⁻¹' {i} =
        ProcessSpec.circleExp '' Ico (t + (i : ℕ) / (n : ℝ))
          (t + ((i : ℕ) + 1) / (n : ℝ))) ∧
      (∀ i : Fin (n + 1),
        (μ : Measure Circle) {ProcessSpec.circleExp (t + (i : ℕ) / (n : ℝ))} = 0) ∧
      (∀ i, (μ : Measure Circle) (frontier (q ⁻¹' {i})) = 0) ∧
      (∀ x y, q x = q y → dist x y < δ)

def partitionAgreementStatement : Prop :=
  ∀ {Ω K : Type*} [MeasurableSpace Ω] [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : ProbabilityMeasure Ω) {n : ℕ} (q : K → Fin n), Measurable q →
    ∀ (X : ℕ → Ω → K) (Y : Ω → K), (∀ j, Measurable (X j)) → Measurable Y →
    (∀ i, Measure.map Y (μ : Measure Ω) (frontier (q ⁻¹' {i})) = 0) →
    TendstoInMeasure (μ : Measure Ω) X atTop Y →
    Tendsto (fun j => (μ : Measure Ω) {ω | q (X j ω) ≠ q (Y ω)}) atTop (𝓝 0)

end ShiftLimits.PartitionApproxSpec
