import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PartitionRemainder
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace ComplexShiftLimits.MarkKernelSpec

open NoiseDataSpec (Angle MarkedPart MarkedPartition sizeIntensity IsNoiseDisintegration
  principalAngle partitionMarkKernel markedPartitionLaw)
open NoiseSpec (PartSize poissonDirichletOne)
open ShiftLimits.ListsSpec (LengthSequence)
open PartitionRemainderSpec (remainingLengths)
open ShiftLimits.StickIntensitySpec (simplexIntensity)

noncomputable section

/-- Extend the conditional law by the zero angle when there is no positive part. -/
def angleAtSize (κ : Kernel PartSize Angle) : Kernel ℝ Angle :=
  Kernel.piecewise (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))
    (κ.comap (fun x : ℝ => if h : x ∈ Ioc (0 : ℝ) 1 then ⟨x, h⟩ else ⟨1, zero_lt_one, le_rfl⟩)
      ((measurable_id : Measurable (id : PartSize → PartSize)).dite
        measurable_const measurableSet_Ioc))
    (Kernel.const _ (Measure.dirac (principalAngle 1)))

instance (κ : Kernel PartSize Angle) [IsMarkovKernel κ] : IsMarkovKernel (angleAtSize κ) := by
  constructor
  intro x
  simp only [angleAtSize, Kernel.piecewise_apply, Kernel.comap_apply, Kernel.const_apply]
  split_ifs <;> infer_instance

abbrev angleAtSizeType := type_of% @angleAtSize

def disintegrationStatement : Prop :=
  ∀ μ : Measure MarkedPart, μ.map Prod.fst = sizeIntensity →
    ∃ (κ : Kernel PartSize Angle) (_ : IsMarkovKernel κ),
      μ = sizeIntensity ⊗ₘ κ ∧ IsNoiseDisintegration μ κ

def uniquenessStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (κ η : Kernel PartSize Angle)
    [IsMarkovKernel κ] [IsMarkovKernel η],
    IsNoiseDisintegration μ κ → IsNoiseDisintegration μ η → κ =ᵐ[sizeIntensity] η

/-- Coordinate sizes of the scaled partition avoid every intensity-null subset. -/
def scaledCoordinateACStatement : Prop :=
  ∀ (s : ℝ) (i : ℕ), 0 < s → s ≤ 1 →
    (poissonDirichletOne : Measure LengthSequence).map (fun a => s * a i) ≪
      sizeIntensity.map ((↑) : PartSize → ℝ)

def versionIndependenceStatement : Prop :=
  ∀ (s : ℝ) (κ η : Kernel PartSize Angle) [IsMarkovKernel κ] [IsMarkovKernel η],
    0 ≤ s → s ≤ 1 → κ =ᵐ[sizeIntensity] η → markedPartitionLaw s κ = markedPartitionLaw s η

/-- The selected marks of the common marked partition, with their slot order. -/
def selectedMarkLawStatement : Prop :=
  ∀ (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (a : LengthSequence) (k : ℕ) (e : Fin k ↪ ℕ),
    (partitionMarkKernel s κ a).map (fun y i => y (e i)) =
      Measure.infinitePi (fun i => angleAtSize κ (s * a (e i)))

abbrev MarkedSelection (k : ℕ) := (Fin k → ℝ) × (Fin k → Angle)

/-- Conditionally on the lengths, both groups of marks are sampled from the
product law. The remainder is reported in decreasing length order. The simplex
coordinates are unscaled, so at scale s the observed lengths are s*x and
the fresh residual partition has mass s*(1-sum x). -/
def markedFactorialRemainderStatement : Prop :=
  ∀ (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (k : ℕ), 0 ≤ s → s ≤ 1 → 0 < k →
    ∀ (F : MarkedSelection k × MarkedPartition → ℝ≥0∞), Measurable F →
    (∫⁻ a, ∑' e : Fin k ↪ ℕ,
      ∫⁻ y, ∫⁻ z, F (((fun i => s * a (e i)), y), (s • remainingLengths e a, z))
        ∂partitionMarkKernel s κ (remainingLengths e a)
        ∂Measure.infinitePi (fun i => angleAtSize κ (s * a (e i)))
      ∂(poissonDirichletOne : Measure LengthSequence)) =
    ∫⁻ x, ∫⁻ a,
      ∫⁻ y, ∫⁻ z, F (((fun i => s * x i), y), ((s * (1 - ∑ i, x i)) • a, z))
        ∂partitionMarkKernel (s * (1 - ∑ i, x i)) κ a
        ∂Measure.infinitePi (fun i => angleAtSize κ (s * x i))
      ∂(poissonDirichletOne : Measure LengthSequence) ∂simplexIntensity 0 k

/-- Joint conditional law of selected marks and a disjoint list of remaining
marks. The second embedding can enumerate the actual remainder in ranked order. -/
def splitMarkLawStatement : Prop :=
  ∀ (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (a : LengthSequence) (k : ℕ) (e : Fin k ↪ ℕ) (r : ℕ ↪ ℕ),
    Disjoint (range e) (range r) →
    (partitionMarkKernel s κ a).map (fun y => ((fun i => y (e i)), fun j => y (r j))) =
      (Measure.infinitePi (fun i => angleAtSize κ (s * a (e i)))).prod
        (Measure.infinitePi (fun j => angleAtSize κ (s * a (r j))))

/-- The residual marks in the factorial formula can be read from the common
marked partition by reindexing its unselected occurrences in ranked order. -/
def rankedResidualMarkLawStatement : Prop :=
  ∀ (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ] (k : ℕ),
    ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence),
      ∀ e : Fin k ↪ ℕ, ∃ r : ℕ ↪ ℕ,
        range r = (range e)ᶜ ∧
        (∀ j, remainingLengths e a j = a (r j)) ∧
        (partitionMarkKernel s κ a).map (fun y => ((fun i => y (e i)), fun j => y (r j))) =
          (Measure.infinitePi (fun i => angleAtSize κ (s * a (e i)))).prod
            (partitionMarkKernel s κ (remainingLengths e a))

/-- The marked factorial moment formula for tests of the selected sizes and
marks, obtained with the residual partition integrated out. -/
def markedFactorialStatement : Prop :=
  ∀ (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (k : ℕ), 0 ≤ s → s ≤ 1 → 0 < k →
    ∀ (F : MarkedSelection k → ℝ≥0∞), Measurable F →
    (∫⁻ p, ∑' e : Fin k ↪ ℕ, F ((fun i => s * p.1 (e i)), fun i => p.2 (e i))
      ∂(markedPartitionLaw s κ : Measure MarkedPartition)) =
    ∫⁻ x, ∫⁻ y, F ((fun i => s * x i), y)
        ∂Measure.infinitePi (fun i => angleAtSize κ (s * x i)) ∂simplexIntensity 0 k

/-- For the partition of one, the ordered marked intensity is the product of
the original mark intensities restricted by the strict simplex constraint. -/
def markedProductIntensityStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ],
    μ = sizeIntensity ⊗ₘ κ →
    ∀ (k : ℕ) (F : MarkedSelection k → ℝ≥0∞), Measurable F →
      (∫⁻ x, ∫⁻ y, F (x, y) ∂Measure.infinitePi (fun i => angleAtSize κ (x i))
        ∂simplexIntensity 0 k) =
      ∫⁻ u in {u : Fin k → MarkedPart | (∑ i, ((u i).1 : ℝ)) < 1},
        F ((fun i => ((u i).1 : ℝ)), fun i => (u i).2)
        ∂Measure.pi (fun _ => μ)

/-- Under positive scaling the intensity remains the same product measure,
and the strict simplex bound becomes the total mass of the scaled list. -/
def scaledMarkedProductIntensityStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ],
    μ = sizeIntensity ⊗ₘ κ →
    ∀ (s : ℝ) (k : ℕ), 0 < s → s ≤ 1 →
    ∀ (F : MarkedSelection k → ℝ≥0∞), Measurable F →
      (∫⁻ x, ∫⁻ y, F ((fun i => s * x i), y)
        ∂Measure.infinitePi (fun i => angleAtSize κ (s * x i)) ∂simplexIntensity 0 k) =
      ∫⁻ u in {u : Fin k → MarkedPart | (∑ i, ((u i).1 : ℝ)) < s},
        F ((fun i => ((u i).1 : ℝ)), fun i => (u i).2)
        ∂Measure.pi (fun _ => μ)

end
end ComplexShiftLimits.MarkKernelSpec
