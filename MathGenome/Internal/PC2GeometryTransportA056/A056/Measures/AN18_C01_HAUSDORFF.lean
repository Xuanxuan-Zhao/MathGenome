import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.DiameterLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ImageEstimate
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C01_HAUSDORFF

open MeasureTheory
open scoped ENNReal NNReal

namespace A056
universe u v

theorem diameter_and_image : HausdorffSpec.diameter_and_image.{u,v} :=
  ⟨c_natCast, c_of_not_natCast, @tendsto_HContent, @H_isMetric,
    @H_borel_le_caratheodory, @H_borel_hull, @H_zero,
    @H_image_le_holder, @H_image_le_lipschitz⟩

theorem diameterCost_zero {X : Type u} [EMetricSpace X] (A : Set X) (h : A.Nonempty) :
    diameterCost 0 A = 1 := by
  simp [diameterCost, h]

theorem H_of_lt_dimH {X : Type u} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} {s : ℝ≥0} (h : (s : ℝ≥0∞) < dimH A) : H s A = ∞ := by
  rw [H, Measure.smul_apply, smul_eq_mul, hausdorffMeasure_of_lt_dimH h,
    ENNReal.mul_top (c_pos _).ne']

theorem H_of_dimH_lt {X : Type u} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} {s : ℝ≥0} (h : dimH A < (s : ℝ≥0∞)) : H s A = 0 := by
  rw [H, Measure.smul_apply, smul_eq_mul, hausdorffMeasure_of_dimH_lt h, mul_zero]

theorem dimH_countable_union {X : Type u} [EMetricSpace X] {ι : Type v} [Countable ι]
    (A : ι → Set X) : dimH (⋃ i, A i) = ⨆ i, dimH (A i) :=
  dimH_iUnion A

theorem dimH_lipschitz_image {X : Type u} {Y : Type v} [EMetricSpace X] [EMetricSpace Y]
    {f : X → Y} {A : Set X} {L : ℝ≥0} (hf : LipschitzOnWith L f A) :
    dimH (f '' A) ≤ dimH A :=
  hf.dimH_image_le

theorem dimH_small_image {X : Type u} {Y : Type v} [EMetricSpace Y]
    {f : X → Y} {A : Set X} (h : (f '' A).Subsingleton) : dimH (f '' A) = 0 :=
  h.dimH_zero

theorem dimH_zero_lipschitz_image {X : Type u} {Y : Type v} [EMetricSpace X] [EMetricSpace Y]
    {f : X → Y} {A : Set X} (hf : LipschitzOnWith 0 f A) : dimH (f '' A) = 0 := by
  apply dimH_small_image
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (LipschitzOnWith.zero_iff f).mp hf x hx y hy

end A056
