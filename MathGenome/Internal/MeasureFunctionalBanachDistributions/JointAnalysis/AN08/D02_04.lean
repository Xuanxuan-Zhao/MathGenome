import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PartitionMeasure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PartitionMeans
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_12
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D02_04

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace JointAnalysis.AN08.D02_04

universe u v

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem density [IsFiniteMeasure μ] (hr : AN03.C03_12.RNP.{v,u} X)
    (m : VectorMeasure Ω X) {C : ℝ} (hb : m.variation ≤ ENNReal.ofReal C • μ) :
    ∃ f : Ω → X, Integrable f μ ∧ ∀ A, MeasurableSet A → m A = ∫ x in A, f x ∂μ := by
  apply hr Ω μ m
  · apply lt_of_le_of_lt (hb univ)
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  · intro A _ hA
    have h := (m.enorm_measure_le_variation A).trans (hb A)
    simpa [Measure.smul_apply, hA] using h

variable [IsProbabilityMeasure μ]

private theorem eq_means (d : PartitionMartingale μ X) (f : Ω → X)
    (hf : ∀ n A, A ∈ d.partitions.cells n →
      (∫ x in A, f x ∂μ) = ∫ x in A, d.u n x ∂μ) (n : ℕ) :
    d.u n =ᵐ[μ] d.partitions.means μ f n := by
  have h : ∀ᵐ x ∂μ, ∀ A ∈ d.partitions.cells n, x ∈ A → μ A ≠ 0 := by
    apply (ae_ball_iff (d.partitions.cells n).countable_toSet).2
    intro A _
    by_cases hA : μ A = 0
    · filter_upwards [show ∀ᵐ x ∂μ, x ∉ A by simpa [ae_iff] using hA] with x hx
      exact fun h => (hx h).elim
    · exact Eventually.of_forall fun _ _ => hA
  filter_upwards [h] with x hx
  have hcov : x ∈ ⋃ A ∈ d.partitions.cells n, A := by rw [d.partitions.cover]; trivial
  obtain ⟨A,ha,hxA⟩ := mem_iUnion₂.mp hcov
  obtain ⟨y,hy⟩ := d.constant n A ha
  have hpos : μ.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hx A ha hxA, measure_ne_top μ A⟩
  rw [d.partitions.means_cell μ f ha hxA, hf n A ha,
    setIntegral_congr_fun (d.partitions.measurable n A ha) (g := fun _ => y) hy,
    setIntegral_const, inv_smul_smul₀ hpos, hy x hxA]

theorem partitionMartingaleConverges {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hr : AN03.C03_12.RNP.{v,u} X)
    (d : PartitionMartingale μ X) : ConvergesL1 μ d.u := by
  obtain ⟨hle, m, hb, hc, _⟩ := partitionMeasure d
  obtain ⟨f, hf, hm⟩ := density (mΩ := d.partitions.generated) (μ := μ.trim d.partitions.generated_le) hr m hb
  have havg : ∀ n, d.u n =ᵐ[μ] d.partitions.means μ f n := by
    apply eq_means
    intro n A ha
    have hA := d.partitions.cell_generated ha
    refine Eq.trans ?_ ((hm A hA).symm.trans (hc n A ha))
    rw [restrict_trim d.partitions.generated_le μ hA]
    apply integral_trim_ae d.partitions.generated_le
    rw [← restrict_trim d.partitions.generated_le μ hA]
    exact hf.aestronglyMeasurable.restrict
  obtain ⟨hi, _, _, _, ht⟩ := partitionMeans d.partitions μ f hf
  refine ⟨d.integrable, f, hi, ht.congr ?_⟩
  intro n
  apply integral_congr_ae
  filter_upwards [havg n] with x hx
  simp only [hx]

end JointAnalysis.AN08.D02_04
