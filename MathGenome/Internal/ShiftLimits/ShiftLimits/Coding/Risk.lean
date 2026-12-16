import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Risk
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDilate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators

namespace ShiftLimits.Coding.Risk

universe u

open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
open CodingVersionsSpec
open ShiftLimits.Coding.RiskSpec

open private measurable_from_finset
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

theorem selectedTableRisk : SelectedTableRisk.{u} := by
  intro Ω mΩ P O H C₀ hp
  obtain ⟨hm, heq, -⟩ := CodingVersions.tableVersions O H
  refine ⟨?_, heq.mono fun y hy j w ξ s => (hy j (revealedIndices P H C₀ w y ξ s)).2.2.2⟩
  intro j
  let X := Ω × Marks H C₀ × ℝ × ℝ
  let m : MeasurableSpace X := (initial P H).prod
    (inferInstance : MeasurableSpace (Marks H C₀ × ℝ × ℝ))
  let A (x : X) := revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2
  have hA : Measurable[m] A :=
    (@measurable_finset_iff ℤ X m _).mpr (CodingVersions.jointMeasurability O H C₀ hp).1
  apply @measurable_from_finset X ℝ m _ A hA (fun B x => tableRisk O H j B x.1)
  intro B
  have hmean (b : Pattern O B) : Measurable[initial P H] (tableMean O H j B b) := by
    unfold tableMean
    exact (Finset.measurable_sum _ fun a _ => measurable_const.mul (hm j B b a)).div
      (Finset.measurable_sum _ fun a _ => hm j B b a)
  have hR : Measurable[initial P H] (tableRisk O H j B) := by
    unfold tableRisk
    exact Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun a _ =>
      (hm j B b a).mul ((measurable_const.sub (hmean b)).pow_const 2)
  exact hR.comp measurable_fst

private theorem measurable_integral_to_positive_part {X : Type*} [MeasurableSpace X]
    {f : X × ℝ → ℝ} {t : X → ℝ} (hf : Measurable f) (ht : Measurable t) :
    Measurable (fun x => ∫ s in (0 : ℝ)..max (t x) 0, f (x, s)) := by
  have hlimit : Measurable (fun x : X × ℝ => max (t x.1) 0) :=
    (ht.comp measurable_fst).max measurable_const
  have hset : MeasurableSet {x : X × ℝ | x.2 ∈ Set.Ioc (0 : ℝ) (max (t x.1) 0)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd hlimit)
  have hm := (hf.indicator hset).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hm.measurable using 1
  funext x
  rw [intervalIntegral.integral_of_le (le_max_right _ _), ← integral_indicator measurableSet_Ioc]
  rfl

theorem integratedMeasurability : IntegratedMeasurability.{u} := by
  intro Ω mΩ P O H C₀ hp
  let X := Ω × Marks H C₀ × ℝ × ℝ
  let m : MeasurableSpace X := (initial P H).prod
    (inferInstance : MeasurableSpace (Marks H C₀ × ℝ × ℝ))
  change Measurable[m]
    (fun x : X => integratedRisk O H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2)
  have hmap : @Measurable (X × ℝ) X (m.prod inferInstance) m
      (fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.2)) :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk measurable_snd))
  have hr : Measurable[m] (fun x : X => risk O H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2) :=
    (CodingVersions.jointMeasurability O H C₀ hp).2.2.2.1 0
  exact @measurable_integral_to_positive_part X m _ _ (hr.comp hmap) measurable_snd.snd.snd

theorem windowSampling : WindowSampling.{u} := by
  intro Ω mΩ P k H C₀ D₀ hθ
  refine ⟨?_, CodingModel.prefix_absolutelyContinuous P.toPrefixData k⟩
  have : IsProbabilityMeasure (P.M k) := P.probability k
  have : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  have : IsProbabilityMeasure (singleMarkLaw H D₀) :=
    CodingDraws.singleMarkLawProbability H D₀ hθ
  unfold windowSampleLaw marksLaw
  infer_instance

theorem markProbabilityRange : MarkProbabilityRange := by
  intro H D₀ hH hD
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) _,
    (CodingDraws.markProbability_mem_Icc hH hD).2⟩

theorem windowVersions : WindowVersions.{u} :=
  ⟨CodingRisk.mem_window, CodingRisk.offsetLaw_probability, CodingRisk.offsetLaw_ae_mem,
    windowSampling, CodingVersions.tableVersions, CodingVersions.jointMeasurability,
    CodingVersions.selectedVersions, selectedTableRisk, integratedMeasurability⟩

private theorem reference_ae_u_pos {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) :
    ∀ᵐ y ∂P.toPrefixData.reference, 0 < P.u y := by
  rw [CodingModelSpec.PrefixData.reference, Measure.ae_sum_iff]
  intro j
  exact (CodingRisk.prefix_ae_u_pos P _).filter_mono (Measure.ae_smul_measure_le _)

theorem windowProperties : WindowProperties.{u} := by
  intro Ω mΩ P O H hH
  filter_upwards [reference_ae_u_pos P, CodingMarkChange.goodPoints O H,
    CodingVersions.riskComparisons O H, CodingVersions.groupDrops O H,
    CodingDilate.dilationComparisons O H hH] with y hu hgood hr hg hd
  refine ⟨hu, hgood, ?_⟩
  intro C₀ ξ hξ w hw
  have hc := hr 0
  have hw₀ : ∀ p, 0 ≤ w p := fun p => (hw p).1
  refine ⟨fun s => hc.1 _, (hc.2.2.2.2 C₀ w w ξ).1,
    (hc.2.2.2.2 C₀ w w ξ).2.2 rfl hH hu hξ hw₀, ?_,
    fun s => ⟨(hg C₀ w ξ).1 0 s, (hg C₀ w ξ).2.2.1 0 s⟩,
    (hg C₀ w ξ).2.1 0, ((hg C₀ w ξ).2.2.2.1 hH hu hξ hw₀).2, ?_⟩
  · intro w' hww'
    exact ⟨(hc.2.2.2.2 C₀ w w' ξ).2.1 hww', (hg C₀ w ξ).2.2.2.2 w' hww'⟩
  · intro hp p
    exact hd C₀ hp p w hw ξ hξ

theorem prescribedMark : PrescribedMark.{u} := by
  intro Ω mΩ P O H hH
  filter_upwards [reference_ae_u_pos P, CodingMarkChange.goodPoints O H] with y hu hy
  intro C₀ D₀ p ξ hξ t
  exact ⟨fun w => CodingMarkChange.continuousMarkChange O H C₀ p y hy ξ t w,
    CodingMarkChange.markChange O H C₀ D₀ p y hy ξ t hH hu hξ⟩

theorem codingRisk : RiskSpec.CodingRisk.{u} :=
  ⟨windowVersions, windowProperties, markProbabilityRange, CodingVersions.tiedGroups, prescribedMark⟩

end ShiftLimits.Coding.Risk
