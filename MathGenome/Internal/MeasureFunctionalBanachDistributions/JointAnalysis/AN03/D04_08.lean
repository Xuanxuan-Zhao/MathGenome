import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_07
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open Set MeasureTheory Topology
open scoped ENNReal

namespace JointAnalysis.AN03.D04_08

open D04_01

universe u v
variable {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X}

theorem analytic_universal (hA : analyticSet A) : universallyMeasurableSet A := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  intro μ hμ
  obtain ⟨_, hc, _, _⟩ := D04_07.outerMeasure_capacity μ
  have he : μ A = sSup (μ '' {K : Set X | K ⊆ A ∧ IsCompact K}) :=
    D04_06.choquet μ.toOuterMeasure hc A hA
  have hn : (μ '' {K : Set X | K ⊆ A ∧ IsCompact K}).Nonempty :=
    ⟨_, ∅, ⟨empty_subset _, isCompact_empty⟩, rfl⟩
  obtain ⟨u, _, hu, hm⟩ := exists_seq_tendsto_sSup hn (OrderTop.bddAbove _)
  choose K hK hk using hm
  let C := ⋃ n, K n
  have hC : MeasurableSet C := MeasurableSet.iUnion fun n => (hK n).2.measurableSet
  have hsub : C ⊆ A := iUnion_subset fun n => (hK n).1
  have heq : μ A ≤ μ C := by
    rw [he]
    apply le_of_tendsto hu
    exact Filter.Eventually.of_forall fun n => (hk n).symm.le.trans
      (measure_mono (subset_iUnion K n))
  have hz : μ (A \ C) = 0 := by
    rw [measure_sdiff hsub hC.nullMeasurableSet (measure_ne_top μ C), tsub_eq_zero_of_le heq]
  change NullMeasurableSet A μ
  simpa [union_sdiff_self, union_eq_self_of_subset_left hsub] using
    hC.nullMeasurableSet.union_null hz

theorem analytic_completion [m : MeasurableSpace X] [b : BorelSpace X]
    (μ : Measure X) [SigmaFinite μ] (hA : analyticSet A) :
    MeasurableSet[eventuallyMeasurableSpace m (ae μ)] A := by
  obtain ⟨ν, hν, hac, _⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  apply NullMeasurableSet.mono_ac _ hac
  have hm := b.measurable_eq
  subst m
  exact analytic_universal hA ν hν

theorem universal_iSup {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y]
    {h : X × Y → EReal} (hh : Measurable[borel (X × Y), borel EReal] h) :
    universallyMeasurable (fun x => ⨆ y, h (x, y)) := by
  have levels (r : EReal) : analyticSet ((fun x => ⨆ y, h (x, y)) ⁻¹' Ioi r) := by
    have e : (fun x => ⨆ y, h (x, y)) ⁻¹' Ioi r = Prod.fst '' (h ⁻¹' Ioi r) := by
      ext x
      change r < (⨆ y, h (x, y)) ↔ _
      rw [lt_iSup_iff]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨(x,y), hy, rfl⟩
      · rintro ⟨⟨x,y⟩, hy, rfl⟩
        exact ⟨y, hy⟩
    rw [e]
    let : MeasurableSpace (X × Y) := borel (X × Y)
    have : BorelSpace (X × Y) := ⟨rfl⟩
    exact D04_03.analytic_projection (D04_03.analytic_of_borel (hh measurableSet_Ioi))
  intro B hB μ hμ
  have hf : Measurable[eventuallyMeasurableSpace (borel X) (ae μ), borel EReal]
      (fun x => ⨆ y, h (x, y)) :=
    measurable_of_Ioi fun r => analytic_universal (levels r) μ hμ
  exact hf hB

end JointAnalysis.AN03.D04_08
