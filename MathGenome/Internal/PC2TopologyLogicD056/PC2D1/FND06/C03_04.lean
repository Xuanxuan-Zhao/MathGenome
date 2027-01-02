import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.MeasureRegular
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

namespace PC2D1.FND06

universe u v

theorem costOfContinuityRegularity :
    Specs.PC2D1.FND06.finiteBorelTight.{u} ∧ Specs.PC2D1.FND06.compactInnerRegular.{u} ∧
      Specs.PC2D1.FND06.universalMeasurabilityTests.{u} :=
  ⟨@finiteBorelTight, @compactInnerRegular, @universalMeasurabilityTests⟩

private theorem compactOpenTest {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {s : Set X} (hs : NullMeasurableSet s μ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ C U : Set X, IsCompact C ∧ IsOpen U ∧ μ Cᶜ ≤ δ ∧
      ∀ x ∈ C, (x ∈ s ↔ x ∈ U) := by
  obtain ⟨A, hA, cA, mA⟩ := compactInnerRegular μ hs _ (ENNReal.half_pos hδ.ne')
  obtain ⟨B, hB, cB, mB⟩ := compactInnerRegular μ hs.compl _ (ENNReal.half_pos hδ.ne')
  refine ⟨A ∪ B, Bᶜ, cA.union cB, cB.isClosed.isOpen_compl, ?_, ?_⟩
  · have hsub : (A ∪ B)ᶜ ⊆ (s \ A) ∪ (sᶜ \ B) := by
      intro x hx
      by_cases h : x ∈ s
      · exact Or.inl ⟨h, fun ha => hx (Or.inl ha)⟩
      · exact Or.inr ⟨h, fun hb => hx (Or.inr hb)⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add mA.le mB.le).trans_eq (ENNReal.add_halves δ)))
  · intro x hx
    exact ⟨fun hsx hb => hB hb hsx, fun hn => hA (hx.resolve_right hn)⟩

theorem lusinCompact {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Y : Type v} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → Y) (hf : NullMeasurable f μ)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ μ Kᶜ < ε ∧ ContinuousOn f K := by
  obtain ⟨b, hb⟩ := exists_seq_basis Y
  obtain ⟨δ, hd, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose C U hc hu hm he using fun n : ℕ =>
    compactOpenTest μ (hf (hb.isOpen (mem_range_self n)).measurableSet) (hd n)
  refine ⟨⋂ n, C n, (hc 0).of_isClosed_subset
    (isClosed_iInter fun n => (hc n).isClosed) (iInter_subset C 0), ?_, ?_⟩
  · rw [compl_iInter]
    exact lt_of_le_of_lt ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hm)) hsum
  · apply hb.continuousOn_iff.mpr
    rintro _ ⟨n, rfl⟩
    refine ⟨U n, hu n, ?_⟩
    ext x
    exact ⟨fun h => ⟨(he n x (mem_iInter.mp h.2 n)).mp h.1, h.2⟩,
      fun h => ⟨(he n x (mem_iInter.mp h.2 n)).mpr h.1, h.2⟩⟩

end PC2D1.FND06
