import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C02_08
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory Filter Set Specs.D11.Ch07.LusinRealLine
open Specs.JointAnalysis.AN03.C02_09
open scoped Topology ENNReal NNReal

namespace JointAnalysis.AN03.C02_09

private theorem commonCompact {ι : Type} [Countable ι] {E : Set ℝ}
    (hE : NullMeasurableSet E volume) (hfin : volume E < ∞)
    (P : ι → Set ℝ → Prop)
    (good : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ B : Set ℝ, volume B < ENNReal.ofReal δ ∧
      ∀ K ⊆ E \ B, P i K)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ K ⊆ E, IsCompact K ∧ volume (E \ K) < ε ∧ ∀ i, P i K := by
  have hp := (ENNReal.half_pos he).ne'
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable hp ι
  choose B hB hgood using fun i => good i (δ i) (NNReal.coe_pos.mpr (hδ i))
  let N := toMeasurable volume (⋃ i, B i)
  have hN : volume N < ε / 2 := by
    unfold N
    rw [measure_toMeasurable]
    refine (measure_iUnion_le B).trans_lt ((ENNReal.tsum_le_tsum ?_).trans_lt hs)
    intro i
    simpa only [ENNReal.ofReal_coe_nnreal] using (hB i).le
  have hH := hE.diff (measurableSet_toMeasurable volume (⋃ i, B i)).nullMeasurableSet
  obtain ⟨A, hA, hm, hae⟩ := hH.exists_measurable_subset_ae_eq
  have hAE : A ⊆ E := hA.trans sdiff_subset
  obtain ⟨K, hk, hc, hl⟩ := hm.exists_isCompact_sdiff_lt
    ((measure_mono hAE).trans_lt hfin).ne hp
  refine ⟨K, hk.trans hAE, hc, ?_, fun i => hgood i K ?_⟩
  · have heq : A \ K =ᵐ[volume] (E \ N) \ K := by
      filter_upwards [hae] with x hx
      exact propext (and_congr (Iff.of_eq hx) Iff.rfl)
    rw [measure_congr heq] at hl
    have sub : E \ K ⊆ N ∪ ((E \ N) \ K) := by
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · exact Or.inr ⟨⟨hx.1, hxN⟩, hx.2⟩
    exact (measure_mono sub).trans_lt ((measure_union_le _ _).trans_lt
      ((ENNReal.add_lt_add hN hl).trans_eq (ENNReal.add_halves ε)))
  · intro x hx
    exact ⟨hAE (hk hx), fun hb => (hA (hk hx)).2
      (subset_toMeasurable volume _ (mem_iUnion.mpr ⟨i, hb⟩))⟩

private theorem simultaneous_of_lusin (Y : Type) [MetricSpace Y]
    [SecondCountableTopology Y]
    (lusin : ∀ (E : Set ℝ), MeasurableSet[realLebesgueSpace] E →
      ∀ (f : E → Y), @Measurable E Y (realLebesgueSpace.comap Subtype.val) (borel Y) f →
      ∀ ε : ℝ, 0 < ε →
        ∃ (F : Set ℝ) (hFE : F ⊆ E) (g : ℝ → Y),
          IsClosed F ∧ Continuous g ∧
          (volume : Measure ℝ).completion (E \ F) < ENNReal.ofReal ε ∧
          ∀ x : F, g x = f ⟨x, hFE x.property⟩) :
    simultaneous Y := by
  intro E hE hfin μ u v hu hv hlim ε he
  let : MeasurableSpace E := realLebesgueSpace.comap Subtype.val
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have image_measure (s : Set E) : μ s = volume (Subtype.val '' s) :=
    (MeasurableEmbedding.subtype_coe hE).comap_apply (volume : Measure ℝ).completion s
  let : IsFiniteMeasure μ := ⟨by
    rw [image_measure, image_univ, Subtype.range_coe]
    exact hfin⟩
  let C (f : E → Y) (K : Set ℝ) := ContinuousOn f (Subtype.val ⁻¹' K)
  let U (j : ℕ) (K : Set ℝ) := TendstoUniformlyOn (v j) (u j) atTop (Subtype.val ⁻¹' K)
  let P : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ → Set ℝ → Prop :=
    Sum.elim (fun j => C (u j)) (Sum.elim (fun p => C (v p.1 p.2)) U)
  have cont (f : E → Y) (hf : Measurable f) (δ : ℝ) (hd : 0 < δ) :
      ∃ B : Set ℝ, volume B < ENNReal.ofReal δ ∧ ∀ K ⊆ E \ B, C f K := by
    obtain ⟨F, hFE, g, _, hg, hl, heq⟩ := lusin E hE f hf δ hd
    refine ⟨E \ F, hl, fun K hk => ?_⟩
    apply (hg.comp (continuous_subtype_val : Continuous (Subtype.val : E → ℝ))).continuousOn.congr
    intro x hx
    have hxF : x.val ∈ F := by
      by_contra hn
      exact (hk hx).2 ⟨x.property, hn⟩
    exact (heq ⟨x.val, hxF⟩).symm
  have good : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ B : Set ℝ, volume B < ENNReal.ofReal δ ∧
      ∀ K ⊆ E \ B, P i K := by
    rintro (j | (⟨j,n⟩ | j)) δ hd
    · exact cont _ (hu j) δ hd
    · exact cont _ (hv j n) δ hd
    · obtain ⟨η, hη, hηδ⟩ := exists_between (ENNReal.ofReal_pos.mpr hd)
      obtain ⟨N, _, hl, hc⟩ := tendstoUniformlyOn_of_ae_tendsto'
        (fun n => (hv j n).stronglyMeasurable) (hu j).stronglyMeasurable (hlim j) hη
      rw [image_measure] at hl
      refine ⟨Subtype.val '' N, hl.trans_lt hηδ, fun K hk => hc.mono ?_⟩
      intro x hx hn
      exact (hk hx).2 ⟨x, hn, rfl⟩
  obtain ⟨K, hk, hc, hl, hall⟩ := commonCompact hE hfin P good (ENNReal.ofReal_pos.mpr he).ne'
  exact ⟨K, hk, hc, hl, fun j => ⟨hall (.inl j), fun n => hall (.inr (.inl (j,n))),
    hall (.inr (.inr j))⟩⟩

theorem simultaneousReal : Specs.JointAnalysis.AN03.C02_09.simultaneousReal :=
  simultaneous_of_lusin ℝ C02_08.lusin_real

theorem simultaneousComplex : Specs.JointAnalysis.AN03.C02_09.simultaneousComplex :=
  simultaneous_of_lusin ℂ C02_08.lusin_complex

end JointAnalysis.AN03.C02_09
