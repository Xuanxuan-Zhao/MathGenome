import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.LoebPremeasure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.InternalEnvelope
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_05

open Set MeasureTheory MeasurableSpace Filter
open scoped ENNReal Topology
namespace JointAnalysis.Loeb.InternalMass
universe u

theorem loebExtension :
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∃ ν : @Measure (realize Ω) (generateFrom M.algebra),
      ν univ < ∞ ∧ (∀ A ∈ M.algebra, ν A = M.cost A) ∧
      (∀ ρ : @Measure (realize Ω) (generateFrom M.algebra),
        (∀ A ∈ M.algebra, ρ A = M.cost A) → ρ = ν) ∧
      ν.completion.toOuterMeasure = @Measure.toOuterMeasure _ (generateFrom M.algebra) ν ∧
      (∀ E : Set (realize Ω), ν.completion E =
        ⨅ B ∈ M.algebra, ⨅ (_ : E ⊆ B), M.cost B) ∧
      ∀ E : Set (realize Ω),
        MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] E ↔
        ∀ ε : ℝ, 0 < ε → ∃ A ∈ M.algebra, ∃ B ∈ M.algebra,
          A ⊆ E ∧ E ⊆ B ∧ M.cost (B \ A) < ENNReal.ofReal ε := by
  intro U S _ Ω M hU
  let _ : MeasurableSpace (realize Ω) := generateFrom M.algebra
  obtain ⟨ν, hfin, agree, uniq, covers⟩ := M.costExtension hU
  have above (E : Set (realize Ω)) (t : ℝ≥0∞) (ht : ν E < t) :
      ∃ B ∈ M.algebra, E ⊆ B ∧ M.cost B < t := by
    obtain ⟨r, hr, hrt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    rw [covers] at hr
    simp only [iInf_lt_iff] at hr
    obtain ⟨F, hf, he, hs⟩ := hr
    obtain ⟨B, hb, hsub, _, hcost⟩ := M.internalEnvelope hU F hf r
      (by rwa [ENNReal.ofReal_coe_nnreal])
    rw [ENNReal.ofReal_coe_nnreal] at hcost
    exact ⟨trace Ω B, ⟨B, hb, rfl⟩, he.trans hsub, hcost.trans_lt hrt⟩
  refine ⟨ν, hfin, agree, uniq, rfl, ?_, ?_⟩
  · intro E
    change ν E = _
    apply le_antisymm
    · exact le_iInf fun B => le_iInf fun hb => le_iInf fun he =>
        (measure_mono (μ := ν) he).trans_eq (agree B hb)
    · by_contra! h
      obtain ⟨B, hb, he, hlt⟩ := above E _ h
      apply (not_le.mpr hlt)
      exact iInf_le_of_le B (iInf_le_of_le hb (iInf_le _ he))
  intro E
  constructor
  · intro hE ε hε
    change NullMeasurableSet E ν at hE
    have hp := half_pos hε
    have approx (T : Set (realize Ω)) (hm : NullMeasurableSet T ν) :
        ∃ B ∈ M.algebra, T ⊆ B ∧ ν (B \ T) < ENNReal.ofReal (ε / 2) := by
      have hf : ν T ≠ ∞ := ((measure_mono (subset_univ T)).trans_lt hfin).ne
      obtain ⟨B, hb, hs, hc⟩ := above T _
        (ENNReal.lt_add_right hf (ENNReal.ofReal_pos.mpr hp).ne')
      refine ⟨B, hb, hs, ?_⟩
      rw [measure_sdiff hs hm hf, ENNReal.sub_lt_iff_lt_right hf (measure_mono hs),
        agree B hb, add_comm]
      exact hc
    obtain ⟨B, hb, heb, hB⟩ := approx E hE
    obtain ⟨C, hc, hec, hC⟩ := approx Eᶜ hE.compl
    have ha := M.algebra_laws.2.1 C hc
    refine ⟨Cᶜ, ha, B, hb, compl_subset_comm.mp hec, heb, ?_⟩
    rw [← agree _ (M.isSetAlgebra.sdiff_mem hb ha)]
    have sub : B \ Cᶜ ⊆ (B \ E) ∪ (C \ Eᶜ) := by
      intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inr ⟨not_not.mp hx.2, fun h => h hxE⟩
      · exact Or.inl ⟨hx.1, hxE⟩
    refine ((measure_mono sub).trans (measure_union_le _ _)).trans_lt ?_
    simpa only [← ENNReal.ofReal_add hp.le hp.le, add_halves] using ENNReal.add_lt_add hB hC
  · intro h
    apply (JointAnalysis.AN03.C01_05.completion_iff ν E).mpr
    obtain ⟨δ, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose A ha B hb hA hB herr using fun n => h (δ n) (hp n)
    refine ⟨⋃ n, A n, ⋂ n, B n,
      MeasurableSet.iUnion (fun n => measurableSet_generateFrom (ha n)),
      MeasurableSet.iInter (fun n => measurableSet_generateFrom (hb n)),
      iUnion_subset hA, subset_iInter hB, ?_⟩
    apply le_zero_iff.mp
    have ht' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at ht'
    apply ge_of_tendsto ht'
    refine Eventually.of_forall fun n => ?_
    have sub : (⋂ i, B i) \ (⋃ i, A i) ⊆ B n \ A n :=
      sdiff_subset_sdiff (iInter_subset B n) (subset_iUnion A n)
    exact (measure_mono sub).trans ((agree _ (M.isSetAlgebra.sdiff_mem (hb n) (ha n))).le.trans
      (herr n).le)

end JointAnalysis.Loeb.InternalMass
