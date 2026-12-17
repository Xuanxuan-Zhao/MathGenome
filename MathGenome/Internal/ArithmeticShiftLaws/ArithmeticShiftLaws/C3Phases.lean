import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.C3Phases
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PhaseConcentration

open Filter MeasureTheory OrdinaryV89 ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.C3Phases

noncomputable section

universe u

abbrev readableWord : C3PhasesSpecs.readableWordType := @C3PhasesSpecs.readableWordValue

private theorem readableWord_iff {Ω : Type u} [MeasurableSpace Ω]
    {M : CodingModelSpec.PrefixModel Ω} (V : CodingObservableSpec.Observable M)
    {κ : ℝ} {N : ℕ} (a : CTables.Table κ N) (hκ : 0 < κ) (f : CodingPhaseSpec.Word a Ω)
    (h : CTablesSpecs.paddedInformationValue V a hκ = CodingBackgroundSpec.information V a hκ) :
    readableWord V a hκ f ↔ CodingPhaseSpec.ReadableWord V a hκ f := by
  unfold readableWord C3PhasesSpecs.readableWordValue
  rw [h]

theorem first : C3PhasesSpecs.firstStatement.{u} := by
  intro Ω _ M V κ hκ hκ₁ B hB E hE ε hε
  filter_upwards [PhaseConcentration.first V κ hκ hκ₁ B hB E hE ε hε,
    CTables.paddedInformationEq.{u} κ hκ hκ₁ B hB] with N hfirst hinfo
  intro hN a T A d hd hdE f hf hb
  exact hfirst hN a T A d hd hdE f
    (fun v => (readableWord_iff V a hκ (f v) (hinfo a V)).mp (hf v)) hb

theorem pair : C3PhasesSpecs.pairStatement.{u} := by
  intro Ω _ M V κ hκ hκ₁ B hB E hE ε hε
  filter_upwards [PhaseConcentration.pair V κ hκ hκ₁ B hB E hE ε hε,
    CTables.paddedInformationEq.{u} κ hκ hκ₁ B hB] with N hpair hinfo
  intro hN a T A A' hne d hd hdE f hf hb
  exact hpair hN a T A A' hne d hd hdE f
    (fun v t => (readableWord_iff V a hκ (f v t) (hinfo a V)).mp (hf v t)) hb

theorem cross : C3PhasesSpecs.crossStatement.{u} := by
  intro Ω _ M V κ hκ hκ₁ B hB E hE ε hε
  filter_upwards [PhaseConcentration.cross V κ hκ hκ₁ B hB E hE ε hε,
    CTables.paddedInformationEq.{u} κ hκ hκ₁ B hB] with N hcross hinfo
  intro hN a T A A' hne d hd hdE
  obtain ⟨hA', h⟩ := hcross hN a T A A' hne d hd hdE
  exact ⟨hA', fun f hf hb => h f
    (fun v => (readableWord_iff V a hκ (f v) (hinfo a V)).mp (hf v)) hb⟩

theorem weighted : C3PhasesSpecs.weightedStatement.{u} := by
  intro Ω _ M V κ hκ hκ₁ B hB ε hε
  filter_upwards [PhaseConcentration.weighted V κ hκ hκ₁ B hB ε hε,
    CTables.paddedInformationEq.{u} κ hκ hκ₁ B hB] with N hweighted hinfo
  intro hN a C A
  obtain ⟨hA, hD, h⟩ := hweighted hN a C A
  exact ⟨hA, hD, fun f hf hb =>
    h f ((readableWord_iff V a hκ f (hinfo a V)).mp hf) hb⟩

theorem firstLarge : C3PhasesSpecs.firstLargeStatement.{u} := by
  intro Ω _ M V κ hκ hκ₁ B hB E hE H hH ε hε
  filter_upwards [PhaseConcentration.firstLarge V κ hκ hκ₁ B hB E hE H hH ε hε,
    CTables.paddedInformationEq.{u} κ hκ hκ₁ B hB] with N hfirst hinfo
  intro hN a T A d hd hdE f hf hb
  exact hfirst hN a T A d hd hdE f
    (fun v => (readableWord_iff V a hκ (f v) (hinfo a V)).mp (hf v)) hb

theorem frozenTail : C3PhasesSpecs.frozenTailStatement.{u} :=
  PhaseConcentration.backgroundTail

open CodingModelSpec (PrefixData)
open CodingPhaseSpec (FamilyAt)
open CodingPhaseSingleSpec (background discrepancy phaseDifference phaseLaw phases Values)
open CodingRowsSpec (phase)
open Set
open scoped ENNReal MeasureTheory

/-- Restricting to any event from the conditioning field leaves the phase law
unchanged in every fiber of a background-measurable statistic. -/
private theorem restrictedProduct {Ω X Y : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {x : Ω → X} {z : Ω → Y} {S : Set Ω}
    (hx : Measurable[m] x) (hxa : AEMeasurable x (μ.restrict S))
    (hz : Measurable z) (hS : MeasurableSet[m] S)
    (hlaw : CodingInvariantSpec.ConstantConditionalLaw μ m z ν) :
    (μ.restrict S).map (fun y => (x y, z y)) = ((μ.restrict S).map x).prod ν := by
  symm
  apply Measure.prod_eq
  intro U V hU hV
  have he := congrArg (fun ρ : Measure Y => ρ V) (hlaw (x ⁻¹' U ∩ S) ((hx hU).inter hS))
  rw [Measure.map_apply hz hV, Measure.restrict_apply (hz hV),
    Measure.smul_apply, smul_eq_mul] at he
  rw [Measure.map_apply_of_aemeasurable (hxa.prodMk hz.aemeasurable) (hU.prod hV),
    Measure.map_apply_of_aemeasurable hxa hU]
  change μ.restrict S (x ⁻¹' U ∩ z ⁻¹' V) = μ.restrict S (x ⁻¹' U) * ν V
  rw [Measure.restrict_apply₀ (hxa.nullMeasurable hU),
    Measure.restrict_apply₀ ((hxa.nullMeasurable hU).inter (hz hV).nullMeasurableSet)]
  simpa only [inter_left_comm, inter_comm, inter_assoc] using he

open private basePhase_measurable phases_measurable isProbability_phaseLaw
  phaseDifference_actual measurable_phaseDifference
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhaseSingle

set_option maxHeartbeats 600000 in
theorem backgroundTail : C3PhasesSpecs.backgroundTailStatement.{u} := by
  classical
  intro κ hκ hκ₁ B hB E hE H hH
  obtain ⟨c, hc, htail⟩ := PhaseConcentration.fixedTail κ hκ hκ₁ B hB E hE H hH
  let D := (insert 1 E).sup id
  refine ⟨c, hc, ?_⟩
  filter_upwards [htail, CodingPhaseSingle.revealedLaw.{u} κ hκ hκ₁ B hB,
    CodingFamilies.separation κ hκ hκ₁ B hB, eventually_ge_atTop D]
    with N ht hl hsep hD
  intro hN a A d hd hdE Ω mΩ P T
  dsimp only
  intro f hf hb S hS
  let F := FamilyAt B a A
  let L := N * CodingTableSpec.scale a
  let cutoff := CodingBackgroundSpec.longCutoff a T
  let μ := P.M cutoff
  let bg := CodingBackgroundSpec.initialInformation P a
  let : MeasurableSpace Ω := mΩ
  let δ := (N : ℝ) ^ (-1 / 8 : ℝ)
  let τ := 2 * Real.exp (-c * (CodingTableSpec.scale a : ℝ) /
    ((N : ℝ) * Real.log (CodingTableSpec.scale a : ℝ)))
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero L := ⟨Nat.mul_ne_zero hN.ne' (by dsimp [L, CodingTableSpec.scale]; positivity)⟩
  let : IsProbabilityMeasure μ := P.probability cutoff
  let : IsProbabilityMeasure (phaseLaw F) := isProbability_phaseLaw F
  have hdN : d ≤ N := (Finset.le_sup (f := id) hdE).trans hD
  have hbg : bg ≤ background P a ∅ := le_sup_left
  have hβ : Measurable[bg] (fun y => phase d (P.z y)) := by
    apply (basePhase_measurable P a ∅ hdN).mono _ le_rfl
    have he : background P a ∅ = bg := by
      unfold background bg
      apply sup_eq_left.mpr
      exact Measurable.comap_le (by
        convert (measurable_const (a := fun v : ↥(∅ : Finset Nat.Primes) => (Finset.notMem_empty v.val v.property).elim))
          using 1
        funext y v
        exact (Finset.notMem_empty v.val v.property).elim)
    exact he.le
  let X := Fin d × (↥F → Fin L → ℝ)
  let x (y : Ω) : X := (phase d (P.z y), fun v i => f v y i)
  let z := phases P F
  have hx : Measurable[bg] x := by
    let : MeasurableSpace Ω := bg
    exact hβ.prodMk (Measurable.of_eval fun v => Measurable.of_eval fun i => hf v i)
  have hz : Measurable z := phases_measurable P F
  have hnull (U : Set Ω) (hU : MeasurableSet[bg] U) : NullMeasurableSet U μ := by
    obtain ⟨U', hU', he⟩ := CTables.initialInformationLeCompleted P a U hU
    exact ⟨U', hU', (CodingModel.prefix_absolutelyContinuous P cutoff).ae_le he⟩
  have hxμ : AEMeasurable x μ := NullMeasurable.aemeasurable fun U hU => hnull _ (hx hU)
  have hjoint : (μ.restrict S).map (fun y => (x y, z y)) =
      ((μ.restrict S).map x).prod (phaseLaw F) :=
    restrictedProduct (hx.mono hbg le_rfl) hxμ.restrict hz (hbg _ hS)
      (hl a A ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _) P T)
  let g (p : X × Values F) :=
    (∑ v : ↥F, phaseDifference p.1.1 (p.2 v) (p.1.2 v)) / (F.card : ℝ)
  have hg : Measurable g := by
    apply Measurable.div_const
    refine Finset.measurable_sum _ fun v _ => ?_
    have ha : Measurable (fun p : X × Values F => p.2 v) :=
      (measurable_pi_apply v).comp measurable_snd
    have hb : Measurable (fun p : X × Values F => p.1.2 v) :=
      (measurable_pi_apply v).comp (measurable_snd.comp measurable_fst)
    exact (measurable_phaseDifference (L := L) (d := d) (v := v.val.val)).comp
      ((measurable_fst.comp measurable_fst).prodMk (ha.prodMk hb))
  have hg_actual (y : Ω) : g (x y, z y) = discrepancy P F L d f y := by
    unfold g discrepancy
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    let : NeZero v.val.val := ⟨v.val.property.ne_zero⟩
    have hv : d.Coprime v.val.val := by
      rw [Nat.coprime_comm, v.val.property.coprime_iff_not_dvd]
      intro hdiv
      have hlarge := (hsep a).2 (.inr (.inr A)) v.val v.property
      have hNle : N ≤ (2 * N)^3 :=
        (show N ≤ 2 * N by omega).trans (Nat.le_self_pow (by decide) _)
      exact (not_lt_of_ge ((Nat.le_of_dvd hd hdiv).trans (hdN.trans hNle))) hlarge
    exact phaseDifference_actual hv (P.z y) (f v y)
  let K : Set (X × Values F) := {p | δ < |g p|}
  have hK : MeasurableSet K := measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have hsection (b : X) (hb' : ∀ v i, |b.2 v i| ≤ H * (N : ℝ) ^ (3 / 8 : ℝ)) :
      phaseLaw F (Prod.mk b ⁻¹' K) ≤ ENNReal.ofReal τ := by
    rw [← ofReal_measureReal (measure_ne_top (phaseLaw F) (Prod.mk b ⁻¹' K))]
    exact ENNReal.ofReal_le_ofReal (ht a A d hdE b.1 b.2 hb')
  have hgood : ∀ᵐ b ∂(μ.restrict S).map x,
      phaseLaw F (Prod.mk b ⁻¹' K) ≤ ENNReal.ofReal τ := by
    rw [ae_map_iff hxμ.restrict (measurableSet_le (measurable_measure_prodMk_left hK)
      measurable_const)]
    exact Eventually.of_forall fun y => hsection (x y) fun v i => hb v y i
  change μ (S ∩ {y | δ < |discrepancy P F L d f y|}) ≤ μ S * ENNReal.ofReal τ
  simp_rw [← hg_actual]
  change μ (S ∩ ((fun y => (x y, z y)) ⁻¹' K)) ≤ _
  rw [inter_comm, ← Measure.restrict_apply₀' (hnull S hS),
    ← Measure.map_apply_of_aemeasurable (hxμ.restrict.prodMk hz.aemeasurable) hK,
    hjoint, Measure.prod_apply hK]
  calc
    _ ≤ lintegral ((μ.restrict S).map x) (fun _ => ENNReal.ofReal τ) := lintegral_mono_ae hgood
    _ = _ := by rw [lintegral_const, Measure.map_apply_of_aemeasurable hxμ.restrict
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, mul_comm]

end

end ArithmeticShiftLaws.C3Phases
