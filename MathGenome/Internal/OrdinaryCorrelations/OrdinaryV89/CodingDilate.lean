import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDilate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScores
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingDilate

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingVersionsSpec CodingTransportSpec

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}

open private le_aeClosure closure_le closure_sup closure_invariant_sup
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
open private uniform_map haar_map phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private prefixCompletion prefixCompletion_probability prefixCompletion_ae_iff
  prefixCompletion_apply integrable_square initial_le_finite from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private def scaledIndices (a : ℕ+) (A : Finset ℤ) : Finset ℤ :=
  A.image fun i => (a.val : ℤ) * i

private theorem reference_ae_of_prefix {P : PrefixModel Ω} {Q : Ω → Prop}
    (h : ∀ k, ∀ᵐ y ∂P.M k, Q y) :
    ∀ᵐ y ∂P.toPrefixData.reference, Q y := by
  unfold PrefixData.reference
  rw [Measure.ae_sum_iff]
  intro n
  exact (h _).filter_mono (Measure.ae_smul_measure_le _)

private theorem shift_dilate (P : PrefixModel Ω) (a : ℕ+) (i : ℤ) (y : Ω) :
    shift P ((a.val : ℤ) * i) (P.D a y) = P.D a (shift P i y) := by
  let e : Equiv.Perm Ω := P.S.toEquiv
  let f := P.D a
  have h : Function.Semiconj f (e : Ω → Ω) ((e ^ a.val : Equiv.Perm Ω) : Ω → Ω) :=
    fun x => congrFun (P.toPrefixData.dilate_shift a) x
  have hn (n : ℕ) : Function.Semiconj f (e ^ n : Equiv.Perm Ω)
      ((e ^ a.val : Equiv.Perm Ω) ^ n : Equiv.Perm Ω) := h.iterate_right n
  change (e ^ ((a.val : ℤ) * i)) (f y) = f ((e ^ i) y)
  rw [zpow_mul, zpow_natCast]
  cases i with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (hn n y).symm
  | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc]
      apply (((e ^ a.val : Equiv.Perm Ω) ^ (n + 1))).injective
      change (((e ^ a.val : Equiv.Perm Ω) ^ (n + 1))) _ =
        (((e ^ a.val : Equiv.Perm Ω) ^ (n + 1))) _
      rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
        ← hn (n + 1), Equiv.apply_symm_apply]

private theorem letter_dilate (O : Observable P) (a : ℕ+) :
    ∀ᵐ y ∂P.toPrefixData.reference, ∀ i : ℤ,
      letter O ((a.val : ℤ) * i) (P.D a y) = O.χ a * letter O i y := by
  apply ae_all_iff.mpr
  intro i
  have h := (CodingObservable.shift_preserves P i).2.quasiMeasurePreserving.ae (O.dilate a)
  exact h.mono fun y hy => by
    simpa only [letter, comp_apply, shift_dilate] using hy

private theorem completed_dilate_measurable (P : PrefixModel Ω) (a : ℕ+) :
    Measurable[P.toPrefixData.completedSpace, P.toPrefixData.completedSpace] (P.D a) := by
  intro E hE
  exact NullMeasurableSet.preimage hE (CodingObservable.dilation_nonsingular P a)

private theorem original_dilate_apply (P : PrefixModel Ω) (a : ℕ+) (k : Cutoff)
    {E : Set Ω} (hE : NullMeasurableSet E P.toPrefixData.reference) :
    P.M k (P.D a ⁻¹' E) =
      (a.val : ℝ≥0∞) * P.M (scaleCutoff a k) (E ∩ P.toPrefixData.phase a) := by
  have hd := P.toPrefixData.measurable_D a
  have hn : NullMeasurableSet E (Measure.map (P.D a) (P.M k)) :=
    hE.mono_ac (((CodingModel.prefix_absolutelyContinuous P.toPrefixData k).map hd).trans
      (CodingObservable.dilation_nonsingular P a).absolutelyContinuous)
  rw [← Measure.map_apply₀ hd.aemeasurable hn, P.dilation_law a k,
    ProbabilityTheory.cond, phase_mass, inv_inv, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (CodingModel.measurable_phase P.toPrefixData a)]

set_option maxHeartbeats 500000 in
private theorem completed_dilate_law (P : PrefixModel Ω) (a : ℕ+) (k : Cutoff) :
    @MeasurePreserving Ω Ω P.toPrefixData.completedSpace P.toPrefixData.completedSpace
      (P.D a) (prefixCompletion P k)
      ((a.val : ℝ≥0∞) • (prefixCompletion P (scaleCutoff a k)).restrict
        (P.toPrefixData.phase a)) := by
  let Q := P.toPrefixData
  let m : MeasurableSpace Ω := Q.completedSpace
  let : MeasurableSpace Ω := mΩ
  have hd := completed_dilate_measurable P a
  have he : MeasurableSet[m] (Q.phase a) :=
    (CodingModel.measurable_phase Q a).nullMeasurableSet
  refine @MeasurePreserving.mk Ω Ω m m _ _ _ hd
    (@Measure.ext Ω m _ _ fun E hE => ?_)
  have hleft := @Measure.map_apply Ω Ω m m (prefixCompletion P k) (P.D a) hd E hE
  have hright := @Measure.restrict_apply Ω m (prefixCompletion P (scaleCutoff a k))
    (Q.phase a) E hE
  rw [hleft, Measure.smul_apply, hright, smul_eq_mul]
  rw [prefixCompletion_apply P k _ (hd hE),
    prefixCompletion_apply P (scaleCutoff a k) _ (hE.inter he)]
  exact original_dilate_apply P a k hE

omit mΩ in
private theorem condExp_dilate {m₀ m n : MeasurableSpace Ω} {μ ν : @Measure Ω m₀}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : Ω → Ω} {E : Set Ω} {c : ℝ≥0∞}
    (hD : @MeasurePreserving Ω Ω m₀ m₀ D μ (c • ν.restrict E)) (hc : c ≠ ∞)
    (hm : m ≤ m₀) (hn : n ≤ m₀) (hE : MeasurableSet[n] E)
    (hread : n.comap D ≤ m) (htest : m ≤ @aeClosure Ω m₀ μ (n.comap D))
    {f : Ω → ℝ} (hf : Integrable f ν) :
    ν[f | n] ∘ D =ᵐ[μ] μ[f ∘ D | m] := by
  let : MeasurableSpace Ω := m₀
  let ν' := c • ν.restrict E
  have hf' : Integrable f ν' := hf.restrict.smul_measure hc
  have hg' : Integrable (ν[f | n]) ν' := integrable_condExp.restrict.smul_measure hc
  have hg : Integrable (ν[f | n] ∘ D) μ := hD.integrable_comp_of_integrable hg'
  have hmeas : Measurable[m] (ν[f | n] ∘ D) :=
    stronglyMeasurable_condExp.measurable.comp (Measurable.of_comap_le hread)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hD.integrable_comp_of_integrable hf')
    (fun _ _ _ => hg.integrableOn) (fun A hA _ => ?_) hmeas.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨_, ⟨B, hB, rfl⟩, hAB⟩ := htest A hA
  have hset (g : Ω → ℝ) (hg : Integrable g ν') :
      ∫ x in D ⁻¹' B, (g ∘ D) x ∂μ = ∫ x in B, g x ∂ν' := by
    rw [← integral_indicator (hD.measurable (hn B hB)), ← integral_indicator (hn B hB)]
    change ∫ x, (B.indicator g ∘ D) x ∂μ = _
    change Integrable g (c • ν.restrict E) at hg
    dsimp only [ν']
    rw [← hD.map_eq] at hg ⊢
    exact (integral_map hD.measurable.aemeasurable
      ((hg.indicator (hn B hB)).aestronglyMeasurable)).symm
  rw [setIntegral_congr_set hAB, setIntegral_congr_set (f := f ∘ D) hAB,
    hset _ hg', hset _ hf']
  dsimp only [ν']
  simp only [Measure.restrict_smul, integral_smul_measure, 
    Measure.restrict_restrict (hn B hB)]
  exact congrArg (c.toReal • ·) (setIntegral_condExp hn hf (hB.inter hE))

private theorem read_dilate (P : PrefixModel Ω) (a : ℕ+) (H : ℕ) :
    aeClosure P.toPrefixData.reference ((initial P H).comap (P.D a)) = initial P H :=
  (CodingTransport.dilationInformation P a H).2.1

private theorem signed_comap {μ : Measure Ω} {f g : Ω → ℝ} {c : ℝ}
    (hc : c = -1 ∨ c = 1) (hfg : f =ᵐ[μ] fun x => c * g x) :
    aeClosure μ (MeasurableSpace.comap f inferInstance) =
      aeClosure μ (MeasurableSpace.comap g inferInstance) := by
  have hc' : c * c = 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have hg : g =ᵐ[μ] fun x => c * f x := hfg.mono fun x hx => by
    dsimp only at hx ⊢
    rw [hx, ← mul_assoc, hc', one_mul]
  have incl {f g : Ω → ℝ} (h : f =ᵐ[μ] fun x => c * g x) :
      MeasurableSpace.comap f inferInstance ≤
        aeClosure μ (MeasurableSpace.comap g inferInstance) := by
    rintro _ ⟨B, hB, rfl⟩
    have hm : Measurable (fun x : ℝ => c * x) := measurable_const.mul measurable_id
    exact ⟨g ⁻¹' ((fun x : ℝ => c * x) ⁻¹' B), ⟨_, hm hB, rfl⟩,
      h.mono fun x hx => by simp only [mem_preimage, hx]⟩
  exact le_antisymm (closure_le (incl hfg)) (closure_le (incl hg))

private theorem finite_read_dilate (O : Observable P) (H : ℕ) (a : ℕ+) (A : Finset ℤ) :
    aeClosure P.toPrefixData.reference
      ((finiteInformation O H (scaledIndices a A)).comap (P.D a)) = finiteInformation O H A := by
  classical
  let ρ := P.toPrefixData.reference
  let f := P.D a
  let L : MeasurableSpace Ω := initial P H
  let : MeasurableSpace Ω := mΩ
  let obs (i : ℤ) := MeasurableSpace.comap (letter O i) inferInstance
  have he (i : ℤ) : aeClosure ρ ((obs ((a.val : ℤ) * i)).comap f) = aeClosure ρ (obs i) := by
    dsimp only [obs, f]
    rw [MeasurableSpace.comap_comp]
    exact signed_comap (O.sign a) ((letter_dilate O a).mono fun x hx => hx i)
  have hm₁ :
      (⨆ i : scaledIndices a A, (obs i.val).comap f) ≤ aeClosure ρ (⨆ i : A, obs i.val) := by
    apply iSup_le
    intro j
    obtain ⟨i, hi, hj⟩ := Finset.mem_image.mp j.property
    rw [← hj]
    exact (le_aeClosure ρ _).trans ((le_of_eq (he i)).trans
      (closure_le ((le_iSup (fun k : A => obs k.val) ⟨i, hi⟩).trans (le_aeClosure ρ _))))
  have hm₂ :
      (⨆ i : A, obs i.val) ≤ aeClosure ρ (⨆ i : scaledIndices a A, (obs i.val).comap f) := by
    apply iSup_le
    intro i
    let j : scaledIndices a A := ⟨(a.val : ℤ) * i.val, Finset.mem_image_of_mem _ i.property⟩
    exact (le_aeClosure ρ _).trans ((le_of_eq (he i.val).symm).trans
      (closure_le ((le_iSup (fun k : scaledIndices a A => (obs k.val).comap f) j).trans
        (le_aeClosure ρ _))))
  have hL := read_dilate P a H
  have hs : aeClosure ρ (L.comap f ⊔ ⨆ i : scaledIndices a A, (obs i.val).comap f) =
      aeClosure ρ (L ⊔ ⨆ i : A, obs i.val) :=
    le_antisymm (closure_sup ((le_aeClosure ρ _).trans ((le_of_eq hL).trans (le_aeClosure ρ _))) hm₁)
      (closure_sup (le_of_eq hL.symm) hm₂)
  unfold finiteInformation
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  exact hs.trans (closure_invariant_sup P.toPrefixData _ (le_sup_left.trans le_sup_left))

private theorem prefix_ac_completion (P : PrefixModel Ω) (k : Cutoff) :
    prefixCompletion P k ≪ reference P := by
  intro S hS
  have hm : MeasurableSet[P.toPrefixData.completedSpace] S :=
    NullMeasurableSet.of_null hS
  rw [prefixCompletion_apply P k S hm]
  exact CodingModel.prefix_absolutelyContinuous P.toPrefixData k hS

private theorem prefix_finite_versions (O : Observable P) (H : ℕ) (A : Finset ℤ)
    (k : Cutoff) :
    let μ := prefixCompletion P k
    let l := letter O 0
    let pred := finitePrediction O H 0 A
    let err := fun y => (l y - pred y) ^ 2
    pred =ᵐ[μ] μ[l | finiteInformation O H A] ∧
      finiteRisk O H 0 A =ᵐ[μ] μ[err | initial P H] := by
  dsimp only
  let μ := prefixCompletion P k
  have h := (CodingVersions.tableVersions O H).2.1
  have hk := (CodingVersions.tableVersions O H).2.2 k
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData k)
  have hb := (CodingModel.prefix_absolutelyContinuous P.toPrefixData k).ae_le h
  have hm := CodingRisk.finiteInformation_le_completed O H A
  have hL := CodingModel.information_le_completed P.toPrefixData H
  have hep : finitePrediction O H 0 A =ᵐ[μ]
      μ[letter O 0 | finiteInformation O H A] := by
    apply (prefixCompletion_ae_iff P k
      (measurableSet_eq_fun
        (stronglyMeasurable_condExp.measurable.mono hm le_rfl)
        (stronglyMeasurable_condExp.measurable.mono hm le_rfl))).mpr
    filter_upwards [hb, hk] with x hbx hkx
    exact (hbx 0 A).2.2.1.symm.trans (hkx 0 A).2.1
  have htp : tablePrediction O H 0 A =ᵐ[μ] finitePrediction O H 0 A :=
    (prefix_ac_completion P k).ae_le (h.mono fun x hx => (hx 0 A).2.2.1)
  refine ⟨hep, ?_⟩
  have hr : finiteRisk O H 0 A =ᵐ[μ] μ[(fun x =>
      (letter O 0 x - tablePrediction O H 0 A x) ^ 2) | initial P H] := by
    apply (prefixCompletion_ae_iff P k
      (measurableSet_eq_fun
        (stronglyMeasurable_condExp.measurable.mono hL le_rfl)
        (stronglyMeasurable_condExp.measurable.mono hL le_rfl))).mpr
    filter_upwards [hb, hk] with x hbx hkx
    exact (hbx 0 A).2.2.2.symm.trans (hkx 0 A).2.2
  exact hr.trans (condExp_congr_ae (htp.mono fun x hx => by dsimp only; rw [hx]))

private theorem condExp_at_dilation (P : PrefixModel Ω) (a : ℕ+) (k : Cutoff)
    {m n : MeasurableSpace Ω} :
    let _ : MeasurableSpace Ω := mΩ
    ∀ (_hm : m ≤ P.toPrefixData.completedSpace)
    (_hn : n ≤ P.toPrefixData.completedSpace)
    (_hE : MeasurableSet[n] (P.toPrefixData.phase a))
    (_h : @aeClosure Ω mΩ P.toPrefixData.reference (n.comap (P.D a)) = m)
    {f : Ω → ℝ} (_hf : Integrable f (prefixCompletion P (scaleCutoff a k))),
    (prefixCompletion P (scaleCutoff a k))[f | n] ∘ P.D a
      =ᵐ[prefixCompletion P k] (prefixCompletion P k)[f ∘ P.D a | m] := by
  dsimp only
  intro hm hn hE h f hf
  let : MeasurableSpace Ω := mΩ
  let := prefixCompletion_probability P k
  let := prefixCompletion_probability P (scaleCutoff a k)
  apply condExp_dilate (completed_dilate_law P a k) (ENNReal.natCast_ne_top _) hm hn hE
    ((le_aeClosure P.toPrefixData.reference _).trans (le_of_eq h)) _ hf
  intro A hA
  obtain ⟨B, hB, he⟩ := (le_of_eq h.symm) A hA
  exact ⟨B, hB, (prefix_ac_completion P k).ae_le he⟩

private theorem fixed_risk_dilate (O : Observable P) (H : ℕ) (a : ℕ+)
    (hE : MeasurableSet[initial P H] (P.toPrefixData.phase a)) (A : Finset ℤ) :
    ∀ᵐ y ∂P.toPrefixData.reference,
      finiteRisk O H 0 (scaledIndices a A) (P.D a y) = finiteRisk O H 0 A y := by
  apply reference_ae_of_prefix
  intro k
  let k' := scaleCutoff a k
  let μ := prefixCompletion P k
  let ν := prefixCompletion P k'
  let f := P.D a
  let B := scaledIndices a A
  let l := letter O 0
  let predA := finitePrediction O H 0 A
  let predB := finitePrediction O H 0 B
  let L := initial P H
  let : MeasurableSpace Ω := mΩ
  have hmA := CodingRisk.finiteInformation_le_completed O H A
  have hmB := CodingRisk.finiteInformation_le_completed O H B
  have hL := CodingModel.information_le_completed P.toPrefixData H
  have hmap := completed_dilate_law P a k
  let : IsProbabilityMeasure ν := prefixCompletion_probability P k'
  have hq : @QuasiMeasurePreserving Ω Ω P.toPrefixData.completedSpace
      P.toPrefixData.completedSpace f μ ν :=
    @QuasiMeasurePreserving.mk Ω Ω P.toPrefixData.completedSpace
      P.toPrefixData.completedSpace f μ ν (completed_dilate_measurable P a) (by
        let : MeasurableSpace Ω := P.toPrefixData.completedSpace
        rw [hmap.map_eq]
        exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _)
  have hletter := CodingObservable.letter_properties O 0
  have hl : MemLp l 2 ν := MemLp.of_bound hletter.1.measurable'.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hletter.2.2 y)
  have hsign : l ∘ f =ᵐ[μ] (fun y => O.χ a * l y) :=
    (prefix_ac_completion P k).ae_le ((letter_dilate O a).mono fun x hx => by
      simpa only [l, f, mul_zero, comp_apply] using hx 0)
  have heA := prefix_finite_versions O H A k
  have heB := prefix_finite_versions O H B k'
  have hpred : predB ∘ f =ᵐ[μ] (fun y => O.χ a * predA y) := by
    refine (hq.ae_eq_comp heB.1).trans ((condExp_at_dilation P a k hmA hmB
      (initial_le_finite O H B _ hE) (finite_read_dilate O H a A)
      (memLp_one_iff_integrable.mp (hl.mono_exponent one_le_two))).trans ?_)
    exact (condExp_congr_ae hsign).trans
      ((condExp_smul (μ := μ) (O.χ a) l (finiteInformation O H A)).trans
        (heA.1.symm.mono fun y hy => congrArg (O.χ a * ·) hy))
  let errB := fun y => (l y - predB y) ^ 2
  let errA := fun y => (l y - predA y) ^ 2
  have herr : Integrable errB ν := by
    have hp : MemLp ν[l | finiteInformation O H B] 2 ν := MemLp.condExp (by norm_num) hl
    exact integrable_square (hl.sub (MemLp.ae_eq heB.1.symm hp))
  have herr' : errB ∘ f =ᵐ[μ] errA := by
    filter_upwards [hsign, hpred] with y hy hp
    dsimp only [comp_apply] at hy hp
    change (l (f y) - predB (f y)) ^ 2 = (l y - predA y) ^ 2
    rw [hy, hp]
    rcases O.sign a with h | h <;> rw [h] <;> ring
  have heq : ∀ᵐ y ∂μ, finiteRisk O H 0 B (f y) = finiteRisk O H 0 A y :=
    (hq.ae_eq_comp heB.2).trans ((condExp_at_dilation P a k hL hL hE
      (read_dilate P a H) herr).trans ((condExp_congr_ae herr').trans heA.2.symm))
  have hmeas (A : Finset ℤ) : Measurable[P.toPrefixData.completedSpace] (finiteRisk O H 0 A) :=
    stronglyMeasurable_condExp.measurable.mono hL le_rfl
  exact (prefixCompletion_ae_iff P k (measurableSet_eq_fun
    ((hmeas B).comp (completed_dilate_measurable P a)) (hmeas A))).mp heq

private theorem revealed_dilate (P : PrefixModel Ω) (H : ℕ) (C : ℝ)
    (p : pool H C) (w : Marks H C) (hw : ∀ q, w q ∈ Icc 0 1)
    (y : Ω) (hy : ∀ (i : ℤ) (q : Nat.Primes), (P.z y + (i : ProfiniteInt)) q ≠ 0)
    (ξ s : ℝ) :
    let a : ℕ+ := ⟨p.val.val, p.val.property.pos⟩
    scaledIndices a (revealedIndices P H C w y ξ (s - w p)) ⊆
      revealedIndices P H C w (P.D a y) ξ s := by
  classical
  dsimp only
  let a : ℕ+ := ⟨p.val.val, p.val.property.pos⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  simp only [revealedIndices, Finset.mem_filter] at hi ⊢
  refine ⟨?_, ?_⟩
  · have hi' := (CodingRisk.mem_window P H y ξ i).mp hi.1
    apply (CodingRisk.mem_window P H (P.D a y) ξ _).mpr
    have ha : 0 < (a.val : ℝ) := Nat.cast_pos.mpr a.property
    rw [P.toPrefixData.dilate_u]
    push_cast
    constructor
    · convert mul_le_mul_of_nonneg_left hi'.1 ha.le using 1
      ring
    · convert mul_lt_mul_of_pos_left hi'.2 ha using 1
      ring
  · have hz : P.z (P.D a y) + (((a.val : ℤ) * i : ℤ) : ProfiniteInt) =
        (p.val.val : ProfiniteInt) * (P.z y + (i : ProfiniteInt)) := by
      rw [P.toPrefixData.dilate_z, Int.cast_mul, Int.cast_natCast, mul_add]
      rfl
    change s ≤ score H C w _
    rw [hz]
    exact (sub_le_iff_le_add.mp hi.2).trans
      (CodingScores.dilation H C w hw p _ (fun q => hy i q.val))

private theorem area_comparison {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {d : ℝ} (hd : 0 ≤ d) (hf0 : ∀ s ≤ 0, f s = 0)
    (h : ∀ s, g s ≤ f (s - d)) (t : ℝ) :
    (∫ s in (0 : ℝ)..max t 0, g s) ≤ ∫ s in (0 : ℝ)..max (t - d) 0, f s := by
  have hi (b : ℝ) : ∫ s in -d..b, f s = ∫ s in 0..max b 0, f s := by
    have hz (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : ∫ s in a..b, f s = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      apply intervalIntegral.integral_congr
      intro s hs
      exact hf0 s ((mem_uIcc.mp hs).elim (fun h => h.2.trans hb) (fun h => h.2.trans ha))
    by_cases hb : 0 ≤ b
    · rw [max_eq_left hb, ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable) (hf.intervalIntegrable), hz (-d) 0 (neg_nonpos.mpr hd)
        le_rfl, zero_add]
    · rw [max_eq_right (le_of_not_ge hb), intervalIntegral.integral_same,
        hz (-d) b (neg_nonpos.mpr hd) (le_of_not_ge hb)]
  calc
    _ ≤ ∫ s in (0 : ℝ)..max t 0, f (s - d) :=
      intervalIntegral.integral_mono_on (le_max_right t 0)
        (hg.intervalIntegrable) ((hf.comp (show Monotone (fun s : ℝ => s - d) from fun _ _ h => sub_le_sub_right h d)).intervalIntegrable)
        (fun s _ => h s)
    _ = ∫ s in -d..(max t 0 - d), f s := by
      rw [intervalIntegral.integral_comp_sub_right, zero_sub]
    _ = _ := by rw [hi, ← max_sub_sub_right, zero_sub, max_assoc,
      max_eq_right (neg_nonpos.mpr hd)]

private theorem time_positive (P : PrefixModel Ω) :
    ∀ᵐ y ∂P.toPrefixData.reference, 0 < P.u y := by
  apply reference_ae_of_prefix
  intro k
  have hp : MeasurePreserving P.u (P.M k) (uniformPrefix k) :=
    ⟨P.toPrefixData.measurable_u, uniform_map P.toPrefixData k⟩
  apply hp.quasiMeasurePreserving.ae
  rw [ae_iff]
  change uniformPrefix k {r | ¬0 < r} = 0
  rw [uniformPrefix, ProbabilityTheory.cond, Measure.smul_apply,
    Measure.restrict_apply' measurableSet_Ioc]
  have h : {r : ℝ | ¬0 < r} ∩ Ioc 0 k.val = ∅ := by
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
    exact fun hr => hr.1 hr.2.1
  rw [h, measure_empty, smul_zero]

private theorem coordinates_nonzero (P : PrefixModel Ω) :
    ∀ᵐ y ∂P.toPrefixData.reference, ∀ (i : ℤ) (q : Nat.Primes),
      (P.z y + (i : ProfiniteInt)) q ≠ 0 := by
  apply reference_ae_of_prefix
  intro k
  exact (show MeasurePreserving P.z (P.M k) ProfiniteInt.haar from
    ⟨P.toPrefixData.measurable_z, haar_map P.toPrefixData k⟩).quasiMeasurePreserving.ae
      CodingDraws.translatedCoordinatesNonzero

theorem dilationComparisons : CodingDilateSpec.DilationComparisons := by
  intro Ω mΩ P O H hH
  let a (p : Nat.Primes) : ℕ+ := ⟨p.val, p.property.pos⟩
  have hfixed : ∀ᵐ y ∂P.toPrefixData.reference, ∀ (p : Nat.Primes) (A : Finset ℤ),
      (p.val : ℝ) ≤ H →
      finiteRisk O H 0 (scaledIndices (a p) A) (P.D (a p) y) = finiteRisk O H 0 A y := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun A => ?_
    by_cases hp : (p.val : ℝ) ≤ H
    · have he : MeasurableSet[initial P H] (P.toPrefixData.phase (a p)) := by
        apply CodingTransport.smoothPhase
        intro q hq
        have hqp := (Nat.prime_dvd_prime_iff_eq q.property p.property).mp hq
        simpa only [hqp] using hp
      exact (fixed_risk_dilate O H (a p) he A).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hp h).elim
  have hc := CodingVersions.riskComparisons O H
  have hcup := ae_all_iff.mpr (fun p : Nat.Primes =>
    (CodingObservable.dilation_nonsingular P (a p)).ae hc)
  filter_upwards [hfixed, hc, hcup, coordinates_nonzero P, time_positive P]
    with y hfixed hc hcup hcoord hu
  intro C hp p w hw ξ hξ
  have hr (s : ℝ) : risk O H C w (P.D (a p.val) y) ξ s ≤
      risk O H C w y ξ (s - w p) := by
    let A := revealedIndices P H C w y ξ (s - w p)
    change finiteRisk O H 0 _ (P.D (a p.val) y) ≤ finiteRisk O H 0 A y
    rw [← hfixed p.val A (hp p.val p.property)]
    exact ((hcup p.val 0).2.2.1 _ _ (revealed_dilate P H C p w hw y hcoord ξ s)).1
  refine ⟨hr, fun t => ?_⟩
  exact area_comparison ((hc 0).2.2.2.2 C w w ξ).1
    ((hcup p.val 0).2.2.2.2 C w w ξ).1 (hw p).1
    (((hc 0).2.2.2.2 C w w ξ).2.2 rfl hH hu hξ (fun q => (hw q).1)) hr t


end
end OrdinaryV89.CodingDilate
