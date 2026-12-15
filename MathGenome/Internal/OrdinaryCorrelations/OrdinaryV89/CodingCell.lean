import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCell
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingExchange
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingIterate
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators Function

namespace OrdinaryV89.CodingCell

open CodingCellSpec CodingDrawsSpec CodingModelSpec CodingObservableSpec CodingSeedSpec
  CodingScaleSpec CodingPairDataSpec CodingRiskSpec CodingVersionsSpec CodingMarkChangeSpec

noncomputable section

private theorem select_cell {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {ν : Measure X} {μ : Measure A} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f ν) (hn : 0 ≤ᵐ[ν] f)
    {S : Finset ℕ} {E : ℕ → Set A} (hE : ∀ k, MeasurableSet (E k))
    (hd : Pairwise (Disjoint on E)) (hcover : ∀ᵐ a ∂μ, a ∈ ⋃ k ∈ S, E k)
    {g : X → A} (hg : Measurable g) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : (S.card : ℝ) * δ ≤ 1 / 2) :
    ∃ k ∈ S, δ ≤ μ.real (E k) ∧
      (∫ x in g ⁻¹' E k, f x ∂ν) / μ.real (E k) ≤ 2 * ∫ x, f x ∂ν := by
  classical
  let B := S.filter fun k => δ ≤ μ.real (E k)
  have hsum : ∑ k ∈ S, μ.real (E k) = 1 := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij => hd hij) (fun k _ => hE k)]
    rw [measureReal_def, ← Measure.restrict_apply_univ,
      Measure.restrict_eq_self_of_ae_mem hcover, measure_univ, ENNReal.toReal_one]
  have hlight : ∑ k ∈ S.filter (fun k => ¬δ ≤ μ.real (E k)), μ.real (E k) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _k ∈ S.filter (fun k => ¬δ ≤ μ.real (E k)), δ :=
        Finset.sum_le_sum fun k hk => (lt_of_not_ge (Finset.mem_filter.mp hk).2).le
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hδ.le).trans hsmall
  have hheavy : 1 / 2 ≤ ∑ k ∈ B, μ.real (E k) := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun k => δ ≤ μ.real (E k))
      (fun k => μ.real (E k))
    rw [hsum] at h
    change 1 / 2 ≤ ∑ k ∈ S.filter (fun k => δ ≤ μ.real (E k)), μ.real (E k)
    linarith
  have hB : B.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, Finset.sum_empty] at hheavy
    norm_num at hheavy
  have htotal : 0 ≤ ∫ x, f x ∂ν := integral_nonneg_of_ae hn
  by_contra! hfail
  have hstrict :
      ∑ k ∈ B, (2 * ∫ x, f x ∂ν) * μ.real (E k) <
      ∑ k ∈ B, ∫ x in g ⁻¹' E k, f x ∂ν := by
    refine Finset.sum_lt_sum_of_nonempty hB fun k hk => ?_
    obtain ⟨hkS, hkδ⟩ := Finset.mem_filter.mp hk
    exact (lt_div_iff₀ (hδ.trans_le hkδ)).mp (hfail k hkS hkδ)
  have hintegral : (∑ k ∈ B, ∫ x in g ⁻¹' E k, f x ∂ν) ≤ ∫ x, f x ∂ν := by
    rw [← integral_biUnion_finset B (fun k _ => hg (hE k))
      (fun i _ j _ hij => (hd hij).preimage g) (fun _ _ => hf.integrableOn)]
    exact integral_mono_measure Measure.restrict_le_self hn hf
  rw [← Finset.mul_sum] at hstrict
  have hmul := mul_le_mul_of_nonneg_left hheavy (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) htotal)
  linarith

private theorem logHeight_tendsto : Tendsto logHeight atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem positive_height {H : ℕ} (hL : 0 < logHeight H) : 0 < (H : ℝ) := by
  by_contra! h
  have he : (H : ℝ) = 0 := le_antisymm h (by positivity)
  simp [logHeight, he] at hL

private theorem logCell_disjoint {H : ℕ} (hℓ : 0 < logLogHeight H) :
    Pairwise (Disjoint on logCell H) := by
  have hden : 0 < 2 * logLogHeight H := by positivity
  have split_cells (i j : ℕ) (hij : i < j) : Disjoint (logCell H i) (logCell H j) := by
    rw [Set.disjoint_left]
    intro a hai haj
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact hai.2.2.not_ge ((div_le_div_of_nonneg_right hij' hden.le).trans haj.2.1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact split_cells i j h
  · exact (split_cells j i h).symm

private def cellIndices (H : ℕ) : Finset ℕ :=
  Finset.range (⌊0.002 * logHeight H * logLogHeight H⌋₊ + 1)

private theorem mem_cells {H a : ℕ} (hL : 0 < logHeight H) (hℓ : 0 < logLogHeight H)
    (ha : 0 < a) (hsize : (a : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ)) :
    a ∈ ⋃ k ∈ cellIndices H, logCell H k := by
  have hden : 0 < 2 * logLogHeight H := by positivity
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hlog : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hsize' := Real.log_le_log ha' hsize
  rw [Real.log_rpow (positive_height hL)] at hsize'
  change Real.log (a : ℝ) ≤ 0.001 * logHeight H at hsize'
  let x := Real.log (a : ℝ) * (2 * logLogHeight H)
  have hx : 0 ≤ x := mul_nonneg hlog hden.le
  refine Set.mem_iUnion₂.mpr ⟨⌊x⌋₊, ?_, ha, ?_, ?_⟩
  · simp only [cellIndices, Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_mono
    exact (mul_le_mul_of_nonneg_right hsize' hden.le).trans_eq (by ring)
  · exact (div_le_iff₀ hden).mpr (Nat.floor_le hx)
  · exact (lt_div_iff₀ hden).mpr (Nat.lt_floor_add_one x)

private theorem cellIndices_small {H : ℕ} (hL : 1000 ≤ logHeight H)
    (hℓ : 0 < logLogHeight H) :
    ((cellIndices H).card : ℝ) * (logHeight H ^ 2)⁻¹ ≤ 1 / 2 := by
  have hL' : 0 < logHeight H := by linarith
  have hℓ' : logLogHeight H ≤ logHeight H := (Real.log_le_sub_one_of_pos hL').trans (by linarith)
  simp only [cellIndices, Finset.card_range, Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
  apply (div_le_iff₀ (sq_pos_of_pos hL')).mpr
  have hfloor := Nat.floor_le (show 0 ≤ 0.002 * logHeight H * logLogHeight H by positivity)
  have hmul := mul_le_mul_of_nonneg_left hℓ'
    (show 0 ≤ 0.002 * logHeight H by positivity)
  nlinarith

private theorem cell_geometry {H k : ℕ} (hL : 1000 ≤ logHeight H) (hℓ : 0 < logLogHeight H)
    (hk : k ∈ cellIndices H) :
    let T := cellLeft H k
    let N := ⌈(H : ℝ) * T⌉₊
    1 ≤ T ∧ H ≤ N ∧ logHeight H ≤ Real.log N ∧ Real.log N ≤ 1.002 * logHeight H ∧
      ∀ a ∈ logCell H k, (a : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ) →
        T ≤ (a : ℝ) ∧ (a : ℝ) ≤ T * Real.exp (1 / (2 * logLogHeight H)) ∧
          (a : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hL' : 0 < logHeight H := by linarith
  have hH := positive_height hL'
  have hden : 0 < 2 * logLogHeight H := by positivity
  let T := cellLeft H k
  let N := ⌈(H : ℝ) * T⌉₊
  have hT : 1 ≤ T := Real.one_le_exp (div_nonneg (by positivity) hden.le)
  have hHT : (H : ℝ) ≤ (H : ℝ) * T := le_mul_of_one_le_right hH.le hT
  have hHN : (H : ℝ) ≤ N := hHT.trans (Nat.le_ceil _)
  have hN : 0 < (N : ℝ) := hH.trans_le hHN
  have hlog := Real.log_le_log hH hHN
  have hk' : (k : ℝ) ≤ 0.002 * logHeight H * logLogHeight H := by
    have hkNat : k ≤ ⌊0.002 * logHeight H * logLogHeight H⌋₊ :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (show (k : ℝ) ≤ (⌊0.002 * logHeight H * logLogHeight H⌋₊ : ℕ) by
      exact_mod_cast hkNat).trans (Nat.floor_le (by positivity))
  have hlogT : Real.log T ≤ 0.001 * logHeight H := by
    rw [show Real.log T = (k : ℝ) / (2 * logLogHeight H) from Real.log_exp _]
    apply (div_le_iff₀ hden).mpr
    convert hk' using 1 <;> ring
  have hHT1 : 1 ≤ (H : ℝ) * T := (by exact_mod_cast hH : (1 : ℝ) ≤ (H : ℝ)).trans hHT
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (H : ℝ) * T from by positivity)
  have hlogN := Real.log_le_log hN (show (N : ℝ) ≤ 2 * ((H : ℝ) * T) from by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hH.ne' (by positivity)] at hlogN
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    convert (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) using 1 <;> norm_num
  refine ⟨hT, by exact_mod_cast hHN, hlog, ?_, ?_⟩
  · change Real.log (N : ℝ) ≤ 1.002 * logHeight H
    change Real.log (N : ℝ) ≤ Real.log 2 + (logHeight H + Real.log T) at hlogN
    linarith
  · intro a ha hsize
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha.1
    refine ⟨?_, ?_, hsize.trans ?_⟩
    · exact (Real.exp_le_exp.mpr ha.2.1).trans_eq (Real.exp_log ha')
    · rw [cellLeft,
        ← Real.exp_add, ← add_div, ← Real.exp_log ha']
      exact (Real.exp_lt_exp.mpr ha.2.2).le
    · have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      exact (Real.rpow_le_rpow_of_exponent_le hH1
        (by norm_num : (0.001 : ℝ) ≤ 1 / 4)).trans
        (Real.rpow_le_rpow hH.le hHN (by norm_num))

open private auxiliary_support weighted_ac weighted_mass reference_dilate offsetProbability
  measurable_joint_risk completed_param_ae integrable_ae_bound positiveOrOne
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingExchange
open private measurable_from_pieces from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem measurable_logCell (H k : ℕ) : MeasurableSet (logCell H k) :=
  (Set.to_countable _).measurableSet

private theorem productLaw_support {H : ℕ} {C : ℝ}
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    [IsProbabilityMeasure (multiplierLaw H C (walkLength H C))]
    [IsProbabilityMeasure (auxiliaryLaw H)]
    (hs : ∀ b : ℕ, AdmissibleMultiplier H C b → ∀ d ∈ auxiliaryFactors H,
      (b * d : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ)) :
    ∀ᵐ a : ℕ ∂productLaw H C, 0 < a ∧ (a : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ) := by
  let f (p : ℕ × ℕ) := p.1 * p.2
  have hf : Measurable f := measurable_fst.mul measurable_snd
  unfold productLaw
  apply (ae_map_iff hf.aemeasurable ((Set.to_countable _).measurableSet)).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (CodingDraws.multiplierLaw_ae_admissible (le_refl _) hb hp),
    Measure.quasiMeasurePreserving_snd.ae (auxiliary_support H)] with p h₁ h₂
  refine ⟨Nat.mul_pos ?_ ?_, by simpa only [f, Nat.cast_mul] using hs _ h₁ _ h₂⟩
  · obtain ⟨j, _, draws, he⟩ := h₁
    rw [← he]
    exact Finset.prod_pos fun i _ => (draws i).val.property.pos
  · exact Nat.pos_of_ne_zero ((CodingDraws.memAuxiliaryFactors H _).mp h₂).1.ne_zero

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}
  {primes : Finset Nat.Primes} {H : ℕ} {C D : ℝ}

private abbrev Sample (Ω : Type*) (H : ℕ) (C : ℝ) := Ω × (ℕ × ℕ × Marks H C) × ℝ

private def pointLoss (O : Observable P) (H : ℕ) (C t : ℝ) (a : Sample Ω H C) : ℝ :=
  if hb : 0 < a.2.1.1 then
    if hd : 0 < a.2.1.2.1 then
      risk O H C a.2.1.2.2 (P.D (⟨_, hb⟩ * ⟨_, hd⟩) a.1) a.2.2 t
    else 0
  else 0

set_option maxHeartbeats 1000000 in
private theorem pointLoss_integrable (O : Observable P) (hpool : PoolReadable H C)
    (π₀ : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (j : ℕ) (t : ℝ) [IsProbabilityMeasure (jointLaw H C D j)] :
    let ν := weightedSampleLaw P π₀ wIn H C D j
    Integrable (pointLoss O H C t) ν ∧ 0 ≤ᵐ[ν] pointLoss O H C t := by
  let Y := (ℕ × ℕ × Marks H C) × ℝ
  let law := (jointLaw H C D j).prod offsetLaw
  let μ := weightedPrefix P π₀ wIn
  letI : IsFiniteMeasure μ := ⟨(weighted_mass P π₀ wIn).trans_lt ENNReal.one_lt_top⟩
  let A (y : Y) := positiveOrOne y.1.1 * positiveOrOne y.1.2.1
  let g (z : Ω × Y) := (P.D (A z.2) z.1, z.2)
  letI : MeasurableSpace ℕ+ := ⊤
  letI : MeasurableSingletonClass ℕ+ := ⟨fun _ => trivial⟩
  have hmD : Measurable (Function.uncurry P.D) :=
    measurable_from_pieces _ (fun k z => P.D k z.2)
      (fun k => Prod.fst ⁻¹' {k})
      (fun k => (P.measurable_D k).comp measurable_snd)
      (fun k => measurable_fst (measurableSet_singleton k))
      (fun z => ⟨z.1, rfl⟩) (fun k z hz => by
        change z.1 = k at hz
        simp only [Function.uncurry, hz])
  have hA : Measurable A :=
    (measurable_of_countable (fun y : ℕ × ℕ => positiveOrOne y.1 * positiveOrOne y.2)).comp
      (measurable_fst.fst.prodMk measurable_fst.snd.fst)
  have hm : Measurable g :=
    (hmD.comp ((hA.comp measurable_snd).prodMk measurable_fst)).prodMk measurable_snd
  have hg : QuasiMeasurePreserving g (μ.prod law) (P.toPrefixData.reference.prod law) := by
    refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩
    rw [Measure.map_apply hm hs]
    have hnull : ∀ᵐ z ∂P.toPrefixData.reference.prod law, z ∉ s := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
    have hall : ∀ᵐ z ∂μ.prod law, ∀ a : ℕ+, (P.D a z.1, z.2) ∉ s :=
      ae_all_iff.mpr fun a => (((reference_dilate P a).mono_left (weighted_ac P π₀ wIn)).prodMap
        (QuasiMeasurePreserving.id law)).ae hnull
    have he : ∀ᵐ z ∂μ.prod law, g z ∉ s := hall.mono fun z hz => hz (A z.2)
    change (μ.prod law) {z | g z ∈ s} = 0
    simpa only [ae_iff, not_not] using he
  let Z := Ω × Marks H C × ℝ
  let Z' := Ω × Marks H C × ℝ × ℝ
  let m : MeasurableSpace Z := (initial P H).prod inferInstance
  let m' : MeasurableSpace Z' := (initial P H).prod inferInstance
  let mC : MeasurableSpace Z := P.toPrefixData.completedSpace.prod inferInstance
  let addTime (z : Z) : Z' := (z.1, z.2.1, z.2.2, t)
  have htime : @Measurable Z Z' m m' addTime := by
    have hfst : @Measurable Z Ω m (initial P H) Prod.fst :=
      @measurable_fst Ω (Marks H C × ℝ) (initial P H) _
    have hsnd : @Measurable Z (Marks H C × ℝ) m _ Prod.snd :=
      @measurable_snd Ω (Marks H C × ℝ) (initial P H) _
    exact hfst.prodMk (hsnd.fst.prodMk (hsnd.snd.prodMk measurable_const))
  have hle : m ≤ mC :=
    sup_le_sup (MeasurableSpace.comap_mono
      (CodingModel.information_le_completed P.toPrefixData H)) le_rfl
  have hjoint : Measurable[m'] (fun x : Z' => risk O H C x.2.1 x.1 x.2.2.1 x.2.2.2) :=
    measurable_joint_risk O hpool
  have hr : Measurable[mC] (fun x : Z => risk O H C x.2.1 x.1 x.2.2 t) :=
    (hjoint.comp htime).mono hle le_rfl
  have hRisk := (completed_param_ae law _ hr
      (b := fun y : Y => y.1.2.2) measurable_fst.snd.snd
      (c := Prod.snd) measurable_snd).comp_quasiMeasurePreserving hg
  have hcut : MeasurableSet {z : Ω × Y | 0 < z.2.1.1 ∧ 0 < z.2.1.2.1} :=
    (measurableSet_lt measurable_const measurable_snd.fst.fst).inter
      (measurableSet_lt measurable_const measurable_snd.fst.snd.fst)
  have he : pointLoss O H C t =
      ({z : Ω × Y | 0 < z.2.1.1 ∧ 0 < z.2.1.2.1} : Set _).indicator
        (fun z => risk O H C (g z).2.1.2.2 (g z).1 (g z).2.2 t) := by
    funext z
    by_cases hb : 0 < z.2.1.1 <;> by_cases hd : 0 < z.2.1.2.1 <;>
      simp [pointLoss, g, A, positiveOrOne, hb, hd]
  have hgood : ∀ᵐ z ∂μ.prod law, GoodPoint O H (g z).1 :=
    hg.ae (Measure.quasiMeasurePreserving_fst.ae (CodingMarkChange.goodPoints O H))
  have hbnd : ∀ᵐ z ∂μ.prod law, pointLoss O H C t z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hgood] with z hz
    rw [he]
    by_cases h : z ∈ {z : Ω × Y | 0 < z.2.1.1 ∧ 0 < z.2.1.2.1}
    · rw [Set.indicator_of_mem h]
      exact hz.1 _
    · rw [Set.indicator_of_notMem h]
      exact ⟨le_rfl, zero_le_one⟩
  have hmeas : AEMeasurable (pointLoss O H C t) (μ.prod law) := by
    rw [he]
    exact hRisk.indicator hcut
  let : IsFiniteMeasure (weightedSampleLaw P π₀ wIn H C D j) :=
    inferInstanceAs (IsFiniteMeasure (μ.prod law))
  exact ⟨integrable_ae_bound hmeas hbnd, hbnd.mono fun _ h => h.1⟩

private def prefixBound (H k : ℕ) (C F : ℝ) : Prop :=
  let L := logHeight H
  let ℓ := logLogHeight H
  let T := cellLeft H k
  let N := ⌈(H : ℝ) * T⌉₊
  let μ := productLaw H C
  let E := logCell H k
  let π := cond μ E
  0 < ℓ ∧ (∀ p ∈ pool H C ∪ auxiliaryPrimes H, max 1 F < (p.val : ℝ)) ∧
  IsProbabilityMeasure μ ∧ ENNReal.ofReal ((L ^ 2)⁻¹) ≤ μ E ∧ IsProbabilityMeasure π ∧
  1 ≤ T ∧ L ≤ Real.log N ∧ Real.log N ≤ 1.002 * L ∧
  ∀ᵐ a : ℕ ∂π, T ≤ (a : ℝ) ∧ (a : ℝ) ≤ T * Real.exp (1 / (2 * ℓ)) ∧
    (a : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)

private theorem exists_cell (O : Observable P)
    (π₀ : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes) (τ F : ℝ)
    (hL : 1000 ≤ logHeight H) (hℓ : 0 < logLogHeight H)
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hre : PoolReadable H C)
    (hF : ∀ p ∈ pool H C ∪ auxiliaryPrimes H, max 1 F < (p.val : ℝ))
    (hs : ∀ b : ℕ, AdmissibleMultiplier H C b → ∀ d ∈ auxiliaryFactors H,
      (b * d : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ))
    [IsProbabilityMeasure (multiplierLaw H C (walkLength H C))]
    [IsProbabilityMeasure (auxiliaryLaw H)]
    [IsProbabilityMeasure (jointLaw H C D (walkLength H C))] :
    ∃ k, prefixBound H k C F ∧ H ≤ ⌈(H : ℝ) * cellLeft H k⌉₊ ∧
      0 ≤ CodingIterateSpec.meanPointRisk O π₀ wIn H C D (walkLength H C) (τ * walkLength H C) ∧
      0 ≤ cellRisk O π₀ wIn H C D τ k ∧
      cellRisk O π₀ wIn H C D τ k ≤ 2 * CodingIterateSpec.meanPointRisk O π₀ wIn H C D
        (walkLength H C) (τ * walkLength H C) := by
  let L := logHeight H
  have hL' : 0 < L := by dsimp [L]; linarith
  let μ := productLaw H C
  let f (p : ℕ × ℕ) := p.1 * p.2
  have hf : Measurable f := measurable_fst.mul measurable_snd
  letI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hsupport := productLaw_support hb hp hs
  let g (x : Sample Ω H C) := x.2.1.1 * x.2.1.2.1
  have hg : Measurable g := measurable_snd.fst.fst.mul measurable_snd.fst.snd.fst
  let R := pointLoss O H C (τ * walkLength H C)
  let ν := weightedSampleLaw P π₀ wIn H C D (walkLength H C)
  have hR : Integrable R ν ∧ 0 ≤ᵐ[ν] R :=
    pointLoss_integrable O hre π₀ wIn _ _
  obtain ⟨k, hk, hkδ, hkr⟩ := select_cell hR.1 hR.2 (measurable_logCell H)
    (logCell_disjoint hℓ) (hsupport.mono fun a ha => mem_cells hL' hℓ ha.1 ha.2)
    hg (inv_pos.mpr (sq_pos_of_pos hL')) (cellIndices_small hL hℓ)
  let E := logCell H k
  have hpos : 0 < μ.real E := (inv_pos.mpr (sq_pos_of_pos hL')).trans_le hkδ
  have hne : μ E ≠ 0 := by
    intro hz
    simp [measureReal_def, hz] at hpos
  have hkδ' : ENNReal.ofReal ((L ^ 2)⁻¹) ≤ μ E := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
    exact ENNReal.ofReal_le_ofReal hkδ
  have hcond := cond_isProbabilityMeasure hne
  obtain ⟨hT, hHN, hloglo, hloghi, hgeom⟩ := cell_geometry hL hℓ hk
  refine ⟨k, ⟨hℓ, hF, inferInstance, hkδ', hcond, hT, hloglo, hloghi, ?_⟩,
    hHN, ?_, ?_, ?_⟩
  · unfold ProbabilityTheory.cond
    apply Measure.smul_absolutelyContinuous.ae_le
    apply (ae_restrict_iff' (measurable_logCell H k)).mpr
    exact hsupport.mono fun a ha he => hgeom a he ha.2
  · exact integral_nonneg_of_ae hR.2
  · apply div_nonneg _ (by positivity)
    exact integral_nonneg_of_ae ((Measure.ae_mono' (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) hR.2)
  · exact hkr

private theorem primes_eventually (C D F : ℝ) (hD : 1 < D) (hC : D + 20 < C) :
    ∀ᶠ H in atTop, ∀ p ∈ pool H C ∪ auxiliaryPrimes H, max 1 F < (p.val : ℝ) := by
  classical
  let S := (Finset.range (⌈max 1 F⌉₊ + 1)).subtype Nat.Prime
  filter_upwards [CodingBins.separatedPrimes C D hD hC S] with H hh p hp
  by_contra! h
  have hmem : p ∈ S := Finset.mem_subtype.mpr (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (by exact_mod_cast h.trans (Nat.le_ceil (max 1 F)))))
  exact Finset.disjoint_left.mp hh.2.1 hp hmem

private theorem logLogHeight_pos : ∀ᶠ H : ℕ in atTop, 0 < logLogHeight H :=
  (logHeight_tendsto.eventually_gt_atTop 1).mono fun _ h => Real.log_pos h

set_option maxHeartbeats 1000000 in
theorem localize_conditional (iterate : CodingIterateSpec.IterateStatement.{v}) :
    CellStatement.{v} := by
  obtain ⟨c, K, hc, hc₁, hK, ha⟩ := iterate
  refine ⟨c.val, hc, hc₁, ?_⟩
  intro Ω _ P O η s _ hη _ τ D C hD hC
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hD' : 1 < D := ((lt_div_iff₀ hτ).mpr (by dsimp [τ]; linarith : 1 * τ < 8)).trans hD
  choose Q hQ O' hV hχ hletter hiter using fun n => ha O (s n)
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let F (n : ℕ) : ℝ := Real.log (2 + (s n).T₀.val * (s n).M₀ * max 1 (s n).F₀)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hF (n : ℕ) : 0 ≤ F n := by
    apply Real.log_nonneg
    have ht : 0 ≤ (s n).T₀.val * (s n).M₀ * max 1 (s n).F₀ :=
      mul_nonneg (mul_nonneg (s n).T₀.property.le (zero_le_one.trans (s n).M₀_ge_one))
        (zero_le_one.trans (le_max_left _ _))
    linarith
  have hex (n : ℕ) : ∃ (H k : ℕ),
      n ≤ H ∧ H ≤ ⌈(H : ℝ) * cellLeft H k⌉₊ ∧ prefixBound H k C (s n).F₀ ∧
      (0 ≤ F n / logHeight H ∧ F n / logHeight H ≤ ε n) ∧
      (let m := walkLength H C
       let r := CodingIterateSpec.meanPointRisk (O' n) (s n).π₀ (s n).wIn H C D m (τ * m)
       0 ≤ r ∧ r ≤ K * Real.sqrt (η n) + ε n ∧
       0 ≤ cellRisk (O' n) (s n).π₀ (s n).wIn H C D τ k ∧
       cellRisk (O' n) (s n).π₀ (s n).wIn H C D τ k ≤ 2 * r) := by
    have he := hiter n D C hD hC (ε n) (hε n)
    have hev : ∀ᶠ H : ℕ in atTop, ∃ k,
        n ≤ H ∧ H ≤ ⌈(H : ℝ) * cellLeft H k⌉₊ ∧ prefixBound H k C (s n).F₀ ∧
        (0 ≤ F n / logHeight H ∧ F n / logHeight H ≤ ε n) ∧
        (let m := walkLength H C
         let r := CodingIterateSpec.meanPointRisk (O' n) (s n).π₀ (s n).wIn H C D m (τ * m)
         0 ≤ r ∧ r ≤ K * Real.sqrt (η n) + ε n ∧
         0 ≤ cellRisk (O' n) (s n).π₀ (s n).wIn H C D τ k ∧
         cellRisk (O' n) (s n).π₀ (s n).wIn H C D τ k ≤ 2 * r) := by
      filter_upwards [he, eventually_ge_atTop n, logHeight_tendsto.eventually_ge_atTop 1000,
        logLogHeight_pos, logHeight_tendsto.eventually_ge_atTop (F n / ε n),
        CodingBins.validDraws C D hD' hC, CodingBins.multiplierSizes C D hD' hC,
        CodingBins.separatedPrimes C D hD' hC ∅, primes_eventually C D (s n).F₀ hD' hC]
        with H hiterH hn hL hℓ hdiag hvalid hsize hsep hprimes
      letI := hvalid.2.2.2.2.1 (walkLength H C)
      letI := hvalid.2.2.2.2.2.1
      letI := hvalid.2.2.2.2.2.2.2 (walkLength H C)
      have hre : PoolReadable H C := fun p hp =>
        by exact_mod_cast hsep.2.2 p (Finset.mem_union_left _ hp)
      obtain ⟨k, hk, hHN, hr, hcr, hcr'⟩ :=
        exists_cell (D := D) (O' n) (s n).π₀ (s n).wIn τ _ hL hℓ hvalid.1 hvalid.2.1
          hre hprimes hsize.2.2
      have hL' : 0 < logHeight H := by linarith
      have hdiag' : F n / logHeight H ≤ ε n := by
        apply (div_le_iff₀ hL').mpr
        simpa only [mul_comm (ε n)] using (div_le_iff₀ (hε n)).mp hdiag
      exact ⟨k, hn, hHN, hk, ⟨div_nonneg (hF n) hL'.le, hdiag'⟩, hr,
        hiterH.2.2.2.1.trans hiterH.2.2.2.2, hcr, hcr'⟩
    obtain ⟨H, k, hk⟩ := hev.exists
    exact ⟨H, k, hk⟩
  choose H k hH hN hb hdiag hrisk using hex
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt : Tendsto (fun n => Real.sqrt (η n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hη)
  have hendu : Tendsto (fun n => K * Real.sqrt (η n) + ε n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hsqrt).add hlim
  have hend : Tendsto (fun n =>
      CodingIterateSpec.meanPointRisk (O' n) (s n).π₀ (s n).wIn (H n) C D
        (walkLength (H n) C) (τ * walkLength (H n) C)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hrisk n).1) (fun n => (hrisk n).2.1) hendu
  have hcell : Tendsto (fun n => cellRisk (O' n) (s n).π₀ (s n).wIn (H n) C D τ (k n))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hrisk n).2.2.1) (fun n => (hrisk n).2.2.2) ?_
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hend
  have hHt : Tendsto H atTop atTop :=
    tendsto_atTop_mono hH tendsto_id
  refine ⟨Q, O', H, k, fun n => ⟨hQ n, hV n, hχ n, hletter n⟩, hHt,
    squeeze_zero (fun n => (hdiag n).1) (fun n => (hdiag n).2) hlim,
    hend, hcell, tendsto_atTop_mono hN hHt, hb⟩

end
end OrdinaryV89.CodingCell

universe v8_closure_b6e89942760f09c1_u0
theorem _root_.«OrdinaryV89».«CodingCell».«localize» : _root_.«OrdinaryV89».«CodingCellSpec».«CellStatement».{v8_closure_b6e89942760f09c1_u0} :=
  @_root_.«OrdinaryV89».«CodingCell».«localize_conditional».{v8_closure_b6e89942760f09c1_u0} (@_root_.«OrdinaryV89».«CodingIterate».«iterate».{v8_closure_b6e89942760f09c1_u0})
