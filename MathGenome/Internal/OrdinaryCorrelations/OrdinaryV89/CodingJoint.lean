import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingJoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScores
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingExchange
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace OrdinaryV89.CodingJoint

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingPairDataSpec CodingCellSpec CodingScoresSpec CodingVersionsSpec CodingJointSpec

open private weighted_ac weighted_mass reference_dilate measurable_joint_risk completed_param_ae
  integrable_ae_bound offsetProbability prod_combine from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingExchange
open private measurable_from_pieces from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private singleMark_support from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange
open private pool_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScores

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
variable {H : ℕ} {C D τ : ℝ} {primes : Finset Nat.Primes}

private theorem eventual_readable (C : ℝ) :
    ∀ᶠ H : ℕ in atTop, PoolReadable H C := by
  have h := (isLittleO_rpow_exp_atTop (2 * C)).eventuallyLE
  filter_upwards [eventually_gt_atTop 0, logHeight_atTop.eventually h] with H hH hpow
  intro p hp
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  apply (pool_bounds hp).2.trans
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), logHeight,
      Real.exp_log hH', abs_of_pos hH'] using hpow)

private def positiveOrOne (a : ℕ) : ℕ+ :=
  if h : 0 < a then ⟨a, h⟩ else 1

private def cellIntegrand (O : Observable P) (H : ℕ) (C τ : ℝ)
    (z : Ω × ℕ × (Marks H C × ℝ)) : ℝ :=
  if h : 0 < z.2.1 then
    risk O H C z.2.2.1 (P.D ⟨z.2.1, h⟩ z.1) z.2.2.2 (τ * walkLength H C)
  else 0

private theorem risk_bounded (O : Observable P)
    (π₀ : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes) :
    ∀ᵐ x ∂weightedPrefix P π₀ wIn, ∀ (a : ℕ+) w ξ t,
      risk O H C w (P.D a x) ξ t ∈ Icc (0 : ℝ) 1 := by
  apply ae_all_iff.mpr
  intro a
  have hg := ((reference_dilate P a).mono_left (weighted_ac P π₀ wIn)).ae
    (CodingVersions.riskComparisons O H)
  exact hg.mono fun _ hx w ξ t => (hx 0).1 _

private theorem integrand_integrable (O : Observable P)
    (π₀ : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (hp : PoolReadable H C) (σ : Measure ℕ) [IsFiniteMeasure σ]
    (ν : Measure (Marks H C × ℝ)) [IsFiniteMeasure ν] :
    Integrable (cellIntegrand O H C τ) ((weightedPrefix P π₀ wIn).prod (σ.prod ν)) := by
  let Y := ℕ × (Marks H C × ℝ)
  let μ := weightedPrefix P π₀ wIn
  let κ := σ.prod ν
  let : IsFiniteMeasure μ := ⟨(weighted_mass P π₀ wIn).trans_lt ENNReal.one_lt_top⟩
  let g (z : Ω × Y) := (P.D (positiveOrOne z.2.1) z.1, z.2)
  have hm : Measurable g := by
    apply Measurable.prodMk _ measurable_snd
    apply measurable_from_pieces _ (fun a z => P.D (positiveOrOne a) z.1)
      (fun a => (fun z : Ω × Y => z.2.1) ⁻¹' {a})
    · exact fun a => (P.measurable_D _).comp measurable_fst
    · exact fun a => measurable_snd.fst (measurableSet_singleton a)
    · exact fun z => ⟨z.2.1, rfl⟩
    · intro a z hz
      change z.2.1 = a at hz
      simp [hz]
  have hg : QuasiMeasurePreserving g (μ.prod κ) (P.toPrefixData.reference.prod κ) := by
    refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩
    rw [Measure.map_apply hm hs]
    have hnull : ∀ᵐ z ∂P.toPrefixData.reference.prod κ, z ∉ s := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
    have hall : ∀ᵐ z ∂μ.prod κ, ∀ a : ℕ+, (P.D a z.1, z.2) ∉ s :=
      ae_all_iff.mpr fun a => (((reference_dilate P a).mono_left (weighted_ac P π₀ wIn)).prodMap
        (QuasiMeasurePreserving.id κ)).ae hnull
    have he : ∀ᵐ z ∂μ.prod κ, g z ∉ s := hall.mono fun z hz => hz (positiveOrOne z.2.1)
    simpa only [ae_iff, not_not, Set.preimage] using he
  let f (z : Ω × Marks H C × ℝ) :=
    risk O H C z.2.1 z.1 z.2.2 (τ * walkLength H C)
  have hf : Measurable[(P.toPrefixData.completedSpace).prod inferInstance] f :=
    ((measurable_joint_risk O hp).comp
      ((@measurable_fst Ω (Marks H C × ℝ) (initial P H) _).prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const)))).mono
      (sup_le_sup (MeasurableSpace.comap_mono
        (CodingModel.information_le_completed P.toPrefixData H)) le_rfl) le_rfl
  have hc := (completed_param_ae κ f hf (b := fun y : Y => y.2.1)
    measurable_snd.fst (c := fun y : Y => y.2.2) measurable_snd.snd).comp_quasiMeasurePreserving hg
  have he : cellIntegrand O H C τ =
      ({z : Ω × Y | 0 < z.2.1} : Set _).indicator
        ((fun z : Ω × Y => f (z.1, z.2.2.1, z.2.2.2)) ∘ g) := by
    funext z
    by_cases hz : 0 < z.2.1 <;> simp [cellIntegrand, g, f, positiveOrOne, hz]
  refine integrable_ae_bound (M := 1) ?_ ?_
  · rw [he]
    exact hc.indicator (measurableSet_lt measurable_const measurable_snd.fst)
  · have h := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := κ)).ae
      (risk_bounded (H := H) (C := C) O π₀ wIn)
    filter_upwards [h] with z hz
    unfold cellIntegrand
    split
    · exact hz _ _ _ _
    · exact ⟨le_rfl, zero_le_one⟩

/-- Put the product draw and the two independent parameters in separate coordinates. -/
private theorem product_sample_map (π₀ : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) [IsFiniteMeasure (multiplierLaw H C (walkLength H C))]
    [IsFiniteMeasure (auxiliaryLaw H)] [IsFiniteMeasure (marksLaw H C D)] :
    MeasurePreserving (fun z : Ω × ((ℕ × ℕ × Marks H C) × ℝ) =>
      (z.1, z.2.1.1 * z.2.1.2.1, z.2.1.2.2, z.2.2))
      (weightedSampleLaw P π₀ wIn H C D (walkLength H C))
      ((weightedPrefix P π₀ wIn).prod ((productLaw H C).prod ((marksLaw H C D).prod offsetLaw))) := by
  let μ := weightedPrefix P π₀ wIn
  let : IsFiniteMeasure μ := ⟨(weighted_mass P π₀ wIn).trans_lt ENNReal.one_lt_top⟩
  let β := multiplierLaw H C (walkLength H C)
  let δ := auxiliaryLaw H
  let ω := marksLaw H C D
  have hmul : MeasurePreserving (fun p : ℕ × ℕ => p.1 * p.2) (β.prod δ) (productLaw H C) :=
    ⟨measurable_fst.mul measurable_snd, rfl⟩
  have h₁ := measurePreserving_prodAssoc β (δ.prod ω) offsetLaw
  have h₂ := (MeasurePreserving.id β).prod (measurePreserving_prodAssoc δ ω offsetLaw)
  have h₃ := prod_combine (κ := ω.prod offsetLaw) hmul
  exact (MeasurePreserving.id μ).prod (h₃.comp (h₂.comp h₁))

private theorem fixedRisk_nonnegative (O : Observable P)
    (π₀ : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (k : ℕ) (w : Marks H C) (ξ : ℝ) :
    0 ≤ fixedCellRisk O π₀ wIn H C τ k w ξ := by
  apply integral_nonneg
  intro a
  dsimp only
  split
  · rename_i ha
    exact integral_nonneg_of_ae ((risk_bounded (H := H) (C := C) O π₀ wIn).mono
      fun x hx => (hx ⟨a, ha⟩ w ξ (τ * walkLength H C)).1)
  · exact le_rfl

set_option maxHeartbeats 700000 in
private theorem cell_average (O : Observable P)
    (π₀ : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (k : ℕ) (hp : PoolReadable H C) (hcell : productLaw H C (logCell H k) ≠ 0)
    [IsProbabilityMeasure (multiplierLaw H C (walkLength H C))]
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)] :
    let ν := (marksLaw H C D).prod offsetLaw
    Integrable (fun p => fixedCellRisk O π₀ wIn H C τ k p.1 p.2) ν ∧
      (∫ p, fixedCellRisk O π₀ wIn H C τ k p.1 p.2 ∂ν) = cellRisk O π₀ wIn H C D τ k := by
  dsimp only
  let μ := weightedPrefix P π₀ wIn
  let σ := productLaw H C
  let E := logCell H k
  let ν := (marksLaw H C D).prod offsetLaw
  let κ := cond σ E
  let : IsFiniteMeasure μ := ⟨(weighted_mass P π₀ wIn).trans_lt ENNReal.one_lt_top⟩
  let : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.mul measurable_snd).aemeasurable).mpr
      (inferInstanceAs (IsProbabilityMeasure ((multiplierLaw H C (walkLength H C)).prod (auxiliaryLaw H))))
  let : IsProbabilityMeasure κ := cond_isProbabilityMeasure hcell
  let f := cellIntegrand O H C τ
  have hf : Integrable f (μ.prod (κ.prod ν)) := integrand_integrable O π₀ wIn hp κ ν
  let e : (Marks H C × ℝ) × (ℕ × Ω) ≃ᵐ Ω × ℕ × (Marks H C × ℝ) :=
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))).trans
      MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (ν.prod (κ.prod μ)) (μ.prod (κ.prod ν)) :=
    (measurePreserving_prodAssoc μ κ ν).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)).comp
        Measure.measurePreserving_swap)
  have hfe : Integrable (fun z => f (e z)) (ν.prod (κ.prod μ)) :=
    he.integrable_comp_of_integrable hf
  have hinner : (fun p => ∫ z : ℕ × Ω, f (e (p,z)) ∂κ.prod μ) =ᵐ[ν]
      (fun p => fixedCellRisk O π₀ wIn H C τ k p.1 p.2) := by
    filter_upwards [hfe.prod_right_ae] with p hp'
    rw [integral_prod _ hp']
    apply integral_congr_ae
    exact Eventually.of_forall fun a => by
      change (∫ y : Ω, cellIntegrand O H C τ (y, a, p) ∂μ) = _
      by_cases ha : 0 < a <;> simp [weightedExpectation, cellIntegrand, μ, ha]
  refine ⟨hfe.integral_prod_left.congr hinner, ?_⟩
  calc
    (∫ p, fixedCellRisk O π₀ wIn H C τ k p.1 p.2 ∂ν) =
        ∫ z, f (e z) ∂ν.prod (κ.prod μ) := by
      rw [integral_prod _ hfe]
      exact integral_congr_ae hinner.symm
    _ = ∫ z, f z ∂μ.prod (κ.prod ν) := he.integral_comp' _
    _ = cellRisk O π₀ wIn H C D τ k := by
      let A : Set (Ω × ℕ × (Marks H C × ℝ)) := univ ×ˢ (E ×ˢ univ)
      have hA : MeasurableSet A := MeasurableSet.univ.prod
        ((MeasurableSet.of_discrete (s := E)).prod MeasurableSet.univ)
      have hrestrict : (μ.prod (σ.prod ν)).restrict A = μ.prod ((σ.restrict E).prod ν) := by
        simp only [A, ← Measure.prod_restrict, Measure.restrict_univ]
      have hnorm : μ.prod (κ.prod ν) = (σ E)⁻¹ • (μ.prod (σ.prod ν)).restrict A := by
        rw [hrestrict]
        change μ.prod (((σ E)⁻¹ • σ.restrict E).prod ν) = _
        rw [Measure.prod_smul_left, Measure.prod_smul_right]
      let g : Ω × ((ℕ × ℕ × Marks H C) × ℝ) → Ω × ℕ × (Marks H C × ℝ) :=
        fun z => (z.1, z.2.1.1 * z.2.1.2.1, z.2.1.2.2, z.2.2)
      have hg : MeasurePreserving g (weightedSampleLaw P π₀ wIn H C D (walkLength H C))
          (μ.prod (σ.prod ν)) := product_sample_map π₀ wIn
      have hmap : ((weightedSampleLaw P π₀ wIn H C D (walkLength H C)).restrict
          (g ⁻¹' A)).map g = (μ.prod (σ.prod ν)).restrict A := by
        rw [← Measure.restrict_map hg.measurable hA, hg.map_eq]
      have hfm : AEStronglyMeasurable f ((μ.prod (σ.prod ν)).restrict A) :=
        (integrand_integrable (τ := τ) O π₀ wIn hp σ ν).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self
      rw [hnorm, integral_smul_measure, ← hmap,
        integral_map hg.measurable.aemeasurable (hmap.symm ▸ hfm)]
      rw [ENNReal.toReal_inv, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
      have hpre : g ⁻¹' A = {z | z.2.1.1 * z.2.1.2.1 ∈ logCell H k} := by
        ext z
        simp [g, A, E]
      rw [hpre]
      unfold cellRisk
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall fun ⟨x, ⟨b, d, w⟩, ξ⟩ => ?_
      by_cases hb : 0 < b <;> by_cases hd : 0 < d
      · have hh := Nat.mul_pos hb hd
        simp only [f, g, cellIntegrand, dite_eq_left hb, dite_eq_left hd, dite_eq_left hh]
        rfl
      · simp [f, g, cellIntegrand, hb, Nat.eq_zero_of_not_pos hd]
      · simp [f, g, cellIntegrand, Nat.eq_zero_of_not_pos hb]
      · simp [f, g, cellIntegrand, Nat.eq_zero_of_not_pos hb]

/-- A bad event of probability less than one half leaves room to apply
Markov's inequality to the nonnegative loss. -/
private theorem choose_small_loss {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Integrable f ν) (hn : ∀ x, 0 ≤ f x)
    {B : Set X} (hB : ν B < ENNReal.ofReal (1 / 2)) {S : X → Prop} (hS : ∀ᵐ x ∂ν, S x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x, S x ∧ x ∉ B ∧ f x ≤ 4 * (∫ y, f y ∂ν) + ε := by
  let A := ∫ y, f y ∂ν
  let q := 4 * A + ε
  let F : Set X := {x | q ≤ f x}
  have hA : 0 ≤ A := integral_nonneg hn
  have hq : 0 < q := by dsimp [q]; positivity
  have hm : q * (ν F).toReal ≤ A := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hf q
  have hFreal : (ν F).toReal ≤ 1 / 4 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hq
    dsimp [q] at hh
    linarith
  by_contra! h
  have hcover : ∀ᵐ x ∂ν, x ∈ B ∪ F := hS.mono fun x hx => by
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr (h x hx hb).le
  have hcompl : ν (B ∪ F)ᶜ = 0 := mem_ae_iff.mp hcover
  have hmass : (1 : ℝ≥0∞) ≤ ν B + ν F := by
    have hu := measure_union_le (B ∪ F) (B ∪ F)ᶜ (μ := ν)
    rw [Set.union_compl_self, measure_univ, hcompl, add_zero] at hu
    exact hu.trans (measure_union_le B F)
  have hBl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB.le
  have htotal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top ν B, measure_ne_top ν F⟩) hmass
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hBl
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top ν B) (measure_ne_top ν F)] at htotal
  linarith

universe v

set_option maxHeartbeats 700000 in
theorem chooseMarksWindow_conditional : JointStatement.{v} := by
  classical
  intro X _ Q O primes π₀ wIn H k C D τ hD hCD hτ hDτ hH hcell hmean
  let A n := cellRisk (O n) (π₀ n) (wIn n) (H n) C D τ (k n)
  let bound n := ENNReal.ofReal (Real.exp (-6 * walkLength (H n) C * logLogHeight (H n)))
  let loss (n : ℕ) (p : Marks (H n) C × ℝ) :=
    fixedCellRisk (O n) (π₀ n) (wIn n) (H n) C τ (k n) p.1 p.2
  let valid (n : ℕ) (p : Marks (H n) C × ℝ) :=
    (∀ q, p.1 q ∈ Icc (0 : ℝ) 1) ∧ p.2 ∈ Ico (0 : ℝ) 1
  let good (n : ℕ) (p : Marks (H n) C × ℝ) :=
    valid n p ∧ scoreTail (H n) C p.1 (τ * walkLength (H n) C) ≤ bound n ∧
      loss n p ≤ 4 * A n + 1 / ((n : ℝ) + 1)
  have hpool := hH.eventually (eventual_readable C)
  have htail := (CodingScores.tailTypical C D τ hD hCD hτ hDτ).comp hH
  have hprob := hH.eventually (CodingBins.validDraws C D hD hCD)
  have hgood : ∀ᶠ n in atTop, ∃ p, good n p := by
    filter_upwards [hpool, hprob, hcell, htail.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)))]
      with n hp hl hc hb
    let := hl.2.2.2.2.1 (walkLength (H n) C)
    let := hl.2.2.2.2.2.1
    let := hl.2.2.2.2.2.2.1
    let : IsProbabilityMeasure (marksLaw (H n) C D) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : pool (H n) C => singleMarkLaw (H n) D))
    let ν := (marksLaw (H n) C D).prod offsetLaw
    let B := {p : Marks (H n) C × ℝ | bound n <
      scoreTail (H n) C p.1 (τ * walkLength (H n) C)}
    have hB : ν B < ENNReal.ofReal (1 / 2) := by
      have hmap : MeasurePreserving Prod.fst ν (marksLaw (H n) C D) := measurePreserving_fst
      have hset : MeasurableSet {w | bound n < scoreTail (H n) C w (τ * walkLength (H n) C)} :=
        measurableSet_lt measurable_const (CodingScores.measurable_scoreTail (H n) C _)
      rw [show B = Prod.fst ⁻¹' {w | bound n < scoreTail (H n) C w (τ * walkLength (H n) C)} from rfl, ← Measure.map_apply hmap.measurable hset, hmap.map_eq]
      exact hb
    have hw : ∀ᵐ w ∂marksLaw (H n) C D, ∀ q, w q ∈ Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun q =>
        (measurePreserving_eval (fun _ : pool (H n) C => singleMarkLaw (H n) D) q).quasiMeasurePreserving.ae (singleMark_support (H n) D)
    have hξ : ∀ᵐ x ∂offsetLaw, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
    have hs : ∀ᵐ p ∂ν, valid n p :=
      ((Measure.quasiMeasurePreserving_fst (μ := marksLaw (H n) C D) (ν := offsetLaw)).ae hw).and
        ((Measure.quasiMeasurePreserving_snd (μ := marksLaw (H n) C D) (ν := offsetLaw)).ae hξ)
    obtain ⟨hi, he⟩ := cell_average (D := D) (τ := τ) (O n) (π₀ n) (wIn n) (k n) hp hc
    obtain ⟨p, hvalid, htail', hr⟩ := choose_small_loss (ν := ν) hi
      (fun p => fixedRisk_nonnegative (O n) (π₀ n) (wIn n) (k n) p.1 p.2) hB hs
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨p, hvalid, le_of_not_gt htail', ?_⟩
    change (∫ y, fixedCellRisk (O n) (π₀ n) (wIn n) (H n) C τ (k n) y.1 y.2 ∂ν) = _ at he
    simpa only [he, A, loss] using hr
  let pick (n : ℕ) : Marks (H n) C × ℝ :=
    if h : ∃ p, good n p then h.choose else (fun _ => 0, 0)
  have hpick : ∀ᶠ n in atTop, good n (pick n) := hgood.mono fun n hn => by
    simpa only [pick, dite_eq_left hn] using hn.choose_spec
  refine ⟨fun n => (pick n).1, fun n => (pick n).2, ?_, hpick.mono (fun _ hn => hn.2.1), ?_, ?_⟩
  · intro n
    by_cases h : ∃ p, good n p
    · simpa only [pick, dite_eq_left h] using h.choose_spec.1
    · change valid n (pick n)
      rw [show pick n = (fun _ => 0, 0) by exact dite_eq_right h]
      simp [valid]
  · have ht : Tendsto (fun n => 4 * A n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add] using
        (hmean.const_mul 4).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun n => fixedRisk_nonnegative (O n) (π₀ n) (wIn n)
        (k n) (pick n).1 (pick n).2) (hpick.mono fun _ hn => hn.2.2)
  · filter_upwards [hpool] with n hn
    exact CodingVersions.selectedVersions (O n) (H n) C hn (pick n).1 (pick n).2
      (τ * walkLength (H n) C)

end
end OrdinaryV89.CodingJoint

universe v8_closure_23c2363e58e75459_u0
theorem _root_.«OrdinaryV89».«CodingJoint».«chooseMarksWindow» : _root_.«OrdinaryV89».«CodingJointSpec».«JointStatement».{v8_closure_23c2363e58e75459_u0} :=
  @_root_.«OrdinaryV89».«CodingJoint».«chooseMarksWindow_conditional».{v8_closure_23c2363e58e75459_u0}
