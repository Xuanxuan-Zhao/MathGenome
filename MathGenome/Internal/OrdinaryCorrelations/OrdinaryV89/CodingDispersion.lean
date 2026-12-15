import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDispersion
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import Batteries.Tactic.OpenPrivate

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology ProbabilityTheory

namespace OrdinaryV89.CodingDispersion

open CodingModelSpec CodingDrawsSpec CodingPosteriorSpec CodingDispersionSpec
open private factor_prime scale_val measurable_sample measurable_total measurable_weight from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior
open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω]

def Good : GoodType := @CodingDispersionSpec.Good

private def extendCoordinates {s : Finset Nat.Primes} (a : LocalCoordinates s) : ProfiniteInt :=
  fun p => if hp : p ∈ s then a ⟨p, hp⟩ else 0

private theorem measurable_extendCoordinates {s : Finset Nat.Primes} :
    Measurable (extendCoordinates (s := s)) := by
  apply Measurable.of_eval
  intro p
  by_cases hp : p ∈ s
  · simpa [extendCoordinates, hp] using (measurable_pi_apply (⟨p, hp⟩ : s))
  · simp [extendCoordinates, hp, measurable_const]

private theorem phase_eq_divides (Q : PrefixData Ω) {d : ℕ} (hd : 0 < d) (y : Ω) :
    letI : NeZero d := ⟨hd.ne'⟩
    y ∈ Q.phase (positiveScale d) ↔ ProfiniteInt.Divides d (Q.z y) := by
  rw [show positiveScale d = ⟨d, hd⟩ from Subtype.ext (scale_val hd)]
  rfl

private theorem residue_extension (Q : PrefixData Ω) {H d : ℕ} (hd : d ∈ auxiliaryFactors H)
    (y : Ω) :
    letI : NeZero d := ⟨(auxiliaryFactor_pos hd).ne'⟩
    ProfiniteInt.residue d (extendCoordinates (auxiliaryCoordinates Q H y)) =
      ProfiniteInt.residue d (Q.z y) := by
  letI : NeZero d := ⟨(auxiliaryFactor_pos hd).ne'⟩
  apply (ProfiniteInt.crt d).injective
  change (ProfiniteInt.crt d) ((ProfiniteInt.crt d).symm _) =
    (ProfiniteInt.crt d) ((ProfiniteInt.crt d).symm _)
  simp only [RingEquiv.apply_symm_apply]
  funext p
  have hp := factor_prime hd (ProfiniteInt.primeIndex p) (Nat.dvd_of_mem_primeFactors p.property)
  change LocalUniformity.Compatible.residue _ _
      (extendCoordinates (auxiliaryCoordinates Q H y) (ProfiniteInt.primeIndex p)) = _
  simp [extendCoordinates, hp, auxiliaryCoordinates]
  rfl

open Classical in
private def baseWeight (H b d : ℕ) (a : ℝ × LocalCoordinates (auxiliaryPrimes H)) : ℝ≥0∞ :=
  if hd : d ∈ auxiliaryFactors H then
    letI : NeZero d := ⟨(auxiliaryFactor_pos hd).ne'⟩
    if ProfiniteInt.Divides d (extendCoordinates a.2) ∧ a.1 ≤ (b : ℝ) * d
    then (d : ℝ≥0∞)⁻¹ else 0
  else 0

private theorem measurable_baseWeight (H b d : ℕ) : Measurable (baseWeight H b d) := by
  unfold baseWeight
  split
  · rename_i hd
    letI : NeZero d := ⟨(auxiliaryFactor_pos hd).ne'⟩
    exact Measurable.ite
      (((ProfiniteInt.continuous_residue d).measurable.comp
        (measurable_extendCoordinates.comp measurable_snd) (measurableSet_singleton 0)).inter
          (measurable_fst measurableSet_Iic)) measurable_const measurable_const
  · exact measurable_const

private theorem baseWeight_eq (Q : PrefixData Ω) (H b d : ℕ) (y : Ω) :
    baseWeight H b d (Q.u y, auxiliaryCoordinates Q H y) = weight Q H b y d := by
  unfold baseWeight weight
  split
  · rename_i hd
    have hphase := phase_eq_divides Q (auxiliaryFactor_pos hd) y
    have hext := residue_extension Q hd y
    letI : NeZero d := ⟨(auxiliaryFactor_pos hd).ne'⟩
    have h : ProfiniteInt.Divides d (extendCoordinates (auxiliaryCoordinates Q H y)) ∧
        Q.u y ≤ (b : ℝ) * d ↔
        d ∈ auxiliaryFactors H ∧ y ∈ Q.phase (positiveScale d) ∧ Q.u y ≤ (b : ℝ) * d := by
      simp [hd, hphase, ProfiniteInt.Divides, hext]
    by_cases hpass : d ∈ auxiliaryFactors H ∧ y ∈ Q.phase (positiveScale d) ∧
        Q.u y ≤ (b : ℝ) * d
    · simp only [ite_eq_left hpass, ite_eq_left (h.mpr hpass)]
    · simp only [ite_eq_right hpass, ite_eq_right (mt h.mp hpass)]
  · rename_i hd
    rw [ite_eq_right (fun h => hd h.1)]

private def basePosterior (H b : ℕ) (a : ℝ × LocalCoordinates (auxiliaryPrimes H)) :
    ℕ → ℝ≥0∞ :=
  fun d => (∑ e ∈ auxiliaryFactors H, baseWeight H b e a)⁻¹ * baseWeight H b d a

private theorem measurable_basePosterior (H b : ℕ) : Measurable (basePosterior H b) :=
  Measurable.of_eval fun d =>
    (Finset.measurable_sum _ fun e _ => measurable_baseWeight H b e).inv.mul
      (measurable_baseWeight H b d)

private theorem measurable_summaryFlag (H b : ℕ) (c : ℝ) :
    Measurable (fun a : ℝ × LocalCoordinates (auxiliaryPrimes H) =>
      if ∀ d ∈ auxiliaryFactors H,
        basePosterior H b a d ≤ ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))
      then true else false) := by
  have he : {a : ℝ × LocalCoordinates (auxiliaryPrimes H) | ∀ d ∈ auxiliaryFactors H,
      basePosterior H b a d ≤ ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))} =
      ⋂ d ∈ auxiliaryFactors H,
        (fun a => basePosterior H b a d) ⁻¹'
          Iic (ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))) := by
    ext a
    simp
  have hm := (auxiliaryFactors H).measurableSet_biInter fun d _ =>
    ((measurable_pi_apply d).comp (measurable_basePosterior H b))
      (measurableSet_Iic (a := ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))))
  have hm' := he.symm ▸ hm
  exact Measurable.ite hm' measurable_const measurable_const

theorem information : informationStatement := by
  intro Ω _ P H C b hb hdis hnon c
  let Q := P.toPrefixData
  let f := fun a : ℝ × LocalCoordinates (auxiliaryPrimes H) =>
    (basePosterior H b a,
      if ∀ d ∈ auxiliaryFactors H,
        basePosterior H b a d ≤ ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))
      then true else false)
  have hf : Measurable f :=
    (measurable_basePosterior H b).prodMk (measurable_summaryFlag H b c)
  have he (y : Ω) : summary Q H b c y = f (Q.u y, auxiliaryCoordinates Q H y) := by
    have hp : basePosterior H b (Q.u y, auxiliaryCoordinates Q H y) = posterior Q H b y := by
      funext d
      simp [basePosterior, posterior, totalWeight, baseWeight_eq]
    simp [summary, CodingDispersionSpec.Good, f, hp]
  refine ⟨⟨f, hf, he⟩, ?_⟩
  obtain ⟨hpool, hprod⟩ := CodingPosterior.poolIndependence P H C b hb hdis hnon
  have haux : Measurable (auxiliaryCoordinates Q H) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.val).comp Q.measurable_z
  let other := fun t : Ω × ℕ => (Q.u t.1, auxiliaryCoordinates Q H t.1, t.2)
  have ho : Measurable other :=
    (Q.measurable_u.comp measurable_fst).prodMk ((haux.comp measurable_fst).prodMk measurable_snd)
  let g := fun t : ℝ × LocalCoordinates (auxiliaryPrimes H) × ℕ => f (t.1, t.2.1)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hs : Measurable (summary Q H b c) := by
    convert hf.comp (Q.measurable_u.prodMk haux) using 1
    exact funext he
  change (sampleLaw Q H b).map _ = _
  rw [sampleLaw, Measure.map_map (hpool.prodMk hs) measurable_fst,
    Measure.map_map hs measurable_fst]
  have hm : (fun y => (poolCoordinates Q H C b y, summary Q H b c y)) ∘ Prod.fst =
      (Prod.map id g) ∘ (fun t : Ω × ℕ => (poolCoordinates Q H C b t.1, other t)) := by
    funext t
    simp [other, g, he]
  have hm' : summary Q H b c ∘ Prod.fst = g ∘ other := by
    funext t
    simp [other, g, he]
  have hpair : Measurable (fun t : Ω × ℕ => (poolCoordinates Q H C b t.1, other t)) :=
    (hpool.comp measurable_fst).prodMk ho
  letI := Q.probability unitCutoff
  letI := CodingDraws.auxiliaryLawProbability H hnon
  letI : IsProbabilityMeasure (joint Q H b) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sample Q b).aemeasurable).2 inferInstance
  rw [hm, hm', ← Measure.map_map (measurable_id.prodMap hg) hpair, hprod,
    ← Measure.map_prod_map _ _ measurable_id hg,
    Measure.map_id, Measure.map_map hg ho]

open private auxiliary_log_bound logLogHeight_atTop logHeight_atTop auxiliaryFactors_nonempty
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private chosen_product chosen_of_product hit_set_measurable joint_sum scaled_probability
  admissible_pos preimage_divides measurable_hit total_ne_top from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior

private def primeProduct (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

private theorem chosen_card {H d : ℕ} (hd : d ∈ auxiliaryFactors H) :
    (chosenPrimes H d).card = auxiliaryCount H := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  rw [chosen_of_product (Finset.mem_powersetCard.mp hs).1]
  exact (Finset.mem_powersetCard.mp hs).2

private theorem prod_mem_factors {H : ℕ} {s : Finset Nat.Primes}
    (hs : s ⊆ auxiliaryPrimes H) (hc : s.card = auxiliaryCount H) :
    primeProduct s ∈ auxiliaryFactors H :=
  Finset.mem_image.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨hs, hc⟩, rfl⟩

private theorem chosen_hits_on_dilation (Q : PrefixData Ω) {H b d : ℕ}
    (hb : 0 < b) (hd : d ∈ auxiliaryFactors H) (x : Ω) :
    chosenPrimes H d ⊆ hitPrimes Q H (Q.D (positiveScale (b * d)) x) := by
  classical
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  apply Finset.mem_filter.mpr
  refine ⟨hp'.1, ?_⟩
  rw [Q.dilate_z]
  change ProfiniteInt.Divides p.val (ApDivisionSpec.multiply (positiveScale (b*d)).val (Q.z x))
  rw [preimage_divides, scale_val (Nat.mul_pos hb (auxiliaryFactor_pos hd))]
  exact Or.inl (dvd_mul_of_dvd_right hp'.2 b)

private theorem extraHitCount_eq (Q : PrefixData Ω) (H d : ℕ) (y : Ω)
    (hsub : chosenPrimes H d ⊆ hitPrimes Q H y) :
    extraHitCount Q H d y = ((hitPrimes Q H y).card : ℝ) - (chosenPrimes H d).card := by
  classical
  have he : (remainingPrimes H d).filter
      (fun p : Nat.Primes => letI : NeZero p.val := ⟨p.property.ne_zero⟩
                ProfiniteInt.Divides p.val (Q.z y)) =
      hitPrimes Q H y \ chosenPrimes H d := by
    ext p
    simp only [remainingPrimes, hitPrimes, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [extraHitCount]
  change (∑ p ∈ remainingPrimes H d,
    if (letI : NeZero p.val := ⟨p.property.ne_zero⟩; ProfiniteInt.Divides p.val (Q.z y))
    then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

private theorem memLp_extra (Q : PrefixData Ω) (H b d : ℕ) :
    MemLp (extraHitCount Q H d) 2 (scaledLaw Q b d) := by
  classical
  letI := scaled_probability Q b d
  have he : extraHitCount Q H d = ∑ p ∈ remainingPrimes H d, hitIndicator Q p := by
    funext y
    simp [extraHitCount, Finset.sum_apply]
  rw [he]
  refine memLp_finsetSum' (remainingPrimes H d) ?_
  intro p _
  apply MemLp.of_bound (measurable_hit Q p).aestronglyMeasurable 1
  filter_upwards with y
  unfold hitIndicator
  split <;> simp

private theorem scaled_hits_tail (P : PrefixModel Ω) {H b d : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hd : d ∈ auxiliaryFactors H) (hℓ : 30 ≤ logLogHeight H)
    (hm : |extraHitMean H d - (2 / 15 : ℝ) * logLogHeight H| < 1) :
    scaledLaw P.toPrefixData b d {y |
      ((hitPrimes P.toPrefixData H y).card : ℝ) <
        auxiliaryCount H + logLogHeight H / 20} ≤
      ENNReal.ofReal (80 / logLogHeight H) := by
  let Q := P.toPrefixData
  let μ := scaledLaw Q b d
  letI := scaled_probability Q b d
  obtain ⟨_, _, he, hv⟩ := CodingPosterior.extraHits P H C b d hb hdis hd
  let s : Set Ω := {y | ((hitPrimes Q H y).card : ℝ) < auxiliaryCount H + logLogHeight H / 20}
  have hs : MeasurableSet s := by
    have hhit : Measurable (hitPrimes Q H) :=
      measurable_to_countable' (hit_set_measurable Q H)
    exact (measurable_of_countable (fun E : Finset Nat.Primes => (E.card : ℝ))).comp hhit
      measurableSet_Iio
  let T : Set Ω := {y | logLogHeight H / 20 ≤
    |extraHitCount Q H d y - ∫ x, extraHitCount Q H d x ∂μ|}
  have hT : MeasurableSet T := measurableSet_le measurable_const
    ((Finset.measurable_sum (remainingPrimes H d) fun p _ => measurable_hit Q p).sub measurable_const).abs
  have hsub : μ s ≤ μ T := by
    change (Measure.map (Q.D (positiveScale (b*d))) (Q.M unitCutoff)) s ≤
      (Measure.map (Q.D (positiveScale (b*d))) (Q.M unitCutoff)) T
    rw [Measure.map_apply (Q.measurable_D _) hs, Measure.map_apply (Q.measurable_D _) hT]
    apply measure_mono
    intro x hx
    change ((hitPrimes Q H (Q.D (positiveScale (b*d)) x)).card : ℝ) < _ at hx
    change logLogHeight H / 20 ≤
      |extraHitCount Q H d (Q.D (positiveScale (b*d)) x) - ∫ y, extraHitCount Q H d y ∂μ|
    rw [extraHitCount_eq _ _ _ _ (chosen_hits_on_dilation Q (admissible_pos hb) hd x),
      chosen_card hd, he]
    apply le_abs.mpr
    right
    have hh := (abs_lt.mp hm).1
    linarith
  exact hsub.trans ((meas_ge_le_variance_div_sq (memLp_extra Q H b d)
    (by linarith : 0 < logLogHeight H / 20)).trans (ENNReal.ofReal_le_ofReal (by
      have hℓp : 0 < logLogHeight H := by linarith
      apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < logLogHeight H / 20))).mpr
      have heq : 80 / logLogHeight H * (logLogHeight H / 20) ^ 2 = logLogHeight H / 5 := by
        field_simp
        <;> ring
      rw [heq]
      have hh := (abs_lt.mp hm).2
      linarith)))

private def logCell (H : ℕ) (d : ℕ) : ℕ :=
  ⌊logHeight H * Real.log (d : ℝ)⌋₊

private theorem logCell_close {H d e : ℕ} (hL : 0 < logHeight H)
    (hd : 0 < d) (he : 0 < e) (hc : logCell H d = logCell H e) :
    (d : ℝ) * Real.exp (-(logHeight H)⁻¹) ≤ e ∧
      (e : ℝ) ≤ d * Real.exp ((logHeight H)⁻¹) := by
  have ha := Nat.floor_le
    (mul_nonneg hL.le (Real.log_nonneg (by exact_mod_cast hd : 1 ≤ (d : ℝ))))
  have hb := Nat.floor_le
    (mul_nonneg hL.le (Real.log_nonneg (by exact_mod_cast he : 1 ≤ (e : ℝ))))
  have hac := Nat.lt_floor_add_one (logHeight H * Real.log (d : ℝ))
  have hbc := Nat.lt_floor_add_one (logHeight H * Real.log (e : ℝ))
  change (logCell H d : ℝ) ≤ _ at ha
  change (logCell H e : ℝ) ≤ _ at hb
  change _ < (logCell H d : ℝ) + 1 at hac
  change _ < (logCell H e : ℝ) + 1 at hbc
  rw [hc] at ha hac
  have hdiv : logHeight H * (logHeight H)⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have he' : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  constructor
  · have hh : Real.log (d : ℝ) - (logHeight H)⁻¹ ≤ Real.log (e : ℝ) := by
      apply le_of_mul_le_mul_left _ hL
      rw [mul_sub, hdiv]
      linarith
    simpa [sub_eq_add_neg, Real.exp_add, Real.exp_log hd', Real.exp_log he'] using
      Real.exp_le_exp.mpr hh
  · have hh : Real.log (e : ℝ) ≤ Real.log (d : ℝ) + (logHeight H)⁻¹ := by
      apply le_of_mul_le_mul_left _ hL
      rw [mul_add, hdiv]
      linarith
    simpa [Real.exp_add, Real.exp_log hd', Real.exp_log he'] using Real.exp_le_exp.mpr hh

private theorem logCell_mem {H d : ℕ} (hL : 1 ≤ logHeight H)
    (hd : d ∈ auxiliaryFactors H) :
    logCell H d ∈ Finset.range (⌊logHeight H ^ 2⌋₊ + 1) := by
  have hp := auxiliary_log_bound (zero_lt_one.trans_le hL) hd
  apply Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
  calc
    _ ≤ logHeight H * logHeight H ^ (7 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_left hp.2 (zero_le_one.trans hL)
    _ ≤ logHeight H * logHeight H := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hL)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (7 / 12 : ℝ) ≤ 1)
    _ = _ := (pow_two _).symm


private theorem count_candidates {H : ℕ} {E : Finset Nat.Primes}
    (hL : 0 < logHeight H) (hℓ : 256 ≤ logLogHeight H)
    (hE : (auxiliaryCount H : ℝ) + logLogHeight H / 20 ≤ E.card) :
    Real.exp (logLogHeight H ^ 2 / 400) ≤
      ((E.powersetCard (auxiliaryCount H)).card : ℝ) := by
  let ℓ := logLogHeight H
  let k := auxiliaryCount H
  let j := ⌊ℓ / 20⌋₊
  have hj₀ : (ℓ / 40 : ℝ) ≤ j := by
    have h := Nat.lt_floor_add_one (ℓ / 20)
    dsimp [j]
    change 256 ≤ ℓ at hℓ
    linarith
  have hj₁ : (j : ℝ) ≤ ℓ / 20 := Nat.floor_le (by dsimp [ℓ]; linarith)
  have hjp : 0 < (j : ℝ) := by change 256 ≤ ℓ at hℓ; linarith
  have hkj : k + j ≤ E.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    exact (add_le_add_right hj₁ (k : ℝ)).trans hE
  have hsmall : 2 * ℓ ≤ Real.exp (ℓ / 8) := by
    have hh := Real.pow_div_factorial_le_exp (x := ℓ / 8) (by change 256 ≤ ℓ at hℓ; linarith) 2
    norm_num [Nat.factorial] at hh
    change 256 ≤ ℓ at hℓ
    nlinarith [mul_nonneg (show 0 ≤ ℓ by linarith) (show 0 ≤ ℓ - 256 by linarith)]
  have hpow : logHeight H ^ (1 / 4 : ℝ) = Real.exp (ℓ / 4) := by
    rw [Real.rpow_def_of_pos hL]
    congr 1
    change ℓ * (1 / 4 : ℝ) = ℓ / 4
    ring
  have hk : Real.exp (ℓ / 4) / 2 ≤ k := by
    have hb : 2 ≤ Real.exp (ℓ / 4) := by
      have hh := Real.add_one_le_exp (ℓ / 4)
      change 256 ≤ ℓ at hℓ
      linarith
    have hh : Real.exp (ℓ / 4) < (k : ℝ) + 1 := hpow ▸ Nat.lt_floor_add_one _
    linarith
  have hratio : Real.exp (ℓ / 8) ≤ (k : ℝ) / j := by
    apply (le_div_iff₀ hjp).mpr
    calc
      _ ≤ Real.exp (ℓ / 8) * (Real.exp (ℓ / 8) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith
      _ = Real.exp (ℓ / 4) / 2 := by
        rw [← mul_div_assoc, ← Real.exp_add]
        ring_nf
      _ ≤ _ := hk
  have hchoose : ((k : ℝ) / j) ^ j ≤ ((k + j).choose j : ℝ) := by
    have hf : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    rw [div_pow]
    refine (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast j.factorial_pos) hf).trans ?_
    have hn : k + j + 1 - j = k + 1 := by omega
    have hh := Nat.pow_le_choose (α := ℝ) j (k+j)
    rw [hn, Nat.cast_add, Nat.cast_one] at hh
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _) (by positivity)).trans hh
  rw [Finset.card_powersetCard]
  calc
    _ ≤ Real.exp ((ℓ / 8) * (j : ℝ)) := by
      apply Real.exp_le_exp.mpr
      change 256 ≤ ℓ at hℓ
      change ℓ ^ 2 / 400 ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hj₀ (show 0 ≤ ℓ / 8 by linarith)]
    _ = Real.exp (ℓ / 8) ^ j := by rw [mul_comm, Real.exp_nat_mul]
    _ ≤ ((k : ℝ) / j) ^ j := pow_le_pow_left₀ (Real.exp_nonneg _) hratio _
    _ ≤ ((k + j).choose j : ℝ) := hchoose
    _ = ((k + j).choose k : ℝ) := by rw [← Nat.choose_symm_add, Nat.add_comm]
    _ ≤ _ := by exact_mod_cast Nat.choose_le_choose k hkj

private def cellMembers (H : ℕ) (E : Finset Nat.Primes) (i : ℕ) : Finset (Finset Nat.Primes) :=
  (E.powersetCard (auxiliaryCount H)).filter fun s => logCell H (primeProduct s) = i

private def smallCell (H : ℕ) (E : Finset Nat.Primes) (s : Finset Nat.Primes) : Prop :=
  (cellMembers H E (logCell H (primeProduct s))).card <
    Real.exp (logLogHeight H ^ 2 / 800)

private noncomputable instance (H : ℕ) (E : Finset Nat.Primes) : DecidablePred (smallCell H E) :=
  Classical.decPred _

private theorem smallCell_count {H : ℕ} {E : Finset Nat.Primes}
    (hL : 1 ≤ logHeight H) (hE : E ⊆ auxiliaryPrimes H) :
    (((E.powersetCard (auxiliaryCount H)).filter (smallCell H E)).card : ℝ) ≤
      (logHeight H ^ 2 + 1) * Real.exp (logLogHeight H ^ 2 / 800) := by
  classical
  let K := (E.powersetCard (auxiliaryCount H)).filter (smallCell H E)
  let I := Finset.range (⌊logHeight H ^ 2⌋₊ + 1)
  have hmap (s : Finset Nat.Primes) (hs : s ∈ K) : logCell H (primeProduct s) ∈ I := by
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
    exact logCell_mem hL (prod_mem_factors (hs.trans hE) hc)
  change (K.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ I, Real.exp (logLogHeight H ^ 2 / 800) := by
      apply Finset.sum_le_sum
      intro i _
      let F := K.filter fun s => logCell H (primeProduct s) = i
      change (F.card : ℝ) ≤ _
      by_cases hF : F.Nonempty
      · obtain ⟨s, hs⟩ := hF
        obtain ⟨hK, he⟩ := Finset.mem_filter.mp hs
        have hsmall := (Finset.mem_filter.mp hK).2
        unfold smallCell at hsmall
        rw [he] at hsmall
        apply le_trans _ hsmall.le
        exact_mod_cast Finset.card_le_card (show F ⊆ cellMembers H E i from
          fun t ht => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
        positivity
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
      gcongr
      exact Nat.floor_le (sq_nonneg _)

private theorem joint_probability (Q : PrefixData Ω) (H b : ℕ)
    (hn : (auxiliaryFactors H).Nonempty) : IsProbabilityMeasure (joint Q H b) := by
  letI := Q.probability unitCutoff
  letI := CodingDraws.auxiliaryLawProbability H hn
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sample Q b).aemeasurable).2 inferInstance

private theorem joint_bound_from_scaled (Q : PrefixData Ω) (H b : ℕ)
    (hn : (auxiliaryFactors H).Nonempty) {s : Set (Ω × ℕ)} (hs : MeasurableSet s)
    (r : ℝ≥0∞) (hr : ∀ d ∈ auxiliaryFactors H, scaledLaw Q b d ((fun y => (y,d)) ⁻¹' s) ≤ r) :
    joint Q H b s ≤ r := by
  letI := joint_probability Q H b hn
  let a := fun d : ℕ => (auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹
  have hmap (d : ℕ) : Measurable (fun y : Ω => (y,d)) := measurable_id.prodMk measurable_const
  have hsum : (∑ d ∈ auxiliaryFactors H, a d) = 1 := by
    have he := measure_univ (μ := joint Q H b)
    rw [joint_sum, Measure.finsetSum_apply] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro d _
    letI := scaled_probability Q b d
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmap d) MeasurableSet.univ,
      preimage_univ, measure_univ, mul_one]
  rw [joint_sum, Measure.finsetSum_apply]
  calc
    _ ≤ ∑ d ∈ auxiliaryFactors H, a d * r := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmap d) hs]
      exact mul_le_mul' le_rfl (hr d hd)
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem measurable_hitPrimes (Q : PrefixData Ω) (H : ℕ) :
    Measurable (hitPrimes Q H) :=
  measurable_to_countable' (hit_set_measurable Q H)

private theorem hits_subset (Q : PrefixData Ω) (H : ℕ) (y : Ω) :
    hitPrimes Q H y ⊆ auxiliaryPrimes H := by
  classical
  exact Finset.filter_subset _ _

private theorem measure_smallCell (P : PrefixModel Ω) {H b : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hn : (auxiliaryFactors H).Nonempty) (hL : 1 ≤ logHeight H) (hℓ : 256 ≤ logLogHeight H) :
    joint P.toPrefixData H b {t | (auxiliaryCount H : ℝ) + logLogHeight H / 20 ≤
        (hitPrimes P.toPrefixData H t.1).card ∧
      smallCell H (hitPrimes P.toPrefixData H t.1) (chosenPrimes H t.2)} ≤
      ENNReal.ofReal ((logHeight H ^ 2 + 1) * Real.exp (-(logLogHeight H ^ 2 / 800))) := by
  classical
  let Q := P.toPrefixData
  let μ := joint Q H b
  letI := joint_probability Q H b hn
  let r := ENNReal.ofReal ((logHeight H ^ 2 + 1) * Real.exp (-(logLogHeight H ^ 2 / 800)))
  let T := (auxiliaryPrimes H).powerset.filter fun E =>
    (auxiliaryCount H : ℝ) + logLogHeight H / 20 ≤ E.card
  let B := fun E => hitEvent Q H E
  let F := fun E : Finset Nat.Primes => {s | smallCell H E s}
  let f := fun t : Ω × ℕ => chosenPrimes H t.2
  have hf : Measurable f := (measurable_of_countable (chosenPrimes H)).comp measurable_snd
  have hm (E : Finset Nat.Primes) : MeasurableSet (B E) :=
    (measurable_hitPrimes Q H).comp measurable_fst (measurableSet_singleton E)
  have he : {t : Ω × ℕ | (auxiliaryCount H : ℝ) + logLogHeight H / 20 ≤
        (hitPrimes Q H t.1).card ∧ smallCell H (hitPrimes Q H t.1) (chosenPrimes H t.2)} =
      ⋃ E ∈ T, B E ∩ f ⁻¹' F E := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨hitPrimes Q H t.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hits_subset Q H t.1), h⟩, rfl, hs⟩
    · rintro ⟨E, hE, hhit, hs⟩
      change hitPrimes Q H t.1 = E at hhit
      rw [hhit]
      exact ⟨(Finset.mem_filter.mp hE).2, hs⟩
  have hbound (E : Finset Nat.Primes) (hE : E ∈ T) : μ (B E ∩ f ⁻¹' F E) ≤ r * μ (B E) := by
    by_cases hz : μ (B E) = 0
    · exact (measure_mono inter_subset_left).trans (by simp [hz])
    have hcond := CodingPosterior.uniformGivenHits P H C b hb hdis hn E hz
    have hF : MeasurableSet (F E) := (Set.to_countable _).measurableSet
    rw [← cond_mul_eq_inter (hm E), ← Measure.map_apply hf hF, hcond,
      Measure.uniformOfFinset_apply]
    apply mul_le_mul' _ le_rfl
    obtain ⟨hsub, hsize⟩ := Finset.mem_filter.mp hE
    have hlo := count_candidates (zero_lt_one.trans_le hL) hℓ hsize
    have hhi := smallCell_count hL (Finset.mem_powerset.mp hsub)
    have hd' : 0 < ((E.powersetCard (auxiliaryCount H)).card : ℝ) :=
      (Real.exp_pos _).trans_le hlo
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hd']
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hd').mpr
    refine hhi.trans ?_
    calc
      _ = (logHeight H ^ 2 + 1) * Real.exp (-(logLogHeight H ^ 2 / 800)) *
          Real.exp (logLogHeight H ^ 2 / 400) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hpair : Set.PairwiseDisjoint (T : Set (Finset Nat.Primes)) B := by
    intro E _ E' _ hne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact hne (ht.symm.trans ht')
  change μ _ ≤ r
  rw [he]
  calc
    _ ≤ ∑ E ∈ T, μ (B E ∩ f ⁻¹' F E) := measure_biUnion_finset_le _ _
    _ ≤ ∑ E ∈ T, r * μ (B E) := Finset.sum_le_sum hbound
    _ ≤ r := by
      rw [← Finset.mul_sum, ← measure_biUnion_finset hpair (fun E _ => hm E)]
      simpa using mul_le_mul' (a := r) le_rfl (measure_mono (subset_univ _) :
        μ (⋃ E ∈ T, B E) ≤ μ univ)

open private uniform_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

private def cutoffOK (Q : PrefixData Ω) (H b d : ℕ) (y : Ω) : Prop :=
  (b : ℝ) * d * (logHeight H)⁻¹ ≤ Q.u y ∧
    Q.u y ≤ (b : ℝ) * d * Real.exp (-(logHeight H)⁻¹)

private theorem measurable_cutoffOK (Q : PrefixData Ω) (H b d : ℕ) :
    MeasurableSet {y | cutoffOK Q H b d y} :=
  (measurableSet_le measurable_const Q.measurable_u).inter
    (measurableSet_le Q.measurable_u measurable_const)

private theorem scaled_cutoff_tail (Q : PrefixData Ω) {H b d : ℕ}
    (hL : 1 ≤ logHeight H) (hb : 0 < b) (hd : 0 < d) :
    scaledLaw Q b d {y | ¬cutoffOK Q H b d y} ≤ ENNReal.ofReal
      ((logHeight H)⁻¹ + (1 - Real.exp (-(logHeight H)⁻¹))) := by
  let a := positiveScale (b*d)
  let L := logHeight H
  have ha : 0 < ((a.val : ℕ) : ℝ) := by exact_mod_cast a.property
  have hv : ((a.val : ℕ) : ℝ) = (b : ℝ) * d := by
    rw [scale_val (Nat.mul_pos hb hd), Nat.cast_mul]
  let T : Set ℝ := (Icc L⁻¹ (Real.exp (-L⁻¹)))ᶜ
  have hpre : Q.D a ⁻¹' {y | ¬cutoffOK Q H b d y} = Q.u ⁻¹' T := by
    ext x
    change (¬cutoffOK Q H b d (Q.D a x)) ↔ _
    rw [cutoffOK, Q.dilate_u, ← hv, mul_le_mul_iff_of_pos_left ha, mul_le_mul_iff_of_pos_left ha]
    rfl
  have hT : MeasurableSet T := measurableSet_Icc.compl
  change (Measure.map (Q.D a) (Q.M unitCutoff)) {y | ¬cutoffOK Q H b d y} ≤ _
  have hbad : MeasurableSet {y | ¬cutoffOK Q H b d y} :=
    (measurable_cutoffOK Q H b d).compl
  rw [Measure.map_apply (Q.measurable_D a) hbad,
    hpre, ← Measure.map_apply Q.measurable_u hT, uniform_map]
  have hd₀ : 0 ≤ L⁻¹ := by dsimp [L]; positivity
  have hball : Ioc 0 (1 : ℝ) ∩ T ⊆ Ioc 0 L⁻¹ ∪ Ioc (Real.exp (-L⁻¹)) 1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    change ¬ (L⁻¹ ≤ x ∧ x ≤ Real.exp (-L⁻¹)) at hx2
    rcases not_and_or.mp hx2 with h | h
    · exact Or.inl ⟨hx1.1, (lt_of_not_ge h).le⟩
    · exact Or.inr ⟨lt_of_not_ge h, hx1.2⟩
  change cond volume (Ioc 0 (1 : ℝ)) T ≤ _
  rw [cond_apply measurableSet_Ioc, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  refine (measure_mono hball).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ioc, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_add hd₀ (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd₀)))]

open private divides_local from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior

private theorem phase_of_hitSubset (Q : PrefixData Ω) {H d : ℕ}
    (hd : d ∈ auxiliaryFactors H) (y : Ω) (hh : chosenPrimes H d ⊆ hitPrimes Q H y) :
    y ∈ Q.phase (positiveScale d) := by
  classical
  letI : NeZero d := ⟨(auxiliaryFactor_pos hd).ne'⟩
  rw [phase_eq_divides Q (auxiliaryFactor_pos hd)]
  change ProfiniteInt.residue d (Q.z y) = 0
  apply (ProfiniteInt.crt d).injective
  change (ProfiniteInt.crt d) ((ProfiniteInt.crt d).symm _) = (ProfiniteInt.crt d) 0
  rw [RingEquiv.apply_symm_apply, map_zero]
  funext p
  let q := ProfiniteInt.primeIndex p
  have hp := Nat.dvd_of_mem_primeFactors p.property
  have hm : q ∈ chosenPrimes H d := Finset.mem_filter.mpr ⟨factor_prime hd q hp, hp⟩
  have hzero := (divides_local q (Q.z y)).mp (Finset.mem_filter.mp (hh hm)).2
  have hpow : d.factorization q.val = 1 :=
    Nat.factorization_eq_one_of_squarefree ((CodingDraws.memAuxiliaryFactors H d).mp hd).1
      q.property hp
  change (fun k => LocalUniformity.Compatible.residue q.val k (Q.z y q) = 0)
    (d.factorization q.val)
  rw [hpow]
  exact hzero

private theorem hitSubset_of_phase (Q : PrefixData Ω) {H d : ℕ}
    (hd : d ∈ auxiliaryFactors H) (y : Ω) (hy : y ∈ Q.phase (positiveScale d)) :
    chosenPrimes H d ⊆ hitPrimes Q H y := by
  classical
  letI : NeZero d := ⟨(auxiliaryFactor_pos hd).ne'⟩
  have hzero := (phase_eq_divides Q (auxiliaryFactor_pos hd) y).mp hy
  intro p hp
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  obtain ⟨hpA, hpd⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpA, ?_⟩
  change ProfiniteInt.residue p.val (Q.z y) = 0
  rw [← ProfiniteInt.residue_compatible p.val d hpd]
  change ProfiniteInt.residue d (Q.z y) = 0 at hzero
  rw [hzero, map_zero]

private def hitWeight (H b d : ℕ) (a : ℝ × Finset Nat.Primes) : ℝ≥0∞ :=
  if d ∈ auxiliaryFactors H ∧ chosenPrimes H d ⊆ a.2 ∧ a.1 ≤ (b : ℝ) * d
  then (d : ℝ≥0∞)⁻¹ else 0

theorem hitInformation : hitInformationStatement := by
  classical
  intro Ω _ Q H b c
  let p := fun (a : ℝ × Finset Nat.Primes) d =>
    (∑ e ∈ auxiliaryFactors H, hitWeight H b e a)⁻¹ * hitWeight H b d a
  let G : Set (ℝ × Finset Nat.Primes) :=
    {a | ∀ d ∈ auxiliaryFactors H, p a d ≤ ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))}
  have hw (d : ℕ) : Measurable (hitWeight H b d) := by
    have hpred : MeasurableSet {a : ℝ × Finset Nat.Primes |
        d ∈ auxiliaryFactors H ∧ chosenPrimes H d ⊆ a.2} :=
      measurable_snd ((Set.to_countable _).measurableSet :
        MeasurableSet {E | d ∈ auxiliaryFactors H ∧ chosenPrimes H d ⊆ E})
    have hmeas : MeasurableSet {a : ℝ × Finset Nat.Primes |
        d ∈ auxiliaryFactors H ∧ chosenPrimes H d ⊆ a.2 ∧ a.1 ≤ (b : ℝ) * d} := by
      have he : {a : ℝ × Finset Nat.Primes |
          d ∈ auxiliaryFactors H ∧ chosenPrimes H d ⊆ a.2 ∧ a.1 ≤ (b : ℝ) * d} =
          {a : ℝ × Finset Nat.Primes | d ∈ auxiliaryFactors H ∧ chosenPrimes H d ⊆ a.2} ∩
            Prod.fst ⁻¹' Iic ((b : ℝ) * d) := by
        ext a
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, and_assoc]
      rw [he]
      exact hpred.inter (measurable_fst measurableSet_Iic)
    exact Measurable.ite hmeas measurable_const measurable_const
  have hp : Measurable p := Measurable.of_eval fun d =>
    (Finset.measurable_sum _ fun e _ => hw e).inv.mul (hw d)
  have hG : MeasurableSet G := by
    have hEq : G = ⋂ d ∈ auxiliaryFactors H,
        (fun a => p a d) ⁻¹' Iic (ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))) := by
      ext a
      simp [G]
    rw [hEq]
    exact (auxiliaryFactors H).measurableSet_biInter fun d _ =>
      ((measurable_pi_apply d).comp hp) measurableSet_Iic
  refine ⟨fun a => (p a, if a ∈ G then true else false),
    hp.prodMk (Measurable.ite hG measurable_const measurable_const), ?_⟩
  intro y
  have he (d : ℕ) : hitWeight H b d (Q.u y, hitPrimes Q H y) = weight Q H b y d := by
    by_cases hd : d ∈ auxiliaryFactors H
    · have hh : chosenPrimes H d ⊆ hitPrimes Q H y ↔ y ∈ Q.phase (positiveScale d) :=
        ⟨phase_of_hitSubset Q hd y, hitSubset_of_phase Q hd y⟩
      simp [hitWeight, weight, hd, hh]
    · simp [hitWeight, weight, hd]
  have hfun : p (Q.u y, hitPrimes Q H y) = posterior Q H b y := by
    funext d
    simp [p, posterior, totalWeight, he]
  simp [summary, G, CodingDispersionSpec.Good, hfun]

private theorem posterior_from_cell (Q : PrefixData Ω) {H b d : ℕ}
    (hL : 1 ≤ logHeight H) (hb : 0 < b) (hd : d ∈ auxiliaryFactors H)
    {y : Ω} (hcut : cutoffOK Q H b d y)
    (hcell : ¬smallCell H (hitPrimes Q H y) (chosenPrimes H d))
    (hsize : logHeight H * Real.exp ((logHeight H)⁻¹) /
      Real.exp (logLogHeight H ^ 2 / 800) ≤ Real.exp (-(1 / 1600) * logLogHeight H ^ 2)) :
    y ∈ Good Q H b (1 / 1600) := by
  classical
  let L := logHeight H
  let E := hitPrimes Q H y
  let K := cellMembers H E (logCell H d)
  let J := K.image primeProduct
  let R := ENNReal.ofReal (L * Real.exp L⁻¹)
  let S := totalWeight Q H b y
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast auxiliaryFactor_pos hd
  have hcard : Real.exp (logLogHeight H ^ 2 / 800) ≤ (K.card : ℝ) := by
    have hh : primeProduct (chosenPrimes H d) = d := chosen_product hd
    unfold smallCell at hcell
    rw [hh] at hcell
    exact le_of_not_gt hcell
  have hJ (e : ℕ) (he : e ∈ J) : e ∈ auxiliaryFactors H ∧
      y ∈ Q.phase (positiveScale e) ∧ logCell H e = logCell H d := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpow, hlog⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hpow
    have hs' := hsub.trans (hits_subset Q H y)
    have hmem := prod_mem_factors hs' hc
    refine ⟨hmem, phase_of_hitSubset Q hmem y ?_, hlog⟩
    simpa [primeProduct, chosen_of_product hs'] using hsub
  have hcardJ : J.card = K.card := by
    apply Finset.card_image_of_injOn
    intro s hs t ht he
    have hsub (s : Finset Nat.Primes) (hs : s ∈ K) : s ⊆ auxiliaryPrimes H :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1.trans (hits_subset Q H y)
    have h₁ : chosenPrimes H (primeProduct s) = s := chosen_of_product (hsub s hs)
    have h₂ : chosenPrimes H (primeProduct t) = t := chosen_of_product (hsub t ht)
    exact h₁.symm.trans ((congrArg (chosenPrimes H) he).trans h₂)
  have hJpos : 0 < (J.card : ℝ) := by
    rw [hcardJ]
    exact (Real.exp_pos _).trans_le hcard
  have helig (e : ℕ) (he : e ∈ J) : weight Q H b y e = (e : ℝ≥0∞)⁻¹ := by
    obtain ⟨hmem, hphase, hlog⟩ := hJ e he
    have hh := (logCell_close hLp (auxiliaryFactor_pos hd) (auxiliaryFactor_pos hmem) hlog.symm).1
    have hu := hcut.2.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh hb'.le)
    rw [weight, ite_eq_left ⟨hmem, hphase, hu⟩]
  intro n hn
  by_cases hpass : n ∈ auxiliaryFactors H ∧ y ∈ Q.phase (positiveScale n) ∧ Q.u y ≤ (b : ℝ) * n
  · have hnd : (d : ℝ) * L⁻¹ ≤ n := by
      apply le_of_mul_le_mul_left _ hb'
      rw [← mul_assoc]
      exact hcut.1.trans hpass.2.2
    have hcomp (e : ℕ) (he : e ∈ J) :
        weight Q H b y n ≤ R * weight Q H b y e := by
      have hmem := (hJ e he).1
      have hh := (logCell_close hLp (auxiliaryFactor_pos hd) (auxiliaryFactor_pos hmem)
        (hJ e he).2.2.symm).2
      have hen : (e : ℝ) ≤ (L * Real.exp L⁻¹) * n := by
        refine hh.trans ?_
        have hm := mul_le_mul_of_nonneg_right hnd (mul_nonneg hLp.le (Real.exp_nonneg L⁻¹))
        rw [show (d : ℝ) * L⁻¹ * (L * Real.exp L⁻¹) = d * Real.exp L⁻¹ by
          rw [mul_assoc, ← mul_assoc L⁻¹, inv_mul_cancel₀ hLp.ne', one_mul]] at hm
        simpa only [mul_comm (n : ℝ)] using hm
      rw [weight, ite_eq_left hpass, helig e he]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast auxiliaryFactor_pos hn
      have he' : 0 < (e : ℝ) := by exact_mod_cast auxiliaryFactor_pos hmem
      change (n : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (L * Real.exp L⁻¹) * (e : ℝ≥0∞)⁻¹
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_inv_of_pos hn', ← ENNReal.ofReal_inv_of_pos he',
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rwa [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hn' he', one_mul]
    have hs : (J.card : ℝ≥0∞) * weight Q H b y n ≤ R * S := by
      calc
        _ = ∑ _e ∈ J, weight Q H b y n := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ J, R * weight Q H b y e := Finset.sum_le_sum hcomp
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul' le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he => (hJ e he).1) (fun _ _ _ => zero_le))
    have hS : S ≠ 0 := by
      obtain ⟨e, he⟩ : J.Nonempty := Finset.card_pos.mp (by exact_mod_cast hJpos)
      have hle : weight Q H b y e ≤ S :=
        Finset.single_le_sum (f := weight Q H b y) (fun _ _ => zero_le) (hJ e he).1
      rw [helig e he] at hle
      exact ne_of_gt ((ENNReal.inv_pos.mpr (by simp)).trans_le hle)
    have hcancel := mul_le_mul' (a := S⁻¹) le_rfl hs
    rw [← mul_assoc, mul_comm S⁻¹ (J.card : ℝ≥0∞), mul_assoc,
      show S⁻¹ * (R * S) = R by
        rw [mul_comm R S, ← mul_assoc, ENNReal.inv_mul_cancel hS (total_ne_top Q H b y), one_mul]] at hcancel
    have hdiv : posterior Q H b y n ≤ R / (J.card : ℝ≥0∞) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hJpos.ne'))
        (Or.inl (by simp))).mpr (by simpa only [posterior, mul_comm] using hcancel)
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hJpos]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (by rwa [hcardJ])).trans hsize
  · rw [posterior, weight, ite_eq_right hpass, mul_zero]
    exact zero_le


private theorem measurable_good (Q : PrefixData Ω) (H b : ℕ) (c : ℝ) :
    MeasurableSet (Good Q H b c) := by
  have hm (d : ℕ) : Measurable (fun y => posterior Q H b y d) :=
    (measurable_total Q H b).inv.mul (measurable_weight Q H b d)
  have he : Good Q H b c = ⋂ d ∈ auxiliaryFactors H,
      (fun y => posterior Q H b y d) ⁻¹'
        Iic (ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))) := by
    ext y
    simp [Good, CodingDispersionSpec.Good]
  rw [he]
  exact (auxiliaryFactors H).measurableSet_biInter fun d _ => hm d measurableSet_Iic

private theorem eventual_posterior_ratio :
    ∀ᶠ H : ℕ in atTop, logHeight H * Real.exp ((logHeight H)⁻¹) /
      Real.exp (logLogHeight H ^ 2 / 800) ≤ Real.exp (-(1 / 1600) * logLogHeight H ^ 2) := by
  filter_upwards [logHeight_atTop.eventually_ge_atTop 1,
    logLogHeight_atTop.eventually_ge_atTop 3200] with H hL hℓ
  let L := logHeight H
  let ℓ := logLogHeight H
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have he : L = Real.exp ℓ := (Real.exp_log hLp).symm
  change L * Real.exp L⁻¹ / Real.exp (ℓ ^ 2 / 800) ≤ _
  calc
    _ = Real.exp (ℓ + L⁻¹ - ℓ ^ 2 / 800) := by
      rw [Real.exp_sub, Real.exp_add, ← he]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change 3200 ≤ ℓ at hℓ
      nlinarith [mul_nonneg (show 0 ≤ ℓ by linarith) (show 0 ≤ ℓ - 3200 by linarith)]

private theorem eventual_smallCell_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (logHeight H ^ 2 + 1) * Real.exp (-(logLogHeight H ^ 2 / 800)) ≤ ε := by
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp logLogHeight_atTop).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  filter_upwards [logHeight_atTop.eventually_ge_atTop 1,
    logLogHeight_atTop.eventually_ge_atTop 2400,
    hlim.eventually (Iio_mem_nhds hε)] with H hL hℓ hsmall
  let L := logHeight H
  let ℓ := logLogHeight H
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : L = Real.exp ℓ := (Real.exp_log hLp).symm
  change (L ^ 2 + 1) * Real.exp (-(ℓ ^ 2 / 800)) ≤ _
  calc
    _ ≤ (2 * L ^ 2) * Real.exp (-(ℓ ^ 2 / 800)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      change 1 ≤ L at hL
      nlinarith
    _ = 2 * Real.exp (2 * ℓ - ℓ ^ 2 / 800) := by
      rw [mul_assoc, he, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num [sub_eq_add_neg]
    _ ≤ 2 * Real.exp (-ℓ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      change 2400 ≤ ℓ at hℓ
      nlinarith [mul_nonneg (show 0 ≤ ℓ by linarith) (show 0 ≤ ℓ - 2400 by linarith)]
    _ ≤ ε := hsmall.le

private theorem eventual_cutoff_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (logHeight H)⁻¹ + (1 - Real.exp (-(logHeight H)⁻¹)) ≤ ε := by
  have hi := tendsto_inv_atTop_zero.comp logHeight_atTop
  have he := Real.continuous_exp.continuousAt.tendsto.comp hi.neg
  simp only [neg_zero, Real.exp_zero] at he
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hs := hi.add (hc.sub he)
  simp only [sub_self, add_zero] at hs
  exact (hs.eventually (Iio_mem_nhds hε)).mono fun H h => h.le

theorem dispersion : dispersionStatement := by
  classical
  refine ⟨1 / 1600, by norm_num, ?_⟩
  intro D C hD hC ε hε
  have htpos : 0 < ε / 3 := by positivity
  have hCheb := (tendsto_inv_atTop_zero.comp logLogHeight_atTop).const_mul (80 : ℝ)
  rw [mul_zero] at hCheb
  filter_upwards [CodingBins.separatedPrimes C D hD hC ∅, auxiliaryFactors_nonempty,
    logHeight_atTop.eventually_ge_atTop 1, logLogHeight_atTop.eventually_ge_atTop 256,
    CodingPosterior.uniformMean 1 zero_lt_one, eventual_posterior_ratio,
    eventual_smallCell_bound htpos, eventual_cutoff_bound htpos,
    hCheb.eventually (Iio_mem_nhds htpos)] with H hsep hn hL hℓ hm hratio hsmall hcut hcheb
  change 80 * (logLogHeight H)⁻¹ < ε / 3 at hcheb
  intro Ω _ P b hb
  let Q := P.toPrefixData
  let μ := joint Q H b
  let A : Set (Ω × ℕ) := {t | ((hitPrimes Q H t.1).card : ℝ) <
    auxiliaryCount H + logLogHeight H / 20}
  let B : Set (Ω × ℕ) := {t | (auxiliaryCount H : ℝ) + logLogHeight H / 20 ≤
    (hitPrimes Q H t.1).card ∧ smallCell H (hitPrimes Q H t.1) (chosenPrimes H t.2)}
  let T : Set (Ω × ℕ) := {t | ¬cutoffOK Q H b t.2 t.1}
  let U : Set Ω := (Good Q H b (1 / 1600))ᶜ
  have hA : MeasurableSet A := measurableSet_lt
    ((measurable_of_countable (fun E : Finset Nat.Primes => (E.card : ℝ))).comp
      ((measurable_hitPrimes Q H).comp measurable_fst)) measurable_const
  have hT : MeasurableSet T := by
    have hf : Measurable (fun t : Ω × ℕ => (if cutoffOK Q H b t.2 t.1 then true else false)) := by
      apply measurable_from_prod_countable_left
      intro d
      exact Measurable.ite (measurable_cutoffOK Q H b d) measurable_const measurable_const
    convert hf (measurableSet_singleton false) using 1
    ext t
    simp [T]
  have ha : μ A ≤ ENNReal.ofReal (ε / 3) := by
    apply joint_bound_from_scaled Q H b hn hA
    intro d hd
    exact (scaled_hits_tail P hb hsep.1 hd (by linarith) (hm d hd)).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [div_eq_mul_inv] using hcheb.le))
  have hbm : μ B ≤ ENNReal.ofReal (ε / 3) :=
    (measure_smallCell P hb hsep.1 hn hL hℓ).trans (ENNReal.ofReal_le_ofReal hsmall)
  have htm : μ T ≤ ENNReal.ofReal (ε / 3) := by
    apply joint_bound_from_scaled Q H b hn hT
    intro d hd
    exact (scaled_cutoff_tail Q hL (admissible_pos hb) (auxiliaryFactor_pos hd)).trans
      (ENNReal.ofReal_le_ofReal hcut)
  have hsub (d : ℕ) (hd : d ∈ auxiliaryFactors H) :
      (fun y : Ω => (y,d)) ⁻¹' (Prod.fst ⁻¹' U) ⊆
        (fun y : Ω => (y,d)) ⁻¹' (A ∪ B ∪ T) := by
    intro y hy
    by_contra hh
    have ha' : ¬ ((hitPrimes Q H y).card : ℝ) <
        auxiliaryCount H + logLogHeight H / 20 := fun h => hh (Or.inl (Or.inl h))
    have hb' : ¬ smallCell H (hitPrimes Q H y) (chosenPrimes H d) :=
      fun h => hh (Or.inl (Or.inr ⟨le_of_not_gt ha', h⟩))
    have hc' : cutoffOK Q H b d y := by
      by_contra hc
      exact hh (Or.inr hc)
    exact hy (posterior_from_cell Q hL (admissible_pos hb) hd hc' hb' hratio)
  have hU : MeasurableSet U := (measurable_good Q H b _).compl
  have hB : MeasurableSet B := by
    have hf : Measurable (fun t : Ω × ℕ => (hitPrimes Q H t.1, chosenPrimes H t.2)) :=
      ((measurable_hitPrimes Q H).comp measurable_fst).prodMk
        ((measurable_of_countable (chosenPrimes H)).comp measurable_snd)
    exact hf ((Set.to_countable {s : Finset Nat.Primes × Finset Nat.Primes |
      (auxiliaryCount H : ℝ) + logLogHeight H / 20 ≤ s.1.card ∧ smallCell H s.1 s.2}).measurableSet)
  have hu : μ (Prod.fst ⁻¹' U) ≤ μ (A ∪ B ∪ T) := by
    let hemb (d : ℕ) : Measurable (fun y : Ω => (y,d)) := measurable_id.prodMk measurable_const
    change joint Q H b _ ≤ joint Q H b _
    rw [joint_sum, Measure.finsetSum_apply, Measure.finsetSum_apply]
    apply Finset.sum_le_sum
    intro d hd
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (hemb d) (measurable_fst hU), Measure.map_apply (hemb d) ((hA.union hB).union hT)]
    exact mul_le_mul' le_rfl (measure_mono (hsub d hd))
  change (μ.map Prod.fst) U ≤ _
  rw [Measure.map_apply measurable_fst hU]
  calc
    _ ≤ μ (A ∪ B ∪ T) := hu
    _ ≤ μ A + μ B + μ T := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
      add_le_add (add_le_add ha hbm) htm
    _ = _ := by
      rw [← ENNReal.ofReal_add htpos.le htpos.le, ← ENNReal.ofReal_add (by positivity) htpos.le]
      ring_nf

end
end OrdinaryV89.CodingDispersion
