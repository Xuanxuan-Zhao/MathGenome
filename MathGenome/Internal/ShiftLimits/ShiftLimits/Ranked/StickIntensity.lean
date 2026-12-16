import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickLaw
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.StickIntensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace ShiftLimits

noncomputable section

abbrev simplexIntensity := StickIntensitySpec.simplexIntensity

private abbrev Tuple (s : ℕ) := Fin s → ℝ
private abbrev Test (s : ℕ) := Tuple s → ℝ≥0∞

local notation "stickMeasure" => (stickInputs : Measure (ℕ → ℝ))
local notation "uniformMeasure" => (stickUniform : Measure ℝ)

private def simplex (s : ℕ) (r : ℝ) : Set (Tuple s) :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i) < r}

private theorem measurableSet_simplex (s : ℕ) (r : ℝ) : MeasurableSet (simplex s r) := by
  have h : Measurable (fun x : Tuple s => ∑ i, x i) := by fun_prop
  have hp := MeasurableSet.iInter fun i : Fin s =>
    measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_pi_apply i)
  simpa only [simplex, ← Set.ofPred_and, ← Set.ofPred_forall] using
    hp.inter (measurableSet_lt h (measurable_const (a := r)))

private def weight {s : ℕ} (x : Tuple s) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (x i)

private theorem measurable_weight (s : ℕ) : Measurable (@weight s) :=
  Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).ennreal_ofReal

private def weightedStick (s : ℕ) (f : Test s) : ℝ≥0∞ :=
  ∫⁻ v, stickTupleSum s (stickLengths v) (fun x => weight x * f x) ∂stickMeasure

private def simplexIntegral {s : ℕ} (r : ℝ) (f : Test s) : ℝ≥0∞ :=
  ∫⁻ x in simplex s r, f x

private theorem simplexIntegral_le_one {s : ℕ} {f : Test s} (hf : ∀ x, f x ≤ 1) :
    simplexIntegral 1 f ≤ 1 := by
  calc
    simplexIntegral 1 f ≤ volume (simplex s 1) := by
      simpa [simplexIntegral] using
        (lintegral_mono hf : (∫⁻ x in simplex s 1, f x) ≤ ∫⁻ _ in simplex s 1, 1)
    _ ≤ volume (Set.pi univ (fun _ : Fin s => Ioo (0 : ℝ) 1)) := by
      apply measure_mono
      intro x hx i _
      exact ⟨hx.1 i, (Finset.single_le_sum (fun j _ => (hx.1 j).le)
        (Finset.mem_univ i)).trans_lt hx.2⟩
    _ = 1 := by rw [volume_pi_pi]; simp

private theorem lintegral_scale_simplex {s : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Test s} (hf : Measurable f) :
    ENNReal.ofReal r ^ s * simplexIntegral 1 (fun x => f (r • x)) =
      simplexIntegral r f := by
  have he (x : Tuple s) : r • x ∈ simplex s r ↔ x ∈ simplex s 1 := by
    change ((∀ i, 0 < r * x i) ∧ (∑ i, r * x i) < r) ↔ _
    rw [← Finset.mul_sum]
    simp only [simplex, mem_ofPred_eq, mul_pos_iff_of_pos_left hr]
    exact and_congr_right fun _ => by
      conv_lhs => rhs; rw [← mul_one r]
      exact mul_lt_mul_iff_right₀ hr
  have hm : Measurable (simplex s r |>.indicator f) :=
    hf.indicator (measurableSet_simplex s r)
  have mapr : Measure.map (fun x : Tuple s => r • x) volume =
      ENNReal.ofReal ((r ^ s)⁻¹) • (volume : Measure (Tuple s)) := by
    simpa [Module.finrank_fintype_fun_eq_card, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
      using (Measure.map_addHaar_smul (volume : Measure (Tuple s)) hr.ne')
  have hfun : (fun x : Tuple s => (simplex s r).indicator f (r • x)) =
      (simplex s 1).indicator (fun x => f (r • x)) := by
    funext x
    by_cases hx : x ∈ simplex s 1
    · simp [hx, (he x).2 hx]
    · simp [hx, show r • x ∉ simplex s r from fun h => hx ((he x).1 h)]
  have h := lintegral_map (μ := volume) hm (measurable_const_smul r)
  rw [mapr, lintegral_smul_measure, hfun, lintegral_indicator (measurableSet_simplex s 1),
    lintegral_indicator (measurableSet_simplex s r)] at h
  unfold simplexIntegral
  rw [← h, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_inv_cancel₀ (pow_ne_zero _ hr.ne')]
  simp

private theorem measurable_insert {s : ℕ} (k : Fin (s + 1)) :
    Measurable (fun p : ℝ × Tuple s => k.insertNth (α := fun _ => ℝ) p.1 p.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm.measurable

private theorem sum_insert {s : ℕ} (k : Fin (s + 1)) (t : ℝ) (x : Tuple s) :
    (∑ i, k.insertNth (α := fun _ => ℝ) t x i) = t + ∑ j, x j := by
  rw [Fin.sum_univ_succAbove _ k]
  simp

private theorem mem_simplex_insert {s : ℕ} (k : Fin (s + 1)) (t : ℝ) (x : Tuple s) :
    k.insertNth (α := fun _ => ℝ) t x ∈ simplex (s + 1) 1 ↔ t ∈ Ioo 0 1 ∧ x ∈ simplex s (1 - t) := by
  have hpos : (∀ i, 0 < k.insertNth (α := fun _ => ℝ) t x i) ↔ 0 < t ∧ ∀ j, 0 < x j := by
    constructor
    · intro h
      exact ⟨by simpa using h k, fun j => by simpa using h (k.succAbove j)⟩
    · intro h i
      refine k.succAboveCases ?_ (fun j => ?_) i
      · simpa using h.1
      · simpa using h.2 j
  simp only [simplex, mem_ofPred_eq, sum_insert, hpos, mem_Ioo]
  constructor
  · rintro ⟨⟨ht, hx⟩, hs⟩
    have hn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => (hx j).le
    exact ⟨⟨ht, by linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨ht, _⟩, hx, hs⟩
    exact ⟨⟨ht, hx⟩, by linarith⟩

private theorem simplexIntegral_insert {s : ℕ} (k : Fin (s + 1)) {f : Test (s + 1)}
    (hf : Measurable f) :
    (∫⁻ t, ENNReal.ofReal t * simplexIntegral (1 - t) (fun x => f (k.insertNth (α := fun _ => ℝ) t x)) ∂uniformMeasure) =
      simplexIntegral 1 (fun x => ENNReal.ofReal (x k) * f x) := by
  let g : Test (s + 1) := (simplex (s + 1) 1).indicator
    (fun x => ENNReal.ofReal (x k) * f x)
  have hg : Measurable g :=
    ((measurable_pi_apply k).ennreal_ofReal.mul hf).indicator (measurableSet_simplex _ _)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) k).symm
  change _ = ∫⁻ x in simplex (s + 1) 1, ENNReal.ofReal (x k) * f x
  rw [← lintegral_indicator (measurableSet_simplex _ _)]
  change _ = ∫⁻ x, g x
  rw [he.lintegral_map_equiv g e]
  change _ = ∫⁻ p, (g ∘ e) p ∂(volume.prod volume)
  rw [lintegral_prod _ (hg.comp e.measurable).aemeasurable]
  change _ = ∫⁻ t : ℝ, ∫⁻ x : Tuple s, g (k.insertNth (α := fun _ => ℝ) t x)
  change (∫⁻ t in Ioo (0 : ℝ) 1, _) = _
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have hm : Measurable (fun x : Tuple s => f (k.insertNth t x)) :=
      hf.comp ((measurable_insert k).comp (measurable_const.prodMk measurable_id))
    rw [indicator_of_mem ht, simplexIntegral, ← lintegral_const_mul _ hm,
      ← lintegral_indicator (measurableSet_simplex _ _)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ simplex s (1 - t)
    · simp [g, hx, (mem_simplex_insert k t x).2 ⟨ht, hx⟩]
    · simp [g, hx, show k.insertNth t x ∉ simplex (s + 1) 1 from
        fun h => hx ((mem_simplex_insert k t x).1 h).2]
  · rw [indicator_of_notMem ht]
    symm
    calc
      _ = ∫⁻ _ : Tuple s, 0 := lintegral_congr fun x => by
        simp [g, show k.insertNth t x ∉ simplex (s + 1) 1 from
          fun h => ht ((mem_simplex_insert k t x).1 h).1]
      _ = 0 := lintegral_zero

private theorem measurable_moving_simplex (s : ℕ) :
    MeasurableSet {p : ℝ × Tuple s | p.2 ∈ simplex s (1 - p.1)} := by
  have hp : Measurable (fun p : ℝ × Tuple s => ∑ i, p.2 i) := by fun_prop
  have hc : Measurable (fun p : ℝ × Tuple s => 1 - p.1) := by fun_prop
  have h := measurableSet_lt hp hc
  exact ((MeasurableSet.iInter fun i : Fin s =>
    measurableSet_lt (measurable_const (a := (0 : ℝ)))
      ((measurable_pi_apply i).comp measurable_snd)).inter h) |>.congr
    (by ext p; simp [simplex])

private theorem simplexIntegral_omit {s : ℕ} {f : Test s} (hf : Measurable f) :
    (∫⁻ t, simplexIntegral (1 - t) f ∂uniformMeasure) =
      simplexIntegral 1 (fun x => ENNReal.ofReal (1 - ∑ i, x i) * f x) := by
  let g (t : ℝ) (x : Tuple s) := (simplex s (1 - t)).indicator f x
  have hg : Measurable (Function.uncurry g) := by
    exact (hf.comp measurable_snd).indicator (measurable_moving_simplex _)
  simp only [simplexIntegral]
  rw [← lintegral_indicator (measurableSet_simplex s 1)]
  simp_rw [← lintegral_indicator (measurableSet_simplex s (1 - _))]
  change (∫⁻ t, ∫⁻ x, g t x ∂volume ∂uniformMeasure) =
    ∫⁻ x, (simplex s 1).indicator (fun x => ENNReal.ofReal (1 - ∑ i, x i) * f x) x
  rw [lintegral_lintegral_swap hg.aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hp : ∀ i, 0 < x i
  · have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hp i).le
    let a : ℝ := 1 - ∑ i, x i
    have ha : a ≤ 1 := by dsimp [a]; linarith
    have he : (fun t => g t x) = (Iio a).indicator (fun _ => f x) := by
      funext t
      have ht : x ∈ simplex s (1 - t) ↔ t < a := by
        change ((∀ i, 0 < x i) ∧ (∑ i, x i) < 1 - t) ↔ t < a
        rw [and_iff_right hp]
        dsimp [a]
        constructor <;> intro h <;> linarith
      by_cases hh : t < a
      · simp [g, ht.mpr hh, hh]
      · simp [g, show x ∉ simplex s (1 - t) from fun h => hh (ht.mp h), hh]
    rw [he, lintegral_indicator_const measurableSet_Iio, mul_comm]
    change _ * (f x) = _
    have hset : Ioo (0 : ℝ) 1 ∩ Iio a = Ioo 0 a := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le ha⟩, h.2⟩⟩
    have huniformMeasure : uniformMeasure (Iio a) = ENNReal.ofReal a := by
      change volume.restrict (Ioo (0 : ℝ) 1) (Iio a) = _
      rw [Measure.restrict_apply measurableSet_Iio, inter_comm, hset, Real.volume_Ioo, sub_zero]
    rw [huniformMeasure]
    by_cases hx : x ∈ simplex s 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_eq_zero.mpr, zero_mul]
      exact sub_nonpos.mpr (le_of_not_gt fun h => hx ⟨hp, h⟩)
  · have hx (r : ℝ) : x ∉ simplex s r := fun h => hp h.1
    simp [g, hx]

private def scaleFactor (s : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - t) ^ s

private def omitted {s : ℕ} (f : Test s) (t : ℝ) : Test s := fun x => f ((1 - t) • x)

private def inserted {s : ℕ} (f : Test (s + 1)) (k : Fin (s + 1)) (t : ℝ) : Test s :=
  fun x => f (k.insertNth t ((1 - t) • x))

private theorem measurable_omitted {s : ℕ} {f : Test s} (hf : Measurable f) :
    Measurable (Function.uncurry (omitted f)) :=
  hf.comp ((measurable_const.sub measurable_fst).smul measurable_snd)

private theorem measurable_inserted {s : ℕ} {f : Test (s + 1)} (hf : Measurable f)
    (k : Fin (s + 1)) :
    Measurable (Function.uncurry (inserted f k)) :=
  hf.comp ((measurable_insert k).comp
    (measurable_fst.prodMk ((measurable_const.sub measurable_fst).smul measurable_snd)))

private theorem ae_uniform : ∀ᵐ t ∂uniformMeasure, t ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private theorem measurable_scaleFactor (s : ℕ) : Measurable (scaleFactor s) :=
  (measurable_const.sub measurable_id).ennreal_ofReal.pow_const _

private theorem measurable_simplexIntegral {s : ℕ} {φ : ℝ → Test s}
    (hφ : Measurable (Function.uncurry φ)) :
    Measurable (fun t => simplexIntegral 1 (φ t)) :=
  hφ.lintegral_prod_right'

private theorem simplexIntegral_recursion (s : ℕ) {f : Test (s + 1)} (hf : Measurable f) :
    simplexIntegral 1 f =
      (∫⁻ t, scaleFactor (s + 1) t * simplexIntegral 1 (omitted f t) ∂uniformMeasure) +
      ∑ k : Fin (s + 1), ∫⁻ t,
        ENNReal.ofReal t * scaleFactor s t * simplexIntegral 1 (inserted f k t) ∂uniformMeasure := by
  have hO : (∫⁻ t, scaleFactor (s + 1) t * simplexIntegral 1 (omitted f t) ∂uniformMeasure) =
      ∫⁻ t, simplexIntegral (1 - t) f ∂uniformMeasure := by
    apply lintegral_congr_ae
    filter_upwards [ae_uniform] with t ht
    exact lintegral_scale_simplex (sub_pos.mpr ht.2) hf
  have hI (k : Fin (s + 1)) :
      (∫⁻ t, ENNReal.ofReal t * scaleFactor s t * simplexIntegral 1 (inserted f k t) ∂uniformMeasure) =
        ∫⁻ t, ENNReal.ofReal t * simplexIntegral (1 - t) (fun x => f (k.insertNth t x)) ∂uniformMeasure := by
    apply lintegral_congr_ae
    filter_upwards [ae_uniform] with t ht
    rw [mul_assoc]
    congr 1
    exact lintegral_scale_simplex (sub_pos.mpr ht.2)
      (hf.comp ((measurable_insert k).comp (measurable_const.prodMk measurable_id)))
  rw [hO, simplexIntegral_omit hf]
  simp_rw [hI, simplexIntegral_insert _ hf]
  unfold simplexIntegral
  have hm (k : Fin (s + 1)) : Measurable (fun x => ENNReal.ofReal (x k) * f x) :=
    (measurable_pi_apply k).ennreal_ofReal.mul hf
  rw [← lintegral_finsetSum _ (fun k _ => hm k)]
  have hsum : Measurable (fun x : Tuple (s + 1) => ∑ i, x i) := by fun_prop
  have ho : Measurable (fun x => ENNReal.ofReal (1 - ∑ i, x i) * f x) :=
    (measurable_const.sub hsum).ennreal_ofReal.mul hf
  rw [← lintegral_add_left ho]
  symm
  apply setLIntegral_congr_fun (measurableSet_simplex _ _)
  intro x hx
  change ENNReal.ofReal (1 - ∑ i, x i) * f x + (∑ k, ENNReal.ofReal (x k) * f x) = f x
  rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hx.1 k).le),
    ← ENNReal.ofReal_add (sub_nonneg.mpr hx.2.le) (Finset.sum_nonneg fun k _ => (hx.1 k).le),
    sub_add_cancel, ENNReal.ofReal_one, one_mul]

private theorem weight_scale {s : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Tuple s) :
    weight (r • x) = ENNReal.ofReal r ^ s * weight x := by
  simp [weight, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hr, Finset.prod_mul_distrib]

private theorem weight_insert {s : ℕ} (k : Fin (s + 1)) (t : ℝ) (x : Tuple s) :
    weight (k.insertNth (α := fun _ => ℝ) t x) = ENNReal.ofReal t * weight x := by
  unfold weight
  rw [Fin.prod_univ_succAbove _ k]
  simp

private theorem measurable_weightedStick {s : ℕ} {φ : ℝ → Test s}
    (hφ : Measurable (Function.uncurry φ)) :
    Measurable (fun t => weightedStick s (φ t)) := by
  let g (p : ℝ × (ℕ → ℝ)) := stickTupleSum s (stickLengths p.2)
    (fun x => weight x * φ p.1 x)
  change Measurable (fun t => ∫⁻ v, g (t, v) ∂stickMeasure)
  apply Measurable.lintegral_prod_right'
  unfold g stickTupleSum StickLawSpec.tupleSum
  apply Measurable.tsum
  intro e
  have he : Measurable (fun p : ℝ × (ℕ → ℝ) => fun i : Fin s => stickLengths p.2 (e i)) :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).comp (measurable_stickLengths.comp measurable_snd)
  exact ((measurable_weight s).comp he).mul (hφ.comp (measurable_fst.prodMk he))

private theorem weightedStick_recursion (s : ℕ) {f : Test (s + 1)} (hf : Measurable f) :
    weightedStick (s + 1) f =
      (∫⁻ t, scaleFactor (s + 1) t * weightedStick (s + 1) (omitted f t) ∂uniformMeasure) +
      ∑ k : Fin (s + 1), ∫⁻ t,
        ENNReal.ofReal t * scaleFactor s t * weightedStick s (inserted f k t) ∂uniformMeasure := by
  let O := fun t => scaleFactor (s + 1) t * weightedStick (s + 1) (omitted f t)
  let I := fun (k : Fin (s + 1)) t =>
    ENNReal.ofReal t * scaleFactor s t * weightedStick s (inserted f k t)
  have hO : Measurable O :=
    (measurable_scaleFactor _).mul (measurable_weightedStick (measurable_omitted hf))
  have hI (k : Fin (s + 1)) : Measurable (I k) :=
    (measurable_id.ennreal_ofReal.mul (measurable_scaleFactor _)).mul
      (measurable_weightedStick (measurable_inserted hf k))
  change _ = (∫⁻ t, O t ∂uniformMeasure) + ∑ k, ∫⁻ t, I k t ∂uniformMeasure
  rw [← lintegral_finsetSum _ (fun k _ => hI k), ← lintegral_add_left hO]
  unfold weightedStick at ⊢
  have hmf : Measurable (fun x => weight x * f x) := (measurable_weight _).mul hf
  rw [lintegral_stickTupleSum_succ s _ hmf]
  apply lintegral_congr_ae
  filter_upwards [ae_uniform] with t ht
  have hr : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hmain : ∀ v : ℕ → ℝ,
      stickTupleSum (s + 1) (fun i => (1 - t) * stickLengths v i) (fun x => weight x * f x) =
        scaleFactor (s + 1) t * stickTupleSum (s + 1) (stickLengths v)
          (fun x => weight x * omitted f t x) := by
    intro v
    unfold stickTupleSum StickLawSpec.tupleSum
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro e
    change weight ((1 - t) • (fun i => stickLengths v (e i))) * _ = _
    rw [weight_scale hr, mul_assoc]
    rfl
  have hins : ∀ (k : Fin (s + 1)) (v : ℕ → ℝ),
      stickTupleSum s (fun i => (1 - t) * stickLengths v i)
          (fun x => weight (k.insertNth t x) * f (k.insertNth t x)) =
        ENNReal.ofReal t * scaleFactor s t * stickTupleSum s (stickLengths v)
          (fun x => weight x * inserted f k t x) := by
    intro k v
    unfold stickTupleSum StickLawSpec.tupleSum
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro e
    change weight (k.insertNth t ((1 - t) • (fun i => stickLengths v (e i)))) * _ = _
    rw [weight_insert, weight_scale hr]
    simp only [mul_assoc, scaleFactor, inserted]
    rfl
  simp_rw [hmain, hins]
  have hm {n : ℕ} {g : Test n} (hg : Measurable g) :
      Measurable (fun v => stickTupleSum n (stickLengths v) fun x => weight x * g x) := by
    apply Measurable.tsum
    intro e
    have he := Measurable.of_eval fun i : Fin n => (measurable_pi_apply (e i)).comp
      measurable_stickLengths
    exact ((measurable_weight n).comp he).mul (hg.comp he)
  have hmo : Measurable (fun v => stickTupleSum (s + 1) (stickLengths v)
      (fun x => weight x * omitted f t x)) :=
    hm ((measurable_omitted hf).comp ((measurable_const (a := t)).prodMk measurable_id))
  have hmi (k : Fin (s + 1)) : Measurable (fun v => stickTupleSum s (stickLengths v)
      (fun x => weight x * inserted f k t x)) :=
    hm ((measurable_inserted hf k).comp ((measurable_const (a := t)).prodMk measurable_id))
  have hmo' : Measurable (fun v => scaleFactor (s + 1) t *
      stickTupleSum (s + 1) (stickLengths v) (fun x => weight x * omitted f t x)) :=
    measurable_const.mul hmo
  have hmi' (k : Fin (s + 1)) : Measurable (fun v => ENNReal.ofReal t * scaleFactor s t *
      stickTupleSum s (stickLengths v) (fun x => weight x * inserted f k t x)) :=
    measurable_const.mul (hmi k)
  rw [lintegral_add_left hmo' _, lintegral_finsetSum _ (fun k _ => hmi' k)]
  rw [lintegral_const_mul _ hmo]
  simp_rw [lintegral_const_mul _ (hmi _)]
  rfl

private theorem tsum_tuple_prod (s : ℕ) (a : ℕ → ℝ≥0∞) :
    (∑' x : Fin s → ℕ, ∏ i, a (x i)) = (∑' n, a n) ^ s := by
  induction s with
  | zero =>
      have : Unique (Fin 0 → ℕ) := ⟨⟨fun i => Fin.elim0 i⟩, fun x =>
        funext fun i => Fin.elim0 i⟩
      simp
  | succ s ih =>
      let e := Fin.insertNthEquiv (fun _ : Fin (s + 1) => ℕ) 0
      rw [← e.tsum_eq, ENNReal.tsum_prod']
      change (∑' n : ℕ, ∑' x : Fin s → ℕ, ∏ i, a (Fin.insertNth (α := fun _ => ℕ) 0 n x i)) = _
      simp_rw [Fin.prod_univ_succAbove _ (0 : Fin (s + 1)),
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right, pow_succ']

private theorem ae_sticks_closed : ∀ᵐ v ∂stickMeasure, ∀ i, v i ∈ Icc (0 : ℝ) 1 :=
  ae_stickInputs_mem_openUnitInterval.mono fun _ hv i => Ioo_subset_Icc_self (hv i)

private theorem weightedStick_le_one {s : ℕ} {f : Test s} (hf : ∀ x, f x ≤ 1) :
    weightedStick s f ≤ 1 := by
  calc
    _ ≤ ∫⁻ _ : (ℕ → ℝ), 1 ∂stickMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_sticks_closed, ae_tsum_stickLengths] with v hv hsum
      let a (n : ℕ) := ENNReal.ofReal (stickLengths v n)
      have hs : Summable (stickLengths v) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (stickLengths_nonneg hv _)] using
          (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mp (stickLengths_memℓp hv)
      have ha : (∑' n, a n) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (stickLengths_nonneg hv) hs, hsum, ENNReal.ofReal_one]
      calc
        _ ≤ ∑' e : Fin s ↪ ℕ, ∏ i, a (e i) := by
          apply ENNReal.tsum_le_tsum
          intro e
          exact mul_le_of_le_one_right' (hf _)
        _ ≤ ∑' x : Fin s → ℕ, ∏ i, a (x i) :=
          ENNReal.tsum_comp_le_tsum_of_injective
            (Function.Embedding.coe_injective (α := Fin s) (β := ℕ)) (fun x => ∏ i, a (x i))
        _ = 1 := by rw [tsum_tuple_prod, ha, one_pow]
    _ = 1 := by simp

open private integral_uniform_complement from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickLaw

private theorem integral_scaleFactor_le_half (s : ℕ) :
    (∫⁻ t, scaleFactor (s + 1) t ∂uniformMeasure) ≤ (2 : ℝ≥0∞)⁻¹ := by
  have hn : ∀ᵐ t ∂uniformMeasure, 0 ≤ 1 - t :=
    ae_uniform.mono fun _ ht => sub_nonneg.mpr ht.2.le
  have hi : Integrable (fun t : ℝ => 1 - t) uniformMeasure := by
    apply (integrable_const (1 : ℝ)).mono (by fun_prop)
    filter_upwards [ae_uniform] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2.le), norm_one]
    linarith [ht.1]
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (1 - t) ∂uniformMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_uniform] with t ht
      have h : ENNReal.ofReal (1 - t) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [ht.1])
      rw [scaleFactor, pow_succ']
      exact mul_le_of_le_one_right' (pow_le_one₀ zero_le h)
    _ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_uniform_complement]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

/-- The omission term contracts errors in the weighted recursion. -/
private theorem omission_le {s : ℕ} {F G : Test (s + 1) → ℝ≥0∞}
    {f : Test (s + 1)} {ε : ℝ≥0∞}
    (hG : Measurable (fun t => scaleFactor (s + 1) t * G (omitted f t)))
    (h : ∀ t, F (omitted f t) ≤ G (omitted f t) + ε) :
    (∫⁻ t, scaleFactor (s + 1) t * F (omitted f t) ∂uniformMeasure) ≤
      (∫⁻ t, scaleFactor (s + 1) t * G (omitted f t) ∂uniformMeasure) + 2⁻¹ * ε := by
  calc
    _ ≤ ∫⁻ t, scaleFactor (s + 1) t * (G (omitted f t) + ε) ∂uniformMeasure :=
      lintegral_mono fun t => mul_le_mul_right (h t) _
    _ = (∫⁻ t, scaleFactor (s + 1) t * G (omitted f t) ∂uniformMeasure) +
        (∫⁻ t, scaleFactor (s + 1) t ∂uniformMeasure) * ε := by
      simp_rw [mul_add]
      rw [lintegral_add_left hG, lintegral_mul_const _ (measurable_scaleFactor _)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left (integral_scaleFactor_le_half s) _)

private theorem weightedStick_eq_simplexIntegral_bounded (s : ℕ) :
    ∀ f : Test s, Measurable f → (∀ x, f x ≤ 1) →
      weightedStick s f = simplexIntegral 1 f := by
  induction s with
  | zero =>
      intro f _ _
      have h : simplex 0 1 = univ := by ext x; simp [simplex]
      have hvol : volume (univ : Set (Tuple 0)) = 1 := by
        have he : (univ : Set (Tuple 0)) = Set.pi univ (fun _ => Ioo (0 : ℝ) 1) := by
          ext x; simp
        rw [he, volume_pi_pi]
        simp
      have hf (x : Tuple 0) : f x = f (fun i => Fin.elim0 i) := by
        congr 1
        funext i
        exact Fin.elim0 i
      unfold weightedStick simplexIntegral
      rw [h, Measure.restrict_univ]
      simp only [weight, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      have hz (v : ℕ → ℝ) : stickTupleSum 0 (stickLengths v) f = f (fun i => Fin.elim0 i) :=
        stickTupleSum_zero _ _
      rw [lintegral_congr hz]
      conv_rhs => enter [2, x]; rw [hf x]
      simp [hvol]
  | succ s ih =>
      let c : ℝ≥0∞ := 2⁻¹
      have happrox (j : ℕ) : ∀ f : Test (s + 1), Measurable f → (∀ x, f x ≤ 1) →
          weightedStick (s + 1) f ≤ simplexIntegral 1 f + c ^ j ∧
          simplexIntegral 1 f ≤ weightedStick (s + 1) f + c ^ j := by
        induction j with
        | zero =>
            intro f _ h
            simpa only [pow_zero] using
              And.intro ((weightedStick_le_one h).trans le_add_self)
                ((simplexIntegral_le_one h).trans le_add_self)
        | succ j hj =>
            intro f hf hb
            have ho (t : ℝ) : Measurable (omitted f t) :=
              (measurable_omitted hf).comp (measurable_const.prodMk measurable_id)
            have hins (k : Fin (s + 1)) (t : ℝ) :
                weightedStick s (inserted f k t) = simplexIntegral 1 (inserted f k t) :=
              ih _ ((measurable_inserted hf k).comp (measurable_const.prodMk measurable_id))
                (fun _ => hb _)
            have hA := weightedStick_recursion s hf
            have hB := simplexIntegral_recursion s hf
            simp_rw [hins] at hA
            rw [hA, hB, pow_succ']
            have hS := (measurable_scaleFactor (s + 1)).mul
              (measurable_simplexIntegral (measurable_omitted hf))
            have hW := (measurable_scaleFactor (s + 1)).mul
              (measurable_weightedStick (measurable_omitted hf))
            constructor
            · rw [add_right_comm]
              exact
                (add_le_add (omission_le hS (fun t => (hj _ (ho t) (fun _ => hb _)).1)) le_rfl)
            · rw [add_right_comm]
              exact
                (add_le_add (omission_le hW (fun t => (hj _ (ho t) (fun _ => hb _)).2)) le_rfl)
      intro f hf hb
      have hc : c < 1 := by norm_num [c]
      have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
      apply le_antisymm
      · apply ge_of_tendsto (by simpa only [add_zero] using
          (Tendsto.const_add (simplexIntegral 1 f) ht))
        exact Eventually.of_forall fun j => (happrox j f hf hb).1
      · apply ge_of_tendsto (by simpa only [add_zero] using
          (Tendsto.const_add (weightedStick (s + 1) f) ht))
        exact Eventually.of_forall fun j => (happrox j f hf hb).2

private theorem weightedStick_eq_simplexIntegral_of_bound (s : ℕ) {f : Test s}
    (hf : Measurable f) {b : ℝ≥0∞} (hb₀ : b ≠ 0) (hbtop : b ≠ ∞)
    (hb : ∀ x, f x ≤ b) :
    weightedStick s f = simplexIntegral 1 f := by
  have hg : Measurable (fun x => b⁻¹ * f x) := measurable_const.mul hf
  have h := weightedStick_eq_simplexIntegral_bounded s _ hg (fun x => by
    calc
      _ ≤ b⁻¹ * b := mul_le_mul_right (hb x) _
      _ = 1 := ENNReal.inv_mul_cancel hb₀ hbtop)
  have hrec (x : Tuple s) : b * (b⁻¹ * f x) = f x := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hb₀ hbtop, one_mul]
  have hw : weightedStick s f = b * weightedStick s (fun x => b⁻¹ * f x) := by
    let g := fun x : Tuple s => b⁻¹ * f x
    have hm : Measurable (fun v => stickTupleSum s (stickLengths v) (fun x => weight x * g x)) :=
      Measurable.tsum fun e => ((measurable_weight s).mul hg).comp
        (Measurable.of_eval fun i => (measurable_pi_apply (e i)).comp measurable_stickLengths)
    unfold weightedStick
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro v
    unfold stickTupleSum StickLawSpec.tupleSum
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro e
    rw [← mul_left_comm, hrec]
  rw [hw, h, simplexIntegral, ← lintegral_const_mul _ hg]
  exact lintegral_congr hrec

private theorem measurableSet_cutoff (δ : ℝ) (s : ℕ) :
    MeasurableSet {x : Tuple s | ∀ i, δ < x i} := by
  simpa only [Set.ofPred_forall] using
    (MeasurableSet.iInter fun i : Fin s => measurableSet_lt
      (measurable_const (a := δ)) (measurable_pi_apply i))

private theorem tupleMeasure_apply_eq_integral (δ : ℝ) (s : ℕ) {A : Set (Tuple s)}
    (hA : MeasurableSet A) (a : LengthSequence) :
    lengthTupleMeasure δ s a A =
      ∫⁻ x, (A ∩ {x | ∀ i, δ < x i}).indicator 1 x ∂lengthTupleMeasure δ s a := by
  classical
  rw [lintegral_indicator_one (hA.inter (measurableSet_cutoff δ s))]
  unfold lengthTupleMeasure ListsSpec.lengthTupleMeasure
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ (hA.inter (measurableSet_cutoff δ s))]
  apply tsum_congr
  intro e
  by_cases he : ∀ i : Fin s, δ < a (e i)
  · rw [ite_eq_left he, Measure.dirac_apply' _ hA,
      Measure.dirac_apply' _ (hA.inter (measurableSet_cutoff δ s))]
    simp [indicator_apply, he]
  · simp [he]

private theorem measurable_tupleMeasure_apply (δ : ℝ) (s : ℕ) {A : Set (Tuple s)}
    (hA : MeasurableSet A) :
    Measurable (fun a : LengthSequence => lengthTupleMeasure δ s a A) := by
  classical
  simp only [lengthTupleMeasure, ListsSpec.lengthTupleMeasure, Measure.sum_apply _ hA]
  apply Measurable.tsum
  intro e
  let ev (a : LengthSequence) : Tuple s := fun i => a (e i)
  have hev : Measurable ev := Measurable.of_eval fun i =>
    (lp.lipschitzWith_one_eval 1 (e i)).continuous.measurable
  have hcut := (measurableSet_cutoff δ s).preimage hev
  have hm : Measurable (fun a => A.indicator (1 : Tuple s → ℝ≥0∞) (ev a)) :=
    (measurable_const.indicator hA).comp hev
  convert hm.indicator hcut using 1
  funext a
  by_cases he : ∀ i : Fin s, δ < a (e i)
  · simp [he, ev, Measure.dirac_apply' _ hA]
  · simp [he, ev]

theorem poissonDirichletOne_factorialIntensity : StickIntensitySpec.stickIntensityStatement := by
  classical
  intro δ s hδ _ _ A hA
  let C : Set (Tuple s) := {x | ∀ i, δ < x i}
  let B := A ∩ C
  have hB : MeasurableSet B := hA.inter (measurableSet_cutoff δ s)
  let f : Test s := B.indicator fun x => (weight x)⁻¹
  have hf : Measurable f := (measurable_weight s).inv.indicator hB
  let b := (ENNReal.ofReal δ ^ s)⁻¹
  have hδ₀ : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have hδtop : ENNReal.ofReal δ ≠ ∞ := ENNReal.ofReal_ne_top
  have hb₀ : b ≠ 0 := by simp [b, hδtop]
  have hbtop : b ≠ ∞ := by simp [b, hδ₀]
  have hlo (x : Tuple s) (hx : x ∈ C) : ENNReal.ofReal δ ^ s ≤ weight x := by
    unfold weight
    have he : ENNReal.ofReal δ ^ s = ∏ _ : Fin s, ENNReal.ofReal δ := by simp
    rw [he]
    exact Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal (hx i).le
  have hW (x : Tuple s) : weight x ≠ ∞ := by
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hb (x : Tuple s) : f x ≤ b := by
    by_cases hx : x ∈ B
    · rw [show f x = (weight x)⁻¹ from indicator_of_mem hx _]
      exact ENNReal.inv_le_inv.mpr (hlo x hx.2)
    · exact (show f x = 0 from indicator_of_notMem hx _).trans_le zero_le
  have hcancel (x : Tuple s) : weight x * f x = B.indicator 1 x := by
    by_cases hx : x ∈ B
    · rw [show f x = (weight x)⁻¹ from indicator_of_mem hx _, indicator_of_mem hx]
      exact ENNReal.mul_inv_cancel ((pos_iff_ne_zero.mpr (pow_ne_zero s hδ₀)).trans_le (hlo x hx.2)).ne' (hW x)
    · simp [f, hx]
  change (∫⁻ a, lengthTupleMeasure δ s a A ∂(poissonDirichletOne : Measure LengthSequence)) =
    simplexIntensity δ s A
  change (∫⁻ a, lengthTupleMeasure δ s a A ∂Measure.map (fun v => rankedLengths (stickLengths v)) stickMeasure) = _
  have hmap : Measurable (fun v => rankedLengths (stickLengths v)) :=
    measurable_rankedLengths.comp measurable_stickLengths
  rw [lintegral_map (measurable_tupleMeasure_apply δ s hA) hmap]
  calc
    _ = weightedStick s f := by
      unfold weightedStick
      simp_rw [hcancel]
      apply lintegral_congr_ae
      filter_upwards [ae_sticks_closed] with v hv
      rw [tupleMeasure_apply_eq_integral δ s hA]
      have hm : Measurable (fun x => B.indicator (1 : Test s) x) :=
        measurable_const.indicator hB
      refine lintegral_rankedLengthTupleMeasure δ s (stickLengths v) _ hδ
        (stickLengths_memℓp hv) (stickLengths_nonneg hv) hm ?_
      rintro x ⟨i, hi⟩
      exact indicator_of_notMem (fun hx : x ∈ B => (not_lt_of_ge hi) (hx.2 i)) _
    _ = simplexIntegral 1 f := weightedStick_eq_simplexIntegral_of_bound s hf hb₀ hbtop hb
    _ = simplexIntensity δ s A := by
      unfold simplexIntegral simplexIntensity StickIntensitySpec.simplexIntensity
      rw [withDensity_apply _ hA, ← lintegral_indicator (measurableSet_simplex _ _),
        ← lintegral_indicator hA]
      apply lintegral_congr
      intro x
      have hprod (hp : ∀ i, 0 < x i) :
          (weight x)⁻¹ = ∏ i, (ENNReal.ofReal (x i))⁻¹ := by
        unfold weight
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i).le),
          ← ENNReal.ofReal_inv_of_pos (Finset.prod_pos fun i _ => hp i),
          ← Finset.prod_inv_distrib,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hp i).le)]
        exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_inv_of_pos (hp i)
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        by_cases hc : x ∈ C
        · have hpos (i : Fin s) : 0 < x i := hδ.trans (hc i)
          have hcut : ∀ i, δ < x i := hc
          by_cases hs : (∑ i, x i) < 1
          · rw [indicator_of_mem (show x ∈ simplex s 1 from ⟨hpos, hs⟩)]
            change B.indicator _ x = _
            rw [indicator_of_mem (show x ∈ B from ⟨hx, hc⟩), ite_eq_left ⟨hcut, hs⟩]
            exact hprod hpos
          · rw [indicator_of_notMem (show x ∉ simplex s 1 from fun h => hs h.2)]
            simp [hs]
        · have hc' : ¬ ∀ i, δ < x i := hc
          simp only [hc', false_and, ite_false]
          by_cases hs : x ∈ simplex s 1
          · rw [indicator_of_mem hs]
            exact indicator_of_notMem (show x ∉ B from fun h => hc h.2) _
          · rw [indicator_of_notMem hs]
      · rw [indicator_of_notMem hx]
        by_cases hs : x ∈ simplex s 1
        · rw [indicator_of_mem hs]
          exact indicator_of_notMem (show x ∉ B from fun h => hx h.1) _
        · rw [indicator_of_notMem hs]

end
end ShiftLimits
