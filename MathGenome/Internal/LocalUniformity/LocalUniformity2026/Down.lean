import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Down
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory
open scoped BigOperators ENNReal

namespace LocalUniformity.Down

noncomputable section

open DownSpec (window)

abbrev Representative := DownSpec.Representative
abbrev proportionalWindow := DownSpec.window
abbrev levelScale := DownSpec.levelScale
abbrev bandWidth := DownSpec.bandWidth
abbrev wordBudget := DownSpec.wordBudget
abbrev bandLaw := DownSpec.bandLaw
abbrev comparisonLength := DownSpec.comparisonLength
abbrev measurableRepresentative := DownSpec.measurableRepresentative
abbrev supportedOn := DownSpec.supportedOn
abbrev pairingIntegrand := DownSpec.pairingIntegrand
abbrev pairing := DownSpec.pairing
abbrev finiteNorm := DownSpec.finiteNorm
abbrev sampleNorm := DownSpec.sampleNorm
abbrev asL2 := DownSpec.asL2
abbrev isUnitTest := @DownSpec.isUnitTest
abbrev down := DownSpec.down
abbrev independentDown := DownSpec.independentDown

theorem windowDivide : DownSpec.windowDivideStatement := by
  intro θ y d
  simp [window, ShortInterval.divide, mul_div_assoc]

theorem scaledMem : DownSpec.scaledMemStatement := by
  intro θ y p n hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [mem_integers (window θ y) n, mem_integers (window θ ((p : ℝ) * y)) ((p : ℤ) * n)]
  simp only [window, ShortInterval.points, Set.mem_Ioc, Int.cast_mul, Int.cast_natCast]
  rw [show (p : ℝ) * y + θ * ((p : ℝ) * y) = p * (y + θ * y) by ring]
  simp [mul_lt_mul_iff_of_pos_left hp', mul_le_mul_iff_of_pos_left hp']

theorem scaleLevel : DownSpec.scaleLevelStatement := by
  intro Y P j hp
  cases j with
  | zero =>
    change Y * P ^ 0 = P * (Y / P)
    field_simp
  | succ j =>
    change Y * P ^ (j + 1) = P * (Y * P ^ j)
    rw [pow_succ]
    ring

private theorem levelScale_pos {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (j : ℕ) :
    0 < levelScale Y P j := by
  cases j with
  | zero => exact div_pos hY hP
  | succ j => exact mul_pos hY (pow_pos hP _)

private theorem length_calculation {h Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (j : ℕ) :
    h * P ^ j / levelScale Y P (j + 1) = h / Y := by
  change h * P ^ j / (Y * P ^ j) = h / Y
  field_simp

theorem lengthBounds : DownSpec.lengthBoundsStatement := by
  intro h Y P A B j hh hY hP y hy
  have hl := length_calculation (h := h) hY hP j
  have hpos : 0 ≤ h / Y := (div_pos hh hY).le
  refine ⟨by simp [DownSpec.comparisonLength, window, hl], ?_, ?_⟩
  · calc
      A * (h * P ^ j) = h / Y * (A * levelScale Y P (j + 1)) := by
        change _ = h / Y * (A * (Y * P ^ j))
        field_simp
      _ ≤ h / Y * y := mul_le_mul_of_nonneg_left hy.1 hpos
  · calc
      h / Y * y ≤ h / Y * (B * levelScale Y P (j + 1)) :=
        mul_le_mul_of_nonneg_left hy.2 hpos
      _ = B * (h * P ^ j) := by
        change h / Y * (B * (Y * P ^ j)) = _
        field_simp

theorem intervalRegime : DownSpec.intervalRegimeStatement := by
  intro ι l h Y P X A B s j hA hAB hs hj hjs hpos hscale
  obtain ⟨C, hC, hscale⟩ := hscale
  constructor
  · refine ⟨hA, hAB, by omega, A, B, C, hA, hAB, hC, ?_⟩
    filter_upwards [hpos, hscale] with i hi hZi
    let Z := levelScale (Y i) (P i) (j + 1)
    have hZ : 0 < Z := levelScale_pos hi.2.1 hi.2.2.1 _
    refine ⟨hi.2.2.2, hZ, hZi.1, hZi.2, ?_⟩
    intro r _ _
    have hc : 0 < h i * P i ^ r / Z := div_pos (mul_pos hi.1 (pow_pos hi.2.2.1 _)) hZ
    refine ⟨?_, _, hc, Or.inr (fun _ _ => rfl)⟩
    intro y hy
    change _ ≤ (h i * P i ^ r / Z) * y ∧ (h i * P i ^ r / Z) * y ≤ _
    have hcancel (c : ℝ) : h i * P i ^ r / Z * (c * Z) = c * (h i * P i ^ r) := by
      field_simp
    exact ⟨hcancel A ▸ mul_le_mul_of_nonneg_left hy.1 hc.le,
      hcancel B ▸ mul_le_mul_of_nonneg_left hy.2 hc.le⟩
  · filter_upwards [hpos] with i hi y hy
    exact (lengthBounds _ _ _ _ _ _ hi.1 hi.2.1 hi.2.2.1 y hy).1

theorem fullWindowRegime : DownSpec.fullWindowRegimeStatement := by
  intro ι l h Y P X A B s j hA hAB hs hj hjs hadm hYscale
  obtain ⟨C, hC, hYscale⟩ := hYscale
  have hpos : ∀ᶠ i in l, 0 < h i ∧ 0 < Y i ∧ 0 < P i ∧ 1 < X i :=
    hadm.mono (fun i hi => ⟨hi.1, hi.2.1, zero_lt_one.trans_le hi.2.2.1, hi.2.2.2.1⟩)
  refine intervalRegime l h Y P X A B s j hA hAB hs hj hjs hpos
    ⟨C + (j : ℝ) / 5, by positivity, ?_⟩
  filter_upwards [hadm, hYscale] with i hi hYi
  rcases hi with ⟨hh, hY, hP, hX, hPmax⟩
  let L := Real.log (X i)
  have hLpos : 0 < L := Real.log_pos hX
  have hL : 1 ≤ L := by
    by_contra! h
    exact (not_lt_of_ge (hP.trans hPmax)) (Real.rpow_lt_one hLpos.le h (by norm_num))
  have hjR : 0 ≤ (j : ℝ) / 5 := by positivity
  have hpow : P i ^ j ≤ L ^ ((j : ℝ) / 5) := by
    calc
      P i ^ j ≤ (L ^ (1 / 5 : ℝ)) ^ j := pow_le_pow_left₀ (zero_le_one.trans hP) hPmax _
      _ = L ^ ((j : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        congr 1
        ring
  change X i * L ^ (-(C + (j : ℝ) / 5)) ≤ Y i * P i ^ j ∧
    Y i * P i ^ j ≤ X i * L ^ (C + (j : ℝ) / 5)
  constructor
  · calc
      _ ≤ X i * L ^ (-C) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (zero_le_one.trans hX.le)
      _ ≤ Y i := hYi.1
      _ ≤ Y i * P i ^ j := le_mul_of_one_le_right hY.le (one_le_pow₀ hP)
  · calc
      _ ≤ (X i * L ^ C) * L ^ ((j : ℝ) / 5) :=
        mul_le_mul hYi.2 hpow (pow_nonneg (zero_le_one.trans hP) _) (by positivity)
      _ = _ := by rw [Real.rpow_add hLpos, mul_assoc]

theorem pairingRestrict : DownSpec.pairingRestrictStatement := by
  intro θ W a b S hS hSpos hzero
  change (∫ y in Set.Ioi 0, pairingIntegrand θ W a b y ∂QuantSpec.locationMeasure) = _
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hys : y ∈ S
  · simp [Set.indicator_of_mem, hys, hSpos hys]
  · by_cases hy : y ∈ Set.Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy, hys, hzero y hy hys]
    · simp [Set.indicator_of_notMem, hy, hys]

theorem locationScale : DownSpec.locationScaleStatement := by
  intro d hd
  let g : ℝ → ℝ := fun y => d * y
  have hg : Measurable g := by unfold g; fun_prop
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal y⁻¹
  have hw : Measurable w := by unfold w; fun_prop
  have hvolume : Measure.map g volume = ENNReal.ofReal d⁻¹ • (volume : Measure ℝ) := by
    simpa [g, smul_eq_mul, Module.finrank_self, abs_of_pos (inv_pos.mpr hd)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hd.ne'
  change Measure.map g (volume.withDensity w) = volume.withDensity w
  ext S hS
  rw [Measure.map_apply hg hS, withDensity_apply _ (hg hS), withDensity_apply _ hS,
    ← lintegral_indicator (hg hS), ← lintegral_indicator hS]
  have hscale (y : ℝ) : w y = ENNReal.ofReal d * w (g y) := by
    unfold w g
    rw [← ENNReal.ofReal_mul hd.le, mul_inv_rev, mul_left_comm d, mul_inv_cancel₀ hd.ne', mul_one]
  have hpoint :
      (g ⁻¹' S).indicator w = fun y => ENNReal.ofReal d * S.indicator w (g y) := by
    funext y
    by_cases hy : g y ∈ S
    · simpa [hy, Set.indicator_of_mem] using hscale y
    · have hpre : y ∉ g ⁻¹' S := hy
      simp [Set.indicator_of_notMem, hy, hpre]
  rw [hpoint]
  have hm : Measurable (fun y => S.indicator w (g y)) := (hw.indicator hS).comp hg
  rw [lintegral_const_mul (ENNReal.ofReal d) hm,
    ← lintegral_map (hw.indicator hS) hg, hvolume, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]

private theorem integral_sample_pair (θ : ℝ) (W : ℤ → ℝ) (a b : Representative)
    (hθ : 0 < θ) (hW : ∀ n > 0, 0 ≤ W n) (y : ℝ) :
    (∫ n, inner (𝕜 := ℂ) (DownSpec.weightedSample θ W b (y, n))
        (DownSpec.weightedSample θ W a (y, n)) ∂Measure.count) =
      (Set.Ioi (0 : ℝ)).indicator (pairingIntegrand θ W a b) y := by
  by_cases hy : 0 < y
  · let I := window θ y
    let f : ℤ → ℂ := fun n => (W n : ℂ) * (a y n * conjugate (b y n)) / (θ * y : ℝ)
    have hf : (fun n => inner (𝕜 := ℂ) (DownSpec.weightedSample θ W b (y, n))
        (DownSpec.weightedSample θ W a (y, n))) = (↑I.integers : Set ℤ).indicator f := by
      funext n
      by_cases hn : n ∈ I.integers
      · have hnpos : 0 < n := by
          have hny := ((mem_integers I n).mp hn).1
          exact_mod_cast hy.trans hny
        have hs := Real.mul_self_sqrt (div_nonneg (hW n hnpos) (mul_pos hθ hy).le)
        have hs' := congrArg (fun x : ℝ => (x : ℂ)) hs
        push_cast at hs'
        have hn' : n ∈ (window θ y).integers := hn
        simp [DownSpec.weightedSample, hy, hn', I, f, conjugate, RCLike.inner_apply]
        rw [show (Real.sqrt (W n / (θ * y)) : ℂ) * a y n *
            ((Real.sqrt (W n / (θ * y)) : ℂ) * (starRingEnd ℂ) (b y n)) =
            ((Real.sqrt (W n / (θ * y)) : ℂ) * (Real.sqrt (W n / (θ * y)) : ℂ)) *
              (a y n * (starRingEnd ℂ) (b y n)) by ring, hs']
        ring
      · have hn' : n ∉ (window θ y).integers := hn
        simp [DownSpec.weightedSample, hn', I]
    rw [hf, integral_indicator I.integers.measurableSet, setIntegral_finset]
    · simp [hy, f, DownSpec.pairingIntegrand, ShortInterval.average, I, window,
        Finset.sum_div]
    · let : IsFiniteMeasure (Measure.count.restrict (I.integers : Set ℤ)) :=
        isFiniteMeasure_restrict.mpr (by rw [Measure.count_apply_finset]; simp)
      have hs : IntegrableOn f (I.integers : Set ℤ)
          (Measure.count.restrict (I.integers : Set ℤ)) := IntegrableOn.finset
      simpa only [IntegrableOn, Measure.restrict_restrict I.integers.measurableSet, Set.inter_self] using hs
  · simp [DownSpec.weightedSample, hy]

theorem pairingL2 : DownSpec.pairingL2Statement := by
  intro θ W a b ha hb hθ hW
  let f : ℝ × ℤ → ℂ := fun x => inner (𝕜 := ℂ)
    (DownSpec.weightedSample θ W b x) (DownSpec.weightedSample θ W a x)
  have heq : (fun x => inner (𝕜 := ℂ) (asL2 θ W b hb x) (asL2 θ W a ha x)) =ᵐ[DownSpec.sampleMeasure] f := by
    filter_upwards [ha.2.coeFn_toLp, hb.2.coeFn_toLp] with x hax hbx
    change inner (𝕜 := ℂ) (hb.2.toLp _ x) (ha.2.toLp _ x) = f x
    rw [hax, hbx]
  have hf : Integrable f DownSpec.sampleMeasure :=
    (L2.integrable_inner (𝕜 := ℂ) (asL2 θ W b hb) (asL2 θ W a ha)).congr heq
  rw [L2.inner_def, integral_congr_ae heq]
  change pairing θ W a b = ∫ x, f x ∂(QuantSpec.locationMeasure.prod Measure.count)
  let : SFinite QuantSpec.locationMeasure := by unfold QuantSpec.locationMeasure; infer_instance
  rw [integral_prod _ hf]
  change (∫ y in Set.Ioi 0, pairingIntegrand θ W a b y ∂QuantSpec.locationMeasure) = _
  rw [← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => (integral_sample_pair θ W a b hθ hW y).symm)

theorem normL2 : DownSpec.normL2Statement := by
  intro θ W a ha hθ hW
  unfold DownSpec.sampleNorm
  rw [pairingL2 θ W a a ha ha hθ hW, inner_self_eq_norm_sq_to_K]
  change √(((‖asL2 θ W a ha‖ : ℝ) : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

theorem quotientDistance : DownSpec.quotientDistanceStatement := by
  intro θ W a b ha hb hθ hW
  have hsub : DownSpec.weightedSample θ W (a - b) =
      DownSpec.weightedSample θ W a - DownSpec.weightedSample θ W b := by
    funext x
    by_cases hx : 0 < x.1 ∧ x.2 ∈ (window θ x.1).integers
    · simp [DownSpec.weightedSample, hx, mul_sub]
    · simp [DownSpec.weightedSample, hx]
  have hc : finiteNorm θ W (a - b) := by
    refine ⟨fun n => (ha.1 n).sub (hb.1 n), ?_⟩
    rw [hsub]
    exact ha.2.sub hb.2
  refine ⟨hc, ?_⟩
  have hL2 : asL2 θ W (a - b) hc = asL2 θ W a ha - asL2 θ W b hb := by
    apply Lp.ext
    filter_upwards [hc.2.coeFn_toLp, ha.2.coeFn_toLp, hb.2.coeFn_toLp,
      Lp.coeFn_sub (asL2 θ W a ha) (asL2 θ W b hb)] with x hcx hax hbx hx
    change hc.2.toLp _ x = (asL2 θ W a ha - asL2 θ W b hb) x
    rw [hcx, hx, hsub]
    change _ = ha.2.toLp _ x - hb.2.toLp _ x
    rw [hax, hbx]
    rfl
  rw [normL2 θ W (a - b) hc hθ hW]
  change ‖asL2 θ W (a - b) hc‖ = dist (asL2 θ W a ha) (asL2 θ W b hb)
  rw [hL2, dist_eq_norm]

private theorem bandWidth_pos (t : ℝ) : 0 < bandWidth t := Real.exp_pos _

theorem measurableDown : DownSpec.measurableDownStatement := by
  intro primes ν α a ha n
  change Measurable (fun y => weightedAverage primes ν
    (fun p => conjugate (α p) * a ((p : ℝ) * y) ((p : ℤ) * n)))
  unfold weightedAverage
  apply Finset.measurable_sum
  intro p hp
  have hm : Measurable (fun y : ℝ => (p : ℝ) * y) := by fun_prop
  exact (measurable_const (a := ν p)).smul
    ((measurable_const (a := conjugate (α p))).mul ((ha ((p : ℤ) * n)).comp hm))

theorem supportDown : DownSpec.supportDownStatement := by
  intro t θ Y P A B j primes ν α a hY hP hA hb ha y hy n hn
  have hu : 0 < 1 + bandWidth t := by linarith [bandWidth_pos t]
  have hZ := levelScale_pos hY hP j
  change weightedAverage primes ν _ = 0
  unfold weightedAverage
  apply Finset.sum_eq_zero
  intro p hp
  have hprime := (hb.1.2 p hp).1
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have hpP := (hb.1.2 p hp).2.1
  have hpU := hb.2 p hp
  have hnot : (p : ℝ) * y ∉ QuantSpec.locationRange (levelScale Y P (j + 1)) A B := by
    intro hpy
    apply hy
    change (p : ℝ) * y ∈ QuantSpec.locationRange (DownSpec.levelScale Y P (j + 1)) A B at hpy
    rw [scaleLevel Y P j hP.ne'] at hpy
    have hy0 : 0 ≤ y := by
      have : 0 < A * (P * levelScale Y P j) := by positivity
      exact le_of_lt ((mul_pos_iff_of_pos_left hp0).mp (this.trans_le hpy.1))
    change (A / (1 + bandWidth t)) * levelScale Y P j ≤ y ∧
      y ≤ B * levelScale Y P j
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hu]
      apply le_of_mul_le_mul_left _ hP
      calc
        P * (A * levelScale Y P j) = A * (P * levelScale Y P j) := by ring
        _ ≤ (p : ℝ) * y := hpy.1
        _ ≤ P * (y * (1 + bandWidth t)) := by
          calc
            _ ≤ ((1 + bandWidth t) * P) * y := mul_le_mul_of_nonneg_right hpU hy0
            _ = _ := by ring
    · apply le_of_mul_le_mul_left _ hP
      calc
        P * y ≤ (p : ℝ) * y := mul_le_mul_of_nonneg_right hpP hy0
        _ ≤ B * (P * levelScale Y P j) := hpy.2
        _ = P * (B * levelScale Y P j) := by ring
  dsimp only
  rw [ha _ hnot _ ((scaledMem θ y p n hprime.pos).mp hn), mul_zero, smul_zero]

theorem logarithmicSupport : DownSpec.logarithmicSupportStatement := by
  intro t Y P A B j y hY hP hA hy
  have hu : 0 < 1 + bandWidth t := by linarith [bandWidth_pos t]
  have hZ := levelScale_pos hY hP j
  have hl := (le_div_iff₀ hZ).mpr hy.1
  have hr := (div_le_iff₀ hZ).mpr hy.2
  have hmin := div_pos hA hu
  exact ⟨Real.log_div hA.ne' hu.ne' ▸ Real.log_le_log hmin hl,
    Real.log_le_log (hmin.trans_le hl) hr⟩

universe u v
variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}

private def pullSample (θ y : ℝ) (p : ℕ) (hp : 0 < p) (c : ℂ) :
    IntervalSample (window θ ((p : ℝ) * y)) →ₗ[ℝ] IntervalSample (window θ y) where
  toFun a n := c * a ⟨(p : ℤ) * (n : ℤ), (scaledMem θ y p n hp).mp n.property⟩
  map_add' a b := by ext n; simp [mul_add]
  map_smul' r a := by ext n; simp [Complex.real_smul, mul_left_comm]

private theorem pullSample_mem (F : M.Quotient → ℂ) (θ y : ℝ) (p : ℕ) (hp : 0 < p)
    (c : ℂ) (hc : ‖c‖ ≤ 1) (a : IntervalSample (window θ ((p : ℝ) * y)))
    (ha : a ∈ AtomSpec.closedAtomHull F _) :
    pullSample θ y p hp c a ∈ AtomSpec.closedAtomHull F _ := by
  let L := pullSample θ y p hp c
  have hcont : Continuous L := by
    apply continuous_pi
    intro n
    exact continuous_const.mul (continuous_apply _)
  have hatom : Set.MapsTo L (AtomSpec.atomSet F _) (AtomSpec.atomSet F _) := by
    intro b hb
    rcases hb with hb | ⟨z, g, hz, rfl⟩
    · change b = 0 at hb
      rw [hb, map_zero]
      exact Atoms.zeroAtom F _
    · obtain ⟨g', hg'⟩ :=
        Word.affine N k M.toFilteredLieGroup (p : ℝ) 0 g.eval ⟨g, rfl⟩
      right
      refine ⟨c * z, g', ?_, ?_⟩
      · rw [norm_mul]
        nlinarith [norm_nonneg c, norm_nonneg z, mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hz)]
      · funext n
        simp [L, pullSample, sampleOn, AtomSpec.nilsequence, hg', mul_assoc]
  have hpre : Convex ℝ (L ⁻¹' AtomSpec.closedAtomHull F _) :=
    ((convex_convexHull ℝ _).closure).linear_preimage L
  have hisclosed : IsClosed (L ⁻¹' AtomSpec.closedAtomHull F _) :=
    isClosed_closure.preimage hcont
  have hs : AtomSpec.atomSet F (window θ ((p : ℝ) * y)) ⊆
      L ⁻¹' AtomSpec.closedAtomHull F (window θ y) :=
    fun b hb => subset_closure (subset_convexHull ℝ _ (hatom hb))
  exact (closure_minimal (convexHull_min hs hpre) hisclosed) ha

theorem unitDown : DownSpec.unitDownStatement.{u,v} := by
  intro N k M F t θ Y P A B j primes ν α a hY hP hA hj hb hα ha
  refine ⟨measurableDown _ _ _ _ ha.1, supportDown _ _ _ _ _ _ _ _ _ _ _ hY hP hA hb ha.2.1, ?_⟩
  intro y hy
  have hprob := hb.1.1
  let rows (p : ℕ) : IntervalSample (window θ y) :=
    if hp : 0 < p then pullSample θ y p hp (conjugate (α p)) (sampleOn _ (a (p * y))) else 0
  have hrows : ∀ p ∈ primes, rows p ∈ AtomSpec.closedAtomHull F _ := by
    intro p hp
    have hpos := (hb.1.2 p hp).1.pos
    simp only [rows, dite_eq_left hpos]
    apply pullSample_mem _ _ _ _ _ _ (by simpa [conjugate] using hα p hp)
    exact ha.2.2 _ (mul_pos (by exact_mod_cast hpos) hy)
  have hsum := ((convex_convexHull ℝ (AtomSpec.atomSet F (window θ y))).closure).sum_mem
    hprob.1 hprob.2 hrows
  have heq : sampleOn (window θ y) (down primes ν α a y) =
      ∑ p ∈ primes, ν p • rows p := by
    funext n
    simp only [sampleOn, down, DownSpec.down, LinearMap.coe_mk, AddHom.coe_mk,
      weightedAverage, Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro p hp
    simp [rows, (hb.1.2 p hp).1.pos, pullSample, sampleOn]
  exact heq.symm ▸ hsum

private theorem measurable_weightedSample (θ : ℝ) (W : ℤ → ℝ) (a : Representative)
    (ha : measurableRepresentative a) : Measurable (DownSpec.weightedSample θ W a) := by
  apply measurable_from_prod_countable_left
  intro n
  have hs : MeasurableSet {y | 0 < y ∧ n ∈ (window θ y).integers} := by
    have heq : {y | 0 < y ∧ n ∈ (window θ y).integers} =
        {y | 0 < y} ∩ ({y | y < (n : ℝ)} ∩ {y | (n : ℝ) ≤ y + θ * y}) := by
      ext y
      rw [Set.mem_ofPred_eq, mem_integers]
      rfl
    rw [heq]
    exact measurableSet_Ioi.inter
      ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (by fun_prop)))
  change Measurable (fun y => if y ∈ {y | 0 < y ∧ n ∈ (window θ y).integers} then
    (Real.sqrt (W n / (θ * y)) : ℂ) * a y n else 0)
  exact Measurable.ite hs ((by fun_prop : Measurable (fun y : ℝ =>
    (Real.sqrt (W n / (θ * y)) : ℂ))).mul (ha n)) measurable_const

private theorem integrable_count_of_finite_support (s : Finset ℤ) (f : ℤ → ℂ)
    (h : ∀ n ∉ s, f n = 0) : Integrable f Measure.count := by
  rw [show f = (s : Set ℤ).indicator f by funext n; by_cases hn : n ∈ s <;> simp [hn, h]]
  apply (integrable_indicator_iff s.measurableSet).mpr
  let : IsFiniteMeasure (Measure.count.restrict (s : Set ℤ)) :=
    isFiniteMeasure_restrict.mpr (by rw [Measure.count_apply_finset]; simp)
  have hs : IntegrableOn f (s : Set ℤ) (Measure.count.restrict (s : Set ℤ)) := IntegrableOn.finset
  simpa only [IntegrableOn, Measure.restrict_restrict s.measurableSet, Set.inter_self] using hs

theorem finiteNormIff : DownSpec.finiteNormIffStatement := by
  intro θ W a hθ hW
  change (_ ∧ MemLp _ _ _) ↔ _
  apply and_congr_right
  intro ha
  let μ := QuantSpec.locationMeasure
  let : SFinite μ := by unfold μ QuantSpec.locationMeasure; infer_instance
  let g := DownSpec.weightedSample θ W a
  have hm : Measurable g := measurable_weightedSample θ W a ha
  change MemLp g 2 (μ.prod Measure.count) ↔ _
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, integrable_prod_iff
    ((hm.norm.pow_const 2).aestronglyMeasurable)]
  have hrow (y : ℝ) : Integrable (fun n : ℤ => inner (𝕜 := ℂ) (g (y, n)) (g (y, n)))
      Measure.count := by
    apply integrable_count_of_finite_support (window θ y).integers
    intro n hn
    simp [g, DownSpec.weightedSample, hn]
  have hrow_re (y : ℝ) : Integrable (fun n : ℤ => ‖g (y, n)‖ ^ 2) Measure.count := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using (hrow y).re
  refine (and_iff_right (ae_of_all _ hrow_re)).trans ?_
  have heq : (fun y => ∫ n, ‖‖g (y, n)‖ ^ 2‖ ∂Measure.count) =
      (Set.Ioi (0 : ℝ)).indicator (fun y => (pairingIntegrand θ W a a y).re) := by
    funext y
    have hi := congrArg Complex.re (integral_sample_pair θ W a a hθ hW y)
    change RCLike.re (∫ n : ℤ, inner (𝕜 := ℂ) (g (y, n)) (g (y, n)) ∂Measure.count) = _ at hi
    rw [← integral_re (hrow y)] at hi
    simp_rw [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
    by_cases hy : 0 < y
    · simpa [hy, Set.indicator_of_mem, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hi
    · simpa [hy, Set.indicator_of_notMem, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hi
  rw [heq, integrable_indicator_iff measurableSet_Ioi]

theorem unitFiniteNorm : DownSpec.unitFiniteNormStatement.{u,v} := by
  intro N k d M basis F θ Y P A B j W a hF hθ hY hP hA ha
  refine ⟨ha.1, ?_⟩
  let Z := levelScale Y P j
  let S := QuantSpec.locationRange Z A B
  let T := Finset.Icc (0 : ℤ) ⌊B * Z + θ * (B * Z)⌋
  let R := S ×ˢ (T : Set ℤ)
  let g := DownSpec.weightedSample θ W a
  have hS : MeasurableSet S := measurableSet_Icc
  have hR : MeasurableSet R := hS.prod T.measurableSet
  have hmin : 0 < A * Z := mul_pos hA (levelScale_pos hY hP j)
  have hloc : QuantSpec.locationMeasure S < ∞ := by
    rw [QuantSpec.locationMeasure, withDensity_apply _ hS]
    have hc : ∀ y ∈ S, ENNReal.ofReal y⁻¹ ≤ ENNReal.ofReal (A * Z)⁻¹ :=
      fun y hy => ENNReal.ofReal_le_ofReal (inv_le_inv₀ (hmin.trans_le hy.1) hmin |>.mpr hy.1)
    calc
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal (A * Z)⁻¹ ∂volume :=
        setLIntegral_mono' hS hc
      _ < ∞ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
  have hmass : DownSpec.sampleMeasure R ≠ ∞ := by
    unfold DownSpec.sampleMeasure R
    rw [Measure.prod_prod, Measure.count_apply_finset]
    exact (ENNReal.mul_lt_top hloc (ENNReal.natCast_lt_top _)).ne
  have hsupp : ∀ x, x ∉ R → g x = 0 := by
    rintro ⟨y, n⟩ hout
    by_cases hn : 0 < y ∧ n ∈ (window θ y).integers
    · have hnot : y ∉ S := by
        intro hy
        apply hout
        have hm := (mem_integers _ _).mp hn.2
        have hnpos : (0 : ℝ) < (n : ℝ) := hn.1.trans hm.1
        have hu : (n : ℝ) ≤ B * Z + θ * (B * Z) :=
          hm.2.trans (add_le_add hy.2 (mul_le_mul_of_nonneg_left hy.2 hθ.le))
        exact ⟨hy, Finset.mem_Icc.mpr ⟨by exact_mod_cast hnpos.le, Int.le_floor.mpr hu⟩⟩
      simp [g, DownSpec.weightedSample, hn, ha.2.1 _ hnot _ hn.2]
    · simp [g, DownSpec.weightedSample, hn]
  change MemLp g 2 DownSpec.sampleMeasure
  rw [show g = R.indicator g by funext x; by_cases hx : x ∈ R <;> simp [hx, hsupp]]
  apply (memLp_indicator_iff_restrict hR.nullMeasurableSet).mpr
  let : IsFiniteMeasure (DownSpec.sampleMeasure.restrict R) := isFiniteMeasure_restrict.mpr hmass
  let C : ℝ := ∑ n ∈ T, |W n|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun n _ => abs_nonneg (W n))
  apply MemLp.of_bound (measurable_weightedSample θ W a ha.1).aestronglyMeasurable
    (Real.sqrt (C / (θ * (A * Z))))
  filter_upwards [ae_restrict_mem hR] with x hx
  rcases x with ⟨y, n⟩
  by_cases hn : 0 < y ∧ n ∈ (window θ y).integers
  · have hWn : W n ≤ C := (le_abs_self _).trans
      (Finset.single_le_sum (fun m _ => abs_nonneg (W m)) hx.2)
    have hdiv : W n / (θ * y) ≤ C / (θ * (A * Z)) :=
      (div_le_div_of_nonneg_right hWn (mul_pos hθ hn.1).le).trans
        (div_le_div_of_nonneg_left hC (mul_pos hθ hmin)
          (mul_le_mul_of_nonneg_left hx.1.1 hθ.le))
    have hunit := Atoms.closedAtomHullUnitBound basis F (window θ y) hF
      (sampleOn (window θ y) (a y)) (ha.2.2 y hn.1) ⟨n, hn.2⟩
    change ‖a y n‖ ≤ 1 at hunit
    simp only [DownSpec.weightedSample, ite_eq_left hn, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hunit).trans (Real.sqrt_le_sqrt hdiv)
  · simp [DownSpec.weightedSample, hn]

theorem iterateDown : DownSpec.iterateDownStatement := by
  intro primes ν α m
  induction m with
  | zero =>
    intro a y n
    simp [DownSpec.independentDown, weightedAverage]
  | succ m ih =>
    intro a y n
    rw [Function.iterate_succ_apply']
    change (down primes ν α (((down primes ν α : Representative → Representative)^[m]) a)) y n = _
    simp only [down, DownSpec.down, LinearMap.coe_mk, AddHom.coe_mk, weightedAverage,
      DownSpec.independentDown] at *
    simp_rw [ih]
    have hs : (Fintype.piFinset fun _ : Fin (m + 1) => primes) =
        (primes ×ˢ Fintype.piFinset (fun _ : Fin m => primes)).map
          (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).toEmbedding := by
      have hm := Finset.filter_piFinset_eq_map_consEquiv
        (fun _ : Fin (m + 1) => primes) (fun _ => True)
      have ht : Fin.tail (fun _ : Fin (m + 1) => primes) = (fun _ : Fin m => primes) := rfl
      rw [ht] at hm
      simpa only [Finset.filter_true_of_mem (fun _ _ => trivial)] using hm
    rw [hs, Finset.sum_map, Finset.sum_product]
    simp only [Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro ps hps
    simp only [Equiv.coe_toEmbedding, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Nat.cast_mul]
    push_cast
    simp only [mul_assoc, mul_left_comm, mul_comm]

end
end LocalUniformity.Down
