import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Beurling
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section

open MeasureTheory Filter
open scoped ENNReal ContDiff ComplexInnerProductSpace FourierTransform SchwartzMap LineDeriv Topology

namespace YeChenExp.Beurling

open Specs.YeChenExp.Beurling (L2 translate dz dbar symbol_norm symbol_measurable)

abbrev symbol := Specs.YeChenExp.Beurling.symbol
abbrev S := Specs.YeChenExp.Beurling.S

private theorem unit_mul_memLp {q : ℂ → ℂ} (hq : Measurable q)
    (hn : ∀ z, ‖q z‖ = 1) (f : L2) :
    MemLp (fun z => q z * f z) 2 volume :=
  (Lp.memLp f).of_le_mul (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun z => by rw [norm_mul, hn])

private def unitMul (q : ℂ → ℂ) (hq : Measurable q) (hn : ∀ z, ‖q z‖ = 1) :
    L2 →ₗᵢ[ℂ] L2 where
  toFun f := (unit_mul_memLp hq hn f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (unit_mul_memLp hq hn (f + g)),
      MemLp.coeFn_toLp (unit_mul_memLp hq hn f), MemLp.coeFn_toLp (unit_mul_memLp hq hn g),
      Lp.coeFn_add f g,
      Lp.coeFn_add ((unit_mul_memLp hq hn f).toLp _) ((unit_mul_memLp hq hn g).toLp _)]
      with z hfg hf hg ha hb
    rw [hfg, hb, Pi.add_apply, hf, hg, ha, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (unit_mul_memLp hq hn (c • f)),
      MemLp.coeFn_toLp (unit_mul_memLp hq hn f), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((unit_mul_memLp hq hn f).toLp _)] with z hcf hf ha hb
    rw [RingHom.id_apply, hcf, hb, Pi.smul_apply, hf, ha, Pi.smul_apply]
    simp [smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(unit_mul_memLp hq hn f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_norm_ae
      (unit_mul_memLp hq hn f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
      (Eventually.of_forall fun z => by rw [norm_mul, hn, one_mul])]

private theorem unitMul_ae (q : ℂ → ℂ) (hq : Measurable q) (hn : ∀ z, ‖q z‖ = 1)
    (f : L2) : (unitMul q hq hn f : ℂ → ℂ) =ᵐ[volume] fun z => q z * f z :=
  MemLp.coeFn_toLp (unit_mul_memLp hq hn f)

private def symbolMul := unitMul symbol symbol_measurable symbol_norm

/-- The Beurling transform as a complex linear isometry. -/
def operator : L2 →ₗᵢ[ℂ] L2 :=
  let F := Lp.fourierTransformₗᵢ ℂ ℂ
  F.symm.toLinearIsometry.comp (symbolMul.comp F.toLinearIsometry)

@[simp] theorem operator_apply (f : L2) : operator f = S f := rfl

theorem linear_isometry : Specs.YeChenExp.Beurling.linear_isometry_type :=
  ⟨operator, fun _ => rfl⟩

private theorem fourier_S (f : L2) : 𝓕 (S f) = symbolMul (𝓕 f) := by
  change 𝓕 (𝓕⁻ (symbolMul (𝓕 f))) = _
  exact FourierTransform.fourier_fourierInv_eq _

/-- Plancherel identifies the transform with multiplication by its symbol. -/
theorem fourier_S_ae (f : L2) : ((𝓕 (S f) : L2) : ℂ → ℂ) =ᵐ[volume]
    fun ξ => symbol ξ * (𝓕 f) ξ := by
  rw [fourier_S]
  exact unitMul_ae symbol symbol_measurable symbol_norm _

/-- The complex coordinate and its conjugate give the two Wirtinger symbols. -/
theorem symbol_coordinates {ξ : ℂ} (hξ : ξ ≠ 0) :
    symbol ξ = ((ξ.re : ℂ) - Complex.I * (ξ.im : ℂ)) /
      ((ξ.re : ℂ) + Complex.I * (ξ.im : ℂ)) := by
  have hplus : (ξ.re : ℂ) + Complex.I * (ξ.im : ℂ) = ξ := by
    simpa [mul_comm] using Complex.re_add_im ξ
  have hminus : (ξ.re : ℂ) - Complex.I * (ξ.im : ℂ) = star ξ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  simp [Specs.YeChenExp.Beurling.symbol, hξ, hplus, hminus]

private def translation (a : ℂ) : L2 →ₗᵢ[ℂ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume a)

private def phase (a ξ : ℂ) : ℂ :=
  (Real.fourierChar (inner ℝ a ξ) : ℂ)

private theorem phase_measurable (a : ℂ) : Measurable (phase a) :=
  (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner
    continuous_id))).measurable

private theorem phase_norm (a ξ : ℂ) : ‖phase a ξ‖ = 1 := Circle.norm_coe _

private def phaseMul (a : ℂ) := unitMul (phase a) (phase_measurable a) (phase_norm a)

private theorem fourier_translation (a : ℂ) (f : L2) :
    𝓕 (translation a f) = phaseMul a (𝓕 f) := by
  let F := Lp.fourierTransformₗᵢ ℂ ℂ
  apply DenseRange.induction_on (p := fun g : L2 => F (translation a g) = phaseMul a (F g))
    (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq (F.continuous.comp (translation a).continuous)
      ((phaseMul a).continuous.comp F.continuous)
  intro g
  change 𝓕 (translation a (g.toLp 2)) = phaseMul a (𝓕 (g.toLp 2))
  let h := SchwartzMap.compSubConstCLM ℂ (-a) g
  have htr : translation a (g.toLp 2) = h.toLp 2 := by
    apply Lp.ext
    have hmp := measurePreserving_add_right (volume : Measure ℂ) a
    filter_upwards [Lp.coeFn_compMeasurePreserving (g.toLp 2) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2 volume),
      h.coeFn_toLp 2 volume] with z hz hg hh
    change translation a (g.toLp 2) z = (h.toLp 2 volume) z
    change Lp.compMeasurePreserving _ hmp (g.toLp 2) z = (h.toLp 2 volume) z
    rw [hz, hh]
    simpa [h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add] using hg
  rw [htr, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 h).coeFn_toLp 2 volume, (𝓕 g).coeFn_toLp 2 volume,
    unitMul_ae (phase a) (phase_measurable a) (phase_norm a) ((𝓕 g).toLp 2)]
    with ξ hh hg hp
  change ((𝓕 h).toLp 2 volume) ξ = phaseMul a ((𝓕 g).toLp 2) ξ
  unfold phaseMul
  rw [hh, hp, hg]
  have he : (h : ℂ → ℂ) = (g : ℂ → ℂ) ∘ fun z => z + a := by
    funext z
    simp [h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  rw [SchwartzMap.fourier_coe, he, SchwartzMap.fourier_coe]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℂ) (g : ℂ → ℂ) a) ξ

theorem commute_translate : Specs.YeChenExp.Beurling.commute_translate_type := by
  intro a f
  change S (translation a f) = translation a (S f)
  apply (Lp.fourierTransformₗᵢ ℂ ℂ).injective
  change 𝓕 (S (translation a f)) = 𝓕 (translation a (S f))
  rw [fourier_S, fourier_translation, fourier_translation, fourier_S]
  apply Lp.ext
  set g := 𝓕 f
  filter_upwards [unitMul_ae symbol symbol_measurable symbol_norm (phaseMul a g),
    unitMul_ae (phase a) (phase_measurable a) (phase_norm a) g,
    unitMul_ae (phase a) (phase_measurable a) (phase_norm a) (symbolMul g),
    unitMul_ae symbol symbol_measurable symbol_norm g] with ξ h1 h2 h3 h4
  simp only [symbolMul, phaseMul] at *
  rw [h1, h2, h3, h4, mul_left_comm]

private def dzSchwartz (g : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (2 : ℂ)⁻¹ • (∂_{(1 : ℂ)} g - Complex.I • ∂_{Complex.I} g)

private def dbarSchwartz (g : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (2 : ℂ)⁻¹ • (∂_{(1 : ℂ)} g + Complex.I • ∂_{Complex.I} g)

private theorem dzSchwartz_apply (g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dzSchwartz g z = dz g z := by
  simp [dzSchwartz, Specs.YeChenExp.Beurling.dz, Specs.YeChenExp.WeakData.wirtinger,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem dbarSchwartz_apply (g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarSchwartz g z = dbar g z := by
  simp [dbarSchwartz, Specs.YeChenExp.Beurling.dbar, Specs.YeChenExp.WeakData.wirtingerBar,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_add]

private theorem fourier_partial (g : 𝓢(ℂ, ℂ)) (u ξ : ℂ) :
    (𝓕 (∂_{u} g)) ξ = (2 * (Real.pi : ℂ) * Complex.I) * ((inner ℝ ξ u : ℝ) : ℂ) * (𝓕 g) ξ := by
  have ht : (inner ℝ · u).HasTemperateGrowth := ((innerSL ℝ).flip u).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul]
  simp only [smul_eq_mul, mul_assoc]

private theorem fourier_wirtinger (g : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    (𝓕 (dzSchwartz g)) ξ = symbol ξ * (𝓕 (dbarSchwartz g)) ξ := by
  have h₁ : inner ℝ ξ (1 : ℂ) = ξ.re := by simp [Complex.inner]
  have h₂ : inner ℝ ξ Complex.I = ξ.im := by
    simp [Complex.inner, Complex.mul_re]
  simp only [dzSchwartz, dbarSchwartz, FourierTransform.fourier_add, sub_eq_add_neg, FourierTransform.fourier_neg, FourierTransform.fourier_smul,
    smul_apply, neg_apply, add_apply, smul_eq_mul,
    fourier_partial, h₁, h₂]
  by_cases h : ξ = 0
  · simp [h, Specs.YeChenExp.Beurling.symbol]
  have hplus : (ξ.re : ℂ) + Complex.I * (ξ.im : ℂ) = ξ := by
    simpa [mul_comm] using Complex.re_add_im ξ
  have hm : symbol ξ * ((ξ.re : ℂ) + Complex.I * (ξ.im : ℂ)) =
      (ξ.re : ℂ) - Complex.I * (ξ.im : ℂ) := by
    rw [symbol_coordinates h, div_mul_cancel₀ _ (by rwa [hplus])]
  linear_combination -(Real.pi : ℂ) * Complex.I * (𝓕 g) ξ * hm

theorem compact_support : Specs.YeChenExp.Beurling.compact_support_type := by
  intro v hv hs
  let g := hs.toSchwartzMap hv
  have hd : (dzSchwartz g : ℂ → ℂ) = dz v := funext (dzSchwartz_apply g)
  have hb : (dbarSchwartz g : ℂ → ℂ) = dbar v := funext (dbarSchwartz_apply g)
  have hdz := (dzSchwartz g).memLp (p := 2)
  have hdbar := (dbarSchwartz g).memLp (p := 2)
  refine ⟨hd ▸ hdz, hb ▸ hdbar, ?_⟩
  have he₁ : (hd ▸ hdz).toLp (dz v) = (dzSchwartz g).toLp 2 :=
    MemLp.toLp_congr _ _ (Eventually.of_forall fun z => (congrFun hd z).symm)
  have he₂ : (hb ▸ hdbar).toLp (dbar v) = (dbarSchwartz g).toLp 2 :=
    MemLp.toLp_congr _ _ (Eventually.of_forall fun z => (congrFun hb z).symm)
  rw [he₁, he₂]
  change (dzSchwartz g).toLp 2 = S ((dbarSchwartz g).toLp 2)
  apply (Lp.fourierTransformₗᵢ ℂ ℂ).injective
  change 𝓕 ((dzSchwartz g).toLp 2) = 𝓕 (S ((dbarSchwartz g).toLp 2))
  rw [fourier_S, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (dzSchwartz g)).coeFn_toLp 2 volume,
    (𝓕 (dbarSchwartz g)).coeFn_toLp 2 volume,
    unitMul_ae symbol symbol_measurable symbol_norm ((𝓕 (dbarSchwartz g)).toLp 2)]
    with ξ hx hy hm
  change ((𝓕 (dzSchwartz g)).toLp 2 volume) ξ = symbolMul ((𝓕 (dbarSchwartz g)).toLp 2) ξ
  unfold symbolMul
  rw [hx, hm, hy, fourier_wirtinger]

private def bump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

private def cutoff (R : ℝ) (z : ℂ) : ℝ := bump (R⁻¹ • z)

private theorem cutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (cutoff R) :=
  bump.contDiff.comp (contDiff_id.const_smul _)

private theorem cutoff_range (R : ℝ) (z : ℂ) : cutoff R z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bump.nonneg, bump.le_one⟩

private theorem norm_scaled {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖R⁻¹ • z‖ = ‖z‖ / R := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]

private theorem cutoff_near {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ < R) :
    cutoff R =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(continuous_norm.continuousAt.eventually_lt continuousAt_const hz)] with w hw
  exact bump.one_of_mem_closedBall (by
    change dist (R⁻¹ • w) 0 ≤ 1
    rw [dist_zero_right, norm_scaled hR, div_le_iff₀ hR, one_mul]
    exact hw.le)

private theorem cutoff_support {R : ℝ} (hR : 0 < R) :
    tsupport (cutoff R) ⊆ Metric.closedBall 0 (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  change R⁻¹ • z ∈ Function.support (bump : ℂ → ℝ) at hz
  rw [bump.support_eq, Metric.mem_ball, dist_zero_right, norm_scaled hR,
    div_lt_iff₀ hR] at hz
  simpa [bump] using hz.le

private theorem cutoff_fderiv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ z,
    ‖fderiv ℝ (cutoff R) z‖ ≤ M / R := by
  obtain ⟨C, hC⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((bump.contDiff (n := 1)).continuous_fderiv (by simp))
  let M := max C 0
  refine ⟨M, le_max_right _ _, fun R hR z => ?_⟩
  let A : ℂ →L[ℝ] ℂ := R⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have hA : ‖A‖ ≤ R⁻¹ := by
    simp [A, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  change ‖fderiv ℝ (bump ∘ A) z‖ ≤ _
  rw [fderiv_comp z ((bump.contDiff (n := 1)).differentiable (by simp)).differentiableAt
    A.differentiableAt, A.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul ((hC _).trans (le_max_left C 0)) hA (norm_nonneg _) (le_max_right C 0)

private def directionalPair (s : ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((fderiv ℝ v z) 1 + s * (fderiv ℝ v z) Complex.I) / 2

private theorem directionalPair_continuous (s : ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) :
    Continuous (directionalPair s v) := by
  unfold directionalPair
  have hc := hv.continuous_fderiv (by simp)
  fun_prop

private theorem cutoff_product_bound (s : ℂ) (hs : ‖s‖ = 1)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) {R : ℝ} (z : ℂ) :
    ‖directionalPair s (fun w => cutoff R w • v w) z - directionalPair s v z‖ ≤
      ‖directionalPair s v z‖ + ‖fderiv ℝ (cutoff R) z‖ * ‖v z‖ := by
  have hder (u : ℂ) :
      fderiv ℝ (fun w => cutoff R w • v w) z u =
        cutoff R z • (fderiv ℝ v z) u + (fderiv ℝ (cutoff R) z) u • v z := by
    change fderiv ℝ (cutoff R • v) z u = _
    rw [fderiv_smul ((cutoff_smooth R).differentiable (by simp)).differentiableAt
      (hv.differentiable (by simp)).differentiableAt]
    rfl
  let D := fderiv ℝ (cutoff R) z
  have hb (u : ℂ) : ‖D u‖ ≤ ‖D‖ * ‖u‖ := D.le_opNorm u
  have he : directionalPair s (fun w => cutoff R w • v w) z - directionalPair s v z =
      (cutoff R z - 1) • directionalPair s v z +
        (((D 1 : ℝ) : ℂ) + s * ((D Complex.I : ℝ) : ℂ)) / 2 * v z := by
    unfold directionalPair
    rw [hder, hder]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, D]
    ring
  have hr := cutoff_range R z
  have hq : ‖cutoff R z - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2)]
    linarith [hr.1]
  calc
    _ ≤ ‖(cutoff R z - 1) • directionalPair s v z‖ +
        ‖(((D 1 : ℝ) : ℂ) + s * ((D Complex.I : ℝ) : ℂ)) / 2 * v z‖ :=
      he.symm ▸ norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, norm_mul, norm_div]
      have hb₁ : ‖D 1‖ ≤ ‖D‖ := by simpa using hb 1
      have hb₂ : ‖D Complex.I‖ ≤ ‖D‖ := by simpa using hb Complex.I
      have hn : ‖((D 1 : ℝ) : ℂ) + s * ((D Complex.I : ℝ) : ℂ)‖ ≤ 2 * ‖D‖ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, hs, one_mul, Complex.norm_real]
        linarith
      gcongr
      · simpa using mul_le_mul_of_nonneg_right hq (norm_nonneg (directionalPair s v z))
      · rw [Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        simpa [mul_comm] using hn

private theorem cutoff_tendsto (s : ℂ) (hs : ‖s‖ = 1) {v : ℂ → ℂ}
    (hv : ContDiff ℝ ∞ v)
    (hdec : Asymptotics.IsBigO (Bornology.cobounded ℂ) v (fun z => ‖z‖⁻¹))
    (h : MemLp (directionalPair s v) 2 volume) :
    Tendsto (fun n : ℕ =>
      eLpNorm (directionalPair s (fun w => cutoff (n : ℝ) w • v w) - directionalPair s v)
        2 volume) atTop (𝓝 0) := by
  obtain ⟨M, hM, hD⟩ := cutoff_fderiv_bound
  obtain ⟨C, hC, hdec⟩ := hdec.exists_pos
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hdec.bound
  let B : ℂ → ℝ := fun z => 4 * M * C / (1 + ‖z‖ ^ 2)
  have hB (z : ℂ) : 0 ≤ B z := by positivity
  have htail : ∀ᶠ n : ℕ in atTop, ∀ z,
      ‖fderiv ℝ (cutoff (n : ℝ)) z‖ * ‖v z‖ ≤ B z := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max 1 R₀))] with n hn z
    have hn₁ : 1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
    have hn₀ : 0 < (n : ℝ) := by linarith
    by_cases hz : ‖z‖ < (n : ℝ)
    · rw [(cutoff_near hn₀ hz).fderiv_eq (𝕜 := ℝ)]
      simpa using hB z
    by_cases hz' : 2 * (n : ℝ) < ‖z‖
    · have hnot : z ∉ tsupport (cutoff (n : ℝ)) := fun hzmem =>
        hz'.not_ge (by simpa using cutoff_support hn₀ hzmem)
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      simpa using hB z
    have hzn := le_of_not_gt hz
    have hz₁ : 1 ≤ ‖z‖ := hn₁.trans hzn
    have hz₀ : 0 < ‖z‖ := by linarith
    have hvz : ‖v z‖ ≤ C / ‖z‖ := by
      simpa [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), div_eq_mul_inv] using
        hR₀ (x := z) (((le_max_right 1 R₀).trans hn).trans hzn)
    calc
      _ ≤ (M / (n : ℝ)) * (C / ‖z‖) :=
        mul_le_mul (hD _ hn₀ _) hvz (norm_nonneg _) (by positivity)
      _ ≤ (2 * M / ‖z‖) * (C / ‖z‖) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_div_iff₀ hn₀ hz₀]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hz') hM]
      _ ≤ B z := by
        dsimp [B]
        rw [← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hp : 0 ≤ 2 * M * C := by positivity
        nlinarith [mul_le_mul_of_nonneg_right
          (show 1 + ‖z‖ ^ 2 ≤ 2 * (‖z‖ * ‖z‖) by nlinarith) hp]
  have hBsq : Integrable (fun z => (B z) ^ 2) (volume : Measure ℂ) := by
    have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ))
      (r := 4) (by norm_num [Complex.finrank_real_complex])
    convert hi.const_mul ((4 * M * C) ^ 2) using 1
    funext z
    simp only [B, div_pow]
    norm_num [show (-(4 : ℝ) / 2) = -2 by norm_num,
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖ ^ 2), Real.rpow_natCast]
    ring
  have hbound : Integrable (fun z => 2 * ‖directionalPair s v z‖ ^ 2 + 2 * B z ^ 2)
      (volume : Measure ℂ) :=
    (h.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul 2 |>.add (hBsq.const_mul 2)
  let err (n : ℕ) := directionalPair s (fun w => cutoff (n : ℝ) w • v w) - directionalPair s v
  have heC (n : ℕ) : Continuous (err n) :=
    (directionalPair_continuous s ((cutoff_smooth _).smul hv)).sub
      (directionalPair_continuous s hv)
  have he0 (z : ℂ) : ∀ᶠ n : ℕ in atTop, err n z = 0 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (max 0 ‖z‖))] with n hn
    have hc := cutoff_near ((le_max_left 0 ‖z‖).trans_lt hn) ((le_max_right _ _).trans_lt hn)
    have heq : (fun w => cutoff (n : ℝ) w • v w) =ᶠ[𝓝 z] v :=
      hc.mono fun w hw => by simp [hw]
    change directionalPair s (fun w => cutoff (n : ℝ) w • v w) z - directionalPair s v z = 0
    unfold directionalPair
    rw [heq.fderiv_eq (𝕜 := ℝ), sub_self]
  have hdct : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (‖err n z‖ ^ 2)) atTop (𝓝 0) := by
    rw [← lintegral_zero]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun z => ENNReal.ofReal (2 * ‖directionalPair s v z‖ ^ 2 + 2 * B z ^ 2))
      (Eventually.of_forall fun n => by fun_prop) ?_ hbound.lintegral_lt_top.ne ?_
    · filter_upwards [htail] with n hn
      refine Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_
      have hh := (cutoff_product_bound s hs hv (R := (n : ℝ)) z).trans
        (add_le_add_right (hn z) _)
      have hh₁ : ‖err n z‖ ^ 2 ≤ (‖directionalPair s v z‖ + B z) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hh 2
      nlinarith [sq_nonneg (‖directionalPair s v z‖ - B z)]
    · exact Eventually.of_forall fun z =>
        tendsto_const_nhds.congr' ((he0 z).mono fun n hn => by simp [hn])
  have hr := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp hdct
  rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)] at hr
  change Tendsto (fun n => eLpNorm (err n) 2 volume) atTop (𝓝 0)
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  change (∫⁻ z, ENNReal.ofReal (‖err n z‖ ^ 2)) ^ (2 : ℝ)⁻¹ = eLpNorm (err n) 2 volume
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp : (2 : ℝ≥0∞) ≠ ⊤) (heC n).aestronglyMeasurable]
  simp [ENNReal.rpow_ofNat, ofReal_norm]

theorem decay : Specs.YeChenExp.Beurling.decay_type := by
  intro v hv hdec h hbar
  let w (n : ℕ) (z : ℂ) := cutoff (↑(n + 1) : ℝ) z • v z
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := (cutoff_smooth _).smul hv
  have hws (n : ℕ) : HasCompactSupport (w n) := by
    have hsc : HasCompactSupport (cutoff (↑(n + 1) : ℝ)) :=
      (isCompact_closedBall (x := (0 : ℂ)) (r := 2 * (↑(n + 1) : ℝ))).of_isClosed_subset (isClosed_tsupport _)
        (cutoff_support (by positivity))
    exact hsc.smul_right
  choose h₁ h₂ he using fun n => compact_support (w n) (hw n) (hws n)
  have hd : dz = directionalPair (-Complex.I) := by
    funext v z
    simp [Specs.YeChenExp.Beurling.dz, Specs.YeChenExp.WeakData.wirtinger,
      directionalPair, sub_eq_add_neg]
  have hb : dbar = directionalPair Complex.I := rfl
  have ht₁ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => dz (w n)) h₁ (dz v) h).2
    (by simpa [hd, w, Function.comp_def] using (cutoff_tendsto (-Complex.I) (by simp) hv hdec (hd ▸ h)).comp (tendsto_add_atTop_nat 1))
  have ht₂ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => dbar (w n)) h₂ (dbar v) hbar).2
    (by simpa [hb, w, Function.comp_def] using (cutoff_tendsto Complex.I (by simp) hv hdec (hb ▸ hbar)).comp (tendsto_add_atTop_nat 1))
  have ht₃ := operator.continuous.continuousAt.tendsto.comp ht₂
  exact tendsto_nhds_unique ht₁ (ht₃.congr' (Eventually.of_forall fun n => (he n).symm))

end YeChenExp.Beurling
