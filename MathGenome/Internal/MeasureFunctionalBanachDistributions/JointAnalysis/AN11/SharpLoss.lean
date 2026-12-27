import Mathlib.Analysis.Calculus.BumpFunction.Normed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SharpLoss
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PowerModel
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

noncomputable section
open MeasureTheory FourierTransform Filter
open scoped ENNReal Topology RealInnerProductSpace
open P102.Specs.U3 (Euclidean Test WeakTempered)
namespace JointAnalysis.AN11.SharpLoss
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.SharpLoss

variable {d : ℕ} {p q : ℝ≥0∞}

private lemma count_le (hq : 1 ≤ q) (u : ℕ → ℝ≥0∞) (S : Finset ℕ)
    (hz : ∀ k ∉ S, u k = 0) : eLpNorm u q Measure.count ≤ ∑ k ∈ S, u k := by
  let v := fun k => ({k} : Set ℕ).indicator (fun _ => u k)
  have he : u = ∑ k ∈ S, v k := by
    ext i
    by_cases hi : i ∈ S
    · simp [Finset.sum_apply, v, hi]
    · simp [Finset.sum_apply, v, hi, hz i hi]
  refine le_trans (congrArg (fun f => eLpNorm f q Measure.count) he).le ?_
  refine (eLpNorm_sum_le hq).trans (Finset.sum_le_sum fun k _ => ?_)
  unfold v
  rw [eLpNorm_indicator_const' (measurableSet_singleton _).nullMeasurableSet
    (by simp) (one_pos.trans_le hq).ne']
  simp

private lemma count_meas {u : ℕ → Euclidean d → ℝ≥0∞} (hu : ∀ i, Measurable (u i))
    (hq : q ≠ 0) : Measurable fun x => eLpNorm (fun i => u i x) q Measure.count := by
  have hm (x) : AEStronglyMeasurable (fun i => u i x) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  by_cases ht : q = ∞
  · subst q
    simp only [eLpNorm_exponent_top (hm _), eLpNormEssSup_count, enorm_eq_self]
    exact .iSup hu
  simp only [eLpNorm_eq_eLpNorm' hq ht (hm _), eLpNorm', lintegral_count, enorm_eq_self]
  exact (Measurable.tsum fun i => (hu i).pow_const _).pow_const _

lemma mixed_upper (hp : 1 ≤ p) (hq : 1 ≤ q) (w : Euclidean d → ℝ) (s : ℝ)
    (g : ℕ → Euclidean d → ℂ) (hg : ∀ k, Measurable (g k)) (S : Finset ℕ)
    (hz : ∀ k ∉ S, g k = 0) :
    bSize w s p q g ≤ ∑ k ∈ S, factor s k * eLpNorm (g k) p (spatial w p) ∧
    fSize w s p q g ≤ ∑ k ∈ S, factor s k * eLpNorm (g k) p (spatial w p) := by
  constructor
  · exact count_le hq _ S fun k hk => by simp [hz k hk]
  let u := fun k x => factor s k * ‖g k x‖ₑ
  have hm (k) : Measurable (u k) := measurable_const.mul (hg k).enorm
  refine le_trans (b := eLpNorm (∑ k ∈ S, u k) p (spatial w p))
    (eLpNorm_mono_enorm (count_meas hm (one_pos.trans_le hq).ne').aestronglyMeasurable ?_) ?_
  · intro x
    simp only [enorm_eq_self, Finset.sum_apply]
    exact count_le hq _ S fun k hk => by simp [hz k hk]
  · refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun k _ => ?_)
    unfold u
    rw [eLpNorm_const_mul_ennreal (hg k).enorm.aestronglyMeasurable,
      eLpNorm_enorm _ (hg k).aestronglyMeasurable]


lemma map_dilation (a : Axis d) {t : ℝ} (ht : 0 < t) :
    Measure.map (dilation a t) volume = ENNReal.ofReal (t ^ (-Q a)) • volume := by
  have hd := Diagonal.determinant a ht
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (hd.trans_ne (Real.rpow_pos_of_pos ht _).ne'), hd, Real.rpow_neg ht.le,
    abs_of_pos (by positivity)]

lemma map_weighted (a : Axis d) {w : Euclidean d → ℝ} (hw : Measurable w)
    {t β : ℝ} (ht : 0 < t) (hs : ∀ x, w (dilation a t x) = t ^ β * w x) :
    Measure.map (dilation a t) (weighted w) =
      ENNReal.ofReal (t ^ (-(Q a + β))) • weighted w := by
  have hm := (dilation a t).continuous_of_finiteDimensional.measurable
  have hw' := hw.ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  unfold weighted
  rw [lintegral_map hf hm, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hw' (g := fun x => f (dilation a t x)) (hf.comp hm),
    lintegral_withDensity_eq_lintegral_mul _ hw' hf]
  have he := lintegral_map (μ := volume) (hw'.mul hf) hm
  rw [map_dilation a ht, lintegral_smul_measure] at he
  rw [show -(Q a + β) = -β + -Q a by ring, Real.rpow_add ht,
    ENNReal.ofReal_mul (by positivity), smul_eq_mul, mul_assoc, ← smul_eq_mul (ENNReal.ofReal (t ^ (-Q a))), he]
  simp only [Pi.mul_apply]
  rw [
    ← lintegral_const_mul _ (f := fun x => ENNReal.ofReal (w (dilation a t x)) * f (dilation a t x)) ((hw'.mul hf).comp hm)]
  apply lintegral_congr
  intro x
  simp only [hs, ENNReal.ofReal_mul (Real.rpow_pos_of_pos ht β).le,
    ← mul_assoc,  ]
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos ht (-β)).le,
    Real.rpow_neg ht.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht β).ne',
    ENNReal.ofReal_one, one_mul]

lemma scaled_norm (a : Axis d) {w : Euclidean d → ℝ} (hw : Measurable w)
    {β : ℝ} (hs : ∀ t : ℝ, 0 < t → ∀ x, w (dilation a t x) = t ^ β * w x)
    (g : Euclidean d → ℂ) (hg : Measurable g) (j : ℕ) (s : ℝ) (k : ℕ) :
    factor s (j+k) * eLpNorm (g ∘ dilation a (2^j)) p (spatial w p) =
      factor (s - (Q a + β) / p.toReal) j * (factor s k * eLpNorm g p (spatial w p)) := by
  have ht : 0 < (2 : ℝ)^j := by positivity
  rw [← eLpNorm_map_measure hg.aestronglyMeasurable
    (dilation a (2^j)).continuous_of_finiteDimensional.measurable.aemeasurable]
  unfold spatial factor
  split
  · subst p
    rw [map_dilation a ht, eLpNorm_smul_measure_of_ne_zero (by positivity)]
    simp only [one_div, ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_smul,
      ENNReal.toReal_top, div_zero, sub_zero, Nat.cast_add, add_mul, Real.rpow_add (by norm_num : (0:ℝ)<2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ) ^ ((j:ℝ)*s)), mul_assoc]
  · rw [map_weighted a hw ht (hs _ ht), eLpNorm_smul_measure_of_ne_zero (by positivity),
      smul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
      ENNReal.toReal_div, ENNReal.toReal_one, ← Real.rpow_mul ht.le, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← mul_assoc, ← mul_assoc _ _ (eLpNorm g p (weighted w)), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    push_cast
    congr 3
    ring


def dilEquiv (a : Axis d) {t : ℝ} (ht : 0 < t) : Euclidean d ≃L[ℝ] Euclidean d :=
  LinearEquiv.toContinuousLinearEquiv
    { dilation a t with
      invFun := dilation a t⁻¹
      left_inv := by
        intro x; ext i
        change (t⁻¹) ^ a i * (t ^ a i * x i) = x i
        rw [Real.inv_rpow ht.le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne']
      right_inv := by
        intro x; ext i
        change t ^ a i * ((t⁻¹) ^ a i * x i) = x i
        rw [Real.inv_rpow ht.le, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne'] }

def stretch (a : Axis d) (j : ℕ) (f : Test d) : Test d :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilEquiv a (t := 2^j) (by positivity)) f

lemma stretch_apply (a : Axis d) (j : ℕ) (f : Test d) (x) :
    stretch a j f x = f (dilation a (2^j) x) := rfl

lemma inner_dil (a : Axis d) (t : ℝ) (x y) :
    ⟪dilation a t x, y⟫ = ⟪x, dilation a t y⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change t ^ a i * x i * y i = x i * (t ^ a i * y i)
  ring

lemma integral_dil (a : Axis d) {t : ℝ} (ht : 0 < t) (g : Euclidean d → ℂ) :
    (∫ x, g (dilation a t x)) = (t ^ (-Q a)) • ∫ x, g x := by
  have hm : MeasurableEmbedding (dilation a t) :=
    (dilEquiv a ht).toHomeomorph.measurableEmbedding
  rw [← hm.integral_map g, map_dilation a ht, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

lemma fourier_stretch (a : Axis d) (j : ℕ) (f : Test d) (ξ) :
    (𝓕 (stretch a j f)) (dilation a (2^j) ξ) =
      ((2:ℝ)^j) ^ (-Q a) • (𝓕 f) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← integral_dil a (by positivity : 0 < (2:ℝ)^j)]
  simp only [inner_dil, stretch_apply]

def piece (m : Symbol d) (f : Test d) : Test d :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m.val (𝓕 f))

lemma block_eq (φ : ℕ → Symbol d) (k : ℕ) (f : Test d) :
    blockFun φ (f : WeakTempered d) k = ⇑(piece (φ k) f) := by
  funext x
  unfold blockFun piece
  change (𝓕 (f : WeakTempered d)) _ = _
  rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq, SchwartzMap.coe_apply,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  have hm : (φ k).val.HasTemperateGrowth :=
    ((φ k).property.2.toSchwartzMap (φ k).property.1).hasTemperateGrowth
  rw [SchwartzMap.smulLeftCLM_apply hm, Circle.smul_def, Real.fourierChar_apply]
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) *
    (φ k).val ξ * (𝓕 f) ξ = _ * ((φ k).val ξ * (𝓕 f) ξ)
  rw [real_inner_comm ξ x]
  push_cast
  ring_nf

lemma piece_fourier (m : Symbol d) (f : Test d) (ξ) :
    (𝓕 (piece m f)) ξ = m.val ξ * (𝓕 f) ξ := by
  have hm : m.val.HasTemperateGrowth :=
    (m.property.2.toSchwartzMap m.property.1).hasTemperateGrowth
  rw [piece, fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply hm]
  rfl

lemma dil_mul (a : Axis d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ξ) :
    dilation a s (dilation a t ξ) = dilation a (s*t) ξ := by
  ext i
  change s ^ a i * (t ^ a i * ξ i) = (s*t) ^ a i * ξ i
  rw [Real.mul_rpow hs.le ht.le, mul_assoc]

lemma dil_zero (a : Axis d) (ξ) : dilation a 1 ξ = ξ := by
  ext i
  change (1 : ℝ) ^ a i * ξ i = ξ i
  simp

variable {a : Axis d} {φ : ℕ → Symbol d}

lemma symbol_form (hφ : Admissible a φ) (k : ℕ) (ξ) :
    (φ (k+1)).val ξ = (φ 1).val (dilation a ((2^k)⁻¹) ξ) := by
  rcases hφ with ⟨χ, _, rfl⟩ | ⟨m, _, hm, _⟩
  · change χ.val (dilation a ((2^(k+1))⁻¹) ξ) - χ.val (dilation a ((2^k)⁻¹) ξ) =
      χ.val (dilation a ((2^1)⁻¹) _) - χ.val (dilation a ((2^0)⁻¹) _)
    rw [dil_mul a (by positivity) (by positivity), pow_succ, mul_inv_rev,
      pow_one, pow_zero, inv_one, dil_zero]
  · rw [hm k, hm 0]
    change m.val (dilation a ((2^(k+1))⁻¹) ξ) =
      m.val (dilation a ((2^1)⁻¹) (dilation a ((2^k)⁻¹) ξ))
    rw [dil_mul a (by positivity) (by positivity), pow_succ, mul_inv_rev, pow_one]

lemma symbol_zero (hφ : Admissible a φ) : ∀ᶠ ξ in 𝓝 0, (φ 1).val ξ = 0 := by
  have h (k : ℕ) : Tendsto (dilation a ((2^k)⁻¹)) (𝓝 0) (𝓝 0) :=
    (dilation a ((2^k)⁻¹)).continuous_of_finiteDimensional.tendsto' _ _ (map_zero _)
  rcases hφ with ⟨χ, hχ, rfl⟩ | ⟨m, hm, he, _⟩
  · filter_upwards [(h 1).eventually hχ, (h 0).eventually hχ] with ξ h1 h0
    exact sub_eq_zero.mpr (h1.trans h0.symm)
  · rw [he 0]
    exact (h 1).eventually hm

lemma bands_finite (ha : Valid a) (hφ : Admissible a φ) (f : Test d)
    (hc : HasCompactSupport (fun ξ => (𝓕 f) ξ)) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ ξ, (φ (k+1)).val ξ * (𝓕 f) ξ = 0 := by
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp (symbol_zero hφ)
  let D := fun z : ℝ × Euclidean d => dilation a z.1 z.2
  have hd : Continuous D := by
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    exact ((Real.continuous_rpow_const (zero_le_one.trans (ha i))).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hsub : ({0} : Set ℝ) ×ˢ tsupport (fun ξ => (𝓕 f) ξ) ⊆ D ⁻¹' U := by
    rintro ⟨t,ξ⟩ ⟨ht,_⟩
    change t = 0 at ht
    have he : D (t,ξ) = 0 := by
      ext i
      change t ^ a i * ξ i = 0
      rw [ht, Real.zero_rpow (zero_lt_one.trans_le (ha i)).ne', zero_mul]
    change D (t,ξ) ∈ U
    rwa [he]
  obtain ⟨V,W,hV,_,hv,hw,hvw⟩ :=
    generalized_tube_lemma isCompact_singleton hc.isCompact (ho.preimage hd) hsub
  have hl : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually (hV.mem_nhds (hv rfl)))
  refine ⟨N, fun k hk ξ => ?_⟩
  by_cases hz : (𝓕 f) ξ = 0
  · rw [hz, mul_zero]
  rw [symbol_form hφ, show (φ 1).val (dilation a ((2^k)⁻¹) ξ) = 0 from
    hU (hvw (show (((2:ℝ)^k)⁻¹,ξ) ∈ V ×ˢ W from
      ⟨hN k hk, hw (subset_tsupport _ hz)⟩)), zero_mul]


def High (a : Axis d) (φ : ℕ → Symbol d) (f : Test d) : Prop :=
  ∀ ξ, (𝓕 f) ξ ≠ 0 → ∀ j : ℕ, ∀ i ≤ 1, (φ i).val (dilation a (2^j) ξ) = 0

lemma shift_symbol (hφ : Admissible a φ) (j k : ℕ) (ξ) :
    (φ (j+(k+1))).val (dilation a (2^j) ξ) = (φ (k+1)).val ξ := by
  rw [← Nat.add_assoc, symbol_form hφ, symbol_form hφ k,
    dil_mul a (by positivity) (by positivity), pow_add, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

lemma piece_shift (hφ : Admissible a φ) {f : Test d} (hh : High a φ f) (j k : ℕ) :
    piece (φ (j+k)) (stretch a j f) = stretch a j (piece (φ k) f) := by
  apply (fourierEquiv ℂ (Test d)).injective
  change 𝓕 (_ : Test d) = 𝓕 (_ : Test d)
  ext y : 1
  obtain ⟨ξ,rfl⟩ := (dilEquiv a (t := 2^j) (by positivity)).surjective y
  change (𝓕 (_ : Test d)) (dilation a (2^j) ξ) = (𝓕 (_ : Test d)) (dilation a (2^j) ξ)
  rw [piece_fourier, fourier_stretch, fourier_stretch, piece_fourier, mul_smul_comm]
  cases k with
  | succ k => rw [shift_symbol hφ]
  | zero =>
    by_cases h : (𝓕 f) ξ = 0
    · simp [h]
    have hz := hh ξ h 0 0 (by decide)
    rw [pow_zero, dil_zero] at hz
    rw [hz, Nat.add_zero]
    cases j with
    | zero => rw [hh ξ h 0 0 (by decide)]
    | succ j =>
      rw [pow_add, ← dil_mul a (by positivity) (by positivity), shift_symbol hφ j 0,
        hh ξ h 1 1 le_rfl]

lemma piece_vanish {m : Symbol d} {f : Test d}
    (hz : ∀ ξ, m.val ξ * (𝓕 f) ξ = 0) : piece m f = 0 := by
  apply (fourierEquiv ℂ (Test d)).injective
  rw [map_zero]
  change 𝓕 (_ : Test d) = (0 : Test d)
  ext ξ : 1
  rw [piece_fourier, hz]
  rfl

lemma piece_low (hφ : Admissible a φ) {f : Test d} (hh : High a φ f)
    (j k : ℕ) (hk : k ≤ j) : piece (φ k) (stretch a j f) = 0 := by
  apply piece_vanish
  intro y
  obtain ⟨ξ,rfl⟩ := (dilEquiv a (t := 2^j) (by positivity)).surjective y
  change (φ k).val (dilation a (2^j) ξ) * (𝓕 (stretch a j f)) (dilation a (2^j) ξ) = 0
  rw [fourier_stretch]
  by_cases h : (𝓕 f) ξ = 0
  · simp [h]
  suffices (φ k).val (dilation a (2^j) ξ) = 0 by rw [this, zero_mul]
  cases k with
  | zero => exact hh ξ h j 0 (by decide)
  | succ k =>
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
    rw [hr, pow_add, ← dil_mul a (by positivity) (by positivity), shift_symbol hφ k 0]
    exact hh ξ h r 1 le_rfl


lemma upper (ha : Valid a) (hφ : Admissible a φ) {f : Test d} (hh : High a φ f)
    (hc : HasCompactSupport (fun ξ => (𝓕 f) ξ)) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s : ℝ) {w : Euclidean d → ℝ} (hw : Measurable w)
    {β : ℝ} (hs : ∀ t : ℝ, 0 < t → ∀ x, w (dilation a t x) = t ^ β * w x)
    [ht : (weighted w).HasTemperateGrowth] :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      let u := blockFun φ (stretch a j f : WeakTempered d)
      let U := ENNReal.ofReal C * factor (s - (Q a + β) / p.toReal) j
      bSize w s p q u ≤ U ∧ fSize w s p q u ≤ U := by
  obtain ⟨N,hN⟩ := bands_finite ha hφ f hc
  let S := Finset.range (N+1)
  let B := ∑ k ∈ S, factor s k * eLpNorm (piece (φ k) f) p (spatial w p)
  have hB : B < ∞ := by
    refine ENNReal.sum_lt_top.mpr fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    unfold spatial
    split <;> exact ((piece (φ k) f).memLp p _)
  refine ⟨B.toReal + 1, by positivity, fun j => ?_⟩
  let u := blockFun φ (stretch a j f : WeakTempered d)
  let T := S.image (j + ·)
  have hm (k) : Measurable (u k) := by
    unfold u
    rw [block_eq]
    exact (piece _ _).continuous.measurable
  have hz (k) (hk : k ∉ T) : u k = 0 := by
    unfold u
    rw [block_eq]
    rcases le_total k j with h|h
    · rw [piece_low hφ hh _ _ h]; rfl
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    have hl : l ∉ S := fun h => hk (Finset.mem_image_of_mem _ h)
    simp only [S, Finset.mem_range, not_lt] at hl
    cases l with
    | zero => omega
    | succ l =>
      rw [piece_shift hφ hh, piece_vanish (hN l (by omega))]
      unfold stretch
      rw [map_zero]
      rfl
  obtain ⟨hb,hf⟩ := mixed_upper hp hq w s u hm T hz
  suffices ∑ k ∈ T, factor s k * eLpNorm (u k) p (spatial w p) ≤
      ENNReal.ofReal (B.toReal + 1) * factor (s - (Q a + β) / p.toReal) j from
    ⟨hb.trans this, hf.trans this⟩
  unfold T
  rw [Finset.sum_image (fun i _ k _ h => Nat.add_left_cancel h), mul_comm (ENNReal.ofReal _)]
  refine le_trans (b := factor (s - (Q a + β) / p.toReal) j * B) ?_ ?_
  · unfold B
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    unfold u
    rw [block_eq, piece_shift hφ hh]
    exact (scaled_norm (p := p) a hw hs _ (piece (φ k) f).continuous.measurable j s k).le
  · exact mul_le_mul_right (by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hB.ne]
      exact le_self_add) _

lemma lower (ha : Valid a) (hφ : Admissible a φ) {f : Test d} (hh : High a φ f)
    (hne : f ≠ 0) (hp : 1 ≤ p) (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (r : ℝ≥0∞), 1 ≤ r →
      ENNReal.ofReal c * factor (s - Q a / p.toReal) j ≤
        bSize 1 s p r (blockFun φ (stretch a j f : WeakTempered d)) := by
  have ex : ∃ ξ, (𝓕 f) ξ ≠ 0 := by
    by_contra! he
    apply hne
    apply (fourierEquiv ℂ (Test d)).injective
    rw [map_zero]
    exact SchwartzMap.ext he
  obtain ⟨ξ,hξ⟩ := ex
  have ex' : ∃ k, (φ k).val ξ ≠ 0 := by
    by_contra! he
    have hu := Diagonal.partition ha hφ ξ
    simp only [he] at hu
    exact one_ne_zero (hu.unique hasSum_zero)
  obtain ⟨k,hk⟩ := ex'
  let g := piece (φ k) f
  have hn : eLpNorm g p volume ≠ 0 := by
    intro h
    have he := Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff (one_pos.trans_le hp).ne').mp h)
      g.continuous continuous_zero
    have hg : piece (φ k) f = 0 := SchwartzMap.ext (congrFun he)
    have hne' : (𝓕 (piece (φ k) f)) ξ ≠ 0 := by
      rw [piece_fourier]
      exact mul_ne_zero hk hξ
    exact hne' (by simp [hg])
  have hw : spatial (1 : Euclidean d → ℝ) p = volume := by
    simp [spatial, weighted]
  let B := factor s k * eLpNorm g p volume
  have hb : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (g.memLp p volume)
  refine ⟨B.toReal, ENNReal.toReal_pos (mul_ne_zero (by unfold factor; positivity) hn) hb.ne,
    fun j r hr => ?_⟩
  unfold bSize
  refine le_trans ?_ (enorm_le_eLpNorm_count _ (j+k) (one_pos.trans_le hr).ne')
  rw [enorm_eq_self, block_eq, piece_shift hφ hh, ENNReal.ofReal_toReal hb.ne, mul_comm B]
  have he := scaled_norm (p := p) a (w := 1) measurable_const (β := 0)
    (by intros; simp) _ g.continuous.measurable j s k
  rw [add_zero, hw] at he
  rw [hw]
  exact he.ge


variable {n : ℕ}

def splitE (n : ℕ) : Euclidean (n+1) ≃ᵐ ℝ × Euclidean n :=
  ((MeasurableEquiv.toLp 2 _).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 _))

lemma split_mp (n : ℕ) : MeasurePreserving (splitE n) volume volume :=
  ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    (PiLp.volume_preserving_toLp (Fin n))).comp
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).comp
      (PiLp.volume_preserving_toLp (Fin (n+1))).symm)

lemma split_eq (x : Euclidean (n+1)) : splitE n x = (vertical x, tangential x) := by
  refine Prod.ext rfl ?_
  ext i
  change x ((Fin.last n).succAbove i) = x i.castSucc
  rw [Fin.succAbove_last_apply]

lemma norm_split (x : Euclidean (n+1)) :
    ‖x‖ ^ 2 = ‖tangential x‖ ^ 2 + ‖vertical x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  rfl

lemma line_integrable {γ : ℝ} (hγ : -1 < γ) :
    ∃ k : ℕ, Integrable (fun t : ℝ => |t| ^ γ * (1 + ‖t‖) ^ (-(k:ℝ))) volume := by
  obtain ⟨k,hk⟩ := exists_nat_gt (γ + 1)
  let f := fun t : ℝ => |t| ^ γ * (1 + ‖t‖) ^ (-(k:ℝ))
  have hm : Measurable f := by unfold f; fun_prop
  have hi : IntegrableOn f (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    apply IntegrableOn.union
    · have h : IntegrableOn (fun x : ℝ => x ^ γ) (Set.Ioc 0 1) volume :=
        (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
          ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hγ)
      apply Integrable.mono' h hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : 0 < t := ht.1
      change ‖f t‖ ≤ t ^ γ
      unfold f
      rw [Real.norm_of_nonneg (by positivity), abs_of_pos ht']
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by simp))
    · have h := integrableOn_Ioi_rpow_of_lt (show γ + -(k:ℝ) < -1 by linarith) zero_lt_one
      apply Integrable.mono' h hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := zero_lt_one.trans ht
      change ‖f t‖ ≤ t ^ (γ + -(k:ℝ))
      unfold f
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos ht',
        Real.rpow_add ht']
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht' (by linarith) (by simp)) (by positivity)
  have h := hi.integrable_indicator measurableSet_Ioi
  refine ⟨k,(h.add h.comp_neg).congr ?_⟩
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
  rcases ht.lt_or_gt with ht|ht
  · simp [Set.indicator, ht, ht.not_gt, f]
  · simp [Set.indicator, ht, ht.not_gt, f]


lemma weight_meas (γ : ℝ) : Measurable (weight (n := n) γ) := by
  unfold weight linePower vertical
  fun_prop

lemma power_growth {γ : ℝ} (hγ : -1 < γ) :
    (weighted (weight (n := n) γ)).HasTemperateGrowth := by
  obtain ⟨k,hk⟩ := line_integrable hγ
  let l := (volume : Measure (Euclidean n)).integrablePower
  have h := hk.mul_prod (Measure.integrable_pow_neg_integrablePower
    (volume : Measure (Euclidean n)))
  have hi := ((split_mp n).integrable_comp_emb (splitE n).measurableEmbedding).mpr h
  refine ⟨k+l, ?_⟩
  rw [weighted, integrable_withDensity_iff_integrable_smul' (weight_meas γ).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hi.mono' (by exact ((weight_meas γ).ennreal_ofReal.ennreal_toReal.smul
    (by fun_prop : Measurable fun x : Euclidean (n+1) => (1+‖x‖) ^ (-((k+l:ℕ):ℝ)))).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Function.comp_apply, split_eq]
  change ‖(ENNReal.ofReal (|vertical x| ^ γ)).toReal •
    ((1 + ‖x‖) ^ (-((k+l:ℕ):ℝ)))‖ ≤
    |vertical x| ^ γ * (1 + ‖vertical x‖) ^ (-(k:ℝ)) *
      (1 + ‖tangential x‖) ^ (-(l:ℝ))
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.norm_of_nonneg (by positivity),
    Nat.cast_add, neg_add, Real.rpow_add (by positivity), ← mul_assoc]
  have hv : ‖vertical x‖ ≤ ‖x‖ := by nlinarith [norm_split x, norm_nonneg x, sq_nonneg ‖tangential x‖]
  have hy : ‖tangential x‖ ≤ ‖x‖ := by nlinarith [norm_split x, norm_nonneg x, sq_nonneg ‖vertical x‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)) (by positivity))
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp))
    (by positivity) (by positivity)

lemma weight_scale (a : Axis (n+1)) (γ : ℝ) (t : ℝ) (ht : 0 < t) (x) :
    weight γ (dilation a t x) = t ^ (γ * a (Fin.last n)) * weight γ x := by
  change |t ^ a (Fin.last n) * vertical x| ^ γ = _ * |vertical x| ^ γ
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
    Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul ht.le, mul_comm γ]


def splitL (n : ℕ) : Euclidean (n+1) ≃L[ℝ] ℝ × Euclidean n :=
  LinearEquiv.toContinuousLinearEquiv
    { (splitE n).toEquiv with
      map_add' := by
        intro x y
        change splitE n (x+y) = splitE n x + splitE n y
        rw [split_eq, split_eq, split_eq]
        rfl
      map_smul' := by
        intro r x
        change splitE n (r • x) = r • splitE n x
        rw [split_eq, split_eq]
        rfl }

lemma inner_split (x y : Euclidean (n+1)) :
    ⟪x,y⟫ = ⟪vertical x,vertical y⟫ + ⟪tangential x,tangential y⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply, add_comm]
  rfl

lemma tensor_freq (B : Test n) (b : SchwartzMap ℝ ℂ)
    (hc : HasCompactSupport (fun ξ => B ξ)) (hb : HasCompactSupport (fun t => b t)) :
    ∃ H : Test (n+1), HasCompactSupport (fun ξ => H ξ) ∧
      (∀ ξ, H ξ = b (vertical ξ) * B (tangential ξ)) ∧
      ∀ x, (𝓕⁻ H) x = (𝓕⁻ B) (tangential x) * (𝓕⁻ b) (vertical x) := by
  let G := fun z : ℝ × Euclidean n => b z.1 * B z.2
  have hg : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact (hb.isCompact.prod hc.isCompact)
    intro z hz
    change b z.1 * B z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) G :=
    ((b.smooth ⊤).comp contDiff_fst).mul ((B.smooth ⊤).comp contDiff_snd)
  let H := (hg.comp_homeomorph (splitL n).toHomeomorph).toSchwartzMap
    (hd.comp (splitL n).toContinuousLinearMap.contDiff)
  have he (ξ) : H ξ = b (vertical ξ) * B (tangential ξ) := by
    change G (splitE n ξ) = _
    rw [split_eq]
  refine ⟨H,hg.comp_homeomorph (splitL n).toHomeomorph,he, fun x => ?_⟩
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hp : MeasurePreserving (splitE n) volume (volume.prod volume) := split_mp n
  rw [mul_comm, ← integral_prod_mul, ← hp.integral_comp']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [split_eq, inner_split, AddChar.map_add_eq_mul, he]
  simp only [Circle.smul_def, Circle.coe_mul, smul_eq_mul]
  ring

lemma vertical_profile :
    ∃ b : SchwartzMap ℝ ℂ, HasCompactSupport (fun t => b t) ∧ (𝓕⁻ b) 0 = 1 := by
  let r : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
  have hc : HasCompactSupport (Complex.ofReal ∘ r.normed volume) :=
    r.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  let b := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp r.contDiff_normed)
  refine ⟨b,hc,?_⟩
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp
  change (∫ t, (r.normed volume t : ℂ)) = 1
  rw [integral_complex_ofReal, r.integral_normed, Complex.ofReal_one]


lemma high_cut (φ : ℕ → Symbol d) (i : Fin d) :
    ∃ R : ℝ, 0 < R ∧ ∀ (a : Axis d), Valid a → ∀ ξ : Euclidean d, R < ξ i →
      ∀ j : ℕ, ∀ k ≤ 1, (φ k).val (dilation a (2^j) ξ) = 0 := by
  obtain ⟨r,hr⟩ := ((φ 0).property.2.isCompact.union (φ 1).property.2.isCompact).exists_bound_of_continuousOn
    (PiLp.continuous_apply 2 _ i).continuousOn
  refine ⟨max 1 r, zero_lt_one.trans_le (le_max_left _ _), fun a ha ξ hξ j k hk => ?_⟩
  by_contra hn
  have hy : dilation a (2^j) ξ ∈ tsupport (φ 0).val ∪ tsupport (φ 1).val := by
    interval_cases k
    · exact Or.inl (subset_tsupport _ hn)
    · exact Or.inr (subset_tsupport _ hn)
  have hb := hr _ hy
  change ‖((2:ℝ)^j) ^ a i * ξ i‖ ≤ r at hb
  rw [Real.norm_eq_abs] at hb
  have h1 := (le_max_left 1 r).trans hξ.le
  have he := Real.one_le_rpow (one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n := j))
    (zero_le_one.trans (ha i))
  exact (lt_of_le_of_lt (le_max_right _ _) hξ).not_ge
    ((le_mul_of_one_le_left (zero_le_one.trans h1) he).trans ((le_abs_self _).trans hb))

lemma horizontal_profile (i : Fin n) {R : ℝ} (hR : 0 < R) :
    ∃ B : Test n, B ≠ 0 ∧ HasCompactSupport (fun ξ => B ξ) ∧
      (∀ᶠ ξ in 𝓝 0, B ξ = 0) ∧ ∀ ξ, B ξ ≠ 0 → R < ξ i := by
  let x : Euclidean n := WithLp.toLp 2 (fun _ => R+1)
  have hcont := PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i
  have ho : IsOpen {ξ : Euclidean n | R < ξ i} := isOpen_lt continuous_const hcont
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds
    (show x ∈ {ξ : Euclidean n | R < ξ i} from lt_add_one R))
  let r : ContDiffBump x := ⟨δ/2,δ,by positivity,by linarith⟩
  have hc : HasCompactSupport (Complex.ofReal ∘ r) :=
    r.hasCompactSupport.comp_left Complex.ofReal_zero
  let B := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp r.contDiff)
  have hh (ξ) (h : B ξ ≠ 0) : R < ξ i := by
    apply hs
    change ξ ∈ Metric.ball x r.rOut
    rw [← r.support_eq]
    change (r ξ : ℂ) ≠ 0 at h
    exact fun hz => h (by rw [hz,Complex.ofReal_zero])
  refine ⟨B,?_,hc,?_,hh⟩
  · intro he
    have hz : (r x : ℂ) = 0 := congrArg (fun g : Test n => g x) he
    rw [r.one_of_mem_closedBall (Metric.mem_closedBall_self r.rIn_pos.le), Complex.ofReal_one] at hz
    exact one_ne_zero hz
  · filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds
      (show (0 : Euclidean n) i < R from hR))] with ξ hξ
    exact by_contra fun h => (hh ξ h).not_ge (le_of_lt hξ)


lemma axis_Q (a : Axis (n+1)) : Q (tangentialAxis a) = Q a - a (Fin.last n) := by
  unfold Q
  rw [Fin.sum_univ_castSucc a, add_sub_cancel_right]
  rfl

lemma trace_at_zero (g : Test n) (η : SchwartzMap ℝ ℂ) (hη : η 0 = 1)
    (f : Test (n+1)) (t : ℝ)
    (he : ∀ x, f x = g (tangential x) * η (t * vertical x)) :
    ∀ y, slice f y = g y := by
  intro y
  have hy : tangential (joinPoint y 0) = y := by
    ext i
    simp [tangential, joinPoint]
  have ht : vertical (joinPoint y 0) = 0 := by simp [vertical, joinPoint]
  rw [slice, he, hy, ht, mul_zero, hη, mul_one]

theorem sharpLoss : sharpLossType := by
  intro n a γ s ε p q φ ψ hr _ _ hφ hψ
  obtain ⟨hn,ha,hγ,hp,hq⟩ := hr
  let i : Fin n := ⟨0,hn⟩
  have ha' : Valid (tangentialAxis a) := fun l => ha l.castSucc
  obtain ⟨R,hR,hu⟩ := high_cut φ i.castSucc
  obtain ⟨S,_,hv⟩ := high_cut ψ i
  obtain ⟨B,hB,hc,h0,hs⟩ := horizontal_profile i (hR.trans_le (le_max_left R S))
  obtain ⟨b,hb,hb0⟩ := vertical_profile
  obtain ⟨H,hH,hprod,hphys⟩ := tensor_freq B b hc hb
  let A := 𝓕⁻ B
  let F := 𝓕⁻ H
  let η := 𝓕⁻ b
  have hA : 𝓕 A = B := fourier_fourierInv_eq B
  have hF : 𝓕 F = H := fourier_fourierInv_eq H
  have hη : 𝓕 η = b := fourier_fourierInv_eq b
  have hne : A ≠ 0 := by
    intro h
    apply hB
    rw [← hA, h]
    exact map_zero (fourierEquiv ℂ (Test n))
  have ht : High (tangentialAxis a) ψ A := by
    intro ξ h
    rw [hA] at h
    exact hv _ ha' ξ ((le_max_right R S).trans_lt (hs ξ h))
  have hf : High a φ F := by
    intro ξ h
    rw [hF, hprod] at h
    exact hu _ ha ξ ((le_max_left R S).trans_lt (hs _ (right_ne_zero_of_mul h)))
  let : (weighted (weight (n := n) γ)).HasTemperateGrowth := power_growth hγ
  obtain ⟨C,hC,hup⟩ := upper ha hφ hf (by rw [hF]; exact hH) hp hq s
    (weight_meas γ) (weight_scale a γ)
  obtain ⟨c,hc',hlo⟩ := lower ha' hψ ht hne hp (s - sigma a γ p + ε)
  rw [axis_Q] at hlo
  refine ⟨A,η,fun j => stretch a j F,fun j => stretch (tangentialAxis a) j A,C,c,hne,
    by rw [hA]; exact hc, by rw [hA]; exact h0, hb0, by rw [hη]; exact hb,hC,hc',fun j => ?_⟩
  have he (x) : stretch a j F x = stretch (tangentialAxis a) j A (tangential x) *
      η (((2 : ℝ)^j) ^ a (Fin.last n) * vertical x) := by
    rw [stretch_apply, stretch_apply]
    exact hphys _
  exact ⟨fun _ => rfl,he,trace_at_zero _ η hb0 _ _ he,(hup j).1,
    hlo j q hq,fun _ => ⟨(hup j).2,hlo j p hp⟩⟩

end JointAnalysis.AN11.SharpLoss

