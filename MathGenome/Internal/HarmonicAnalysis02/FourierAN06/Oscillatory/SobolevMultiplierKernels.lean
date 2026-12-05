import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.SobolevMultiplierKernels
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.SobolevSymbolData
import MathGenome.Internal.FourierSobolev.P102.U3.MihlinDyadicKernels
import Mathlib.Analysis.Real.Pi.Bounds

/-! Fractional Sobolev estimates for localized multiplier kernels. -/

open MeasureTheory Filter FourierTransform
open scoped ContDiff ENNReal NNReal FourierTransform Topology

namespace FourierAN06.Oscillatory.SobolevMultiplierKernels

open AN06.Fourier (l2Fourier)
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "L2" d:arg => Lp (α := Euc d) ℂ 2 volume
open AN06.Multipliers.Mihlin (IsCutoff scale annulus annularSymbol inverseKernel
  gradient dilatedKernel finiteKernel)
open SobolevSymbolData
open ExpandedFA.Sobolev.FourierScale (frequencyWeight weight complexWeight)
open scoped BigOperators

noncomputable section

private def kernelWeight {d : ℕ} (s : ℝ) (x : Euc d) : ℝ := (1 + ‖x‖) ^ s

private theorem kernelWeight_pos {d : ℕ} (s : ℝ) (x : Euc d) :
    0 < kernelWeight s x :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem continuous_kernelWeight {d : ℕ} (s : ℝ) :
    Continuous (kernelWeight (d := d) s) := by
  unfold kernelWeight
  exact (continuous_const.add continuous_norm).rpow_const fun x =>
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne'

private theorem weight_pos {d : ℕ} (s : ℝ) (x : Euc d) : 0 < weight s x := by
  unfold weight frequencyWeight
  positivity

private theorem continuous_weight {d : ℕ} (s : ℝ) :
    Continuous (weight (d := d) s) := by
  unfold weight frequencyWeight
  apply (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const
  intro x
  change (1 + 4 * Real.pi ^ 2 * ‖x‖ ^ 2 : ℝ) ≠ 0 ∨ 0 ≤ s / 2
  exact Or.inl (by positivity)

private theorem kernelWeight_mul_bound {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (x y : Euc d) : kernelWeight s x ≤ kernelWeight s (x-y) * kernelWeight s y := by
  have ht : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  have hb : 1 + ‖x‖ ≤ (1 + ‖x-y‖) * (1 + ‖y‖) := by
    nlinarith only [ht, mul_nonneg (norm_nonneg (x-y)) (norm_nonneg y)]
  unfold kernelWeight
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hb hs

private theorem kernelWeight_le_weight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Euc d) :
    kernelWeight s x ≤ (2 : ℝ) ^ (s/2) * weight s x := by
  have hp : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hb : (1 + ‖x‖) ^ 2 ≤ 2 * frequencyWeight x := by
    unfold frequencyWeight
    nlinarith only [sq_nonneg (‖x‖ - 1), mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ‖x‖)]
  unfold weight kernelWeight
  have h := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ s/2 by positivity)
  rw [Real.mul_rpow (by norm_num) (show 0 ≤ frequencyWeight x by unfold frequencyWeight; positivity),
    ← Real.rpow_natCast_mul (by positivity)] at h
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * (s / 2) = s by ring] using h

private theorem weight_le_kernelWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Euc d) :
    weight s x ≤ (1 + 4 * Real.pi ^ 2) ^ (s/2) * kernelWeight s x := by
  have hx := norm_nonneg x
  have hb : frequencyWeight x ≤ (1 + 4 * Real.pi ^ 2) * (1 + ‖x‖) ^ 2 := by
    unfold frequencyWeight
    have hr : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith only [hx]
    have hr' : 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith only [hx, sq_nonneg ‖x‖]
    nlinarith only [hr', mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4 * Real.pi ^ 2)]
  unfold weight kernelWeight
  have h := Real.rpow_le_rpow (by unfold frequencyWeight; positivity) hb
    (show 0 ≤ s/2 by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity)] at h
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * (s / 2) = s by ring] using h

private theorem l2FourierInv_ae_reflect {d : ℕ} (a : L2 d) :
    ((l2Fourier d).symm a : Euc d → ℂ) =ᵐ[volume] fun x => l2Fourier d a (-x) := by
  let R : L2 d →ₗᵢ[ℂ] L2 d := Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : Euc d → Euc d)
    (Measure.measurePreserving_neg (volume : Measure (Euc d)))
  have he : (l2Fourier d).symm a = R (l2Fourier d a) := by
    refine DenseRange.induction_on (p := fun a => (l2Fourier d).symm a = R (l2Fourier d a))
      (SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) a
      (isClosed_eq (l2Fourier d).symm.continuous (R.continuous.comp (l2Fourier d).continuous)) ?_
    intro f
    change (𝓕⁻ (f.toLp 2) : L2 d) = R (𝓕 (f.toLp 2))
    rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have hr := Lp.coeFn_compMeasurePreserving ((𝓕 f).toLp 2 volume)
      (Measure.measurePreserving_neg volume)
    have hneg := (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving
    have hn := hneg.ae_eq_comp ((𝓕 f).coeFn_toLp 2 volume)
    filter_upwards [(𝓕⁻ f).coeFn_toLp 2 volume, hr, hn] with x hx hRx hFx
    change ((𝓕⁻ f).toLp 2 volume) x = (Lp.compMeasurePreserving Neg.neg
      (Measure.measurePreserving_neg volume) ((𝓕 f).toLp 2 volume)) x
    rw [hx, hRx]
    change (𝓕⁻ f) x = ((𝓕 f).toLp 2 volume) (-x)
    change ((𝓕 f).toLp 2 volume) (-x) = (𝓕 f) (-x) at hFx
    rw [hFx, SchwartzMap.fourierInv_apply_eq]
    rfl
  rw [he]
  exact Lp.coeFn_compMeasurePreserving _ (Measure.measurePreserving_neg _)

private theorem sobolevENorm_eq_inverse {d : ℕ} (s : ℝ) (a : L2 d) :
    sobolevENorm s a =
      eLpNorm (fun x => weight s x • (l2Fourier d).symm a x) 2 volume := by
  have hf : AEStronglyMeasurable (fun x => weight s x • l2Fourier d a x) volume :=
    (continuous_weight s).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  simp only [sobolevENorm, complexWeight, ← Complex.real_smul]
  rw [← eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_neg volume)]
  symm
  apply eLpNorm_congr_ae
  filter_upwards [l2FourierInv_ae_reflect a] with x hx
  rw [hx]
  simp [weight, frequencyWeight, Complex.real_smul]

private theorem weighted_schwartz_integrable {d : ℕ} {s : ℝ}
    (f : SchwartzMap (Euc d) ℂ) :
    Integrable (fun x => kernelWeight s x * ‖f x‖) volume := by
  let n := ⌈s⌉₊
  refine ((((f.integrable_pow_mul volume n).const_mul ((2 : ℝ) ^ n)).add
    (f.integrable.norm.const_mul ((2 : ℝ) ^ n))).mono'
    ((continuous_kernelWeight s).mul f.continuous.norm).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (kernelWeight_pos s x).le (norm_nonneg (f x)))]
  have hw : kernelWeight s x ≤ (2 : ℝ) ^ n * ‖x‖ ^ n + (2 : ℝ) ^ n := by
    unfold kernelWeight
    calc
      _ ≤ (1 + ‖x‖) ^ n := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)
      _ ≤ _ := by
        rcases le_total ‖x‖ 1 with h | h
        · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) n).trans
            (le_add_of_nonneg_left (by positivity))
        · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖)
              (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) n
          rw [mul_pow] at hh
          exact hh.trans (le_add_of_nonneg_right (by positivity))
  simpa only [Pi.add_apply, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hw (norm_nonneg (f x))

/-- Comparison of positive weights survives passage to the extended norm. -/
private theorem weighted_eLpNorm_le {d : ℕ} {w v : Euc d → ℝ} (hw : Continuous w)
    (hw₀ : ∀ x, 0 ≤ w x) (hv₀ : ∀ x, 0 ≤ v x) {C : ℝ≥0}
    (h : ∀ x, w x ≤ C * v x) {f : Euc d → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => w x • f x) 2 volume ≤
      C * eLpNorm (fun x => v x • f x) 2 volume := by
  rw [← show ‖(C : ℝ)‖ₑ = (C : ℝ≥0∞) by simp, ← eLpNorm_const_smul]
  apply eLpNorm_mono_ae (hw.aestronglyMeasurable.smul hf)
  filter_upwards with x
  change ‖w x • f x‖ ≤ ‖(C : ℝ) • (v x • f x)‖
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ x),
    abs_of_nonneg (hv₀ x), abs_of_nonneg C.coe_nonneg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg (f x))

private theorem inverse_mul_eq_convolution {d : ℕ} (b : SchwartzMap (Euc d) ℂ) (a : L2 d) :
    ∃ hp : MemLp (fun ξ => b ξ * a ξ) 2 volume,
      let k := 𝓕⁻ b
      let f := (l2Fourier d).symm a
      let g := (l2Fourier d).symm (hp.toLp _)
      (∀ᵐ x ∂volume, Integrable (fun y => k (x-y) * f y)) ∧
      (g : Euc d → ℂ) =ᵐ[volume] (fun x => ∫ y, k (x-y) * f y) := by
  let B := SchwartzMap.seminorm ℂ 0 0 b
  have hB : ∀ x, ‖b x‖ ≤ B := b.norm_le_seminorm ℂ
  have hb := b.continuous.aestronglyMeasurable (μ := (volume : Measure (Euc d)))
  let M := P102.U3.Mihlin.boundedMultiplication b B hb hB
  let F := l2Fourier d
  let T := F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    M ∘L F.toContinuousLinearEquiv.toContinuousLinearMap
  have hM (a : L2 d) : (M a : Euc d → ℂ) =ᵐ[volume] fun ξ => b ξ * a ξ :=
    P102.U3.Mihlin.boundedMultiplication_apply b B hb hB a
  have hp := (Lp.memLp (M a)).ae_eq (hM a)
  have hMa : hp.toLp _ = M a := Lp.ext (hp.coeFn_toLp.trans (hM a).symm)
  refine ⟨hp, ?_⟩
  have hT (f : L2 d) : ((F (T f)) : Euc d → ℂ) =ᵐ[volume] fun ξ => b ξ * (F f) ξ := by
    change (F (F.symm (M (F f))) : Euc d → ℂ) =ᵐ[volume] _
    rw [F.apply_symm_apply]
    exact hM _
  have hk (ξ : Euc d) : 𝓕 ((𝓕⁻ b : SchwartzMap (Euc d) ℂ) : Euc d → ℂ) ξ = b ξ := by
    rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  have h := P102.U3.Mihlin.convolution_representation_of_multiplier
    (𝓕⁻ b).integrable hk T hT (F.symm a)
  dsimp only
  rw [hMa]
  have he : T (F.symm a) = F.symm (M a) := by
    change F.symm (M (F (F.symm a))) = _
    rw [F.apply_symm_apply]
  rwa [he] at h

private theorem weighted_convolution_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {k : Euc d → ℂ} (hk : Integrable (fun x => kernelWeight s x * ‖k x‖))
    {f g : L2 d} (hf : MemLp (fun x => kernelWeight s x • f x) 2 volume)
    (hex : ∀ᵐ x ∂volume, Integrable (fun y => k (x-y) * f y))
    (hg : (g : Euc d → ℂ) =ᵐ[volume] fun x => ∫ y, k (x-y) * f y) :
    eLpNorm (fun x => kernelWeight s x • g x) 2 volume ≤
      eLpNorm (fun x => kernelWeight s x * ‖k x‖) 1 volume *
        eLpNorm (fun x => kernelWeight s x • f x) 2 volume := by
  let kW : Euc d → ℝ := fun x => kernelWeight s x * ‖k x‖
  let fW : Euc d → ℝ := fun x => kernelWeight s x * ‖f x‖
  have hfn : (fun x => ‖kernelWeight s x • f x‖) = fW := by
    funext x
    rw [norm_smul, Real.norm_of_nonneg (kernelWeight_pos s x).le]
  have hfW : MemLp fW 2 volume := hfn ▸ hf.norm
  obtain ⟨hi, -, hyoung, -⟩ :=
    P102.U2.Young.young volume (p := 1) (q := 2) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) (by simp)
      (memLp_one_iff_integrable.mpr hk) hfW
  have hmono : ∀ᵐ x ∂volume,
      ‖kernelWeight s x • g x‖ ≤ ∫ y, kW (x-y) * fW y := by
    filter_upwards [hi, hex, hg] with x hix hex hgx
    rw [hgx, norm_smul, Real.norm_of_nonneg (kernelWeight_pos s x).le]
    calc
      _ ≤ kernelWeight s x * (∫ y, ‖k (x-y) * f y‖) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (kernelWeight_pos s x).le
      _ = ∫ y, kernelWeight s x * ‖k (x-y) * f y‖ := by rw [integral_const_mul]
      _ ≤ _ := by
        refine integral_mono (hex.norm.const_mul _) hix fun y => ?_
        simp only [kW, fW, norm_mul]
        calc
          _ = kernelWeight s x * (‖k (x-y)‖ * ‖f y‖) := rfl
          _ ≤ (kernelWeight s (x-y) * kernelWeight s y) * (‖k (x-y)‖ * ‖f y‖) :=
            mul_le_mul_of_nonneg_right (kernelWeight_mul_bound hs x y) (by positivity)
          _ = _ := by ring
  have hnorm : eLpNorm fW 2 volume = eLpNorm (fun x => kernelWeight s x • f x) 2 volume := by
    rw [← hfn, eLpNorm_norm _ hf.aestronglyMeasurable]
  rw [← hnorm]
  exact (eLpNorm_mono_ae_real
    ((continuous_kernelWeight s).aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
    hmono).trans hyoung

/-- Smooth compactly supported multiplication preserves the Fourier-weighted
Sobolev norm by weighted Young's inequality. -/
theorem smoothMulSobolev {d : ℕ} {s : ℝ} (hs : 0 < s) {b : Euc d → ℂ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ C : ℝ≥0, ∀ a : L2 d, sobolevENorm s a < ⊤ →
      ∃ hp : MemLp (fun ξ => b ξ * a ξ) 2 volume,
        sobolevENorm s (hp.toLp _) ≤ C * sobolevENorm s a := by
  let bS := hbc.toSchwartzMap hb
  let k := 𝓕⁻ bS
  let M := eLpNorm (fun x => kernelWeight s x * ‖k x‖) 1 volume
  let C₁ : ℝ≥0 := ⟨(2 : ℝ) ^ (s/2), by positivity⟩
  let C₂ : ℝ≥0 := ⟨(1 + 4 * Real.pi ^ 2) ^ (s/2), by positivity⟩
  have hk := weighted_schwartz_integrable (s := s) k
  have hM : M ≠ ⊤ := (memLp_one_iff_integrable.mpr hk).eLpNorm_ne_top
  refine ⟨C₂ * M.toNNReal * C₁, fun a ha => ?_⟩
  obtain ⟨hp, hex, hconv⟩ := inverse_mul_eq_convolution bS a
  refine ⟨hp, ?_⟩
  let f := (l2Fourier d).symm a
  let g := (l2Fourier d).symm (hp.toLp _)
  have hinput : eLpNorm (fun x => kernelWeight s x • f x) 2 volume ≤ C₁ * sobolevENorm s a := by
    rw [sobolevENorm_eq_inverse]
    exact weighted_eLpNorm_le (continuous_kernelWeight s) (fun x => (kernelWeight_pos s x).le)
      (fun x => (weight_pos s x).le) (kernelWeight_le_weight hs.le) (Lp.aestronglyMeasurable f)
  have hf : MemLp (fun x => kernelWeight s x • f x) 2 volume := by
    exact hinput.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)
  calc
    _ = eLpNorm (fun x => weight s x • g x) 2 volume := sobolevENorm_eq_inverse _ _
    _ ≤ C₂ * eLpNorm (fun x => kernelWeight s x • g x) 2 volume :=
      weighted_eLpNorm_le (continuous_weight s) (fun x => (weight_pos s x).le)
        (fun x => (kernelWeight_pos s x).le) (weight_le_kernelWeight hs.le)
        (Lp.aestronglyMeasurable g)
    _ ≤ C₂ * (M * eLpNorm (fun x => kernelWeight s x • f x) 2 volume) :=
      mul_le_mul_right (weighted_convolution_le hs.le hk hf hex hconv) _
    _ ≤ C₂ * (M * (C₁ * sobolevENorm s a)) :=
      mul_le_mul_right (mul_le_mul_right hinput _) _
    _ = _ := by simp only [ENNReal.coe_mul, ENNReal.coe_toNNReal hM, mul_assoc]


private theorem inverse_kernelWeight_memLp {d : ℕ} {s : ℝ} (hs : (d : ℝ)/2 < s) :
    MemLp (fun x : Euc d => (kernelWeight s x)⁻¹) 2 volume := by
  let b : Euc d → ℝ := fun x => (kernelWeight s x)⁻¹
  have hbc : Continuous b := (continuous_kernelWeight s).inv₀
    (fun x => (kernelWeight_pos s x).ne')
  apply (memLp_two_iff_integrable_sq hbc.aestronglyMeasurable).mpr
  have hdim : (Module.finrank ℝ (Euc d) : ℝ) < 2 * s := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    linarith
  convert integrable_one_add_norm (μ := (volume : Measure (Euc d))) hdim using 1
  funext x
  dsimp only [b, kernelWeight]
  rw [← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  ring_nf

private theorem integrable_and_L1_le_of_weighted {d : ℕ} {s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Euc d → E} (hs : (d : ℝ)/2 < s)
    (hf : MemLp (fun x => kernelWeight s x • f x) 2 volume) :
    Integrable f ∧
      (∫ x, ‖f x‖) ≤ (eLpNorm (fun x : Euc d => (kernelWeight s x)⁻¹) 2 volume).toReal *
        lpNorm (fun x => kernelWeight s x • f x) 2 volume := by
  have hb := inverse_kernelWeight_memLp hs
  have he : (fun x => (kernelWeight s x)⁻¹ • (kernelWeight s x • f x)) = f := by
    funext x
    rw [smul_smul, inv_mul_cancel₀ (kernelWeight_pos s x).ne', one_smul]
  have hi := memLp_one_iff_integrable.mp (hb.smul hf)
  change Integrable (fun x => (kernelWeight s x)⁻¹ • (kernelWeight s x • f x)) at hi
  rw [he] at hi
  have h := P102.U3.Mihlin.integral_norm_smul_le_two_norms hb hf
  have hnorm (x : Euc d) : ‖(kernelWeight s x)⁻¹ • (kernelWeight s x • f x)‖ = ‖f x‖ :=
    congrArg norm (congrFun he x)
  exact ⟨hi, by simpa only [toReal_eLpNorm, hnorm] using h⟩

private theorem integral_tail_le_of_weighted {d : ℕ} {s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Euc d → E} (hs : (d : ℝ)/2 < s)
    (hf : MemLp (fun x => kernelWeight s x • f x) 2 volume) {R : ℝ} (hR : 0 < R) :
    (∫ x in {x | R < ‖x‖}, ‖f x‖) ≤
      ((2 : ℝ) ^ s * (eLpNorm (fun x : Euc d => (kernelWeight s x)⁻¹) 2 volume).toReal) *
      lpNorm (fun x => kernelWeight s x • f x) 2 volume * R ^ (-(s - (d : ℝ)/2)) := by
  let b : Euc d → ℝ := fun x => (kernelWeight s x)⁻¹
  let g : Euc d → ℝ := fun x => b (R⁻¹ • x)
  let wF : Euc d → E := fun x => kernelWeight s x • f x
  have hs₀ : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hb : MemLp b 2 volume := inverse_kernelWeight_memLp hs
  have hg : MemLp g 2 volume := P102.U3.Mihlin.memLp_two_comp_inv_smul hb hR.ne'
  have hprod : Integrable (g • wF) := memLp_one_iff_integrable.mp (hg.smul hf)
  have hi := (integrable_and_L1_le_of_weighted hs hf).1
  have hc : 0 ≤ (2 / R) ^ s := by positivity
  have hsmeas : MeasurableSet {x : Euc d | R < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hpoint (x : Euc d) (hx : R < ‖x‖) :
      b x ≤ (2 / R) ^ s * g x := by
    have hn : ‖R⁻¹ • x‖ = ‖x‖ / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, div_eq_inv_mul]
    have hbase : 1 + ‖R⁻¹ • x‖ ≤ (2 / R) * (1 + ‖x‖) := by
      rw [hn, div_mul_eq_mul_div, le_div_iff₀ hR]
      have h : (1 + ‖x‖ / R) * R = R + ‖x‖ := by field_simp
      rw [h]
      linarith
    have hp := Real.rpow_le_rpow (by positivity) hbase hs₀
    rw [Real.mul_rpow (by positivity) (by positivity)] at hp
    change (kernelWeight s x)⁻¹ ≤ (2 / R) ^ s * (kernelWeight s (R⁻¹ • x))⁻¹
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀
      (kernelWeight_pos s x) (kernelWeight_pos s (R⁻¹ • x)), one_mul]
    exact hp
  calc
    _ ≤ ∫ x in {x | R < ‖x‖}, (2/R) ^ s * ‖g x • wF x‖ := by
      apply setIntegral_mono_on hi.norm.integrableOn (hprod.norm.const_mul _).integrableOn hsmeas
      intro x hx
      change ‖f x‖ ≤ _
      have he : ‖f x‖ = b x * ‖wF x‖ := by
        dsimp only [b, wF]
        rw [norm_smul, Real.norm_of_nonneg (kernelWeight_pos _ _).le, ← mul_assoc,
          inv_mul_cancel₀ (kernelWeight_pos _ _).ne', one_mul]
      change ‖f x‖ ≤ (2/R) ^ s * ‖g x • wF x‖
      rw [he, norm_smul (g x), Real.norm_of_nonneg
        (inv_nonneg.mpr (kernelWeight_pos s (R⁻¹ • x)).le), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpoint x hx) (norm_nonneg _)
    _ = (2/R) ^ s * (∫ x in {x | R < ‖x‖}, ‖g x • wF x‖) := by
      rw [integral_const_mul]
    _ ≤ (2/R) ^ s * (∫ x, ‖g x • wF x‖) := mul_le_mul_of_nonneg_left
      (integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun x => norm_nonneg (g x • wF x)) hprod.norm) hc
    _ ≤ (2/R) ^ s * ((eLpNorm g 2 volume).toReal * (eLpNorm wF 2 volume).toReal) :=
      mul_le_mul_of_nonneg_left (P102.U3.Mihlin.integral_norm_smul_le_two_norms hg hf) hc
    _ = _ := by
      rw [show (eLpNorm g 2 volume).toReal =
        R ^ ((d : ℝ)/2) * (eLpNorm b 2 volume).toReal from
        P102.U3.Mihlin.eLpNorm_two_comp_inv_smul hb hR,
        toReal_eLpNorm, Real.div_rpow (by norm_num) hR.le,
        div_eq_mul_inv, ← Real.rpow_neg hR.le,
        show -(s - (d : ℝ)/2) = -s + (d : ℝ)/2 by ring, Real.rpow_add hR]
      dsimp only [b, wF]
      rw [toReal_eLpNorm]
      ring

private theorem weighted_inverse_le_sobolev {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {a : Euc d → ℂ} (ha₁ : Integrable a) (ha₂ : MemLp a 2 volume)
    (hA : sobolevENorm s (ha₂.toLp a) < ⊤) :
    MemLp (fun x => kernelWeight s x • 𝓕⁻ a x) 2 volume ∧
    lpNorm (fun x => kernelWeight s x • 𝓕⁻ a x) 2 volume ≤
      (2 : ℝ) ^ (s/2) * (sobolevENorm s (ha₂.toLp a)).toReal := by
  let f := (l2Fourier d).symm (ha₂.toLp a)
  have hae : (f : Euc d → ℂ) =ᵐ[volume] 𝓕⁻ a :=
    (P102.U3.Plancherel.inverse_compatibility (V := Euc d) (H := ℂ)).2 a ha₂ ha₁
  have hw : (fun x => kernelWeight s x • f x) =ᵐ[volume] (fun x => kernelWeight s x • 𝓕⁻ a x) :=
    hae.mono fun x hx => congrArg (kernelWeight s x • ·) hx
  let C : ℝ≥0 := ⟨(2 : ℝ) ^ (s/2), by positivity⟩
  have hb : eLpNorm (fun x => kernelWeight s x • f x) 2 volume ≤ C * sobolevENorm s (ha₂.toLp a) := by
    rw [sobolevENorm_eq_inverse]
    exact weighted_eLpNorm_le (continuous_kernelWeight s) (fun x => (kernelWeight_pos s x).le)
      (fun x => (weight_pos s x).le) (kernelWeight_le_weight hs) (Lp.aestronglyMeasurable f)
  have hM : MemLp (fun x => kernelWeight s x • f x) 2 volume :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hA)
  refine ⟨hM.ae_eq hw, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hw]
  have hbReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hA.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hbReal
  exact hbReal

private theorem inverse_fderiv_apply {d : ℕ} {a : Euc d → ℂ}
    (ha : Integrable a) (hmom : Integrable (fun ξ => ‖ξ‖ * ‖a ξ‖))
    (x v : Euc d) :
    fderiv ℝ (𝓕⁻ a) x v =
      𝓕⁻ (fun ξ => (2 * (Real.pi : ℂ) * Complex.I) • (inner ℝ ξ v) • a ξ) x := by
  let L : Euc d →L[ℝ] Euc d →L[ℝ] ℝ := -innerSL ℝ
  let g := VectorFourier.fourierSMulRight L a
  have hg : Integrable g := by
    apply (hmom.const_mul (2 * Real.pi * ‖L‖)).mono' ha.1.fourierSMulRight
    exact Eventually.of_forall fun ξ => by
      simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le L a ξ
  have hfd : fderiv ℝ (𝓕⁻ a) = 𝓕⁻ g :=
    VectorFourier.fderiv_fourierIntegral L ha hmom
  rw [congrFun hfd x, Real.fourierInv_eq_fourier_neg,
    Real.fourier_continuousLinearMap_apply hg, ← Real.fourierInv_eq_fourier_neg]
  apply congrArg (fun b : Euc d → ℂ => 𝓕⁻ b x)
  funext ξ
  simp only [g, L, VectorFourier.fourierSMulRight_apply, neg_apply,
    neg_smul, smul_neg, neg_neg]
  rfl

private theorem weighted_gradient_le {d : ℕ} {s : ℝ} {L : Euc d → ℂ}
    (h : ∀ k : Fin d,
      MemLp (fun x => kernelWeight s x • fderiv ℝ L x (P102.U3.coordinateVector k)) 2 volume) :
    MemLp (fun x => kernelWeight s x • gradient L x) 2 volume ∧
    lpNorm (fun x => kernelWeight s x • gradient L x) 2 volume ≤
      ∑ k : Fin d, lpNorm (fun x => kernelWeight s x • fderiv ℝ L x (P102.U3.coordinateVector k)) 2 volume := by
  refine ⟨MemLp.of_eval_piLp (fun k => ?_), ?_⟩
  · simpa only [P102.U3.Mihlin.gradient, PiLp.smul_apply, PiLp.toLp_apply] using h k
  let g : Fin d → Euc d → ℝ := fun k x => ‖kernelWeight s x • fderiv ℝ L x (P102.U3.coordinateVector k)‖
  have hg (k : Fin d) : MemLp (g k) 2 volume := (h k).norm
  have hgs : MemLp (∑ k, g k) 2 volume := by
    simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ (fun k _ => hg k)
  calc
    _ ≤ lpNorm (∑ k, g k) 2 volume := by
      apply lpNorm_mono_real hgs
      intro x
      simpa only [Finset.sum_apply, P102.U3.Mihlin.gradient, PiLp.smul_apply,
        PiLp.toLp_apply, g] using
        P102.U3.Mihlin.euclidean_complex_norm_le_sum (kernelWeight s x • gradient L x)
    _ ≤ ∑ k, lpNorm (g k) 2 volume := lpNorm_sum_le (fun k _ => hg k) (by norm_num)
    _ = _ := Finset.sum_congr rfl fun k _ => lpNorm_norm (h k).aestronglyMeasurable 2

private theorem annularSymbol_zero_outside {d : ℕ} {χ : Euc d → ℝ}
    {m : Euc d → ℂ} (hχ : IsCutoff χ) (j : ℤ) {ξ : Euc d} (hξ : 2 ≤ ‖ξ‖) :
    annularSymbol χ m j ξ = 0 := by
  have h₂ : 2 ≤ ‖(2 : ℝ) • ξ‖ := by rw [norm_smul]; norm_num; linarith
  change m (scale j • ξ) * ((χ ξ - χ ((2 : ℝ) • ξ) : ℝ) : ℂ) = 0
  simp [hχ.2.2.2 ξ hξ, hχ.2.2.2 _ h₂]

private def coordinateCutoff {d : ℕ} (χ : Euc d → ℝ) (k : Fin d) (ξ : Euc d) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ (P102.U3.coordinateVector k) : ℝ) *
    (χ ((1/2 : ℝ) • ξ) : ℂ)

private theorem coordinateCutoff_smooth {d : ℕ} {χ : Euc d → ℝ} (hχ : IsCutoff χ) (k : Fin d) :
    ContDiff ℝ ∞ (coordinateCutoff χ k) := by
  unfold coordinateCutoff
  apply (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_id.inner ℝ contDiff_const))).mul
  exact Complex.ofRealCLM.contDiff.comp (hχ.1.comp (contDiff_const_smul _))

private theorem coordinateCutoff_compact {d : ℕ} {χ : Euc d → ℝ} (hχ : IsCutoff χ) (k : Fin d) :
    HasCompactSupport (coordinateCutoff χ k) := by
  apply HasCompactSupport.mul_left
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) 4) (fun x hx => ?_)
  have hx' : 4 < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have h : 2 ≤ ‖(1/2 : ℝ) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  rw [hχ.2.2.2 _ h, Complex.ofReal_zero]

private theorem localizedKernel_weighted {d : ℕ} {s : ℝ} (hs : 0 < s)
    {χ : Euc d → ℝ} (hχ : IsCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : Euc d → ℂ}, MemLp m ∞ volume →
      symbolSobolevBound χ m s < ⊤ → ∀ j : ℤ,
        let A := (symbolSobolevBound χ m s).toReal
        let L := inverseKernel χ m j
        ContDiff ℝ 1 L ∧
        MemLp (fun x => kernelWeight s x • L x) 2 volume ∧
        MemLp (fun x => kernelWeight s x • gradient L x) 2 volume ∧
        lpNorm (fun x => kernelWeight s x • L x) 2 volume +
          lpNorm (fun x => kernelWeight s x • gradient L x) 2 volume ≤ C * A := by
  classical
  choose C hC using fun k : Fin d =>
    smoothMulSobolev hs (coordinateCutoff_smooth hχ k) (coordinateCutoff_compact hχ k)
  let B := (2 : ℝ) ^ (s/2)
  have hB : 0 ≤ B := Real.rpow_nonneg (by norm_num) _
  refine ⟨B + ∑ k : Fin d, B * (C k : ℝ),
    add_nonneg hB (Finset.sum_nonneg fun k _ => mul_nonneg hB (C k).coe_nonneg), ?_⟩
  intro m hm hA j
  let a : Euc d → ℂ := annularSymbol χ m j
  let A := symbolSobolevBound χ m s
  have ha₂ : MemLp a 2 volume := annularSymbol_memLp hχ hm j 2
  have ha₁ : Integrable a := memLp_one_iff_integrable.mp (annularSymbol_memLp hχ hm j 1)
  have ha_moment (n : ℕ) : Integrable (fun ξ => ‖ξ‖ ^ n * ‖a ξ‖) := by
    apply (ha₁.norm.const_mul ((2 : ℝ) ^ n)).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul ha₁.norm.aestronglyMeasurable)
    filter_upwards with ξ
    change ‖‖ξ‖ ^ n * ‖a ξ‖‖ ≤ 2 ^ n * ‖a ξ‖
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) n) (norm_nonneg (a ξ)))]
    by_cases hξ : ‖ξ‖ ≤ 2
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξ _) (norm_nonneg _)
    · simp [a, annularSymbol_zero_outside hχ j (le_of_not_ge hξ)]
  have hL : ContDiff ℝ 1 (inverseKernel χ m j) := by
    change ContDiff ℝ 1 (𝓕⁻ a)
    simp_rw [show 𝓕⁻ a = fun x => 𝓕 a (-x) from funext (Real.fourierInv_eq_fourier_neg a)]
    exact (Real.contDiff_fourier fun n _ => ha_moment n).comp contDiff_neg
  have haA : sobolevENorm s (ha₂.toLp a) ≤ A := by
    rw [← localizedSobolevENorm_eq χ m j s ha₂]
    exact (le_iSup (localizedSobolevENorm χ m · s) j).trans (le_add_of_nonneg_left bot_le)
  have haFin := haA.trans_lt hA
  obtain ⟨hwL, hLbound⟩ := weighted_inverse_le_sobolev hs.le ha₁ ha₂ haFin
  have hLbound' : lpNorm (fun x => kernelWeight s x • inverseKernel χ m j x) 2 volume ≤ B * A.toReal :=
    hLbound.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hA.ne haA) (by positivity))
  have hcoord (k : Fin d) :
      let D := fun x => kernelWeight s x • fderiv ℝ (inverseKernel χ m j) x (P102.U3.coordinateVector k)
      MemLp D 2 volume ∧ lpNorm D 2 volume ≤ (B * (C k : ℝ)) * A.toReal := by
    let p := fun ξ => coordinateCutoff χ k ξ * a ξ
    have hpAE : (fun ξ => coordinateCutoff χ k ξ * (ha₂.toLp a) ξ) =ᵐ[volume] p :=
      ha₂.coeFn_toLp.mono fun ξ h => congrArg (coordinateCutoff χ k ξ * ·) h
    obtain ⟨hp', hb⟩ := hC k (ha₂.toLp a) haFin
    have hp : MemLp p 2 volume := hp'.ae_eq hpAE
    have he : hp'.toLp _ = hp.toLp p := MemLp.toLp_congr _ _ hpAE
    rw [he] at hb
    have hbp := hb.trans (mul_le_mul_right haA (C k : ℝ≥0∞))
    have hpFin := hbp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hA)
    have hp₁ : Integrable p := by
      obtain ⟨b, hb⟩ := (coordinateCutoff_compact hχ k).exists_bound_of_continuous
        (coordinateCutoff_smooth hχ k).continuous
      apply (ha₁.norm.const_mul b).mono'
        ((coordinateCutoff_smooth hχ k).continuous.aestronglyMeasurable.mul ha₁.aestronglyMeasurable)
      exact Eventually.of_forall fun ξ => by
        simpa only [p, Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg (a ξ))
    have hform : p = (fun ξ => (2 * (Real.pi : ℂ) * Complex.I) •
        (inner ℝ ξ (P102.U3.coordinateVector k)) • a ξ) := by
      funext ξ
      by_cases hx : ‖ξ‖ ≤ 2
      · have h : ‖(1/2 : ℝ) • ξ‖ ≤ 1 := by rw [norm_smul]; norm_num; linarith
        dsimp only [p, coordinateCutoff]
        rw [hχ.2.2.1 _ h]
        simp [smul_eq_mul, Complex.real_smul, mul_assoc]
      · simp [p, a, annularSymbol_zero_outside hχ j (le_of_not_ge hx)]
    obtain ⟨hpM, hpB⟩ := weighted_inverse_le_sobolev hs.le hp₁ hp hpFin
    have hD (x : Euc d) : fderiv ℝ (inverseKernel χ m j) x (P102.U3.coordinateVector k) = 𝓕⁻ p x := by
      change fderiv ℝ (𝓕⁻ a) x (P102.U3.coordinateVector k) = 𝓕⁻ p x
      rw [inverse_fderiv_apply ha₁ (by simpa using ha_moment 1), hform]
    simp_rw [hD]
    refine ⟨hpM, hpB.trans ?_⟩
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hA.ne) hbp
  obtain ⟨hwG, hG⟩ := weighted_gradient_le (fun k => (hcoord k).1)
  refine ⟨hL, hwL, hwG, ?_⟩
  rw [add_mul, Finset.sum_mul]
  exact add_le_add hLbound' (hG.trans (Finset.sum_le_sum fun k _ => (hcoord k).2))

/-- The weighted L², L¹, and sharp fractional tail estimates for the annular pieces. -/
theorem localizedKernelEstimates {d : ℕ} (_hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ)/2 < s)
    {χ : Euc d → ℝ} (hχ : IsCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : Euc d → ℂ}, MemLp m ∞ volume →
      symbolSobolevBound χ m s < ⊤ → ∀ j : ℤ,
        let A := (symbolSobolevBound χ m s).toReal
        let L := inverseKernel χ m j
        let G := gradient L
        let w := fun x : Euc d => (1 + ‖x‖) ^ s
        ContDiff ℝ 1 L ∧
        MemLp (fun x => w x • L x) 2 volume ∧
        MemLp (fun x => w x • G x) 2 volume ∧
        lpNorm (fun x => w x • L x) 2 volume +
          lpNorm (fun x => w x • G x) 2 volume ≤ C * A ∧
        Integrable L ∧ Integrable G ∧
        (∫ x, ‖L x‖) + (∫ x, ‖G x‖) ≤ C * A ∧
        ∀ R : ℝ, 1 ≤ R →
          (∫ x in {x | R < ‖x‖}, ‖L x‖) ≤ C * A * R ^ (-(s - (d : ℝ)/2)) := by
  have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
  obtain ⟨C, hC, hW⟩ := localizedKernel_weighted hs₀ hχ
  let D := (eLpNorm (fun x : Euc d => (kernelWeight s x)⁻¹) 2 volume).toReal
  let B := C + D*C + (2 : ℝ)^s * D*C
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨B, by positivity, ?_⟩
  intro m hm hA j
  let A := (symbolSobolevBound χ m s).toReal
  let L := inverseKernel χ m j
  let G := gradient L
  obtain ⟨hLdiff, hL2, hG2, hWsum⟩ := hW hm hA j
  obtain ⟨hLi, hL1⟩ := integrable_and_L1_le_of_weighted hs hL2
  obtain ⟨hGi, hG1⟩ := integrable_and_L1_le_of_weighted hs hG2
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  change ContDiff ℝ 1 L ∧ MemLp (fun x => kernelWeight s x • L x) 2 volume ∧
    MemLp (fun x => kernelWeight s x • G x) 2 volume ∧
    lpNorm (fun x => kernelWeight s x • L x) 2 volume +
      lpNorm (fun x => kernelWeight s x • G x) 2 volume ≤ B * A ∧
    Integrable L ∧ Integrable G ∧ (∫ x, ‖L x‖) + (∫ x, ‖G x‖) ≤ B * A ∧
    ∀ R : ℝ, 1 ≤ R → (∫ x in {x | R < ‖x‖}, ‖L x‖) ≤ B * A * R ^ (-(s - (d : ℝ)/2))
  refine ⟨hLdiff, hL2, hG2, hWsum.trans (mul_le_mul_of_nonneg_right ?_ hA0),
    hLi, hGi, ?_, fun R hR => ?_⟩
  · dsimp only [B]
    linarith only [show 0 ≤ D*C by positivity, show 0 ≤ (2 : ℝ)^s * D*C by positivity]
  · calc
      _ ≤ D * (lpNorm (fun x => kernelWeight s x • L x) 2 volume +
                  lpNorm (fun x => kernelWeight s x • G x) 2 volume) := by
        rw [mul_add]
        exact add_le_add hL1 hG1
      _ ≤ D * (C * A) := mul_le_mul_of_nonneg_left hWsum hD
      _ ≤ B * A := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hA0
        dsimp only [B]
        linarith only [hC, show 0 ≤ (2 : ℝ)^s * D*C by positivity]
  · have hsingle : lpNorm (fun x => kernelWeight s x • L x) 2 volume ≤ C * A :=
      (le_add_of_nonneg_right lpNorm_nonneg).trans hWsum
    have ht := integral_tail_le_of_weighted hs hL2 (lt_of_lt_of_le zero_lt_one hR)
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
    calc
      _ ≤ ((2 : ℝ)^s * D) * (C * A) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)
      _ ≤ B * A := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hA0
        dsimp only [B]
        linarith only [hC, show 0 ≤ D*C by positivity]

private theorem difference_integrable {d : ℕ} {K : Euc d → ℂ}
    (hK : Integrable K) (h : Euc d) :
    Integrable (fun x => ‖K (x-h) - K x‖) :=
  (((measurePreserving_sub_right volume h).integrable_comp_of_integrable hK).sub hK).norm

private theorem dilated_difference_le {d : ℕ} {L : Euc d → ℂ} {s A : ℝ}
    (hL : ContDiff ℝ 1 L) (hLi : Integrable L) (hGi : Integrable (gradient L))
    (hG : (∫ x, ‖gradient L x‖) ≤ A)
    (htail : ∀ R : ℝ, 1 ≤ R →
      (∫ x in {x | R < ‖x‖}, ‖L x‖) ≤ A * R ^ (-(s - (d : ℝ)/2)))
    (hA : 0 ≤ A) {r : ℝ} (hr : 0 < r) (h : Euc d) :
    let K := fun x => (r ^ d : ℝ) • L (r • x)
    (∫ x in {x | 2*‖h‖ < ‖x‖}, ‖K (x-h) - K x‖) ≤
      ((d : ℝ) + 2) * A * (if r * ‖h‖ ≤ 1 then r * ‖h‖
        else (r * ‖h‖) ^ (-(s - (d : ℝ)/2))) := by
  let K : Euc d → ℂ := fun x => (r ^ d : ℝ) • L (r • x)
  have hK : Integrable K := (hLi.comp_smul hr.ne').smul (r ^ d)
  have ht₀ : 0 ≤ r * ‖h‖ := mul_nonneg hr.le (norm_nonneg h)
  by_cases ht : r * ‖h‖ ≤ 1
  · rw [ite_eq_left ht]
    calc
      _ ≤ ∫ x, ‖K (x-h) - K x‖ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun x => norm_nonneg (K (x-h) - K x)) (difference_integrable hK h)
      _ ≤ (d : ℝ) * (r * ‖h‖) * ∫ x, ‖gradient L x‖ :=
        P102.U3.Mihlin.normalizedDilation_translation_le hL hLi hGi hr h
      _ ≤ (d : ℝ) * (r * ‖h‖) * A := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (d : ℝ) * A * (r * ‖h‖) := by ring
      _ ≤ _ := by
        gcongr
        linarith
  · rw [ite_eq_right ht]
    calc
      _ ≤ 2 * (∫ x in {x | ‖h‖ < ‖x‖}, ‖K x‖) :=
        P102.U3.Mihlin.translation_tail_integral_le hK h
      _ = 2 * (∫ x in {x | r * ‖h‖ < ‖x‖}, ‖L x‖) := by
        rw [P102.U3.Mihlin.normalizedDilation_tail L hr]
      _ ≤ 2 * (A * (r * ‖h‖) ^ (-(s - (d : ℝ)/2))) :=
        mul_le_mul_of_nonneg_left (htail _ (le_of_lt (lt_of_not_ge ht))) (by norm_num)
      _ = 2 * A * (r * ‖h‖) ^ (-(s - (d : ℝ)/2)) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (Nat.cast_nonneg d)

private theorem finite_difference_le_sum {d : ℕ} {Kj : ℤ → Euc d → ℂ}
    (hi : ∀ j, Integrable (Kj j)) (J : Finset ℤ) (h : Euc d) :
    let K := fun x => ∑ j ∈ J, Kj j x
    (∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖) ≤
      ∑ j ∈ J, ∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖Kj j (x - h) - Kj j x‖ := by
  let K := fun x => ∑ j ∈ J, Kj j x
  have hK : Integrable K := integrable_finsetSum J (fun j _ => hi j)
  calc
    _ ≤ ∫ x in {x | 2 * ‖h‖ < ‖x‖}, ∑ j ∈ J, ‖Kj j (x-h) - Kj j x‖ := by
      apply integral_mono (difference_integrable hK h).integrableOn
        (integrable_finsetSum J (fun j _ => (difference_integrable (hi j) h).integrableOn))
      intro x
      dsimp only [K]
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    _ = _ := integral_finsetSum J (fun j _ => (difference_integrable (hi j) h).integrableOn)

private theorem reflected_difference_integral {d : ℕ} (K : Euc d → ℂ) (h : Euc d) :
    (∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖star (K (-(x-h))) - star (K (-x))‖) =
      ∫ x in {x | 2 * ‖-h‖ < ‖x‖}, ‖K (x - (-h)) - K x‖ := by
  let S : Set (Euc d) := {x | 2 * ‖h‖ < ‖x‖}
  have hS : (Neg.neg : Euc d → Euc d) ⁻¹' S = S := by ext x; simp [S]
  have hneg (x : Euc d) : -(x-h) = -x - (-h) := by
    simp [sub_eq_add_neg, add_comm]
  simp_rw [← star_sub, norm_star, hneg, norm_neg h]
  have he := (Measure.measurePreserving_neg (volume : Measure (Euc d))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (Euc d)).measurableEmbedding
    (fun x => ‖K (x - (-h)) - K x‖) S
  rw [hS] at he
  exact he

/-- The finite dyadic sums and their adjoint kernels have a uniform integral
Hörmander bound. -/
theorem finiteKernelHormander {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ)/2 < s)
    {χ : Euc d → ℝ} (hχ : IsCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : Euc d → ℂ}, MemLp m ∞ volume →
      symbolSobolevBound χ m s < ⊤ → ∀ J : Finset ℤ,
        let A := (symbolSobolevBound χ m s).toReal
        let K := finiteKernel χ m J
        let Kstar := fun x => star (K (-x))
        Integrable K ∧ Integrable Kstar ∧
        ∀ h : Euc d, h ≠ 0 →
          let S := {x : Euc d | 2 * ‖h‖ < ‖x‖}
          IntegrableOn (fun x => ‖K (x - h) - K x‖) S ∧
          IntegrableOn (fun x => ‖Kstar (x - h) - Kstar x‖) S ∧
          (∫ x in S, ‖K (x - h) - K x‖) ≤ C * A ∧
          (∫ x in S, ‖Kstar (x - h) - Kstar x‖) ≤ C * A := by
  classical
  obtain ⟨B, hB, hEst⟩ := localizedKernelEstimates hd hs hχ
  let δ := s - (d : ℝ)/2
  have hδ : 0 < δ := sub_pos.mpr hs
  let G := 2 + (1 - (2 : ℝ)^(-δ))⁻¹
  have hbase : 0 < 1 - (2 : ℝ)^(-δ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ))
  have hG : 0 ≤ G := add_nonneg (by norm_num) (inv_nonneg.mpr hbase.le)
  refine ⟨((d : ℝ) + 2) * B * G, by positivity, ?_⟩
  intro m hm hA J
  let A := (symbolSobolevBound χ m s).toReal
  let K := finiteKernel χ m J
  let Kstar := fun x => star (K (-x))
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hi (j : ℤ) : Integrable (dilatedKernel χ m j) := by
    obtain ⟨-, -, -, -, hLi, -, -, -⟩ := hEst hm hA j
    exact (hLi.comp_smul (P102.U3.Mihlin.scale_ne_zero j)).smul (scale j ^ d)
  have hK : Integrable K := integrable_finsetSum J (fun j _ => hi j)
  have hKstar : Integrable Kstar := by
    have hKneg : Integrable (fun x : Euc d => K (-x)) :=
      (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hK
    exact hKneg.mono (continuous_star.comp_aestronglyMeasurable hKneg.aestronglyMeasurable)
      (Eventually.of_forall fun x => le_of_eq (norm_star (K (-x))))
  refine ⟨hK, hKstar, ?_⟩
  have hbound (h : Euc d) (hh : h ≠ 0) :
      (∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖K (x-h) - K x‖) ≤ ((d : ℝ) + 2) * B * G * A := by
    let w : ℤ → ℝ := fun j => if scale j * ‖h‖ ≤ 1 then scale j * ‖h‖
      else (scale j * ‖h‖)^(-δ)
    have hj (j : ℤ) : (∫ x in {x | 2 * ‖h‖ < ‖x‖},
        ‖dilatedKernel χ m j (x-h) - dilatedKernel χ m j x‖) ≤
        ((d : ℝ)+2) * (B*A) * w j := by
      obtain ⟨hL, -, -, -, hLi, hGi, hL1, ht⟩ := hEst hm hA j
      have hGi' : (∫ x, ‖gradient (inverseKernel χ m j) x‖) ≤ B*A :=
        (le_add_of_nonneg_left (integral_nonneg fun x => norm_nonneg (inverseKernel χ m j x))).trans hL1
      exact dilated_difference_le hL hLi hGi hGi' ht (mul_nonneg hB hA0)
        (P102.U3.Mihlin.scale_pos j) h
    calc
      _ ≤ ∑ j ∈ J, ∫ x in {x | 2 * ‖h‖ < ‖x‖},
          ‖dilatedKernel χ m j (x-h) - dilatedKernel χ m j x‖ :=
        finite_difference_le_sum hi J h
      _ ≤ ∑ j ∈ J, ((d : ℝ)+2) * (B*A) * w j := Finset.sum_le_sum fun j _ => hj j
      _ = ((d : ℝ)+2) * (B*A) * (∑ j ∈ J, w j) := by rw [Finset.mul_sum]
      _ ≤ ((d : ℝ)+2) * (B*A) * G := mul_le_mul_of_nonneg_left
        (P102.U3.Mihlin.finite_dyadic_difference_sum_le (norm_pos_iff.mpr hh) hδ J) (by positivity)
      _ = _ := by ring
  intro h hh
  refine ⟨(difference_integrable hK h).integrableOn,
    (difference_integrable hKstar h).integrableOn, hbound h hh, ?_⟩
  change (∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖star (K (-(x-h))) - star (K (-x))‖) ≤ _
  rw [reflected_difference_integral]
  exact hbound (-h) (neg_ne_zero.mpr hh)

end

end FourierAN06.Oscillatory.SobolevMultiplierKernels
