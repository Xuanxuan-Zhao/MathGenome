import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletAnalysis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletCoefficients
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds
import Batteries.Tactic.OpenPrivate

/-! Analysis estimates for the Meyer coefficient map. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open FourierAN06.Meyer.Spec
  (BinaryType Translation WaveletType EuclideanL2 TensorMultiresolution LineFunctions
    translationVector dyadicSchwartz select)
open FourierAN06.Scales.PeetreMaximal (peetre scaledKernel frequencySupportIn)
open Specs.FourierAN06.Scales (dyadicWeight)
open private fourier_of_coordinate_product dyadicSchwartz_product
  hasCompactSupport_coordinates from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MeyerSystem
open private affineSchwartz fourier_affineSchwartz from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MeyerOnLine
open private dilate_support test_blocks_hasSum
  homogeneous_symbolTest_hasSum inhomogeneous_symbolTest_hasSum inverseFourier_flat
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction

variable {d : ℕ}

private abbrev conv := @Specs.AN06.Convolution.convolution

private def reflected (u : Schwartz d) : Schwartz d :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := Euclidean d)).toContinuousLinearEquiv u

private theorem reflected_apply (u : Schwartz d) (x : Euclidean d) :
    reflected u x = u (-x) := rfl

private theorem weight_half_squared (j : ℤ) :
    ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ j) ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

private theorem coefficient_integral_eq_convolution (j : ℤ) (k : Translation d)
    (u : Schwartz d) (g : Euclidean d → ℂ) :
    ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) •
      (∫ y, dyadicSchwartz j k u y * g y) =
      conv (scaledKernel j (reflected u)) g ((2 : ℝ) ^ (-j) • translationVector k) := by
  let t := (2 : ℝ) ^ j
  let z := (2 : ℝ) ^ (-j) • translationVector k
  have htz : t • z = translationVector k := by
    dsimp only [t, z]
    rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_smul]
  change _ = ∫ y, scaledKernel j (reflected u) y * g (z - y)
  have hchange := integral_sub_left_eq_self (μ := (volume : Measure (Euclidean d)))
    (fun y => scaledKernel j (reflected u) y * g (z - y)) z
  rw [← hchange, ← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [Meyer.dyadicSchwartz_apply, ← smul_mul_assoc, smul_smul, ← sq,
      weight_half_squared (d := d)]
    change ((t ^ d : ℝ) • u (t • y - translationVector k)) * g y =
      ((t ^ d : ℝ) • reflected u (t • (z - y))) * g (z - (z - y))
    rw [smul_sub, htz, reflected_apply, neg_sub, sub_sub_cancel]

private theorem waveletCube_scaled_distance (j : ℤ) (k : Translation d)
    {x : Euclidean d} (hx : x ∈ waveletCube j k) :
    (2 : ℝ) ^ j * ‖x - (2 : ℝ) ^ (-j) • translationVector k‖ ≤ Real.sqrt d := by
  let t := (2 : ℝ) ^ j
  let z := (2 : ℝ) ^ (-j) • translationVector k
  have ht : 0 < t := by dsimp [t]; positivity
  have hinv : t * (2 : ℝ) ^ (-j) = 1 := by
    dsimp only [t]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have htz : t • z = translationVector k := by
    rw [show z = (2 : ℝ) ^ (-j) • translationVector k from rfl, smul_smul, hinv, one_smul]
  change t * ‖x - z‖ ≤ _
  rw [← Real.norm_of_nonneg ht.le, ← norm_smul, smul_sub, htz]
  apply Real.le_sqrt_of_sq_le
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁, h₂⟩ := (mem_waveletCube j k x).mp hx i
      have h₁' := mul_le_mul_of_nonneg_left h₁ ht.le
      have h₂' := mul_le_mul_of_nonneg_left h₂.le ht.le
      rw [← mul_assoc, hinv, one_mul] at h₁' h₂'
      change ‖t * x i - (k i : ℝ)‖ ^ 2 ≤ 1
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    _ = d := by simp

private theorem peetre_sample (j : ℤ) (a : ℝ) (ha : 0 ≤ a)
    (g : Euclidean d → ℂ) (k : Translation d) {x : Euclidean d}
    (hx : x ∈ waveletCube j k) :
    ‖g ((2 : ℝ) ^ (-j) • translationVector k)‖ₑ ≤
      ENNReal.ofReal ((1 + Real.sqrt d) ^ a) * peetre j a g x := by
  let z := (2 : ℝ) ^ (-j) • translationVector k
  let c := (1 + (2 : ℝ) ^ j * ‖x - z‖) ^ a
  have hc : 0 < c := by dsimp [c]; positivity
  have h := le_iSup (fun y : Euclidean d =>
    ENNReal.ofReal (‖g (x - y)‖ / (1 + (2 : ℝ) ^ j * ‖y‖) ^ a)) (x - z)
  rw [sub_sub_cancel] at h
  change ENNReal.ofReal (‖g z‖ / c) ≤ peetre j a g x at h
  rw [← ofReal_norm, ← div_mul_cancel₀ ‖g z‖ hc.ne',
    ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hc.le), mul_comm]
  apply mul_le_mul' _ h
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
    (add_le_add_right (waveletCube_scaled_distance j k hx) _) ha)

private def offsets (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

private theorem offsets_nonempty (N : ℕ) : (offsets N).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr (by omega)⟩

private theorem peetre_compare (k r : ℤ) (N : ℕ) (hr : r ∈ offsets N)
    (a : ℝ) (ha : 0 ≤ a) (g : Euclidean d → ℂ) (x : Euclidean d) :
    peetre k a g x ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ a) * peetre (k + r) a g x := by
  have hr' := (Finset.mem_Icc.mp hr).2
  change (⨆ y : Euclidean d, ENNReal.ofReal (‖g (x - y)‖ / (1 + (2 : ℝ) ^ k * ‖y‖) ^ a)) ≤
    ENNReal.ofReal (((2 : ℝ) ^ N) ^ a) * (⨆ y : Euclidean d,
      ENNReal.ofReal (‖g (x - y)‖ / (1 + (2 : ℝ) ^ (k + r) * ‖y‖) ^ a))
  rw [ENNReal.mul_iSup]
  apply iSup_mono
  intro y
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hN : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ htwo.le
  have hkr : (2 : ℝ) ^ (k + r) ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right ((zpow_le_zpow_iff_right₀ htwo).mpr hr') (by positivity)
  have hb : 1 + (2 : ℝ) ^ (k + r) * ‖y‖ ≤
      (2 : ℝ) ^ N * (1 + (2 : ℝ) ^ k * ‖y‖) := by
    rw [mul_add, mul_one, ← mul_assoc]
    exact add_le_add hN (mul_le_mul_of_nonneg_right hkr (norm_nonneg _))
  have hw := Real.rpow_le_rpow (by positivity) hb ha
  rw [Real.mul_rpow (by positivity) (by positivity)] at hw
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ : 0 < (1 + (2 : ℝ) ^ k * ‖y‖) ^ a := by positivity
  have h₂ : 0 < (1 + (2 : ℝ) ^ (k + r) * ‖y‖) ^ a := by positivity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ h₂).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ h₁).mpr
  calc
    _ ≤ ‖g (x - y)‖ * (((2 : ℝ) ^ N) ^ a * (1 + (2 : ℝ) ^ k * ‖y‖) ^ a) :=
      mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = _ := by ring

private theorem affine_inverseFourier_support
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (h : TensorMultiresolution φ ψ U V)
    (ε : BinaryType d) (j : ℤ) (k : Translation d) {K : Set (Euclidean d)}
    (hK : IsClosed K)
    (hs : ∀ ξ, (𝓕 (U ε) : Schwartz d) ((2 : ℝ) ^ (-j) • (-ξ)) ≠ 0 → ξ ∈ K) :
    tsupport (⇑((schwartzFourier d).symm (dyadicSchwartz j k (U ε)))) ⊆ K := by
  apply closure_minimal _ hK
  intro ξ hξ
  apply hs
  intro hz
  apply hξ
  change (𝓕⁻ (dyadicSchwartz j k (U ε)) : Schwartz d) ξ = 0
  rw [congrFun (SchwartzMap.fourierInv_coe _) ξ, Real.fourierInv_eq_fourier_neg,
    ← congrFun (SchwartzMap.fourier_coe _) (-ξ)]
  have hu := fourier_of_coordinate_product (U ε) (fun i => select φ ψ (ε i)) (h.tensor_apply ε)
    ((2 : ℝ) ^ (-j) • (-ξ))
  rw [hu] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [fourier_of_coordinate_product _ _ (dyadicSchwartz_product (U ε) _ (h.tensor_apply ε) j k)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [fourier_affineSchwartz]
  change (𝓕 (select φ ψ (ε i)) : SchwartzMap ℝ ℂ)
    ((2 : ℝ) ^ (-j) * (-ξ) i) = 0 at hi
  rw [hi, mul_zero, smul_zero]

private theorem block_pairing (a : CompactSymbol d) (T : Tempered.Distribution d)
    (v : Schwartz d) :
    block a T v = ∫ x, v x * blockFun a T x := by
  rw [← regularFunction_blockFun a T (blockFun_temperate a T)]
  exact AN06.Fourier.Tempered.regularFunction_apply _ _

private theorem block_pairing_eq_zero (a : CompactSymbol d) (T : Tempered.Distribution d)
    (v : Schwartz d)
    (h : Disjoint (tsupport (⇑((schwartzFourier d).symm v)))
      (tsupport (a : Euclidean d → ℂ))) :
    block a T v = 0 := by
  have hf := block_frequencySupported a T ((schwartzFourier d).symm v) h
  change block a T (schwartzFourier d ((schwartzFourier d).symm v)) = 0 at hf
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hf

/-- Frequency bands enlarged to a common dyadic radius. In the inhomogeneous
case the lower bound is dropped at level zero. -/
private def scaleBand (d : ℕ) (inhomogeneous : Bool) (M : ℕ) (j : ℤ) :
    Set (Euclidean d) :=
  {ξ | ‖ξ‖ ≤ (2 : ℝ) ^ (j + (M : ℤ)) ∧
    (inhomogeneous = false ∨ j ≠ 0 → (2 : ℝ) ^ (j - (M : ℤ)) ≤ ‖ξ‖)}

private theorem isClosed_scaleBand (inhomogeneous : Bool) (M : ℕ) (j : ℤ) :
    IsClosed (scaleBand d inhomogeneous M j) := by
  unfold scaleBand
  by_cases h : inhomogeneous = false ∨ j ≠ 0
  · simp only [h, true_implies]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_norm)
  · simpa only [h, false_implies, and_true] using
      (isClosed_le continuous_norm continuous_const (g := fun _ : Euclidean d => (2 : ℝ) ^ (j + (M : ℤ))) :
        IsClosed {ξ : Euclidean d | ‖ξ‖ ≤ (2 : ℝ) ^ (j + (M : ℤ))})

private theorem scaleBand_disjoint {inhomogeneous : Bool} {M : ℕ} {j l : ℤ}
    (hj : inhomogeneous = true → 0 ≤ j) (hl : inhomogeneous = true → 0 ≤ l)
    (hjl : l - j ∉ offsets (M + M)) :
    Disjoint (scaleBand d inhomogeneous M j) (scaleBand d inhomogeneous M l) := by
  apply Set.disjoint_left.mpr
  intro ξ hξj hξl
  have htwo : (1 : ℝ) < 2 := by norm_num
  have h₁ : j - (M : ℤ) ≤ l + (M : ℤ) := by
    by_cases h : inhomogeneous = false ∨ j ≠ 0
    · exact (zpow_le_zpow_iff_right₀ htwo).mp ((hξj.2 h).trans hξl.1)
    · push Not at h
      have := hl (by cases inhomogeneous <;> simp_all)
      omega
  have h₂ : l - (M : ℤ) ≤ j + (M : ℤ) := by
    by_cases h : inhomogeneous = false ∨ l ≠ 0
    · exact (zpow_le_zpow_iff_right₀ htwo).mp ((hξl.2 h).trans hξj.1)
    · push Not at h
      have := hj (by cases inhomogeneous <;> simp_all)
      omega
  apply hjl
  apply Finset.mem_Icc.mpr
  omega

private theorem scaleBand_of_profile {inhomogeneous : Bool} {M : ℕ} {j : ℤ}
    {ρ : ℝ} {ξ : Euclidean d}
    (hupper : ρ ≤ (2 : ℝ) ^ M)
    (hξ : (2 : ℝ) ^ (-j) * ‖ξ‖ ≤ ρ)
    (hlower : inhomogeneous = false ∨ j ≠ 0 →
      ((2 : ℝ) ^ M)⁻¹ ≤ (2 : ℝ) ^ (-j) * ‖ξ‖) :
    ξ ∈ scaleBand d inhomogeneous M j := by
  have ht : 0 < (2 : ℝ) ^ j := by positivity
  have hu := hξ.trans hupper
  rw [zpow_neg] at hu
  refine ⟨?_, fun h => ?_⟩
  · change ‖ξ‖ ≤ (2 : ℝ) ^ (j + (M : ℤ))
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    exact (inv_mul_le_iff₀ ht).mp hu
  · have hv := hlower h
    rw [zpow_neg] at hv
    change (2 : ℝ) ^ (j - (M : ℤ)) ≤ ‖ξ‖
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast]
    exact (le_inv_mul_iff₀ ht).mp hv

private theorem annularSymbol_band (a : AnnularSymbol d) (j : ℤ)
    (inhomogeneous : Bool) (M : ℕ)
    (hinner : ((2 : ℝ) ^ M)⁻¹ ≤ a.innerRadius) (houter : a.outerRadius ≤ (2 : ℝ) ^ M) :
    tsupport (a.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) ⊆
      scaleBand d inhomogeneous M j := by
  intro ξ hξ
  obtain ⟨hi, ho⟩ := dilate_support a j hξ
  have ht : 0 < (2 : ℝ) ^ j := by positivity
  apply scaleBand_of_profile houter
  · rw [zpow_neg]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa only [mul_comm] using ho)
  · intro _
    rw [zpow_neg]
    exact hinner.trans ((le_inv_mul_iff₀ ht).mpr (by simpa only [mul_comm] using hi))

private theorem affine_wavelet_band
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (h : TensorMultiresolution φ ψ U V)
    (ε : BinaryType d) (inhomogeneous : Bool) (M : ℕ) (j : ℤ) (k : Translation d)
    (hs : ∀ ξ, (𝓕 (U ε) : Schwartz d) ξ ≠ 0 →
      ‖ξ‖ ≤ (2 : ℝ) ^ M ∧
        (inhomogeneous = false ∨ j ≠ 0 → ((2 : ℝ) ^ M)⁻¹ ≤ ‖ξ‖)) :
    tsupport (⇑((schwartzFourier d).symm (dyadicSchwartz j k (U ε)))) ⊆
      scaleBand d inhomogeneous M j := by
  apply affine_inverseFourier_support h ε j k (isClosed_scaleBand _ _ _)
  intro ξ hξ
  have hb := hs _ hξ
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)] at hb
  exact scaleBand_of_profile le_rfl hb.1 hb.2

private theorem compactSupport_bounded (f : Euclidean d → ℂ) (hf : HasCompactSupport f) :
    ∃ B : ℝ, ∀ ξ ∈ tsupport f, ‖ξ‖ ≤ B := by
  obtain ⟨B, hB⟩ := hf.isBounded.subset_closedBall 0
  exact ⟨B, fun ξ hξ => by simpa [Metric.mem_closedBall, dist_zero_right] using hB hξ⟩

private theorem scaling_frequency_compact
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hline : LineFunctions φ ψ)
    (h : TensorMultiresolution φ ψ U V) :
    HasCompactSupport ((𝓕 (U fun _ => false) : Schwartz d).toFun) := by
  have heq : (𝓕 (U fun _ => false) : Schwartz d).toFun =
      fun ξ => ∏ i : Fin d, (𝓕 φ : SchwartzMap ℝ ℂ) (ξ i) :=
    funext (fourier_of_coordinate_product _ (fun _ => φ) (h.tensor_apply _))
  rw [heq]
  exact hasCompactSupport_coordinates (fun _ => hline.scaling_frequency_compact)

private theorem exists_band_radius (b B : ℝ) (hb : 0 < b) :
    ∃ M : ℕ, ((2 : ℝ) ^ M)⁻¹ ≤ b ∧ B ≤ (2 : ℝ) ^ M := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (max b⁻¹ B) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨M, ?_, (le_max_right ..).trans hM.le⟩
  rw [inv_le_comm₀ (by positivity) hb]
  exact (le_max_left ..).trans hM.le

private theorem blockFun_frequencySupportIn (a : CompactSymbol d)
    (T : Tempered.Distribution d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hg : MemLp (blockFun a T) p volume) (R : ℝ)
    (hs : tsupport (a : Euclidean d → ℂ) ⊆ Metric.closedBall 0 R) :
    frequencySupportIn (hg.toLp (blockFun a T)) R := by
  have hreg : Tempered.regularLp (hg.toLp (blockFun a T)) = block a T := by
    apply (AN06.Fourier.Tempered.regularLp_eq_iff _ _).mpr
    intro v
    rw [block_pairing]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hg] with x hx
    rw [hx]
  intro v hv
  change Tempered.fourier d (Tempered.regularLp (hg.toLp (blockFun a T))) v = 0
  rw [hreg]
  apply block_frequencySupported
  exact Set.disjoint_left.mpr (fun ξ hξ h' => hv hξ (hs h'))

private theorem blockFun_frequencySupportIn_band (a : CompactSymbol d)
    (T : Tempered.Distribution d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hg : MemLp (blockFun a T) p volume) {b : Bool} {M : ℕ} {j : ℤ}
    (hs : tsupport (a : Euclidean d → ℂ) ⊆ scaleBand d b M j) :
    frequencySupportIn (hg.toLp (blockFun a T)) ((2 : ℝ) ^ M * (2 : ℝ) ^ j) := by
  apply blockFun_frequencySupportIn a T hg
  intro ξ hξ
  have h := (hs hξ).1
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm] at h
  simpa [Metric.mem_closedBall, dist_zero_right] using h

private def extendLevels {α : Type*} [Zero α] (f : ℕ → α) : ℤ → α
  | .ofNat n => f n
  | .negSucc _ => 0

private theorem extendLevels_eq_extend {α : Type*} [Zero α] (f : ℕ → α) :
    extendLevels f = Function.extend Int.ofNat f 0 := by
  funext j
  cases j with
  | ofNat n => exact (Int.ofNat_injective.extend_apply f 0 n).symm
  | negSucc n =>
    rw [Function.extend_apply' _ _ _ (by rintro ⟨k, hk⟩; cases hk)]
    rfl

private theorem count_norm_extendLevels (f : ℕ → ℝ≥0∞) {q : ℝ≥0∞}
    (hq : q ≠ 0) (hqt : q ≠ ⊤) :
    eLpNorm (extendLevels f) q Measure.count = eLpNorm f q Measure.count := by
  rw [← coefficientSequenceNorm_eq_eLpNorm_count q (extendLevels f) hq (lt_top_iff_ne_top.mpr hqt),
    ← coefficientSequenceNorm_eq_eLpNorm_count q f hq (lt_top_iff_ne_top.mpr hqt)]
  unfold Specs.FourierAN06.Scales.coefficientSequenceNorm
  congr 1
  have hf : (fun j => extendLevels f j ^ q.toReal) =
      extendLevels (fun j => f j ^ q.toReal) := by
    funext j
    cases j with
    | ofNat => rfl
    | negSucc =>
      exact ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq hqt)
  rw [hf, extendLevels_eq_extend, tsum_extend_zero Int.ofNat_injective]

private theorem pairings_eq_sum_of_offsets
    (inhomogeneous : Bool) (M : ℕ) (j : ℤ)
    (hj : inhomogeneous = true → 0 ≤ j)
    (g : ℤ → Euclidean d → ℂ) (v : Schwartz d) (c : ℂ)
    (hv : tsupport (⇑((schwartzFourier d).symm v)) ⊆ scaleBand d inhomogeneous M j)
    (hsum : HasSum (fun l : ℤ => ∫ x, v x * g l x) c)
    (hblock : ∀ l : ℤ, (g l = 0) ∨
      ((inhomogeneous = true → 0 ≤ l) ∧ ∃ a : CompactSymbol d, ∃ T : Tempered.Distribution d,
        g l = blockFun a T ∧
        tsupport (a : Euclidean d → ℂ) ⊆ scaleBand d inhomogeneous M l)) :
    c = ∑ r ∈ offsets (M + M), ∫ x, v x * g (j + r) x := by
  let e : ℤ ≃ ℤ := Equiv.addLeft j
  have hs := e.hasSum_iff.mpr hsum
  apply hs.unique
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  rcases hblock (j + r) with hzero | ⟨hl, a, T, heq, ha⟩
  · simp [e, hzero]
  · change (∫ x, v x * g (j + r) x) = 0
    rw [heq, ← block_pairing]
    exact block_pairing_eq_zero a T v
      ((scaleBand_disjoint hj hl (by simpa using hr)).mono hv ha)

private def analysisExponent (d : ℕ) : ℝ := 2 * (d : ℝ) + 1

private theorem analysisExponent_gt (d : ℕ) : 2 * (d : ℝ) < analysisExponent d := by
  unfold analysisExponent
  linarith

private theorem analysisExponent_nonneg (d : ℕ) : 0 ≤ analysisExponent d := by
  unfold analysisExponent
  positivity

private theorem scaled_pairing_bound (d : ℕ) (hd : 0 < d) (U : BinaryType d → Schwartz d)
    (N : ℕ) : ∃ D : ℝ≥0, 0 < D ∧
    ∀ (g : ℤ → Euclidean d → ℂ),
      (∀ l, Continuous (g l)) → (∀ l, ∃ B : ℝ, ∀ x, ‖g l x‖ ≤ B) →
      ∀
      (j : ℤ) (ε : BinaryType d) (k : Translation d) (x : Euclidean d),
      x ∈ waveletCube j k →
      dyadicWeight ((d : ℝ) / 2) j *
        ‖∑ r ∈ offsets N, ∫ y, dyadicSchwartz j k (U ε) y * g (j + r) y‖ₑ ≤
          (D : ℝ≥0∞) * ∑ r ∈ offsets N, peetre (j + r) (analysisExponent d) (g (j + r)) x := by
  classical
  let a := analysisExponent d
  choose A hA hK using fun ε : BinaryType d =>
    PeetreMaximal.kernelEstimate d hd a (analysisExponent_gt d) (reflected (U ε))
  let B : ℝ := 1 + ∑ ε, A ε
  have hB : 0 < B := by
    dsimp [B]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun ε _ => (hA ε).le)
  let H : ℝ := (1 + Real.sqrt d) ^ a
  let G : ℝ := ((2 : ℝ) ^ N) ^ a
  let D : ℝ≥0 := (H * B * G).toNNReal
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hD : 0 < D := Real.toNNReal_pos.mpr (mul_pos (mul_pos hH hB) hG)
  refine ⟨D, hD, fun g hcont hbdd j ε k x hx => ?_⟩
  calc
    _ ≤ dyadicWeight ((d : ℝ) / 2) j *
        ∑ r ∈ offsets N, ‖∫ y, dyadicSchwartz j k (U ε) y * g (j + r) y‖ₑ :=
      mul_le_mul_right (enorm_sum_le _ _) _
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      let l := j + r
      have hAε : A ε ≤ B :=
        (Finset.single_le_sum (fun η _ => (hA η).le) (Finset.mem_univ ε)).trans
          (by dsimp [B]; linarith)
      have hw : dyadicWeight ((d : ℝ) / 2) j = ENNReal.ofReal
          ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) := by
        change ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ((d : ℝ) / 2))) = _
        congr 2
        ring
      rw [hw, ← Real.enorm_of_nonneg (by positivity), ← enorm_smul,
        coefficient_integral_eq_convolution]
      have hsample := peetre_sample j a (analysisExponent_nonneg d)
        (conv (scaledKernel j (reflected (U ε))) (g l)) k hx
      have hc := hK ε j (g l) (hcont l) (hbdd l) x
      have hp := peetre_compare j r N hr a (analysisExponent_nonneg d) (g l) x
      refine hsample.trans ?_
      calc
        _ ≤ ENNReal.ofReal H * (ENNReal.ofReal B *
            (ENNReal.ofReal G * peetre l a (g l) x)) := by
          gcongr
          exact hc.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hAε) hp)
        _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hH.le,
            ← ENNReal.ofReal_mul (mul_nonneg hH.le hB.le)]
          rfl

private theorem coefficientStep_bound {ε : Type*} [Fintype ε]
    (encode : ε → BinaryType d) (he : Function.Injective encode) (j : ℤ)
    (c : ε → Translation d → ℂ) (F : Euclidean d → ℝ≥0∞)
    (h : ∀ e k x, x ∈ waveletCube j k →
      dyadicWeight ((d : ℝ) / 2) j * ‖c e k‖ₑ ≤ F x) (x : Euclidean d) :
    coefficientStep j c x ≤ (Fintype.card (BinaryType d) : ℝ≥0∞) * F x := by
  obtain ⟨k, hk, _⟩ := waveletCube_partition j x
  change Specs.FourierAN06.Scales.coefficientStep j c x ≤ _
  rw [coefficientStep_apply j c hk, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : ε, F x := Finset.sum_le_sum fun e _ => h e k x hk
    _ = (Fintype.card ε : ℝ≥0∞) * F x := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast Fintype.card_le_of_injective encode he) _

open private dyadicWeight_le bandWeight bandWeight_pos count_norm_band
  count_norm_aemeasurable eLpNorm_ennreal_formula vector_maximal_norm eLpNorm_sq
  rootInput rootInput_continuous rootInput_sq ballMax_rootInput
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds

private theorem one_lt_double {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 < p * 2 := by
  calc
    (1 : ℝ≥0∞) < 2 := by norm_num
    _ = 1 * 2 := (one_mul _).symm
    _ ≤ p * 2 := by gcongr

private abbrev ballMax := @Specs.AN06.Maximal.centeredBallMaximal

private abbrev blockMax {d : ℕ} (g : Euclidean d → ℂ) (x : Euclidean d) : ℝ≥0∞ :=
  ballMax (fun y => Real.sqrt ‖g y‖) x ^ (2 : ℕ)

private theorem blockMax_lp (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hpt : p < ∞) :
    ∃ A : ℝ≥0, 0 < A ∧
      ∀ g : Euclidean d → ℂ, MemLp g p volume →
        eLpNorm (blockMax g) p volume ≤ (A : ℝ≥0∞) * eLpNorm g p volume := by
  have hp2 := one_lt_double hp
  have hp2t : p * 2 ≠ ⊤ := (ENNReal.mul_lt_top hpt (by finiteness)).ne
  have hp2R : 1 < (p * 2).toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp2t).mpr hp2
  have hp2z : p * 2 ≠ 0 := (zero_lt_one.trans hp2).ne'
  obtain ⟨K, hK⟩ := AN06.Maximal.centeredBallMaximal_strong_finite d hd (p * 2).toReal hp2R
  refine ⟨(1 + K) ^ (2 : ℕ), by positivity, fun g hg => ?_⟩
  let f (x : Euclidean d) : ℝ := Real.sqrt ‖g x‖
  have hfm : AEMeasurable f volume := hg.aemeasurable.norm.sqrt
  have hnorm : eLpNorm f (p * 2) volume ^ (2 : ℕ) = eLpNorm g p volume := by
    have h := eLpNorm_sq hfm.enorm p
    have heq (x : Euclidean d) : ‖f x‖ₑ ^ (2 : ℕ) = ‖g x‖ₑ := by
      rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (norm_nonneg _), ofReal_norm]
    simpa only [heq, eLpNorm_enorm _ hg.aestronglyMeasurable,
      eLpNorm_enorm _ hfm.aestronglyMeasurable] using h.symm
  have hf : MemLp f (ENNReal.ofReal (p * 2).toReal) volume := by
    rw [ENNReal.ofReal_toReal hp2t]
    change eLpNorm f (p * 2) volume < ⊤
    by_contra! h
    have ht : eLpNorm f (p * 2) volume = ⊤ := top_le_iff.mp h
    rw [ht, ENNReal.top_pow (by decide)] at hnorm
    exact hg.eLpNorm_lt_top.ne hnorm.symm
  have hM := (hK f hf).1
  have hm : AEMeasurable (ballMax f) volume :=
    (AN06.Maximal.centeredBallMaximal_measurable d hd f).aemeasurable
  change (∫⁻ x, ballMax f x ^ (p * 2).toReal) ^ (1 / (p * 2).toReal) ≤ _ at hM
  rw [ENNReal.ofReal_toReal hp2t, ← eLpNorm_ennreal_formula hm hp2z hp2t] at hM
  have hM' : eLpNorm (ballMax f) (p * 2) volume ≤
      (1 + (K : ℝ≥0∞)) * eLpNorm f (p * 2) volume :=
    hM.trans (mul_le_mul_left (le_add_of_nonneg_left bot_le) _)
  change eLpNorm (fun x => ballMax f x ^ (2 : ℕ)) p volume ≤ _
  rw [eLpNorm_sq hm p, ← hnorm, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_one, ← mul_pow]
  exact pow_le_pow_left₀ bot_le hM' _

private theorem blockMax_measurable (hd : 0 < d) (g : Euclidean d → ℂ) :
    Measurable (blockMax g) :=
  (AN06.Maximal.centeredBallMaximal_measurable d hd (fun y => Real.sqrt ‖g y‖)).pow_const _

private theorem blockMax_triebelLizorkin (d : ℕ) (hd : 0 < d) (s : ℝ) (p q : ℝ≥0∞)
    (hp : 1 ≤ p) (hpt : p < ∞) (hq : 1 ≤ q) :
    ∃ A : ℝ≥0, 0 < A ∧
      ∀ (g : ℤ → Euclidean d → ℂ), (∀ j, Continuous (g j)) →
        MixedKernelBounds.triebelLizorkinNorm p q s g < ∞ →
        eLpNorm (fun x => eLpNorm (fun j => dyadicWeight s j * blockMax (g j) x)
            q Measure.count) p volume ≤
          (A : ℝ≥0∞) * MixedKernelBounds.triebelLizorkinNorm p q s g := by
  have hp2 := one_lt_double hp
  have hq2 := one_lt_double hq
  have hp2t : p * 2 ≠ ⊤ := (ENNReal.mul_lt_top hpt (by finiteness)).ne
  obtain ⟨K, hK⟩ := vector_maximal_norm hd hp2 hp2t hq2
  refine ⟨(1 + K) ^ (2 : ℕ), by positivity, fun g hcont hfin => ?_⟩
  let v := rootInput s g
  let P (x : Euclidean d) := eLpNorm (fun j => ‖v j x‖ₑ) (q * 2) Measure.count
  let Q (x : Euclidean d) := eLpNorm (fun j => ballMax (v j) x) (q * 2) Measure.count
  have hvm (j : ℤ) := (rootInput_continuous s j (hcont j)).measurable
  have hPm : AEMeasurable P volume :=
    count_norm_aemeasurable (fun j => (hvm j).aemeasurable.enorm) (zero_lt_one.trans hq2).ne'
  have hQm : AEMeasurable Q volume :=
    count_norm_aemeasurable
      (fun j => (AN06.Maximal.centeredBallMaximal_measurable d hd (v j)).aemeasurable)
      (zero_lt_one.trans hq2).ne'
  have hi : MixedKernelBounds.triebelLizorkinNorm p q s g =
      eLpNorm P (p * 2) volume ^ (2 : ℕ) := by
    rw [← eLpNorm_sq hPm p]
    change eLpNorm (fun x => eLpNorm (fun j => dyadicWeight s j * ‖g j x‖ₑ)
      q Measure.count) p volume = _
    congr 1
    funext x
    have heq (j : ℤ) : dyadicWeight s j * ‖g j x‖ₑ = ‖v j x‖ₑ ^ (2 : ℕ) :=
      (rootInput_sq s g j x).symm
    simp_rw [heq]
    exact eLpNorm_sq (measurable_of_countable _).aemeasurable q
  have ho : eLpNorm (fun x => eLpNorm (fun j => dyadicWeight s j * blockMax (g j) x)
        q Measure.count) p volume = eLpNorm Q (p * 2) volume ^ (2 : ℕ) := by
    rw [← eLpNorm_sq hQm p]
    congr 1
    funext x
    have heq (j : ℤ) : dyadicWeight s j * blockMax (g j) x = ballMax (v j) x ^ (2 : ℕ) :=
      (ballMax_rootInput s j x).symm
    simp_rw [heq]
    exact eLpNorm_sq (measurable_of_countable _).aemeasurable q
  have hP : eLpNorm P (p * 2) volume < ∞ := by
    by_contra! h
    rw [hi, top_le_iff.mp h, ENNReal.top_pow (by decide)] at hfin
    exact lt_irrefl _ hfin
  have hQ : eLpNorm Q (p * 2) volume ≤ (1 + (K : ℝ≥0∞)) * eLpNorm P (p * 2) volume :=
    (hK v (fun j => (hvm j).aemeasurable) hP).trans
      (mul_le_mul_left (le_add_of_nonneg_left bot_le) _)
  rw [hi, ho, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_one, ← mul_pow]
  exact pow_le_pow_left₀ bot_le hQ _

private def analysisBesovNorm (s : ℝ) (p q : ℝ≥0∞) (u : ℤ → Euclidean d → ℝ≥0∞) :=
  eLpNorm (fun j => dyadicWeight s j * eLpNorm (u j) p volume) q Measure.count

private def analysisTriebelLizorkinNorm (s : ℝ) (p q : ℝ≥0∞)
    (u : ℤ → Euclidean d → ℝ≥0∞) :=
  eLpNorm (fun x => eLpNorm (fun j => dyadicWeight s j * u j x) q Measure.count) p volume

private theorem analysisBesovNorm_bound (d : ℕ) (hd : 0 < d) (s : ℝ) (p q : ℝ≥0∞)
    (hp : 1 ≤ p) (hpt : p < ∞) (hq : 1 ≤ q) (N : ℕ) (D : ℝ≥0) (hD : 0 < D) :
    ∃ A : ℝ≥0, 0 < A ∧
      ∀ (g : ℤ → Euclidean d → ℂ) (u : ℤ → Euclidean d → ℝ≥0∞),
        (∀ j, Measurable (u j)) → (∀ j, MemLp (g j) p volume) →
        (∀ j x, u j x ≤ (D : ℝ≥0∞) * ∑ r ∈ offsets N, blockMax (g (j + r)) x) →
        analysisBesovNorm s p q u ≤ (A : ℝ≥0∞) * MixedKernelBounds.besovNorm p q s g := by
  obtain ⟨K, hK, hmax⟩ := blockMax_lp d hd p hp hpt
  let A : ℝ≥0 := ((offsets N).card : ℝ≥0) * (bandWeight s N * (D * K))
  have hcard : (0 : ℝ≥0) < ((offsets N).card : ℝ≥0) := by
    exact_mod_cast Finset.card_pos.mpr (offsets_nonempty N)
  have hA : 0 < A := mul_pos hcard (mul_pos (bandWeight_pos s N) (mul_pos hD hK))
  refine ⟨A, hA, fun g u hu hg hpoint => ?_⟩
  change eLpNorm (fun j => dyadicWeight s j * eLpNorm (u j) p volume) q Measure.count ≤ _
  simp only [MixedKernelBounds.besovNorm, Specs.FourierAN06.Scales.MixedKernelBounds.besovNorm]
  rw [show (A : ℝ≥0∞) =
      ((offsets N).card : ℝ≥0∞) * (bandWeight s N * (D * K) : ℝ≥0) by
    simp [A]]
  have hw (j : ℤ) :
      eLpNorm (u j) p volume ≤ ∑ r ∈ offsets N, (D * K : ℝ≥0) * eLpNorm (g (j + r)) p volume := by
    let f (r : ℤ) (x : Euclidean d) := (D : ℝ≥0∞) * blockMax (g (j + r)) x
    calc
      _ ≤ eLpNorm (∑ r ∈ offsets N, f r) p volume := by
        apply eLpNorm_mono_enorm (hu j).aestronglyMeasurable
        simpa only [enorm_eq_self, Finset.sum_apply, f, ← Finset.mul_sum] using hpoint j
      _ ≤ ∑ r ∈ offsets N, eLpNorm (f r) p volume := eLpNorm_sum_le hp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r _
        rw [show f r = fun x => (D : ℝ≥0∞) * blockMax (g (j + r)) x from rfl,
          eLpNorm_const_mul_ennreal (blockMax_measurable hd _).aestronglyMeasurable,
          ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (hmax (g (j + r)) (hg (j + r))) _
  apply count_norm_band hq (offsets N) (↑(bandWeight s N * (D * K)))
    (fun j => dyadicWeight s j * eLpNorm (g j) p volume)
  intro j
  apply (mul_le_mul_right (hw j) _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  exact (mul_le_mul_left (dyadicWeight_le (s := s) hr j) _).trans_eq (by
    simp only [ENNReal.coe_mul]
    ac_rfl)

private theorem analysisTriebelLizorkinNorm_bound (d : ℕ) (hd : 0 < d) (s : ℝ) (p q : ℝ≥0∞)
    (hp : 1 ≤ p) (hpt : p < ∞) (hq : 1 ≤ q) (N : ℕ) (D : ℝ≥0) (hD : 0 < D) :
    ∃ A : ℝ≥0, 0 < A ∧
      ∀ (g : ℤ → Euclidean d → ℂ) (u : ℤ → Euclidean d → ℝ≥0∞),
        (∀ j, Measurable (u j)) → (∀ j, Continuous (g j)) →
        (∀ j x, u j x ≤ (D : ℝ≥0∞) * ∑ r ∈ offsets N, blockMax (g (j + r)) x) →
        MixedKernelBounds.triebelLizorkinNorm p q s g < ∞ →
        analysisTriebelLizorkinNorm s p q u ≤
          (A : ℝ≥0∞) * MixedKernelBounds.triebelLizorkinNorm p q s g := by
  obtain ⟨K, hK, hmax⟩ := blockMax_triebelLizorkin d hd s p q hp hpt hq
  let E : ℝ≥0 := ((offsets N).card : ℝ≥0) * (bandWeight s N * D)
  have hcard : (0 : ℝ≥0) < ((offsets N).card : ℝ≥0) := by
    exact_mod_cast Finset.card_pos.mpr (offsets_nonempty N)
  have hE : 0 < E := mul_pos hcard (mul_pos (bandWeight_pos s N) hD)
  refine ⟨E * K, mul_pos hE hK, fun g u hu hg hpoint hfin => ?_⟩
  let v (j : ℤ) (x : Euclidean d) := dyadicWeight s j * blockMax (g j) x
  let w (j : ℤ) (x : Euclidean d) := dyadicWeight s j * u j x
  have hvm : ∀ j, AEMeasurable (v j) volume := fun j =>
    (blockMax_measurable hd _).aemeasurable.const_mul _
  have hwm : ∀ j, AEMeasurable (w j) volume := fun j => (hu j).aemeasurable.const_mul _
  have hq0 := (zero_lt_one.trans_le hq).ne'
  have hw (x : Euclidean d) :
      eLpNorm (fun j => w j x) q Measure.count ≤
      (E : ℝ≥0∞) * eLpNorm (fun j => v j x) q Measure.count := by
    rw [show (E : ℝ≥0∞) = ((offsets N).card : ℝ≥0∞) *
      ((bandWeight s N : ℝ≥0∞) * D) by simp [E]]
    refine count_norm_band hq (offsets N) ((bandWeight s N : ℝ≥0∞) * D) _ _ ?_
    intro j
    refine (mul_le_mul_right (hpoint j x) (dyadicWeight s j)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    exact (mul_le_mul_left (dyadicWeight_le (s := s) hr j) _).trans_eq (by
      dsimp [v]
      ac_rfl)
  change eLpNorm (fun x => eLpNorm (fun j => w j x) q Measure.count) p volume ≤ _
  calc
    _ ≤ eLpNorm (fun x => (E : ℝ≥0∞) * eLpNorm (fun j => v j x) q Measure.count) p volume := by
      apply eLpNorm_mono_enorm (count_norm_aemeasurable hwm hq0).aestronglyMeasurable
      simpa only [enorm_eq_self] using hw
    _ ≤ _ := by
      rw [eLpNorm_const_mul_ennreal (count_norm_aemeasurable hvm hq0).aestronglyMeasurable,
        show (↑(E * K) : ℝ≥0∞) = (E : ℝ≥0∞) * K from ENNReal.coe_mul E K, mul_assoc]
      exact mul_le_mul_right (hmax g hg hfin) _

/-- Each active block has its original distributional symbol and the indicated frequency band. -/
private def HasBlocks (inhomogeneous : Bool) (M : ℕ) (g : ℤ → Euclidean d → ℂ) : Prop :=
  ∀ l : ℤ, (g l = 0) ∨
    ((inhomogeneous = true → 0 ≤ l) ∧ ∃ a : CompactSymbol d, ∃ T : Tempered.Distribution d,
      g l = blockFun a T ∧ tsupport (a : Euclidean d → ℂ) ⊆ scaleBand d inhomogeneous M l)

/-- At each active level the step function comes from the finite block pairings
of the basis tests at that level. -/
private def HasCoefficientSteps (U : BinaryType d → Schwartz d) (N : ℕ)
    (g : ℤ → Euclidean d → ℂ) (u : ℤ → Euclidean d → ℝ≥0∞) : Prop :=
  ∀ j, u j = 0 ∨
    ∃ (ε : Type) (inst : Fintype ε) (encode : ε → BinaryType d), Function.Injective encode ∧
      ∃ c : ε → Translation d → ℂ, u j = @coefficientStep d ε inst j c ∧
        ∀ e k, c e k = ∑ r ∈ offsets N, ∫ y, dyadicSchwartz j k (U (encode e)) y * g (j + r) y

private theorem HasBlocks.continuous {b : Bool} {M : ℕ} {g : ℤ → Euclidean d → ℂ}
    (h : HasBlocks b M g) (j : ℤ) : Continuous (g j) := by
  rcases h j with heq | ⟨_, a, T, heq, _⟩
  · rw [heq]
    exact continuous_const
  · rw [heq]
    exact (blockFun_temperate a T).1.continuous

private theorem HasBlocks.frequencySupportIn {b : Bool} {M : ℕ}
    {g : ℤ → Euclidean d → ℂ} (h : HasBlocks b M g) (j : ℤ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hmem : MemLp (g j) p volume) :
    frequencySupportIn (hmem.toLp (g j)) ((2 : ℝ) ^ M * (2 : ℝ) ^ j) := by
  rcases h j with heq | ⟨_, a, T, heq, ha⟩
  · revert hmem
    rw [heq]
    intro hmem v _
    change Tempered.fourier d (Tempered.regularLp (hmem.toLp 0)) v = 0
    rw [MemLp.toLp_zero, map_zero, map_zero, zero_apply]
  · revert hmem
    rw [heq]
    exact fun hmem => blockFun_frequencySupportIn_band a T hmem ha

private theorem waveletNorm_bounds (d : ℕ) (hd : 0 < d) (U : BinaryType d → Schwartz d)
    (M : ℕ) (s : ℝ) (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p < ∞) (hq : 1 ≤ q) :
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧
      ∀ (b : Bool) (g : ℤ → Euclidean d → ℂ) (u : ℤ → Euclidean d → ℝ≥0∞),
        HasBlocks b M g → HasCoefficientSteps U (M + M) g u →
        (MixedKernelBounds.besovNorm p q s g < ∞ →
          analysisBesovNorm s p q u ≤ (A : ℝ≥0∞) * MixedKernelBounds.besovNorm p q s g) ∧
        (MixedKernelBounds.triebelLizorkinNorm p q s g < ∞ →
          analysisTriebelLizorkinNorm s p q u ≤
            (B : ℝ≥0∞) * MixedKernelBounds.triebelLizorkinNorm p q s g) := by
  classical
  let : Fact (1 ≤ p) := ⟨hp⟩
  let a := analysisExponent d
  let N := M + M
  obtain ⟨H, hH, hpeetre⟩ := PeetreMaximal.bandLimitedEstimate d hd a ((2 : ℝ) ^ M)
    (analysisExponent_gt d) (by positivity)
  obtain ⟨L, hL, hsample⟩ := scaled_pairing_bound d hd U N
  let D : ℝ≥0 := (Fintype.card (BinaryType d) : ℝ≥0) * L * H.toNNReal
  have hcard : (0 : ℝ≥0) < (Fintype.card (BinaryType d) : ℝ≥0) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩ : 0 < Fintype.card (BinaryType d))
  have hD : 0 < D := mul_pos (mul_pos hcard hL) (Real.toNNReal_pos.mpr hH)
  obtain ⟨A, hA, hBnorm⟩ := analysisBesovNorm_bound d hd s p q hp hpt hq N D hD
  obtain ⟨B, hB, hFnorm⟩ := analysisTriebelLizorkinNorm_bound d hd s p q hp hpt hq N D hD
  refine ⟨A, B, hA, hB, fun b g u hg hu => ?_⟩
  have hcont := hg.continuous
  have humeas (j : ℤ) : Measurable (u j) := by
    rcases hu j with heq | ⟨ε, inst, _, _, c, heq, _⟩
    · rw [heq]
      exact measurable_const
    · let : Fintype ε := inst
      rw [heq]
      exact coefficientStep_measurable j c
  have hpoint (hmem : ∀ j, MemLp (g j) p volume) (j : ℤ) (x : Euclidean d) :
      u j x ≤ (D : ℝ≥0∞) * ∑ r ∈ offsets N, blockMax (g (j + r)) x := by
    have hblock (l : ℤ) : (∃ B : ℝ, ∀ y, ‖g l y‖ ≤ B) ∧
        ∀ y, peetre l a (g l) y ≤ ENNReal.ofReal H * blockMax (g l) y := by
      obtain ⟨v, hvg, hvs, hvB, hv⟩ := hpeetre l p ((hmem l).toLp (g l))
        (hg.frequencySupportIn l (hmem l))
      have heq : v = g l := (hvs.continuous.ae_eq_iff_eq volume (hcont l)).mp
        (hvg.trans (MemLp.coeFn_toLp (hmem l)))
      rw [heq] at hvB hv
      exact ⟨hvB, fun y => (hv y).2⟩
    rcases hu j with heq | ⟨ε, inst, encode, he, c, heq, hcoeff⟩
    · rw [heq]
      exact bot_le
    · let : Fintype ε := inst
      rw [heq]
      have hlocal (e : ε) (k : Translation d) (y : Euclidean d) (hy : y ∈ waveletCube j k) :
          dyadicWeight ((d : ℝ) / 2) j * ‖c e k‖ₑ ≤
            (L : ℝ≥0∞) * ∑ r ∈ offsets N, peetre (j + r) a (g (j + r)) y := by
        rw [hcoeff]
        exact hsample g hcont (fun l => (hblock l).1) j (encode e) k y hy
      refine (coefficientStep_bound encode he j c _ hlocal x).trans ?_
      calc
        _ ≤ (Fintype.card (BinaryType d) : ℝ≥0∞) *
            ((L : ℝ≥0∞) * ∑ r ∈ offsets N, ENNReal.ofReal H * blockMax (g (j + r)) x) := by
          gcongr with r _
          exact (hblock (j + r)).2 x
        _ = _ := by
          rw [← Finset.mul_sum]
          simp [D, mul_assoc, ENNReal.ofNNReal_toNNReal]
  have hq0 := (zero_lt_one.trans_le hq).ne'
  constructor
  · intro hfin
    have hmem := MixedKernelBounds.memLp_of_besovNorm_lt_top hq0 hfin
    exact hBnorm g u humeas hmem (hpoint hmem)
  · intro hfin
    have hmem : ∀ j, MemLp (g j) p volume := fun j =>
      MixedKernelBounds.memLp_of_triebelLizorkinNorm_lt_top hq0 hfin j (hcont j).aestronglyMeasurable
    exact hFnorm g u humeas hcont (hpoint hmem) hfin

private theorem inhomogeneousBesovNorm_eq_extendLevels
    (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞) (T : Tempered.Distribution d)
    (hq : q ≠ 0) (hqt : q ≠ ⊤) :
    inhomogeneousBesovNorm r s p q T =
      MixedKernelBounds.besovNorm p q s (extendLevels (fun j => inhomogeneousBlockFun r j T)) := by
  change eLpNorm (fun j : ℕ => dyadicWeight s (j : ℤ) *
      eLpNorm (inhomogeneousBlockFun r j T) p volume) q Measure.count =
    eLpNorm (fun j : ℤ => dyadicWeight s j *
      eLpNorm (extendLevels (fun n => inhomogeneousBlockFun r n T) j) p volume) q Measure.count
  rw [← count_norm_extendLevels _ hq hqt]
  congr 1
  funext j
  cases j <;> simp [extendLevels]

private theorem inhomogeneousTriebelLizorkinNorm_eq_extendLevels
    (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞) (T : Tempered.Distribution d)
    (hq : q ≠ 0) (hqt : q ≠ ⊤) :
    inhomogeneousTriebelLizorkinNorm r s p q T =
      MixedKernelBounds.triebelLizorkinNorm p q s
        (extendLevels (fun j => inhomogeneousBlockFun r j T)) := by
  change eLpNorm (fun x => eLpNorm (fun j : ℕ =>
      dyadicWeight s (j : ℤ) * ‖inhomogeneousBlockFun r j T x‖ₑ) q Measure.count) p volume =
    eLpNorm (fun x => eLpNorm (fun j : ℤ => dyadicWeight s j *
      ‖extendLevels (fun n => inhomogeneousBlockFun r n T) j x‖ₑ) q Measure.count) p volume
  congr 1
  funext x
  rw [← count_norm_extendLevels _ hq hqt]
  congr 1
  funext j
  cases j <;> simp [extendLevels]

private theorem analysisBesovNorm_extendLevels (s : ℝ) (p q : ℝ≥0∞)
    (u : ℕ → Euclidean d → ℝ≥0∞) (hq : q ≠ 0) (hqt : q < ⊤) :
    analysisBesovNorm s p q (extendLevels u) =
      coefficientBesovExpression (fun j : ℕ => (j : ℤ)) s p q u := by
  change eLpNorm (fun j : ℤ => dyadicWeight s j * eLpNorm (extendLevels u j) p volume)
    q Measure.count = Specs.FourierAN06.Scales.coefficientSequenceNorm q
      (fun j : ℕ => dyadicWeight s (j : ℤ) * eLpNorm (u j) p volume)
  rw [coefficientSequenceNorm_eq_eLpNorm_count _ _ hq hqt, ← count_norm_extendLevels _ hq hqt.ne]
  congr 1
  funext j
  cases j <;> simp [extendLevels]

private theorem analysisTriebelLizorkinNorm_extendLevels (s : ℝ) (p q : ℝ≥0∞)
    (u : ℕ → Euclidean d → ℝ≥0∞) (hq : q ≠ 0) (hqt : q < ⊤) :
    analysisTriebelLizorkinNorm s p q (extendLevels u) =
      coefficientTriebelLizorkinExpression (fun j : ℕ => (j : ℤ)) s p q u := by
  change eLpNorm (fun x => eLpNorm (fun j : ℤ => dyadicWeight s j * extendLevels u j x)
    q Measure.count) p volume = eLpNorm (fun x =>
      Specs.FourierAN06.Scales.coefficientSequenceNorm q
        (fun j : ℕ => dyadicWeight s (j : ℤ) * u j x)) p volume
  congr 1
  funext x
  rw [coefficientSequenceNorm_eq_eLpNorm_count _ _ hq hqt, ← count_norm_extendLevels _ hq hqt.ne]
  congr 1
  funext j
  cases j <;> simp [extendLevels]

private theorem analysisBesovNorm_eq (s : ℝ) (p q : ℝ≥0∞) (u : ℤ → Euclidean d → ℝ≥0∞)
    (hq : q ≠ 0) (hqt : q < ⊤) :
    analysisBesovNorm s p q u = coefficientBesovExpression id s p q u :=
  (coefficientSequenceNorm_eq_eLpNorm_count q _ hq hqt).symm

private theorem analysisTriebelLizorkinNorm_eq (s : ℝ) (p q : ℝ≥0∞)
    (u : ℤ → Euclidean d → ℝ≥0∞) (hq : q ≠ 0) (hqt : q < ⊤) :
    analysisTriebelLizorkinNorm s p q u = coefficientTriebelLizorkinExpression id s p q u := by
  change eLpNorm (fun x => eLpNorm (fun j : ℤ => dyadicWeight s j * u j x)
    q Measure.count) p volume = eLpNorm (fun x => Specs.FourierAN06.Scales.coefficientSequenceNorm q
      (fun j : ℤ => dyadicWeight s j * u j x)) p volume
  congr 1
  funext x
  exact (coefficientSequenceNorm_eq_eLpNorm_count q _ hq hqt).symm

section Resolutions

variable {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
  {V : ℤ → Submodule ℂ (EuclideanL2 d)}

private theorem homogeneous_blocks_and_steps
    (h : TensorMultiresolution φ ψ U V) (r : HomogeneousResolution d) :
    ∃ M : ℕ, ∀ Q : PolynomialQuotient d,
      HasBlocks false M (fun j => homogeneousBlockFun r j Q) ∧
      HasCoefficientSteps U (M + M) (fun j => homogeneousBlockFun r j Q)
        (homogeneousCoefficientStep (homogeneousCoefficients h Q)) := by
  obtain ⟨b, B, hb, _, hband⟩ := h.annular_support
  obtain ⟨M, hM₁, hM₂⟩ := exists_band_radius (min b r.annular.innerRadius)
    (max B r.annular.outerRadius) (lt_min hb r.annular.innerRadius_pos)
  refine ⟨M, fun Q => ?_⟩
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
  let g : ℤ → Euclidean d → ℂ := fun j => homogeneousBlockFun r j (Submodule.Quotient.mk T)
  have hgeq (j : ℤ) : g j = blockFun (r.annular.toCompactSymbol.dyadicDilate j) T :=
    annularBlockFun_mk r.annular j T
  have hg : HasBlocks false M g := fun j => Or.inr
    ⟨by simp, _, T, hgeq j, annularSymbol_band r.annular j false M
      (hM₁.trans (min_le_right ..)) ((le_max_right ..).trans hM₂)⟩
  refine ⟨hg, fun j => Or.inr ?_⟩
  refine ⟨WaveletType d, inferInstance, Subtype.val, Subtype.val_injective,
    homogeneousSlice (homogeneousCoefficients h (Submodule.Quotient.mk T)) j, rfl, ?_⟩
  intro ε k
  let v := dyadicSchwartz j k (U ε)
  have hv : tsupport (⇑((schwartzFourier d).symm v)) ⊆ scaleBand d false M j := by
    apply affine_wavelet_band h ε false M j k
    intro ξ hξ
    obtain ⟨hlo, hhi⟩ := hband ε (subset_closure hξ)
    exact ⟨hhi.trans ((le_max_left ..).trans hM₂), fun _ => (hM₁.trans (min_le_left ..)).trans hlo⟩
  have hflat := inverseFourier_flat (⟨v, h.affine_moment_cancel ε j k⟩ : momentTests d)
  have hsum := test_blocks_hasSum (fun l => r.annular.toCompactSymbol.dyadicDilate l)
    T v (homogeneous_symbolTest_hasSum r _ hflat)
  have hs : HasSum (fun l => ∫ x, v x * g l x) (T v) := by
    simpa only [hgeq, ← block_pairing] using hsum
  exact pairings_eq_sum_of_offsets false M j (by simp) g v (T v) hv hs hg

private theorem inhomogeneous_wavelet_at_level (j : ℕ) (ε : InhomogeneousLevelType d j)
    (k : Translation d) :
    inhomogeneousWavelet U (inhomogeneousLevelIndex j ε k) =
      dyadicSchwartz (j : ℤ) k (U ε.val) := by
  change Specs.FourierAN06.Scales.inhomogeneousWavelet U
    (Specs.FourierAN06.Scales.inhomogeneousLevelIndex j ε k) = _
  unfold Specs.FourierAN06.Scales.inhomogeneousLevelIndex
  split
  · rename_i hε
    have hzero : j = 0 := ε.property.resolve_right fun h => h hε
    subst j
    simp only [Specs.FourierAN06.Scales.inhomogeneousWavelet, Int.natCast_zero]
    rw [hε]
  · rfl

private theorem inhomogeneous_blocks_and_steps
    (hline : LineFunctions φ ψ) (h : TensorMultiresolution φ ψ U V)
    (r : InhomogeneousResolution d) :
    ∃ M : ℕ, ∀ T : Tempered.Distribution d,
      HasBlocks true M (extendLevels (fun j => inhomogeneousBlockFun r j T)) ∧
      HasCoefficientSteps U (M + M) (extendLevels (fun j => inhomogeneousBlockFun r j T))
        (extendLevels (inhomogeneousCoefficientStep (inhomogeneousCoefficients U T))) := by
  obtain ⟨b, B, hb, _, hband⟩ := h.annular_support
  obtain ⟨B₀, hB₀⟩ := compactSupport_bounded _ (scaling_frequency_compact hline h)
  obtain ⟨C₀, hC₀⟩ := compactSupport_bounded _ r.low.compactSupport
  obtain ⟨M, hM₁, hM₂⟩ := exists_band_radius (min b r.annular.innerRadius)
    (max (max B B₀) (max r.annular.outerRadius C₀)) (lt_min hb r.annular.innerRadius_pos)
  refine ⟨M, fun T => ?_⟩
  let g := extendLevels (fun j => inhomogeneousBlockFun r j T)
  have hg : HasBlocks true M g := by
    intro j
    cases j with
    | negSucc => exact Or.inl rfl
    | ofNat n =>
      refine Or.inr ⟨fun _ => Int.natCast_nonneg n, InhomogeneousResolution.symbol r n, T, rfl, ?_⟩
      cases n with
      | zero =>
        intro ξ hξ
        constructor
        · change ‖ξ‖ ≤ (2 : ℝ) ^ ((0 : ℤ) + (M : ℤ))
          rw [zero_add, zpow_natCast]
          exact (hC₀ ξ hξ).trans ((le_max_right ..).trans ((le_max_right ..).trans hM₂))
        · intro hbad
          simp at hbad
      | succ n =>
        change tsupport (r.annular.toCompactSymbol.dyadicDilate ((n : ℤ) + 1) : Euclidean d → ℂ) ⊆
          scaleBand d true M ((n : ℤ) + 1)
        exact annularSymbol_band r.annular _ true M (hM₁.trans (min_le_right ..))
          ((le_max_left ..).trans ((le_max_right ..).trans hM₂))
  refine ⟨hg, fun j => ?_⟩
  cases j with
  | negSucc => exact Or.inl rfl
  | ofNat n =>
    refine Or.inr ⟨InhomogeneousLevelType d n, inferInstance, Subtype.val, Subtype.val_injective,
      inhomogeneousSlice (inhomogeneousCoefficients U T) n, rfl, ?_⟩
    intro ε k
    let v := dyadicSchwartz (n : ℤ) k (U ε.val)
    have hv : tsupport (⇑((schwartzFourier d).symm v)) ⊆ scaleBand d true M n := by
      apply affine_wavelet_band h ε.val true M n k
      intro ξ hξ
      by_cases hε : ε.val = fun _ => false
      · have hn : n = 0 := ε.property.resolve_right fun hne => hne hε
        rw [hε] at hξ
        exact ⟨(hB₀ ξ (subset_closure hξ)).trans
          ((le_max_right ..).trans ((le_max_left ..).trans hM₂)), by simp [hn]⟩
      · obtain ⟨hlo, hhi⟩ := hband ⟨ε.val, hε⟩ (subset_closure hξ)
        exact ⟨hhi.trans ((le_max_left ..).trans ((le_max_left ..).trans hM₂)),
          fun _ => (hM₁.trans (min_le_left ..)).trans hlo⟩
    have hsum := test_blocks_hasSum (InhomogeneousResolution.symbol r) T v
      (inhomogeneous_symbolTest_hasSum r ((schwartzFourier d).symm v))
    have hsum' : HasSum (extendLevels (fun l : ℕ => ∫ x, v x * inhomogeneousBlockFun r l T x)) (T v) := by
      rw [extendLevels_eq_extend, hasSum_extend_zero Int.ofNat_injective]
      simpa only [block_pairing, inhomogeneousBlockFun,
        Specs.FourierAN06.Scales.inhomogeneousBlockFun] using hsum
    have heq : (fun l : ℤ => ∫ x, v x * g l x) =
        extendLevels (fun l : ℕ => ∫ x, v x * inhomogeneousBlockFun r l T x) := by
      funext l
      cases l <;> simp [g, extendLevels]
    have hs : HasSum (fun l : ℤ => ∫ x, v x * g l x) (T v) := heq ▸ hsum'
    change T (inhomogeneousWavelet U (inhomogeneousLevelIndex n ε k)) = _
    rw [inhomogeneous_wavelet_at_level]
    exact pairings_eq_sum_of_offsets true M n (fun _ => Int.natCast_nonneg n) g v (T v) hv hs hg

end Resolutions

/-- Analysis into the homogeneous Besov coefficient space. -/
theorem homogeneousWaveletBesovAnalysis :
    Specs.FourierAN06.Scales.homogeneousWaveletBesovAnalysisType := by
  intro d φ ψ U V hd h r s p q hp hpt hq hqt
  obtain ⟨M, hdata⟩ := homogeneous_blocks_and_steps h r
  obtain ⟨A, _, hA, _, hnorm⟩ := waveletNorm_bounds d hd U M s p q hp hpt hq
  refine ⟨A, hA, fun Q hfin => ?_⟩
  obtain ⟨hg, hu⟩ := hdata Q
  have hb := (hnorm false _ _ hg hu).1 hfin
  rw [analysisBesovNorm_eq _ _ _ _ (zero_lt_one.trans_le hq).ne' hqt] at hb
  exact hb

/-- Analysis into the homogeneous Triebel–Lizorkin coefficient space. -/
theorem homogeneousWaveletTriebelLizorkinAnalysis :
    Specs.FourierAN06.Scales.homogeneousWaveletTriebelLizorkinAnalysisType := by
  intro d φ ψ U V hd h r s p q hp hpt hq hqt
  obtain ⟨M, hdata⟩ := homogeneous_blocks_and_steps h r
  obtain ⟨_, A, _, hA, hnorm⟩ := waveletNorm_bounds d hd U M s p q hp hpt hq
  refine ⟨A, hA, fun Q hfin => ?_⟩
  obtain ⟨hg, hu⟩ := hdata Q
  have hf := (hnorm false _ _ hg hu).2 hfin
  rw [analysisTriebelLizorkinNorm_eq _ _ _ _ (zero_lt_one.trans_le hq).ne' hqt] at hf
  exact hf

/-- Analysis into the inhomogeneous Besov coefficient space. -/
theorem inhomogeneousWaveletBesovAnalysis :
    Specs.FourierAN06.Scales.inhomogeneousWaveletBesovAnalysisType := by
  intro d φ ψ U V hd hline h r s p q hp hpt hq hqt
  obtain ⟨M, hdata⟩ := inhomogeneous_blocks_and_steps hline h r
  obtain ⟨A, _, hA, _, hnorm⟩ := waveletNorm_bounds d hd U M s p q hp hpt hq
  refine ⟨A, hA, fun T hfin => ?_⟩
  obtain ⟨hg, hu⟩ := hdata T
  have hqz := (zero_lt_one.trans_le hq).ne'
  have heq := inhomogeneousBesovNorm_eq_extendLevels r s p q T hqz hqt.ne
  change inhomogeneousBesovNorm r s p q T < ⊤ at hfin
  rw [heq] at hfin
  have hb := (hnorm true _ _ hg hu).1 hfin
  rw [analysisBesovNorm_extendLevels _ _ _ _ hqz hqt, ← heq] at hb
  exact hb

/-- Analysis into the inhomogeneous Triebel–Lizorkin coefficient space. -/
theorem inhomogeneousWaveletTriebelLizorkinAnalysis :
    Specs.FourierAN06.Scales.inhomogeneousWaveletTriebelLizorkinAnalysisType := by
  intro d φ ψ U V hd hline h r s p q hp hpt hq hqt
  obtain ⟨M, hdata⟩ := inhomogeneous_blocks_and_steps hline h r
  obtain ⟨_, A, _, hA, hnorm⟩ := waveletNorm_bounds d hd U M s p q hp hpt hq
  refine ⟨A, hA, fun T hfin => ?_⟩
  obtain ⟨hg, hu⟩ := hdata T
  have hqz := (zero_lt_one.trans_le hq).ne'
  have heq := inhomogeneousTriebelLizorkinNorm_eq_extendLevels r s p q T hqz hqt.ne
  change inhomogeneousTriebelLizorkinNorm r s p q T < ⊤ at hfin
  rw [heq] at hfin
  have hf := (hnorm true _ _ hg hu).2 hfin
  rw [analysisTriebelLizorkinNorm_extendLevels _ _ _ _ hqz hqt, ← heq] at hf
  exact hf

end FourierAN06.Scales
