import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.Lifting
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.PolynomialQuotient
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSignedSymbols
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HomogeneousFourier
import Mathlib.Analysis.Asymptotics.Lemmas
import Batteries.Tactic.OpenPrivate

/-! Lifting by powers of the Bessel and homogeneous Fourier symbols. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

namespace FourierAN06.Scales.Lifting

open Specs.AN06.Fourier
open Specs.FourierAN06.Scales.Lifting
open AN06.FunctionSpaces (besselPotential besselPotential_comp besselPotential_zero)
open ExpandedFA.PartIV.HomogeneousFourier (degreeFactor homogeneous_kernel_derivative_norm_bound)

noncomputable section

variable {d : ℕ}

theorem besselInverses : besselInversesType := by
  intro d t
  have hc (a b : ℝ) (h : a + b = 0) (T : Tempered.Distribution d) :
      besselPotential a (besselPotential b T) = T := by
    change (besselPotential a ∘L besselPotential b) T = T
    rw [besselPotential_comp, h, besselPotential_zero, ContinuousLinearMap.id_apply]
  exact ⟨hc (-t) t (neg_add_cancel t), hc t (-t) (add_neg_cancel t)⟩

/-- The Bessel potential and its negative-order inverse on tempered distributions. -/
def besselPotentialEquiv (t : ℝ) : Tempered.Distribution d ≃L[ℂ] Tempered.Distribution d where
  toFun := besselPotential t
  invFun := besselPotential (-t)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := (besselInverses d t).1
  right_inv := (besselInverses d t).2
  continuous_toFun := (besselPotential t).continuous
  continuous_invFun := (besselPotential (-t)).continuous

private theorem homogeneousSymbol_scale (t : ℝ) {a : ℝ} (ha : 0 < a) (x : Euclidean d) :
    homogeneousSymbol t (a • x) = (a ^ t : ℝ) * homogeneousSymbol t x := by
  unfold homogeneousSymbol
  rw [norm_smul, Real.norm_of_nonneg ha.le, ← Complex.ofReal_mul,
    show 2 * Real.pi * (a * ‖x‖) = a * (2 * Real.pi * ‖x‖) by ring,
    Real.mul_rpow ha.le (by positivity)]

private theorem homogeneousSymbol_smooth (t : ℝ) {x : Euclidean d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (homogeneousSymbol t) x := by
  have h : ContDiffAt ℝ ∞ (fun y : Euclidean d => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hp : 2 * Real.pi * ‖x‖ ≠ 0 := by positivity
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_const.mul h).rpow_const_of_ne hp)

private theorem homogeneousSymbol_jet_bound (d : ℕ) (t : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euclidean d, x ≠ 0 →
      ‖iteratedFDeriv ℝ n (homogeneousSymbol t) x‖ ≤ C * ‖x‖ ^ (t - (n : ℝ)) := by
  apply homogeneous_kernel_derivative_norm_bound (z := (t : ℂ))
  · intro x hx
    exact (homogeneousSymbol_smooth t hx).contDiffWithinAt
  · intro a ha x _
    rw [homogeneousSymbol_scale t ha]
    congr 1
    unfold degreeFactor
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos ha]

/-- Flatness makes any positive power of the radius available, with a bound
by a single higher derivative seminorm. -/
private theorem flatJet_bound (v : Schwartz d)
    (hv : ∀ n, iteratedFDeriv ℝ n (v : Euclidean d → ℂ) 0 = 0)
    (m n : ℕ) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ n (v : Euclidean d → ℂ) x‖ ≤
      SchwartzMap.seminorm ℝ 0 (n + m) v * ‖x‖ ^ m := by
  induction m generalizing n x with
  | zero =>
    simpa only [add_zero, pow_zero, mul_one] using
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ v n x
  | succ m ih =>
    let f := iteratedFDeriv ℝ n (v : Euclidean d → ℂ)
    let R := ‖x‖
    have hs : ContDiff ℝ ∞ f := v.smooth'.iteratedFDeriv_right (by simp)
    have hderiv (y : Euclidean d) (hy : y ∈ Metric.closedBall 0 R) :
        ‖fderiv ℝ f y‖ ≤ SchwartzMap.seminorm ℝ 0 (n + (m + 1)) v * R ^ m := by
      have hy' : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hy
      have h := ih (n + 1) y
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at h
      rw [show n + (m + 1) = n + 1 + m by omega]
      exact h.trans (by gcongr)
    have h := (convex_closedBall (0 : Euclidean d) R).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hs.differentiable (by simp) y) hderiv
      (x := (0 : Euclidean d)) (y := x) (by simp [R]) (by simp [R])
    change ‖f x - f 0‖ ≤ _ at h
    simpa only [f, hv, sub_zero, R, pow_succ, mul_assoc] using h

private def multipliedFlat (t : ℝ) (v : Schwartz d) : Euclidean d → ℂ :=
  fun x => homogeneousSymbol t x * v x

private theorem multipliedFlat_smoothAt (t : ℝ) (v : Schwartz d)
    {x : Euclidean d} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (multipliedFlat t v) x :=
  (homogeneousSymbol_smooth t hx).mul v.smooth'.contDiffAt

private theorem multipliedFlat_leibniz (t : ℝ) (v : Schwartz d) (n : ℕ)
    {x : Euclidean d} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ n (multipliedFlat t v) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (homogeneousSymbol t) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (v : Euclidean d → ℂ) x‖ := by
  let U : Set (Euclidean d) := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hxU : x ∈ U := hx
  have hm (k : ℕ) (f : Euclidean d → ℂ) :
      iteratedFDerivWithin ℝ k f U x = iteratedFDeriv ℝ k f x :=
    iteratedFDerivWithin_of_isOpen k hU hxU
  have hd : ContDiffOn ℝ ∞ (homogeneousSymbol t : Euclidean d → ℂ) U :=
    fun _ hy => (homogeneousSymbol_smooth t hy).contDiffWithinAt
  have h := norm_iteratedFDerivWithin_mul_le hd v.smooth'.contDiffOn hU.uniqueDiffOn hxU
    (n := n) (by simp)
  simpa only [hm] using! h

private theorem multipliedFlat_near (t : ℝ) (m n : ℕ) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (v : Schwartz d),
      (∀ i, iteratedFDeriv ℝ i (v : Euclidean d → ℂ) 0 = 0) →
      ∀ x : Euclidean d, x ≠ 0 → ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (multipliedFlat t v) x‖ ≤
        (∑ i ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ 0 (n - i + L + m) v) *
        C * ‖x‖ ^ m := by
  obtain ⟨L, hL⟩ := exists_nat_ge (|t| + (n : ℝ))
  choose D hD hbound using homogeneousSymbol_jet_bound d t
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hD i))
  refine ⟨L, C, hC, ?_⟩
  intro v hv x hx hsmall
  have hr := norm_pos_iff.mpr hx
  let P := ∑ i ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ 0 (n - i + L + m) v
  have hPi (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      SchwartzMap.seminorm ℝ 0 (n - i + L + m) v ≤ P :=
    Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 (n - j + L + m) v)
      (fun j _ => apply_nonneg _ _) hi
  calc
    _ ≤ _ := multipliedFlat_leibniz t v n hx
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D i * P * ‖x‖ ^ m := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range_succ_iff.mp hi)
      have hexp : -(L : ℝ) ≤ t - i := by
        have := neg_abs_le t
        linarith
      have hs := (hbound i x hx).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hsmall hexp) (hD i))
      have hv' := flatJet_bound v hv (L + m) (n - i) x
      rw [← Nat.add_assoc] at hv'
      have heq : ‖x‖ ^ (-(L : ℝ)) * ‖x‖ ^ (L + m) = ‖x‖ ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_add, neg_add_cancel_left,
          Real.rpow_natCast]
      calc
        _ ≤ (n.choose i : ℝ) * (D i * ‖x‖ ^ (-(L : ℝ))) *
            (P * ‖x‖ ^ (L + m)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
            (hv'.trans (mul_le_mul_of_nonneg_right (hPi i hi) (by positivity)))
            (norm_nonneg _) ?_
          exact mul_nonneg (by positivity) (mul_nonneg (hD i) (by positivity))
        _ = _ := by rw [show ∀ a b c e f : ℝ, a * (b * c) * (e * f) =
               a * b * e * (c * f) by intros; ring, heq]
    _ = P * C * ‖x‖ ^ m := by simp only [C, ← Finset.sum_mul]; ring

private theorem multipliedFlat_far (t : ℝ) (k n : ℕ) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (v : Schwartz d) (x : Euclidean d), 1 ≤ ‖x‖ →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (multipliedFlat t v) x‖ ≤
        (∑ i ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ (k + L) (n - i) v) * C := by
  obtain ⟨L, hL⟩ := exists_nat_ge t
  choose D hD hbound using homogeneousSymbol_jet_bound d t
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hD i))
  refine ⟨L, C, hC, ?_⟩
  intro v x hx
  have hr : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  let P := ∑ i ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ (k + L) (n - i) v
  have hPi (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      SchwartzMap.seminorm ℝ (k + L) (n - i) v ≤ P :=
    Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ (k + L) (n - j) v)
      (fun j _ => apply_nonneg _ _) hi
  calc
    _ ≤ ‖x‖ ^ k * _ := mul_le_mul_of_nonneg_left
      (multipliedFlat_leibniz t v n (norm_pos_iff.mp hr)) (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D i * P := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hexp : t - (i : ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have hs := (hbound i x (norm_pos_iff.mp hr)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hexp) (hD i))
      rw [Real.rpow_natCast] at hs
      calc
        _ ≤ ‖x‖ ^ k * ((n.choose i : ℝ) * (D i * ‖x‖ ^ L) *
            ‖iteratedFDeriv ℝ (n - i) (v : Euclidean d → ℂ) x‖) := by gcongr
        _ = (n.choose i : ℝ) * D i *
              (‖x‖ ^ (k + L) * ‖iteratedFDeriv ℝ (n - i) (v : Euclidean d → ℂ) x‖) := by
          rw [pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((SchwartzMap.le_seminorm ℝ (k + L) (n - i) v x).trans (hPi i hi))
          (mul_nonneg (by positivity) (hD i))
    _ = P * C := by simp only [C, ← Finset.sum_mul]; ring

private theorem multipliedFlat_hasFDerivAt_zero (t : ℝ) (v : Schwartz d)
    (hv : ∀ i, iteratedFDeriv ℝ i (v : Euclidean d → ℂ) 0 = 0) (n : ℕ)
    (hz : iteratedFDeriv ℝ n (multipliedFlat t v) 0 = 0) :
    HasFDerivAt (iteratedFDeriv ℝ n (multipliedFlat t v))
      (0 : Euclidean d →L[ℝ] (Euclidean d [×n]→L[ℝ] ℂ)) 0 := by
  obtain ⟨L, C, _, h⟩ := multipliedFlat_near (d := d) t 2 n
  let D := (∑ i ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ 0 (n - i + L + 2) v) * C
  have hO : Asymptotics.IsBigO (𝓝 (0 : Euclidean d))
      (iteratedFDeriv ℝ n (multipliedFlat t v)) (fun x => ‖x‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound D ?_
    have hn : ∀ᶠ x : Euclidean d in 𝓝 0, ‖x‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [hn] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hz]
    · simpa only [D, Real.norm_of_nonneg (sq_nonneg ‖x‖)] using h v hv x hx0 hx.le
  apply HasFDerivAt.of_isLittleO
  simpa only [hz, sub_zero, zero_apply] using
    hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by decide : 1 < 2))

private theorem multipliedFlat_jet_zero (t : ℝ) (v : Schwartz d)
    (hv : ∀ i, iteratedFDeriv ℝ i (v : Euclidean d → ℂ) 0 = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (multipliedFlat t v) 0 = 0 := by
  induction n with
  | zero =>
    have hv0 : v 0 = 0 := by
      have h := congrArg (fun A : Euclidean d [×0]→L[ℝ] ℂ => A 0) (hv 0)
      simpa only [iteratedFDeriv_zero_apply, zero_apply] using h
    ext w
    simp [multipliedFlat, hv0]
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      (multipliedFlat_hasFDerivAt_zero t v hv n ih).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Euclidean d)
      ℂ).symm.toLinearEquiv.map_zero

private theorem multipliedFlat_smooth (t : ℝ) (v : Schwartz d)
    (hv : ∀ i, iteratedFDeriv ℝ i (v : Euclidean d → ℂ) 0 = 0) :
    ContDiff ℝ ∞ (multipliedFlat t v) := by
  have h (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (multipliedFlat t v)) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact (multipliedFlat_hasFDerivAt_zero t v hv n
        (multipliedFlat_jet_zero t v hv n)).differentiableAt
    · exact ((multipliedFlat_smoothAt t v hx).iteratedFDeriv_right
        (m := 1) (by simp)).differentiableAt (by simp)
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun n _ => (h n).continuous, fun n _ => h n⟩

private theorem multipliedFlat_seminorm_bound (t : ℝ) (k n : ℕ) :
    ∃ (P : Seminorm ℝ (Schwartz d)), Continuous P ∧
      ∀ (v : Schwartz d), (∀ i, iteratedFDeriv ℝ i (v : Euclidean d → ℂ) 0 = 0) →
      ∀ x : Euclidean d,
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (multipliedFlat t v) x‖ ≤ P v := by
  obtain ⟨L, C, hC, hnear⟩ := multipliedFlat_near (d := d) t 0 n
  obtain ⟨K, D, hD, hfar⟩ := multipliedFlat_far (d := d) t k n
  let c : ℝ≥0 := NNReal.mk C hC
  let e : ℝ≥0 := NNReal.mk D hD
  let P : Seminorm ℝ (Schwartz d) :=
    c • (∑ i ∈ Finset.range (n + 1),
      SchwartzMap.seminorm ℝ (E := Euclidean d) (F := ℂ) 0 (n - i + L))
  let Q : Seminorm ℝ (Schwartz d) :=
    e • (∑ i ∈ Finset.range (n + 1),
      SchwartzMap.seminorm ℝ (E := Euclidean d) (F := ℂ) (k + K) (n - i))
  have hc (a b : ℕ) : Continuous (SchwartzMap.seminorm ℝ a b :
      Schwartz d → ℝ) :=
    (schwartz_withSeminorms ℝ (Euclidean d) ℂ).continuous_seminorm (a, b)
  refine ⟨P + Q, ?_, ?_⟩
  · change Continuous fun v => (P + Q) v
    simp only [P, Q, add_apply, smul_apply, sum_apply]
    exact ((continuous_finsetSum (Finset.range (n + 1)) fun i _ => hc 0 (n - i + L)).const_smul c).add
      ((continuous_finsetSum (Finset.range (n + 1)) fun i _ => hc (k + K) (n - i)).const_smul e)
  intro v hv x
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [multipliedFlat_jet_zero t v hv n, norm_zero, mul_zero]
    exact apply_nonneg (P + Q) v
  by_cases hs : ‖x‖ ≤ 1
  · have hp := pow_le_one₀ (norm_nonneg x) hs (n := k)
    have hb := hnear v hv x hx hs
    rw [pow_zero, mul_one] at hb
    refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans (hb.trans ?_)
    simpa only [P, add_apply, smul_apply, sum_apply, add_zero,
      c, NNReal.smul_def, NNReal.coe_mk, smul_eq_mul, mul_comm C] using
      (le_add_of_nonneg_right (apply_nonneg Q v) : P v ≤ P v + Q v)
  · refine (hfar v x (le_of_not_ge hs)).trans ?_
    simpa only [Q, add_apply, smul_apply, sum_apply,
      e, NNReal.smul_def, NNReal.coe_mk, smul_eq_mul, mul_comm D] using
      (le_add_of_nonneg_left (apply_nonneg P v) : Q v ≤ P v + Q v)

private theorem mem_momentTests_iff_invFourier_flat (v : Schwartz d) :
    v ∈ momentTests d ↔
      ∀ n : ℕ, iteratedFDeriv ℝ n ((schwartzFourier d).symm v : Euclidean d → ℂ) 0 = 0 := by
  rw [mem_momentTests_iff_fourier_flat]
  let f := schwartzFourier d v
  have he : ((schwartzFourier d).symm v : Euclidean d → ℂ) =
      fun x => (f : Euclidean d → ℂ) ((-1 : ℝ) • x) := by
    change ((𝓕⁻ v : Schwartz d) : Euclidean d → ℂ) = _
    rw [SchwartzMap.fourierInv_coe]
    funext x
    rw [Real.fourierInv_eq_fourier_neg, neg_one_smul, ← SchwartzMap.fourier_coe]
    rfl
  rw [he]
  have hd (n : ℕ) := congrFun (iteratedFDeriv_comp_const_smul (-1)
    (f := (f : Euclidean d → ℂ)) (i := n) (f.smooth'.of_le (by simp))) (0 : Euclidean d)
  simp_rw [hd, smul_zero]
  constructor
  · intro h n
    have hn : iteratedFDeriv ℝ n (f : Euclidean d → ℂ) 0 = 0 := h n
    rw [hn, smul_zero]
  · intro h n
    exact (smul_eq_zero.mp (h n)).resolve_left (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))

private def flatProduct (t : ℝ) (v : Schwartz d)
    (hv : ∀ i, iteratedFDeriv ℝ i (v : Euclidean d → ℂ) 0 = 0) : Schwartz d where
  toFun := multipliedFlat t v
  smooth' := multipliedFlat_smooth t v hv
  decay' k n := by
    obtain ⟨P, _, hP⟩ := multipliedFlat_seminorm_bound (d := d) t k n
    exact ⟨P v, hP v hv⟩

private def invFourierOnMoments : momentTests d →L[ℂ] Schwartz d :=
  (schwartzFourier d).symm.toContinuousLinearMap.comp (momentTests d).subtypeL

private theorem invFourierOnMoments_flat (v : momentTests d) :
    ∀ n, iteratedFDeriv ℝ n (invFourierOnMoments v : Euclidean d → ℂ) 0 = 0 :=
  (mem_momentTests_iff_invFourier_flat _).mp v.property

private def momentMultiplierFrequency (t : ℝ) : momentTests d →L[ℂ] Schwartz d := by
  let M : momentTests d →ₗ[ℂ] Schwartz d :=
    { toFun := fun v => flatProduct t (invFourierOnMoments v) (invFourierOnMoments_flat v)
      map_add' := by
        intro v w
        ext x
        change homogeneousSymbol t x * invFourierOnMoments (v + w) x = _
        rw [map_add]
        exact mul_add _ _ _
      map_smul' := by
        intro c v
        ext x
        change homogeneousSymbol t x * invFourierOnMoments (c • v) x = _
        rw [map_smul]
        simp only [smul_apply, smul_eq_mul]
        change homogeneousSymbol t x * (c * invFourierOnMoments v x) =
          c * (homogeneousSymbol t x * invFourierOnMoments v x)
        ring }
  refine ⟨M, ?_⟩
  apply (schwartz_withSeminorms ℝ (Euclidean d) ℂ).continuous_of_continuous_comp
    (M.restrictScalars ℝ)
  intro ⟨k, n⟩
  obtain ⟨P, hP, hb⟩ := multipliedFlat_seminorm_bound (d := d) t k n
  refine Seminorm.continuous_of_le (q := P.comp (invFourierOnMoments.restrictScalars ℝ).toLinearMap)
    (hP.comp invFourierOnMoments.continuous) ?_
  intro v
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (apply_nonneg P _)
  exact hb (invFourierOnMoments v) (invFourierOnMoments_flat v)

def homogeneousMomentMultiplier (t : ℝ) : momentTests d →L[ℂ] momentTests d :=
  ((schwartzFourier d).toContinuousLinearMap.comp (momentMultiplierFrequency t)).codRestrict
    (momentTests d) (by
      intro v
      apply (mem_momentTests_iff_invFourier_flat _).mpr
      change ∀ n, iteratedFDeriv ℝ n
        ((schwartzFourier d).symm (schwartzFourier d (momentMultiplierFrequency t v)) :
          Euclidean d → ℂ) 0 = 0
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact multipliedFlat_jet_zero t _ (invFourierOnMoments_flat v))

theorem homogeneousMomentMultiplier_symbol (t : ℝ) (v : momentTests d) (ξ : Euclidean d) :
    (schwartzFourier d).symm (homogeneousMomentMultiplier t v : Schwartz d) ξ =
      homogeneousSymbol t ξ * (schwartzFourier d).symm (v : Schwartz d) ξ := by
  change (schwartzFourier d).symm (schwartzFourier d (momentMultiplierFrequency t v)) ξ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem homogeneousMomentMultiplier_inverse (t : ℝ) (v : momentTests d) :
    homogeneousMomentMultiplier (-t) (homogeneousMomentMultiplier t v) = v := by
  apply Subtype.ext
  apply (schwartzFourier d).symm.injective
  ext ξ
  rw [homogeneousMomentMultiplier_symbol, homogeneousMomentMultiplier_symbol, ← mul_assoc]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h := congrArg (fun A : Euclidean d [×0]→L[ℝ] ℂ => A 0)
      (invFourierOnMoments_flat v 0)
    change iteratedFDeriv ℝ 0 ((schwartzFourier d).symm (v : Schwartz d) :
      Euclidean d → ℂ) 0 0 = _ at h
    rw [iteratedFDeriv_zero_apply, zero_apply] at h
    simp [h]
  · have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
    simp only [homogeneousSymbol, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Transpose the continuous multiplier on moment tests and transport it to
the polynomial quotient by the canonical restriction equivalence. -/
def homogeneousPotential (t : ℝ) : PolynomialQuotient d →L[ℂ] PolynomialQuotient d :=
  (polynomialQuotientEquiv d).symm.toContinuousLinearMap.comp
    ((PointwiseConvergenceCLM.precomp ℂ (homogeneousMomentMultiplier t)).comp
      (polynomialQuotientEquiv d).toContinuousLinearMap)

theorem homogeneousPotential_spec (t : ℝ) :
    IsHomogeneousLift t (homogeneousPotential (d := d) t) := by
  refine ⟨homogeneousMomentMultiplier t, fun v ξ _ => homogeneousMomentMultiplier_symbol t v ξ,
    fun T U h v => ?_⟩
  have h' := congrArg (polynomialQuotientEquiv d) h
  change polynomialQuotientEquiv d ((polynomials d).mkQ U) =
    polynomialQuotientEquiv d ((polynomialQuotientEquiv d).symm
      (PointwiseConvergenceCLM.precomp ℂ (homogeneousMomentMultiplier t)
        (polynomialQuotientEquiv d ((polynomials d).mkQ T)))) at h'
  rw [ContinuousLinearEquiv.apply_symm_apply, polynomialQuotientEquiv_mkQ,
    polynomialQuotientEquiv_mkQ] at h'
  exact congrArg (fun L : MomentDual d => L v) h'

private theorem homogeneousPotential_inverse (t : ℝ) (Q : PolynomialQuotient d) :
    homogeneousPotential (-t) (homogeneousPotential t Q) = Q := by
  apply (polynomialQuotientEquiv d).injective
  ext v
  simp only [homogeneousPotential, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  change polynomialQuotientEquiv d Q
    (homogeneousMomentMultiplier t (homogeneousMomentMultiplier (-t) v)) = _
  have h := homogeneousMomentMultiplier_inverse (-t) v
  rw [neg_neg] at h
  rw [h]

def homogeneousPotentialEquiv (t : ℝ) : PolynomialQuotient d ≃L[ℂ] PolynomialQuotient d where
  toFun := homogeneousPotential t
  invFun := homogeneousPotential (-t)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := homogeneousPotential_inverse t
  right_inv Q := by simpa only [neg_neg] using homogeneousPotential_inverse (-t) Q
  continuous_toFun := (homogeneousPotential t).continuous
  continuous_invFun := (homogeneousPotential (-t)).continuous

theorem homogeneousLifts : homogeneousLiftsType := by
  intro d _ t
  exact ⟨homogeneousPotentialEquiv t, homogeneousPotential_spec t, homogeneousPotential_spec (-t)⟩

open AN06.Fourier (integralFourier_apply integralFourierInv_apply schwartzFourier_apply
  schwartzFourierInv_apply)
open AN06.Fourier.Tempered (schwartzMultiply_apply)
open AN06.FunctionSpaces (besselSymbol besselSymbol_hasTemperateGrowth)
open FourierAN06.Scales.PeetreMaximal (frequencySupportIn scaledKernel)
open scoped RealInnerProductSpace

private def symbolSchwartz (a : CompactSymbol d) : Schwartz d :=
  a.compactSupport.toSchwartzMap a.smooth

private def symbolKernel (a : CompactSymbol d) : Schwartz d :=
  (schwartzFourier d).symm (symbolSchwartz a)

private theorem frequencyTest_fourier (a : CompactSymbol d) (x y : Euclidean d) :
    schwartzFourier d (frequencyTest a x) y = symbolKernel a (x - y) := by
  change Specs.AN06.Fourier.schwartzFourier d (frequencyTest a x) y =
    (schwartzFourier d).symm (symbolSchwartz a) (x - y)
  rw [schwartzFourier_apply, schwartzFourierInv_apply, integralFourier_apply, integralFourierInv_apply]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [frequencyTest_apply]
  change Complex.exp _ * a ξ * Complex.exp _ = a ξ * Complex.exp _
  rw [mul_comm _ (a ξ), mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [AN06.Fourier.dot, dot, inner_sub_left, Complex.ofReal_sub]
  rw [real_inner_comm ξ y]
  ring

private theorem blockFun_regularFunction (a : CompactSymbol d) {g : Euclidean d → ℂ}
    (hg : g.HasTemperateGrowth) :
    blockFun a (Tempered.regularFunction hg) =
      Specs.AN06.Convolution.convolution (symbolKernel a) g := by
  funext x
  change Tempered.regularFunction hg (schwartzFourier d (frequencyTest a x)) =
    ∫ y, symbolKernel a y * g (x - y) ∂volume
  rw [AN06.Fourier.Tempered.regularFunction_apply]
  simp_rw [frequencyTest_fourier]
  have hd (y : Euclidean d) : x - (x - y) = y := by abel
  simpa only [Function.comp_apply, hd] using
    (integral_sub_left_eq_self (fun y => symbolKernel a (x - y) * g y) volume x).symm

private abbrev dilate := @Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate

private theorem symbolKernel_dilate (a : CompactSymbol d) (j : ℤ) :
    (symbolKernel ((dilate a j)) : Euclidean d → ℂ) = scaledKernel j (symbolKernel a) := by
  funext x
  let r : ℝ := (2 : ℝ) ^ j
  have hr : 0 < r := by dsimp [r]; positivity
  have hrescale := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclidean d))
    (fun ξ => (dilate a j) ξ *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ))) r (hR := hr.le)
  have hsymbol (ξ : Euclidean d) : (dilate a j) (r • ξ) = a ξ := by
    change a ((2 : ℝ) ^ (-j) • (r • ξ)) = a ξ
    rw [zpow_neg, smul_smul, show ((2 : ℝ) ^ j)⁻¹ * r = 1 from inv_mul_cancel₀ hr.ne', one_smul]
  have hphase (ξ : Euclidean d) : dot x (r • ξ) = dot (r • x) ξ := by
    simp [dot, inner_smul_left, inner_smul_right]
  simp only [hsymbol, hphase, Euclidean, finrank_euclideanSpace, Fintype.card_fin] at hrescale
  change (schwartzFourier d).symm (symbolSchwartz ((dilate a j))) x =
    r ^ d • (schwartzFourier d).symm (symbolSchwartz a) (r • x)
  rw [schwartzFourierInv_apply, schwartzFourierInv_apply, integralFourierInv_apply,
    integralFourierInv_apply]
  change (∫ ξ, (dilate a j) ξ * _ ∂volume) = r ^ d • ∫ ξ, a ξ * _ ∂volume
  rw [hrescale, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

private theorem fourier_multiplier_test {m : Euclidean d → ℂ}
    (T : Tempered.Distribution d) (v : Schwartz d) :
    Tempered.fourier d (Tempered.multiplier m T) v =
      Tempered.fourier d T (SchwartzMap.smulLeftCLM ℂ m v) := by
  change (Tempered.fourier d).symm
    (Tempered.multiply m (Tempered.fourier d T)) ((schwartzFourier d) v) = _
  change Tempered.multiply m (Tempered.fourier d T)
    ((schwartzFourier d).symm ((schwartzFourier d) v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem block_has_frequencySupport {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : CompactSymbol d)
    (T : Tempered.Distribution d) {R : ℝ}
    (ha : tsupport (a : Euclidean d → ℂ) ⊆ Metric.closedBall 0 R)
    (h : MemLp (blockFun a T) p volume) :
    frequencySupportIn (h.toLp (blockFun a T)) R := by
  have hreg : Tempered.regularLp (h.toLp (blockFun a T)) = block a T := by
    rw [← regularFunction_blockFun a T (blockFun_temperate a T)]
    ext v
    rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularFunction_apply]
    exact integral_congr_ae ((h.coeFn_toLp).mono fun x hx => congrArg (v x * ·) hx)
  intro v hv
  change Tempered.fourier d (Tempered.regularLp (h.toLp (blockFun a T))) v = 0
  rw [hreg]
  change Tempered.fourier d (Tempered.multiplier a T) v = 0
  rw [fourier_multiplier_test]
  suffices SchwartzMap.smulLeftCLM ℂ a v = 0 by rw [this, map_zero]
  ext ξ
  rw [schwartzMultiply_apply (a.compactSupport.hasTemperateGrowth a.smooth), zero_apply]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : Euclidean d) R
  · have hz : v ξ = 0 := by
      by_contra hn
      exact (hv (subset_tsupport _ hn)) hξ
    rw [hz, mul_zero]
  · have hz : a ξ = 0 := by
      by_contra hn
      exact hξ (ha (subset_tsupport _ hn))
    rw [hz, zero_mul]

private theorem localized_blockFun (a b : CompactSymbol d) (T : Tempered.Distribution d)
    (j : ℤ) (c : ℝ) (x : Euclidean d) (v : Schwartz d)
    (hv : ∀ ξ, v ξ = (c : ℂ) * a ξ * frequencyTest ((dilate b j)) x ξ) :
    Tempered.fourier d T v =
      c • Specs.AN06.Convolution.convolution (scaledKernel j (symbolKernel b)) (blockFun a T) x := by
  have he : v = (c : ℂ) • SchwartzMap.smulLeftCLM ℂ a (frequencyTest ((dilate b j)) x) := by
    ext ξ
    rw [hv, smul_apply, schwartzMultiply_apply (a.compactSupport.hasTemperateGrowth a.smooth),
      smul_eq_mul, mul_assoc]
  rw [he, map_smul]
  change _ = (c : ℂ) * _
  congr 1
  rw [← fourier_multiplier_test]
  change blockFun ((dilate b j)) (block a T) x = _
  rw [← regularFunction_blockFun a T (blockFun_temperate a T), blockFun_regularFunction,
    symbolKernel_dilate]

private def bumpSymbol (b : ContDiffBump (0 : Euclidean d)) : CompactSymbol d where
  toFun ξ := Complex.ofReal (b ξ)
  smooth := Complex.ofRealCLM.contDiff.comp b.contDiff
  compactSupport := b.hasCompactSupport.comp_left Complex.ofReal_zero

private theorem ballCutoff_exists (R : ℝ) (hR : 0 < R) :
    ∃ b : CompactSymbol d, ∀ x : Euclidean d, ‖x‖ ≤ R → b x = 1 := by
  let b : ContDiffBump (0 : Euclidean d) :=
    { rIn := R, rOut := R + 1, rIn_pos := hR, rIn_lt_rOut := by linarith }
  refine ⟨bumpSymbol b, fun x hx => ?_⟩
  have h := b.one_of_mem_closedBall (x := x) (by simpa [b, Metric.mem_closedBall] using hx)
  change Complex.ofReal (b x) = 1
  rw [h, Complex.ofReal_one]

private theorem annularCutoff_exists (a : AnnularSymbol d) :
    ∃ b : CompactSymbol d,
      (∀ ξ ∈ tsupport (a : Euclidean d → ℂ), b ξ = 1) ∧
      ∀ ξ : Euclidean d, ‖ξ‖ ≤ a.innerRadius / 2 → b ξ = 0 := by
  obtain ⟨b, hb⟩ := ballCutoff_exists (d := d) a.outerRadius
    (a.innerRadius_pos.trans_le a.innerRadius_le_outerRadius)
  let e : ContDiffBump (0 : Euclidean d) :=
    { rIn := a.innerRadius / 2, rOut := a.innerRadius,
      rIn_pos := half_pos a.innerRadius_pos, rIn_lt_rOut := half_lt_self a.innerRadius_pos }
  let f : Euclidean d → ℂ := fun ξ => b ξ * (1 - bumpSymbol e ξ)
  let k : CompactSymbol d :=
    { toFun := f
      smooth := b.smooth.mul (contDiff_const.sub (bumpSymbol e).smooth)
      compactSupport := b.compactSupport.mul_right }
  refine ⟨k, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · have hx := a.support_subset hξ
    have he := e.zero_of_le_dist (x := ξ) (by simpa [e, dist_zero_right] using hx.1)
    change b ξ * (1 - Complex.ofReal (e ξ)) = 1
    rw [hb ξ hx.2, he, Complex.ofReal_zero, sub_zero, one_mul]
  · have he := e.one_of_mem_closedBall (x := ξ) (by simpa [e, Metric.mem_closedBall] using hξ)
    change b ξ * (1 - Complex.ofReal (e ξ)) = 0
    rw [he, Complex.ofReal_one, sub_self, mul_zero]

private def homogeneousProfile (t : ℝ) (b : CompactSymbol d) (r : ℝ) (hr : 0 < r)
    (hb : ∀ ξ : Euclidean d, ‖ξ‖ ≤ r → b ξ = 0) : CompactSymbol d where
  toFun ξ := b ξ * homogeneousSymbol t ξ
  compactSupport := b.compactSupport.mul_right
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have hn : ∀ᶠ x : Euclidean d in 𝓝 0, ‖x‖ < r :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hn] with x hx
      rw [hb x hx.le, zero_mul]
    · exact b.smooth.contDiffAt.mul (homogeneousSymbol_smooth t hξ)

private def rescaledBesselSymbol (b : CompactSymbol d) (t : ℝ) (z : ℝ × Euclidean d) : ℂ :=
  b z.2 * Complex.ofReal ((z.1 ^ 2 + 4 * Real.pi ^ 2 * ‖z.2‖ ^ 2) ^ (t / 2))

private theorem rescaledBesselSymbol_smooth (b : CompactSymbol d) {r : ℝ} (hr : 0 < r)
    (hb : ∀ ξ : Euclidean d, ‖ξ‖ ≤ r → b ξ = 0) (t : ℝ) :
    ContDiff ℝ ∞ (rescaledBesselSymbol b t) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 = 0
  · have hn : ∀ᶠ w : ℝ × Euclidean d in 𝓝 z, ‖w.2‖ < r :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (by simpa [hz] using hr)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    rw [rescaledBesselSymbol, hb w.2 hw.le, zero_mul]
  · have hbase : ContDiff ℝ ∞ (fun w : ℝ × Euclidean d =>
        w.1 ^ 2 + 4 * Real.pi ^ 2 * ‖w.2‖ ^ 2) :=
      (contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))
    have hpos : 0 < z.1 ^ 2 + 4 * Real.pi ^ 2 * ‖z.2‖ ^ 2 := by positivity
    exact (b.smooth.comp contDiff_snd).contDiffAt.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (hbase.contDiffAt.rpow_const_of_ne hpos.ne'))

private def besselProfile (b : CompactSymbol d) (r : ℝ) (hr : 0 < r)
    (hb : ∀ ξ : Euclidean d, ‖ξ‖ ≤ r → b ξ = 0) (t u : ℝ) : CompactSymbol d where
  toFun ξ := rescaledBesselSymbol b t (u, ξ)
  smooth := (rescaledBesselSymbol_smooth b hr hb t).comp (contDiff_const.prodMk contDiff_id)
  compactSupport := b.compactSupport.mul_right

private def besselLowProfile (b : CompactSymbol d) (t : ℝ) : CompactSymbol d where
  toFun ξ := b ξ * besselSymbol t ξ
  smooth := b.smooth.mul (besselSymbol_hasTemperateGrowth d t).1
  compactSupport := b.compactSupport.mul_right

open private norm_iteratedFDeriv_slice_le from
  MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSignedSymbols
open private compactSymbol_supported_below from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
open private annular_dilate_eventually_zero from MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms

private theorem compactSymbol_ball (a : CompactSymbol d) :
    ∃ R : ℝ, 0 < R ∧ tsupport (a : Euclidean d → ℂ) ⊆ Metric.closedBall 0 R := by
  obtain ⟨N, hN⟩ := compactSymbol_supported_below a
  refine ⟨(2 : ℝ) ^ N, by positivity, closure_minimal ?_ Metric.isClosed_closedBall⟩
  intro ξ hξ
  simpa [Metric.mem_closedBall] using hN ξ hξ


private theorem besselProfile_schwartz_bound (b : CompactSymbol d) {r : ℝ} (hr : 0 < r)
    (hb : ∀ ξ : Euclidean d, ‖ξ‖ ≤ r → b ξ = 0) (t : ℝ) (m n : ℕ) :
    ∃ C : ℝ≥0, ∀ u ∈ Icc (0 : ℝ) 1,
      SchwartzMap.seminorm ℝ m n (symbolSchwartz (besselProfile b r hr hb t u)) ≤ C := by
  obtain ⟨R, hR, hsupp⟩ := compactSymbol_ball b
  have hs := rescaledBesselSymbol_smooth b hr hb t
  have hK := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
    (isCompact_closedBall (0 : Euclidean d) R)
  have hc := (hs.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm
  obtain ⟨D, hD⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨NNReal.mk (R ^ m * max D 0) (by positivity), fun u hu => ?_⟩
  apply SchwartzMap.seminorm_le_bound ℝ m n _ (by positivity)
  intro x
  change ‖x‖ ^ m *
    ‖iteratedFDeriv ℝ n (fun ξ => rescaledBesselSymbol b t (u, ξ)) x‖ ≤ _
  by_cases hx : x ∈ Metric.closedBall (0 : Euclidean d) R
  · have hn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx
    have hD' := hD (mem_image_of_mem _ (show (u, x) ∈
      Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euclidean d) R from ⟨hu, hx⟩))
    change _ ≤ R ^ m * max D 0
    gcongr
    exact (norm_iteratedFDeriv_slice_le hs n u x).trans (hD'.trans (le_max_left _ _))
  · have hsub : tsupport (fun ξ => rescaledBesselSymbol b t (u, ξ)) ⊆
        Metric.closedBall (0 : Euclidean d) R :=
      tsupport_mul_subset_left.trans hsupp
    have hz : iteratedFDeriv ℝ n (fun ξ => rescaledBesselSymbol b t (u, ξ)) x = 0 := by
      by_contra h
      exact hx (hsub (support_iteratedFDeriv_subset n h))
    rw [hz, norm_zero, mul_zero]
    positivity

private theorem besselProfile_kernel_bound (b : CompactSymbol d) {r : ℝ} (hr : 0 < r)
    (hb : ∀ ξ : Euclidean d, ‖ξ‖ ≤ r → b ξ = 0) (t : ℝ) (m n : ℕ) :
    ∃ C : ℝ≥0, ∀ u ∈ Icc (0 : ℝ) 1,
      SchwartzMap.seminorm ℝ m n (symbolKernel (besselProfile b r hr hb t u)) ≤ C := by
  classical
  let F := ((schwartzFourier d).symm.toContinuousLinearMap.restrictScalars ℝ).toLinearMap
  let P := (SchwartzMap.seminorm ℝ m n).comp F
  have hc : Continuous P := by
    exact ((schwartz_withSeminorms ℝ (Euclidean d) ℂ).continuous_seminorm (m, n)).comp
      (schwartzFourier d).symm.continuous
  obtain ⟨S, D, _, hD⟩ := Seminorm.bound_sum_of_continuous
    (schwartz_withSeminorms ℝ (Euclidean d) ℂ) P hc
  choose B hB using besselProfile_schwartz_bound b hr hb t
  refine ⟨D * ∑ z ∈ S, B z.1 z.2, fun u hu => ?_⟩
  have h := hD (symbolSchwartz (besselProfile b r hr hb t u))
  simp only [P, Seminorm.comp_apply, smul_apply, sum_apply, NNReal.smul_def, smul_eq_mul] at h
  refine h.trans ?_
  push_cast
  gcongr with z hz
  exact hB z.1 z.2 u hu

private def liftingWeight (t : ℝ) (j : ℤ) : ℝ := (2 : ℝ) ^ ((j : ℝ) * t)

private theorem liftingWeight_eq_rpow (t : ℝ) (j : ℤ) :
    liftingWeight t j = ((2 : ℝ) ^ j) ^ t :=
  Real.rpow_intCast_mul (by norm_num) j t

private theorem rescaledBessel_eq (b : CompactSymbol d) (t : ℝ) (j : ℤ) (ξ : Euclidean d) :
    (liftingWeight t j : ℂ) * rescaledBesselSymbol b t ((2 : ℝ) ^ (-j), (2 : ℝ) ^ (-j) • ξ) =
      b ((2 : ℝ) ^ (-j) • ξ) * besselSymbol t ξ := by
  let u : ℝ := (2 : ℝ) ^ (-j)
  have hu : 0 < u := by dsimp [u]; positivity
  have hbase : u ^ 2 + 4 * Real.pi ^ 2 * ‖u • ξ‖ ^ 2 =
      u ^ 2 * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hu.le]
    ring
  have hpow : (u ^ (2 : ℕ)) ^ (t / 2) = u ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1
    push_cast
    ring
  have hcancel : liftingWeight t j * u ^ t = 1 := by
    rw [liftingWeight_eq_rpow, ← Real.mul_rpow (by positivity) hu.le]
    dsimp [u]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, Real.one_rpow]
  change (liftingWeight t j : ℂ) * (b (u • ξ) * Complex.ofReal (_ ^ (t / 2))) =
    b (u • ξ) * Complex.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (t / 2))
  rw [hbase, Real.mul_rpow (sq_nonneg _) (by positivity), hpow, Complex.ofReal_mul]
  calc
    _ = (↑(liftingWeight t j * u ^ t) : ℂ) *
      (b (u • ξ) * Complex.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (t / 2))) := by
      push_cast
      ring
    _ = _ := by rw [hcancel, Complex.ofReal_one, one_mul]

private theorem bessel_localized_block (a b : CompactSymbol d) (t : ℝ) (j : ℤ)
    (T : Tempered.Distribution d)
    (h : ∀ ξ, a ξ ≠ 0 → besselSymbol t ξ = (liftingWeight t j : ℂ) * dilate b j ξ) :
    blockFun a (besselPotential t T) =
      liftingWeight t j •
        Specs.AN06.Convolution.convolution (scaledKernel j (symbolKernel b)) (blockFun a T) := by
  funext x
  change Tempered.fourier d (Tempered.multiplier (besselSymbol t) T) (frequencyTest a x) = _
  rw [fourier_multiplier_test]
  apply localized_blockFun
  intro ξ
  rw [schwartzMultiply_apply (besselSymbol_hasTemperateGrowth d t),
    frequencyTest_apply, frequencyTest_apply]
  by_cases hξ : a ξ = 0
  · simp [hξ]
  · rw [h ξ hξ]
    ring

private theorem homogeneous_localized_block (a : AnnularSymbol d) (b : CompactSymbol d)
    (t : ℝ) (j : ℤ) (J : PolynomialQuotient d →L[ℂ] PolynomialQuotient d)
    (hJ : IsHomogeneousLift t J) (Q : PolynomialQuotient d)
    (h : ∀ ξ, dilate a.toCompactSymbol j ξ ≠ 0 →
      homogeneousSymbol t ξ = (liftingWeight t j : ℂ) * dilate b j ξ) :
    annularBlockFun a j (J Q) =
      liftingWeight t j • Specs.AN06.Convolution.convolution (scaledKernel j (symbolKernel b))
        (annularBlockFun a j Q) := by
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
  obtain ⟨U, hU⟩ := Submodule.Quotient.mk_surjective (polynomials d) (J ((polynomials d).mkQ T))
  obtain ⟨A, hA, hpair⟩ := hJ
  change (polynomials d).mkQ U = _ at hU
  have hU' : (Submodule.Quotient.mk U : PolynomialQuotient d) =
      J (Submodule.Quotient.mk T) := hU
  rw [← hU', annularBlockFun_mk, annularBlockFun_mk]
  funext x
  let f := frequencyTest (dilate a.toCompactSymbol j) x
  have hf0 : (f : Euclidean d → ℂ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [annular_dilate_eventually_zero a j] with ξ hξ
    change dilate a.toCompactSymbol j ξ = 0 at hξ
    change frequencyTest (dilate a.toCompactSymbol j) x ξ = 0
    rw [frequencyTest_apply, hξ, mul_zero]
  let v : momentTests d := ⟨schwartzFourier d f, Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero f hf0⟩
  change U (v : Schwartz d) = _
  rw [hpair T U hU v]
  let w := (schwartzFourier d).symm (A v : Schwartz d)
  have hw : (A v : Schwartz d) = schwartzFourier d w := ((schwartzFourier d).apply_symm_apply _).symm
  rw [hw]
  change Tempered.fourier d T w = _
  apply localized_blockFun
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hjet := invFourierOnMoments_flat (A v) 0
    have hw0 := congrArg (fun G : Euclidean d [×0]→L[ℝ] ℂ => G 0) hjet
    change iteratedFDeriv ℝ 0 (w : Euclidean d → ℂ) 0 0 = _ at hw0
    rw [iteratedFDeriv_zero_apply, zero_apply] at hw0
    have ha0 := (annular_dilate_eventually_zero a j).eq_of_nhds
    change dilate a.toCompactSymbol j 0 = 0 at ha0
    rw [hw0, ha0, mul_zero, zero_mul]
  · have hval := hA v ξ hξ
    change w ξ = homogeneousSymbol t ξ * (schwartzFourier d).symm (schwartzFourier d f) ξ at hval
    rw [ContinuousLinearEquiv.symm_apply_apply] at hval
    rw [hval]
    change homogeneousSymbol t ξ * frequencyTest (dilate a.toCompactSymbol j) x ξ = _
    rw [frequencyTest_apply, frequencyTest_apply]
    by_cases ha : dilate a.toCompactSymbol j ξ = 0
    · simp [ha]
    · rw [h ξ ha]
      ring

private theorem dilate_frequencySupport {R : ℝ} (a : CompactSymbol d) (j : ℤ)
    (ha : tsupport (a : Euclidean d → ℂ) ⊆ Metric.closedBall 0 R) :
    tsupport (dilate a j : Euclidean d → ℂ) ⊆ Metric.closedBall 0 (R * (2 : ℝ) ^ j) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  have hξ' : ‖(2 : ℝ) ^ (-j) • ξ‖ ≤ R := by
    have h := ha (subset_tsupport _ hξ)
    simpa [Metric.mem_closedBall] using h
  rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg] at hξ'
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp hξ' |>.trans_eq (mul_comm _ _)

open MixedKernelBounds (besovNorm triebelLizorkinNorm bandConvolution profilesBoundedBy)

private def weightedArray (t : ℝ) (g : ℤ → Euclidean d → ℂ) : ℤ → Euclidean d → ℂ :=
  fun j => liftingWeight t j • g j

private theorem dyadicWeight_split (s t : ℝ) (j : ℤ) :
    dyadicWeight (s - t) j * ‖liftingWeight t j‖ₑ = dyadicWeight s j := by
  have h : 0 ≤ liftingWeight t j := by unfold liftingWeight; positivity
  rw [Real.enorm_eq_ofReal h]
  change ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s - t))) *
    ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * t)) = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s))
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

private theorem besovNorm_weightedArray (s t : ℝ) (p q : ℝ≥0∞) (g : ℤ → Euclidean d → ℂ) :
    besovNorm p q (s - t) (weightedArray t g) = besovNorm p q s g := by
  unfold besovNorm Specs.FourierAN06.Scales.MixedKernelBounds.besovNorm
  congr 1
  funext j
  change dyadicWeight (s - t) j * eLpNorm (liftingWeight t j • g j) p volume =
    dyadicWeight s j * eLpNorm (g j) p volume
  rw [eLpNorm_const_smul, ← mul_assoc, dyadicWeight_split]

private theorem triebelLizorkinNorm_weightedArray (s t : ℝ) (p q : ℝ≥0∞)
    (g : ℤ → Euclidean d → ℂ) :
    triebelLizorkinNorm p q (s - t) (weightedArray t g) = triebelLizorkinNorm p q s g := by
  unfold triebelLizorkinNorm Specs.FourierAN06.Scales.MixedKernelBounds.triebelLizorkinNorm
  congr 1
  funext x
  congr 1
  funext j
  change dyadicWeight (s - t) j * ‖liftingWeight t j • g j x‖ₑ =
    dyadicWeight s j * ‖g j x‖ₑ
  rw [enorm_smul, ← mul_assoc, dyadicWeight_split]

private theorem bandConvolution_zero_band (I : Set ℤ) (P : ℤ → CompactSymbol d)
    (g : ℤ → Euclidean d → ℂ) (j : ℤ) (hj : j ∈ I) :
    bandConvolution I 0 (fun k _ => symbolKernel (P k)) g j =
      Specs.AN06.Convolution.convolution (scaledKernel j (symbolKernel (P j))) (g j) := by
  classical
  simp [bandConvolution, Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, hj,
    scaledKernel, Finset.Icc_self]

private theorem lifting_array_identity (I : Set ℤ) (P : ℤ → CompactSymbol d) (t : ℝ)
    (g h : ℤ → Euclidean d → ℂ) (hzero : ∀ j, j ∉ I → h j = 0)
    (hrel : ∀ j ∈ I, h j = liftingWeight t j •
      Specs.AN06.Convolution.convolution (scaledKernel j (symbolKernel (P j))) (g j)) :
    h = weightedArray t (bandConvolution I 0 (fun k _ => symbolKernel (P k)) g) := by
  funext j
  unfold weightedArray
  by_cases hj : j ∈ I
  · rw [bandConvolution_zero_band I P g j hj, hrel j hj]
  · rw [hzero j hj]
    simp [bandConvolution, Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, hj]

private theorem lifting_array_bounds (hd : 0 < d) (I : Set ℤ) (P : ℤ → CompactSymbol d)
    (hP : ∀ m n, ∃ C : ℝ≥0, ∀ j, SchwartzMap.seminorm ℝ m n (symbolKernel (P j)) ≤ C)
    (s t C : ℝ) (hC : 0 < C) (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hq : 1 ≤ q) :
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧
      ∀ (g h : ℤ → Euclidean d → ℂ),
        (∀ j, j ∉ I → g j = 0) →
        (∀ j, ContDiff ℝ ∞ (g j)) →
        (∀ j (hj : MemLp (g j) p volume),
          frequencySupportIn (hj.toLp (g j)) (C * (2 : ℝ) ^ j)) →
        h = weightedArray t (bandConvolution I 0 (fun k _ => symbolKernel (P k)) g) →
        (besovNorm p q s g < ⊤ →
          besovNorm p q (s - t) h ≤ (A : ℝ≥0∞) * besovNorm p q s g) ∧
        (p < ⊤ → triebelLizorkinNorm p q s g < ⊤ →
          triebelLizorkinNorm p q (s - t) h ≤ (B : ℝ≥0∞) * triebelLizorkinNorm p q s g) := by
  choose S hS using hP
  let L : ℤ → ℤ → Schwartz d := fun k _ => symbolKernel (P k)
  have hL : profilesBoundedBy L S := fun m n k _ => hS m n k
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  obtain ⟨A, hA, hA'⟩ := MixedKernelBounds.besovEstimate d hd s 0 p q Fact.out hq S
  have hf : ∃ B : ℝ≥0, 0 < B ∧
      ∀ (g : ℤ → Euclidean d → ℂ), (∀ j, j ∉ I → g j = 0) →
        (∀ j, ContDiff ℝ ∞ (g j)) →
        (∀ j (hj : MemLp (g j) p volume),
          frequencySupportIn (hj.toLp (g j)) (C * (2 : ℝ) ^ j)) →
        p < ⊤ → triebelLizorkinNorm p q s g < ⊤ →
        triebelLizorkinNorm p q s (bandConvolution I 0 L g) ≤
          (B : ℝ≥0∞) * triebelLizorkinNorm p q s g := by
    by_cases hp : p < ⊤
    · obtain ⟨B, hB, hB'⟩ := MixedKernelBounds.triebelLizorkinEstimate d hd s C hC 0 p q hp hq S
      refine ⟨B, hB, fun g hzero hs hsupp _ hg => ?_⟩
      have hgLp (j : ℤ) := MixedKernelBounds.memLp_of_triebelLizorkinNorm_lt_top hq0 hg j
        (hs j).continuous.aestronglyMeasurable
      exact hB' I L g hL hzero hs hgLp (fun j => hsupp j (hgLp j))
    · exact ⟨1, zero_lt_one, fun _ _ _ _ h => (hp h).elim⟩
  obtain ⟨B, hB, hB'⟩ := hf
  refine ⟨A, B, hA, hB, fun g h hzero hs hsupp hh => ⟨?_, ?_⟩⟩
  · intro hg
    rw [hh, besovNorm_weightedArray]
    exact hA' I L g hL hzero (MixedKernelBounds.memLp_of_besovNorm_lt_top hq0 hg)
  · intro hp hg
    rw [hh, triebelLizorkinNorm_weightedArray]
    exact hB' g hzero hs hsupp hp hg

private def extendNat {E : Type*} [Zero E] (f : ℕ → E) (j : ℤ) : E :=
  if 0 ≤ j then f j.toNat else 0

private theorem extendNat_nat {E : Type*} [Zero E] (f : ℕ → E) (j : ℕ) :
    extendNat f (j : ℤ) = f j := by simp [extendNat]

private def natLevels : ℕ ≃ (Ici (0 : ℤ)) where
  toFun n := ⟨(n : ℤ), Int.natCast_nonneg n⟩
  invFun j := (j : ℤ).toNat
  left_inv := Int.toNat_natCast
  right_inv j := Subtype.ext (Int.toNat_of_nonneg j.property)

open private count_norm_top count_norm_finite from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds

private theorem eLpNorm_count_nat {f : ℤ → ℝ≥0∞} (hf : ∀ j, j < 0 → f j = 0)
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm f q Measure.count = eLpNorm (fun j : ℕ => f j) q Measure.count := by
  rw [MixedKernelBounds.eLpNorm_count_eq_subtype (I := Ici (0 : ℤ))
    (fun j hj => hf j (lt_of_not_ge hj)) hq]
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rw [count_norm_top, count_norm_top]
    exact (Equiv.iSup_congr natLevels (fun _ => rfl)).symm
  · rw [count_norm_finite _ hq hqt, count_norm_finite _ hq hqt]
    congr 1
    exact (natLevels.tsum_eq (fun j => (f j) ^ q.toReal)).symm

private theorem besovNorm_extendNat (p q : ℝ≥0∞) (hq : q ≠ 0) (s : ℝ)
    (g : ℕ → Euclidean d → ℂ) :
    besovNorm p q s (extendNat g) = besovExpression (fun j : ℕ => (j : ℤ)) s p q g := by
  change eLpNorm (fun j : ℤ => dyadicWeight s j * eLpNorm (extendNat g j) p volume) q
    Measure.count = _
  rw [eLpNorm_count_nat (fun j hj => by simp [extendNat, not_le_of_gt hj]) hq]
  simp only [extendNat_nat]
  rfl

private theorem triebelLizorkinNorm_extendNat (p q : ℝ≥0∞) (hq : q ≠ 0) (s : ℝ)
    (g : ℕ → Euclidean d → ℂ) :
    triebelLizorkinNorm p q s (extendNat g) =
      triebelLizorkinExpression (fun j : ℕ => (j : ℤ)) s p q g := by
  change eLpNorm (fun x => eLpNorm
    (fun j : ℤ => dyadicWeight s j * ‖extendNat g j x‖ₑ) q Measure.count) p volume = _
  unfold triebelLizorkinExpression Specs.FourierAN06.Scales.triebelLizorkinExpression
  congr 1
  funext x
  rw [eLpNorm_count_nat (fun j hj => by simp [extendNat, not_le_of_gt hj]) hq]
  simp only [extendNat_nat]

private theorem annular_outer_support (a : AnnularSymbol d) :
    tsupport (a.toCompactSymbol : Euclidean d → ℂ) ⊆ Metric.closedBall 0 a.outerRadius := by
  intro x hx
  have h := (a.support_subset hx).2
  simpa [Metric.mem_closedBall] using h

private theorem homogeneousLiftingBounds (hd : 0 < d) (r : HomogeneousResolution d)
    (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hq : 1 ≤ q) :
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧
      ∀ (J : PolynomialQuotient d →L[ℂ] PolynomialQuotient d), IsHomogeneousLift t J →
      ∀ Q : PolynomialQuotient d,
        (homogeneousBesovNorm r s p q Q < ⊤ →
          homogeneousBesovNorm r (s - t) p q (J Q) ≤ (A : ℝ≥0∞) * homogeneousBesovNorm r s p q Q) ∧
        (p < ⊤ → homogeneousTriebelLizorkinNorm r s p q Q < ⊤ →
          homogeneousTriebelLizorkinNorm r (s - t) p q (J Q) ≤
            (B : ℝ≥0∞) * homogeneousTriebelLizorkinNorm r s p q Q) := by
  let a := r.annular
  obtain ⟨b, hb, hb0⟩ := annularCutoff_exists a
  let b' := homogeneousProfile t b (a.innerRadius / 2) (half_pos a.innerRadius_pos) hb0
  let P : ℤ → CompactSymbol d := fun _ => b'
  have hP (m n : ℕ) : ∃ C : ℝ≥0, ∀ j, SchwartzMap.seminorm ℝ m n (symbolKernel (P j)) ≤ C := by
    let v := SchwartzMap.seminorm ℝ m n (symbolKernel b')
    exact ⟨NNReal.mk v (apply_nonneg _ _), fun j => le_rfl⟩
  have hC := a.innerRadius_pos.trans_le a.innerRadius_le_outerRadius
  obtain ⟨A, B, hA, hB, hh⟩ := lifting_array_bounds hd univ P hP s t a.outerRadius hC p q hq
  refine ⟨A, B, hA, hB, fun J hJ Q => ?_⟩
  let g := fun j => homogeneousBlockFun r j Q
  let h := fun j => homogeneousBlockFun r j (J Q)
  have hzero (f : ℤ → Euclidean d → ℂ) (j : ℤ) (hj : j ∉ (univ : Set ℤ)) : f j = 0 :=
    (hj (mem_univ j)).elim
  have hs (j : ℤ) : ContDiff ℝ ∞ (g j) := (annularBlockFun_temperate a j Q).1
  have hfreq (j : ℤ) (hj : MemLp (g j) p volume) :
      frequencySupportIn (hj.toLp (g j)) (a.outerRadius * (2 : ℝ) ^ j) := by
    obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
    exact block_has_frequencySupport _ T
      (dilate_frequencySupport a.toCompactSymbol j (annular_outer_support a)) hj
  have hrel (j : ℤ) (_ : j ∈ (univ : Set ℤ)) :
      h j = liftingWeight t j •
        Specs.AN06.Convolution.convolution (scaledKernel j (symbolKernel (P j))) (g j) := by
    apply homogeneous_localized_block a b' t j J hJ Q
    intro ξ hξ
    let η := (2 : ℝ) ^ (-j) • ξ
    have hη := hb η (subset_tsupport _ (show a η ≠ 0 from hξ))
    have hpos : 0 < (2 : ℝ) ^ j := by positivity
    have hscale : (2 : ℝ) ^ j • η = ξ := by
      simp [η, smul_smul, zpow_neg, hpos.ne']
    change homogeneousSymbol t ξ = (liftingWeight t j : ℂ) * (b η * homogeneousSymbol t η)
    rw [hη, one_mul, liftingWeight_eq_rpow]
    simpa only [hscale] using homogeneousSymbol_scale t hpos η
  exact hh g h (hzero g) hs hfreq (lifting_array_identity univ P t g h (hzero h) hrel)

private theorem inhomogeneousLiftingBounds (hd : 0 < d) (r : InhomogeneousResolution d)
    (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hq : 1 ≤ q) :
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧
      ∀ T : Tempered.Distribution d,
        (inhomogeneousBesovNorm r s p q T < ⊤ →
          inhomogeneousBesovNorm r (s - t) p q (besselPotential t T) ≤
            (A : ℝ≥0∞) * inhomogeneousBesovNorm r s p q T) ∧
        (p < ⊤ → inhomogeneousTriebelLizorkinNorm r s p q T < ⊤ →
          inhomogeneousTriebelLizorkinNorm r (s - t) p q (besselPotential t T) ≤
            (B : ℝ≥0∞) * inhomogeneousTriebelLizorkinNorm r s p q T) := by
  let a := r.annular
  obtain ⟨R, hR, hlow⟩ := compactSymbol_ball r.low
  obtain ⟨b₀, hb₀⟩ := ballCutoff_exists (d := d) R hR
  obtain ⟨b, hb, hbzero⟩ := annularCutoff_exists a
  let b' := besselProfile b (a.innerRadius / 2) (half_pos a.innerRadius_pos) hbzero t
  let low := besselLowProfile b₀ t
  let Pnat : ℕ → CompactSymbol d
    | 0 => low
    | n + 1 => b' ((2 : ℝ) ^ (-((n : ℤ) + 1)))
  let P : ℤ → CompactSymbol d := fun j => Pnat j.toNat
  have hparam (n : ℕ) : (2 : ℝ) ^ (-((n : ℤ) + 1)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, zpow_le_one_of_nonpos₀ (by norm_num) (by omega)⟩
  have hP (m n : ℕ) : ∃ C : ℝ≥0, ∀ j, SchwartzMap.seminorm ℝ m n (symbolKernel (P j)) ≤ C := by
    obtain ⟨D, hD⟩ := besselProfile_kernel_bound b (half_pos a.innerRadius_pos) hbzero t m n
    let v := SchwartzMap.seminorm ℝ m n (symbolKernel low)
    let M : ℝ≥0 := NNReal.mk v (apply_nonneg _ _)
    refine ⟨max D M, fun j => ?_⟩
    change SchwartzMap.seminorm ℝ m n (symbolKernel (Pnat j.toNat)) ≤ ↑(max D M)
    cases j.toNat with
    | zero => exact_mod_cast (le_max_right D M)
    | succ k =>
      exact (hD _ (hparam k)).trans (by exact_mod_cast (le_max_left D M))
  let C := max R a.outerRadius
  have hC : 0 < C := hR.trans_le (le_max_left _ _)
  obtain ⟨A, B, hA, hB, hh⟩ := lifting_array_bounds hd (Ici 0) P hP s t C hC p q hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  refine ⟨A, B, hA, hB, fun T => ?_⟩
  let g := fun j => inhomogeneousBlockFun r j T
  let h := fun j => inhomogeneousBlockFun r j (besselPotential t T)
  have hzero (f : ℕ → Euclidean d → ℂ) (j : ℤ) (hj : j ∉ (Ici 0 : Set ℤ)) :
      extendNat f j = 0 := ite_eq_right hj
  have hs (j : ℤ) : ContDiff ℝ ∞ (extendNat g j) := by
    by_cases hj : 0 ≤ j
    · rw [extendNat, ite_eq_left hj]
      exact (blockFun_temperate (InhomogeneousResolution.symbol r j.toNat) T).1
    · rw [extendNat, ite_eq_right hj]
      exact contDiff_const
  have hfreq (j : ℤ) (hj : MemLp (extendNat g j) p volume) :
      frequencySupportIn (hj.toLp (extendNat g j)) (C * (2 : ℝ) ^ j) := by
    by_cases hj' : 0 ≤ j
    · lift j to ℕ using hj'
      simp only [extendNat_nat] at hj ⊢
      apply block_has_frequencySupport
      cases j with
      | zero =>
        change tsupport (r.low : Euclidean d → ℂ) ⊆ Metric.closedBall 0 (C * (2 : ℝ) ^ (0 : ℤ))
        rw [zpow_zero, mul_one]
        exact hlow.trans (Metric.closedBall_subset_closedBall (le_max_left R a.outerRadius))
      | succ k =>
        have ha : tsupport (a.toCompactSymbol : Euclidean d → ℂ) ⊆ Metric.closedBall 0 C :=
          (annular_outer_support a).trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
        exact dilate_frequencySupport a.toCompactSymbol ((k : ℤ) + 1) ha
    · have hz : extendNat g j = 0 := ite_eq_right hj'
      have hz' : hj.toLp (extendNat g j) = 0 := by
        revert hj
        rw [hz]
        exact MemLp.toLp_zero
      rw [hz']
      intro v _
      rw [map_zero, map_zero, zero_apply]
  have hrel (j : ℤ) (hj : j ∈ (Ici 0 : Set ℤ)) :
      extendNat h j = liftingWeight t j •
        Specs.AN06.Convolution.convolution (scaledKernel j (symbolKernel (P j))) (extendNat g j) := by
    change 0 ≤ j at hj
    lift j to ℕ using hj
    simp only [extendNat_nat]
    cases j with
    | zero =>
      apply bessel_localized_block r.low low t 0 T
      intro ξ hξ
      have hξ' : ‖ξ‖ ≤ R := by
        simpa [Metric.mem_closedBall] using hlow (subset_tsupport _ hξ)
      simp [dilate, Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate,
        liftingWeight, low, besselLowProfile, hb₀ ξ hξ']
    | succ k =>
      let j : ℤ := (k : ℤ) + 1
      apply bessel_localized_block (dilate a.toCompactSymbol j) (Pnat (k + 1)) t j T
      intro ξ hξ
      let η := (2 : ℝ) ^ (-j) • ξ
      have hη := hb η (subset_tsupport _ (show a η ≠ 0 from hξ))
      change _ = (liftingWeight t j : ℂ) * rescaledBesselSymbol b t ((2 : ℝ) ^ (-j), η)
      rw [rescaledBessel_eq, show b ((2 : ℝ) ^ (-j) • ξ) = 1 from hη, one_mul]
  have he := hh (extendNat g) (extendNat h) (hzero g) hs hfreq
    (lifting_array_identity (Ici 0) P t (extendNat g) (extendNat h) (hzero h) hrel)
  simpa only [besovNorm_extendNat _ _ hq0, triebelLizorkinNorm_extendNat _ _ hq0] using! he

theorem inhomogeneousBesovLifting : inhomogeneousBesovLiftingType := by
  intro d hd r s t p q hp hq
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨A, _, hA, _, hf⟩ := inhomogeneousLiftingBounds hd r s t p q hq
  obtain ⟨B, _, hB, _, hg⟩ := inhomogeneousLiftingBounds hd r (s - t) (-t) p q hq
  exact ⟨⟨A, hA, fun T => (hf T).1⟩,
    ⟨B, hB, fun T hT => by simpa only [sub_neg_eq_add, sub_add_cancel] using (hg T).1 hT⟩⟩

theorem inhomogeneousTriebelLizorkinLifting : inhomogeneousTriebelLizorkinLiftingType := by
  intro d hd r s t p q hp hpt hq
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨_, A, _, hA, hf⟩ := inhomogeneousLiftingBounds hd r s t p q hq
  obtain ⟨_, B, _, hB, hg⟩ := inhomogeneousLiftingBounds hd r (s - t) (-t) p q hq
  exact ⟨⟨A, hA, fun T => (hf T).2 hpt⟩,
    ⟨B, hB, fun T hT => by simpa only [sub_neg_eq_add, sub_add_cancel] using (hg T).2 hpt hT⟩⟩

theorem homogeneousBesovLifting : homogeneousBesovLiftingType := by
  intro d hd r s t p q hp hq J hJ hK
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨A, _, hA, _, hf⟩ := homogeneousLiftingBounds hd r s t p q hq
  obtain ⟨B, _, hB, _, hg⟩ := homogeneousLiftingBounds hd r (s - t) (-t) p q hq
  let hf := hf J.toContinuousLinearMap hJ
  let hg := hg J.symm.toContinuousLinearMap hK
  exact ⟨⟨A, hA, fun Q => (hf Q).1⟩,
    ⟨B, hB, fun Q hQ => by simpa only [sub_neg_eq_add, sub_add_cancel] using! (hg Q).1 hQ⟩⟩

theorem homogeneousTriebelLizorkinLifting : homogeneousTriebelLizorkinLiftingType := by
  intro d hd r s t p q hp hpt hq J hJ hK
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨_, A, _, hA, hf⟩ := homogeneousLiftingBounds hd r s t p q hq
  obtain ⟨_, B, _, hB, hg⟩ := homogeneousLiftingBounds hd r (s - t) (-t) p q hq
  let hf := hf J.toContinuousLinearMap hJ
  let hg := hg J.symm.toContinuousLinearMap hK
  exact ⟨⟨A, hA, fun Q => (hf Q).2 hpt⟩,
    ⟨B, hB, fun Q hQ => by simpa only [sub_neg_eq_add, sub_add_cancel] using! (hg Q).2 hpt hQ⟩⟩

section Restriction

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {source target : E → ℝ≥0∞}

/-- Restriction of a lifting to the linear subspaces specified by the two
finite-norm conditions. -/
def boundedLiftingLinearEquiv (J : E ≃ₗ[ℂ] E) (hJ : BoundedLifting J J.symm source target)
    (P Q : Submodule ℂ E) (hP : ∀ x, x ∈ P ↔ source x < ⊤)
    (hQ : ∀ x, x ∈ Q ↔ target x < ⊤) : P ≃ₗ[ℂ] Q := by
  have hforward (x : P) : J (x : E) ∈ Q := by
    obtain ⟨C, _, hC⟩ := hJ.1
    exact (hQ _).mpr ((hC x ((hP _).mp x.property)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ((hP _).mp x.property)))
  have hbackward (y : Q) : J.symm (y : E) ∈ P := by
    obtain ⟨C, _, hC⟩ := hJ.2
    exact (hP _).mpr ((hC y ((hQ _).mp y.property)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ((hQ _).mp y.property)))
  exact
    { toFun x := ⟨J (x : E), hforward x⟩
      invFun y := ⟨J.symm (y : E), hbackward y⟩
      left_inv x := Subtype.ext (J.symm_apply_apply x)
      right_inv y := Subtype.ext (J.apply_symm_apply y)
      map_add' x y := Subtype.ext (J.map_add (x : E) y)
      map_smul' c x := Subtype.ext (J.map_smul c (x : E)) }

private theorem tendsto_lifting_of_bound {ι : Type*} {l : Filter ι} {u : ι → E} {x : E}
    (J : E →ₗ[ℂ] E) (hJ : ∃ C : ℝ≥0, 0 < C ∧
      ∀ y, source y < ⊤ → target (J y) ≤ (C : ℝ≥0∞) * source y)
    (h : Tendsto (fun i => source (u i - x)) l (𝓝 0)) :
    Tendsto (fun i => target (J (u i) - J x)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hJ
  have hle (i : ι) : target (J (u i) - J x) ≤ (C : ℝ≥0∞) * source (u i - x) := by
    rw [← map_sub]
    by_cases hi : source (u i - x) < ⊤
    · exact hbound _ hi
    · have ht : source (u i - x) = ⊤ := top_unique (le_of_not_gt hi)
      rw [ht, ENNReal.mul_top (by exact_mod_cast hC.ne')]
      exact le_top
  have hmul := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ => zero_le) hle

/-- The lifting preserves and reflects convergence measured by the respective
dyadic norms of differences. -/
theorem boundedLifting_tendsto_iff {ι : Type*} (l : Filter ι) (u : ι → E) (x : E)
    (J : E ≃ₗ[ℂ] E) (hJ : BoundedLifting J J.symm source target) :
    Tendsto (fun i => source (u i - x)) l (𝓝 0) ↔
      Tendsto (fun i => target (J (u i) - J x)) l (𝓝 0) := by
  refine ⟨tendsto_lifting_of_bound J.toLinearMap hJ.1, fun h => ?_⟩
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    tendsto_lifting_of_bound J.symm.toLinearMap hJ.2 h

end Restriction

end

end FourierAN06.Scales.Lifting
