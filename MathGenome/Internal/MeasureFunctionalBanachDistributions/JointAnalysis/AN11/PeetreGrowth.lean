import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PeetreGrowth
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreIntegral
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.MeanInequalities

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.ScaledKernels
open Specs.JointAnalysis.AN11.Peetre
namespace JointAnalysis.AN11.Peetre
open private rhoNN wp measurableBox from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreIntegral
variable {d : ℕ} {a : Axis d} {w : Euclidean d → ℝ} {p r h : ℝ}

private lemma holder (μ : Measure (Euclidean d)) (hh : 1 < h)
    (hw : AEMeasurable w μ) (hp : ∀ᵐ x ∂μ, 0 < w x)
    {F : Euclidean d → ℝ≥0∞} (hf : AEMeasurable F μ) :
    (∫⁻ x, F x ∂μ)^h ≤ (∫⁻ x, ‖w x‖ₑ * F x ^ h ∂μ) *
      eLpNorm' (fun x => (w x)⁻¹) (1/(h-1)) μ := by
  have h0 : 0 < h := by linarith
  have h1 : 0 < h-1 := by linarith
  let q := h/(h-1)
  have hq : 0 < q := div_pos h0 h1
  have hc : h.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hh, by
    unfold q; field_simp; ring⟩
  let A := fun x => ‖w x‖ₑ * F x ^ h
  let B := fun x => ‖(w x)⁻¹‖ₑ ^ (1/(h-1))
  have hA : AEMeasurable A μ := hw.enorm.mul (hf.pow_const _)
  have hB : AEMeasurable B μ := hw.inv.enorm.pow_const _
  have e : F =ᵐ[μ] (fun x => A x ^ (1/h)) * (fun x => B x ^ (1/q)) := by
    filter_upwards [hp] with x hx
    simp only [Pi.mul_apply, A, B]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show h*(1/h) = 1 by field_simp,
      show 1/(h-1)*(1/q) = 1/h by unfold q; field_simp,
      ENNReal.rpow_one, mul_comm _ (F x), mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      enorm_inv hx.ne', ENNReal.mul_inv_cancel (by simp [hx.ne']) (by simp),
      ENNReal.one_rpow, mul_one]
  have t := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (hA.pow_const (1/h)) (hB.pow_const (1/q))
  rw [← lintegral_congr_ae e] at t
  simp only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h0.ne', inv_mul_cancel₀ hq.ne',
    ENNReal.rpow_one] at t
  have z := ENNReal.rpow_le_rpow t h0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ h0.ne', ENNReal.rpow_one, show q⁻¹*h = h-1 by unfold q; field_simp] at z
  unfold eLpNorm'
  rw [one_div, one_div, inv_inv]
  simpa only [B, one_div] using z

theorem localBound : localType := by
  intro d a w p r hr hrp hw
  obtain ⟨hh,⟨hw,hpos⟩,hK⟩ := hw
  let K := ⨆ x, ⨆ s : ℝ, ⨆ _ : 0 < s, characteristic (p/r) w (cond volume (box a x s))
  refine ⟨K,hK,?_⟩
  intro x s hs
  let B := box a x s
  let μ := cond volume B
  have hm := measurableBox a x s
  have v : volume B ≠ 0 := by unfold B; rw [Diagonal.volumeBox a x hs]; positivity
  have vt : volume B ≠ ∞ := by unfold B; rw [Diagonal.volumeBox a x hs]; exact ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite v vt
  have wm : AEMeasurable w μ := hw.mono_ac cond_absolutelyContinuous
  have wp' : ∀ᵐ y ∂μ, 0 < w y := cond_absolutelyContinuous.ae_le hpos
  let W := ∫⁻ y, ‖w y‖ₑ ∂μ
  let I := eLpNorm' (fun y => (w y)⁻¹) (1/(p/r-1)) μ
  have hWI : W * I ≤ K := by
    have hh' : characteristic (p/r) w μ ≤ K :=
      le_iSup_of_le x (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
    simpa only [characteristic, eLpNorm', div_one, ENNReal.rpow_one, W, I] using hh'
  have h1 : 1 ≤ W * I := by
    simpa [W,I] using holder μ hh wm wp' (F := fun _ => 1) aemeasurable_const
  have wn : W ≠ 0 := by intro e; simp [e] at h1
  have wt : W < ∞ := by
    rcases ENNReal.mul_lt_top_iff.mp (hWI.trans_lt hK) with h|h|h
    · exact h.1
    · contradiction
    · simp [h] at h1
  have eq (F : Euclidean d → ℝ≥0∞) (hf : AEMeasurable F volume) :
      (∫⁻ y, ‖w y‖ₑ * F y ∂μ) = (volume B)⁻¹ * ∫⁻ y in B, F y ∂weighted w := by
    unfold μ ProbabilityTheory.cond weighted
    rw [lintegral_smul_measure, restrict_withDensity hm,
      lintegral_withDensity_eq_lintegral_mul₀ hw.ennreal_ofReal.restrict hf.restrict]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hpos] with y hy
    simp [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hy]
  have ew : W = (volume B)⁻¹ * weighted w B := by
    simpa [W] using eq (fun _ => 1) aemeasurable_const
  rw [ew] at wn wt
  have wpos : 0 < weighted w B := pos_iff_ne_zero.mpr (right_ne_zero_of_mul wn)
  have wfin : weighted w B < ∞ := by
    rcases ENNReal.mul_lt_top_iff.mp wt with ht|ht|ht
    · exact ht.2
    · exact (ENNReal.inv_ne_zero.mpr vt ht).elim
    · exact (wpos.ne' ht).elim
  have main (F : Euclidean d → ℝ≥0∞) (hf : AEMeasurable F volume) :
      (∫⁻ y, F y ∂μ) ^ (p/r) * weighted w B ≤ K * ∫⁻ y in B, F y ^ (p/r) ∂weighted w := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.mpr vt) (ENNReal.inv_ne_top.mpr v)).mp
    rw [mul_left_comm, ← ew, mul_left_comm _ K, ← eq _ (hf.pow_const _)]
    refine (mul_le_mul_left (holder μ hh wm wp' (hf.mono_ac cond_absolutelyContinuous)) W).trans ?_
    rw [mul_assoc, mul_comm I W, mul_comm K]
    gcongr
  refine ⟨wpos,wfin,?_,?_⟩
  · intro g hg
    have t := main (fun y => ‖g y‖ₑ ^ r) (hg.enorm.pow_const _)
    simp only [← ENNReal.rpow_mul, show r*(p/r) = p by field_simp] at t
    simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
    exact t
  · intro E he es
    have t := main (E.indicator fun _ => 1) (measurable_const.indicator he).aemeasurable
    have e (y : Euclidean d) : (E.indicator (fun _ => (1 : ℝ≥0∞)) y) ^ (p/r) =
        E.indicator (fun _ => 1) y := by
      by_cases hy : y ∈ E <;> simp [hy, ENNReal.zero_rpow_of_pos (show 0 < p/r by linarith)]
    change E ⊆ B at es
    simp only [e, lintegral_indicator he, setLIntegral_one, Measure.restrict_apply he, Set.inter_eq_self_of_subset_left es] at t
    unfold μ at t
    rw [cond_apply' he, Set.inter_eq_self_of_subset_right es, mul_comm (volume B)⁻¹,
      ← div_eq_mul_inv] at t
    exact t

variable [NeZero d] {b : ℝ}

omit [NeZero d] in
private lemma qnn (ha : Valid a) : 0 ≤ Q a :=
  Finset.sum_nonneg fun i _ => zero_le_one.trans (ha i)

private lemma finiteFromGrowth (ha : Valid a) (j : ℕ) {g : Euclidean d → ℂ}
    {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ b) {C : ℝ≥0∞} (hc : C < ∞)
    (hg : ∀ z, ‖g z‖ₑ ≤ C * ENNReal.ofReal ((2 + rho a z)^t)) (x : Euclidean d) :
    maximalRatio a j b g x < ∞ := by
  have hx := rhoNN a x
  refine lt_of_le_of_lt (b := C * ENNReal.ofReal ((2 + rho a x)^t))
    (iSup_le fun y => ?_) (ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top)
  rw [ENNReal.ofReal_div_of_pos (wp _ _ _ _), ofReal_norm,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (wp _ _ _ _)).ne' ENNReal.ofReal_ne_top,
    mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply (hg _).trans
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have hy := rhoNN a y
  have hz := rhoNN a (x-y)
  have hn : rho a (-y) = rho a y := by simp [rho]
  have e := Diagonal.subadditive ha x (-y)
  rw [hn, ← sub_eq_add_neg] at e
  have e' := le_mul_of_one_le_left hy (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
  calc
    _ ≤ ((2 + rho a x) * (1 + 2^j * rho a y))^t :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [mul_nonneg hx hy]) ht
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by simpa using (show 0 ≤ (2:ℝ)^j * rho a y by positivity)) hb) (by positivity)

private lemma initial (ha : Valid a) {g : Euclidean d → ℂ} (hg : g.HasTemperateGrowth)
    (j : ℕ) (t : ℝ) : ∃ b' : ℝ, t < b' ∧ ∀ x, maximalRatio a j b' g x < ∞ := by
  obtain ⟨k,C,hC⟩ := hg.2 0
  let A := Real.sqrt d
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hq := qnn ha
  refine ⟨max (Q a * k) (t+1), by grind, finiteFromGrowth ha j
    (t := Q a * k) (by positivity) (le_max_left _ _)
    (C := ENNReal.ofReal (|C| * (1+A)^k)) ENNReal.ofReal_lt_top ?_⟩
  intro z
  have hz := rhoNN a z
  have h2 : 1 ≤ 2 + rho a z := by linarith
  let R := (2 + rho a z) ^ Q a
  have hr : 1 ≤ R := Real.one_le_rpow h2 hq
  have hn : ‖z‖ ≤ A * R := by
    rw [EuclideanSpace.norm_eq]
    have e : A * R = Real.sqrt (∑ _i : Fin d, R^2) := by
      simp [A, Real.sqrt_mul, Real.sqrt_sq (show 0 ≤ R by linarith)]
    rw [e]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    have hi : 0 < a i := zero_lt_one.trans_le (ha i)
    have hi' : a i ≤ Q a := Finset.single_le_sum (f := a)
      (fun k _ => zero_le_one.trans (ha k)) (Finset.mem_univ i)
    have hi'' : |z i| ^ (1/a i) ≤ rho a z :=
      le_ciSup (Set.finite_range (fun k => |z k| ^ (1/a k))).bddAbove i
    have e' := Real.rpow_le_rpow (by positivity : 0 ≤ |z i| ^ (1/a i))
      (hi''.trans (show rho a z ≤ 2 + rho a z by linarith)) hi.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hi.ne', Real.rpow_one] at e'
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact e'.trans (Real.rpow_le_rpow_of_exponent_le h2 hi')) 2
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_mul (by positivity), Real.rpow_natCast, mul_assoc, ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  specialize hC z
  rw [norm_iteratedFDeriv_zero] at hC
  exact hC.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖z‖ ≤ (1+A)*R by nlinarith) _) (by positivity) (abs_nonneg _))

private lemma geometric {z : ℝ} (hz : z < 0) :
    (∑' l : ℕ, ENNReal.ofReal (((2:ℝ)^l)^z)) < ∞ := by
  simp_rw [← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2^z)]
  rw [ENNReal.tsum_geometric, lt_top_iff_ne_top, ENNReal.inv_ne_top, ← pos_iff_ne_zero, tsub_pos_iff_lt]
  exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hz)

private lemma conditional (ha : Valid a) (hr : 0 < r) (hr1 : r < 1) (hrp : r < p)
    (hw : Ah a (p/r) w) (C₀ : ℝ) (hb : Q a/r < b) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (j : ℕ) (u : WeakTempered d),
      Supported u {ξ | rho a ξ ≤ C₀ * 2^j} →
      ∀ g, Represents u g → MemLp g (ENNReal.ofReal p) (weighted w) →
      ∀ x, maximalRatio a j b g x < ∞ →
        ‖g x‖ₑ ≤ C * ((weighted w (box a x (1 / 2^j))) ^ (1/p))⁻¹ *
          eLpNorm g (ENNReal.ofReal p) (weighted w) := by
  have hp := hr.trans hrp
  obtain ⟨K,hK,hl⟩ := localBound hr hrp hw
  obtain ⟨C,D,hC,hD,he⟩ := estimate ha C₀ b r hr hr1 hb
  let S := ∑' l : ℕ, ENNReal.ofReal (((2:ℝ)^l)^(Q a - b*r))
  have hs : S < ∞ := geometric (sub_neg.mpr ((div_lt_iff₀ hr).mp hb))
  let T := ENNReal.ofReal C * (ENNReal.ofReal D * S)
  have ht : T < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs)
  refine ⟨T^(1/r) * K^(1/p), ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ht.ne).lt_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.ne).lt_top,?_⟩
  intro j u hu g hg hmem x hx
  let W := weighted w (box a x (1 / 2^j))
  let N := ∫⁻ y, ‖g y‖ₑ ^ p ∂weighted w
  obtain ⟨hw0,hwt,_⟩ := hl x (1 / 2^j) (by positivity)
  have gm : AEMeasurable g volume := hg.choose.1.continuous.aemeasurable
  have sh : shells a j b r g x ≤ S * (K * N * W⁻¹)^(r/p) := by
    unfold S shells
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro l
    apply mul_le_mul_right
    apply (ENNReal.rpow_le_rpow_iff (div_pos hp hr)).mp
    rw [← ENNReal.rpow_mul, show r/p*(p/r) = 1 by field_simp, ENNReal.rpow_one,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hw0.ne') (.inl hwt.ne)]
    have hsub : box a x (1 / 2^j) ⊆ box a x (2^l / 2^j) := by
      rw [← Diagonal.ball ha x (by positivity), ← Diagonal.ball ha x (by positivity)]
      intro y hy
      change rho a (y-x) < 1 / 2^j at hy
      change rho a (y-x) < 2^l / 2^j
      exact hy.trans_le (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity))
    refine (mul_le_mul_right (measure_mono (μ := weighted w) hsub) _).trans ?_
    refine ((hl x _ (by positivity : (0:ℝ) < 2^l / 2^j)).2.2.1 g gm).trans ?_
    exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
  have hzero : rho a 0 = 0 := by
    have h (i : Fin d) : 0 < (a i)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (ha i))
    simp [rho, Real.zero_rpow (h _).ne']
  have hle : ‖g x‖ₑ ≤ maximalRatio a j b g x := by
    refine le_iSup_of_le (0 : Euclidean d) ?_
    simp [weight, hzero]
  obtain ⟨h₁,h₂⟩ := (he j u hu).2 g hg x hx
  have v : ‖g x‖ₑ ^ r ≤ T * (K * N * W⁻¹)^(r/p) := by
    unfold T
    simp only [mul_assoc]
    exact (ENNReal.rpow_le_rpow hle hr.le).trans (h₁.trans (mul_le_mul_right
      (h₂.trans (mul_le_mul_right (by simpa only [mul_assoc] using sh) _)) _))
  have z := ENNReal.rpow_le_rpow v (by positivity : 0 ≤ 1/r)
  rw [← ENNReal.rpow_mul, show r*(1/r) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show r/p*(1/r) = 1/p by field_simp,
    ENNReal.mul_rpow_of_nonneg (K * N) W⁻¹ (by positivity), ENNReal.mul_rpow_of_nonneg K N (by positivity),
    ENNReal.inv_rpow] at z
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top (hg.choose.1.continuous.aestronglyMeasurable (μ := weighted w)),
    ENNReal.toReal_ofReal hp.le]
  exact z.trans_eq (by unfold W N; ac_rfl)

omit [NeZero d] in
private lemma volumeRatio (a : Axis d) (x : Euclidean d) (j : ℕ)
    {R : ℝ} (hR : 0 < R) (hp : 0 < p) (hr : 0 < r) :
    (volume (box a x (1 / 2^j)) / volume (box a 0 R))^(p/r) =
    (ENNReal.ofReal (((2:ℝ)^j)^(Q a/r) * R^(Q a/r)) ^ p)⁻¹ := by
  rw [Diagonal.volumeBox a x (by positivity), Diagonal.volumeBox a 0 hR,
    ← ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [mul_div_mul_left _ _ (by positivity), Real.div_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (by positivity), Real.one_rpow, one_div, Real.inv_rpow (by positivity),
    div_eq_mul_inv, ← mul_inv, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show Q a * (p/r) = Q a/r*p by ring]

private lemma invert {X W U K : ℝ≥0∞} (hp : 0 < p) (hx : 0 < X) (hxt : X < ∞)
    (hw : 0 < W) (hwt : W < ∞) (hu : 0 < U) (hut : U < ∞)
    (hle : (X^p)⁻¹ * U ≤ K * W) :
    (W^(1/p))⁻¹ ≤ (K * U⁻¹)^(1/p) * X := by
  have he : W⁻¹ ≤ K * U⁻¹ * X^p := by
    rw [mul_comm K, mul_assoc, mul_comm U⁻¹,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hu.ne') (.inl hut.ne),
      mul_comm W⁻¹, ENNReal.mul_inv_le_iff hw.ne' hwt.ne]
    rw [mul_comm, ENNReal.mul_inv_le_iff (ENNReal.rpow_pos_of_nonneg hx hp.le).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp.le hxt.ne)] at hle
    exact hle.trans_eq (by ac_rfl)
  have e := ENNReal.rpow_le_rpow he (by positivity : 0 ≤ 1/p)
  rw [ENNReal.inv_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, show p*(1/p) = 1 by field_simp, ENNReal.rpow_one] at e
  exact e

private lemma comparison (ha : Valid a) (hr : 0 < r) (hrp : r < p) (hw : Ah a (p/r) w) :
    ∃ L : ℝ≥0∞, L < ∞ ∧ ∀ (j : ℕ) x,
      ((weighted w (box a x (1 / 2^j))) ^ (1/p))⁻¹ ≤
        L * ENNReal.ofReal (((2:ℝ)^j)^(Q a/r) * (2 + rho a x)^(Q a/r)) := by
  have hp := hr.trans hrp
  obtain ⟨K,hK,hl⟩ := localBound hr hrp hw
  obtain ⟨hu,hut,_⟩ := hl 0 1 one_pos
  refine ⟨(K * (weighted w (box a 0 1))⁻¹)^(1/p),
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top hK.ne
      (ENNReal.inv_ne_top.mpr hu.ne'))).lt_top,?_⟩
  intro j x
  have hx := rhoNN a x
  have hR : 0 < 2 + rho a x := by positivity
  obtain ⟨he,het,_⟩ := hl x (1 / 2^j) (by positivity)
  have es : box a x (1 / 2^j) ⊆ box a 0 (2 + rho a x) := by
    rw [← Diagonal.ball ha x (by positivity), ← Diagonal.ball ha 0 hR]
    intro z hz
    change rho a (z-x) < 1 / 2^j at hz
    change rho a (z-0) < 2 + rho a x
    have h := Diagonal.subadditive ha (z-x) x
    rw [sub_add_cancel] at h
    rw [sub_zero]
    linarith [one_div_le_one_div_of_le one_pos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))]
  have bs : box a 0 1 ⊆ box a 0 (2 + rho a x) := by
    rw [← Diagonal.ball ha 0 one_pos, ← Diagonal.ball ha 0 hR]
    exact fun z hz => lt_of_lt_of_le (show rho a (z-0) < 1 from hz)
      (show 1 ≤ 2 + rho a x by linarith)
  have t := (hl 0 _ hR).2.2.2 _ (measurableBox _ _ _) es
  rw [volumeRatio a x j hR hp hr] at t
  exact invert hp (by positivity) ENNReal.ofReal_lt_top he het hu hut
    ((mul_le_mul_right (measure_mono bs) _).trans t)

theorem growth : growthType := by
  intro d _ a ha w p r hr hr1 hrp hw C₀ b hb
  obtain ⟨L,hL,hcomp⟩ := comparison ha hr hrp hw
  obtain ⟨C,hC,hbound⟩ := conditional ha hr hr1 hrp hw C₀ hb
  refine ⟨C,C*L,hC,ENNReal.mul_lt_top hC hL,?_⟩
  intro j u hu g hg hm x
  let N := eLpNorm g (ENNReal.ofReal p) (weighted w)
  have hn : N < ∞ := hm
  obtain ⟨b',hb',hinit⟩ := initial ha hg.choose j (Q a/r)
  obtain ⟨A,hA,hfirst⟩ := conditional ha hr hr1 hrp hw C₀ hb'
  have hfin : maximalRatio a j b g x < ∞ := by
    refine finiteFromGrowth ha j (div_nonneg (qnn ha) hr.le) hb.le
      (C := A * L * ENNReal.ofReal (((2:ℝ)^j)^(Q a/r)) * N)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA hL)
        ENNReal.ofReal_lt_top) hn) ?_ x
    intro z
    refine (hfirst j u hu g hg hm z (hinit z)).trans ?_
    have e := hcomp j z
    rw [ENNReal.ofReal_mul (by positivity)] at e
    exact (mul_le_mul_left (mul_le_mul_right e A) N).trans_eq (by ac_rfl)
  have h := hbound j u hu g hg hm x hfin
  exact ⟨hfin,h,h.trans ((mul_le_mul_left (mul_le_mul_right (hcomp j x) C) N).trans_eq
    (by unfold N; ac_rfl))⟩

end JointAnalysis.AN11.Peetre
