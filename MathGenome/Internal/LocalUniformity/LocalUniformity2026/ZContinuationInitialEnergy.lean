import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationInitialEnergy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationCutoff
namespace LocalUniformity.Eisenstein.ZContinuationInitialEnergy

open MeasureTheory Topology Filter
open scoped InnerProductSpace ContDiff ENNReal Matrix
open ContinuousLinearMap
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec ZContinuationInitialEnergySpec
open ZContinuationCutoffSpec (IsHeightCutoff cutoffMean eigenvalue)
open KubSpec (Group level)

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel ZEnergySpec.torusBorel
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

/-- The rescaled truncations have a uniform bound on the normalized
vertical derivative, even as their supports grow. -/
theorem exists_high_cutoff_conditional : existsHighCutoffStatement := by
  let η : ℝ → ℝ := fun t => 1 - Real.smoothTransition (t - 1)
  have hη : ContDiff ℝ ∞ η :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hone : ∀ t ≤ 1, η t = 1 := by
    intro t ht
    simp [η, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]
  have hzero : ∀ t ≥ 2, η t = 0 := by
    intro t ht
    simp [η, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith)]
  have hd : Continuous (fun t => t * deriv η t) :=
    continuous_id.mul (hη.continuous_deriv (by simp))
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hd.abs.continuousOn
  refine ⟨η, |t₀ * deriv η t₀|, hη, ?_, hone, hzero, abs_nonneg _, ?_⟩
  · intro t
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · intro Y hY y _
    let r := y / Y
    have hderiv : HasDerivAt (fun t => η (t / Y)) (deriv η r / Y) y := by
      have h := ((hη.differentiable (by simp) r).hasDerivAt).comp y
        ((hasDerivAt_id y).div_const Y)
      simpa only [r, Function.comp_def, id_eq, div_eq_mul_inv, one_mul, smul_eq_mul] using h
    rw [hderiv.deriv, show y * (deriv η r / Y) = r * deriv η r by
      dsimp [r]; ring]
    by_cases hr : r ∈ Set.Icc (1 : ℝ) 2
    · exact hmax hr
    · have hz : deriv η r = 0 := by
        by_cases hr' : r < 1
        · have he : η =ᶠ[𝓝 r] (fun _ => (1 : ℝ)) :=
            (eventually_lt_nhds hr').mono (fun t ht => hone t ht.le)
          rw [he.deriv_eq, deriv_const]
        · have hr'' : 2 < r := lt_of_not_ge (fun ht => hr ⟨le_of_not_gt hr', ht⟩)
          have he : η =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) :=
            (eventually_gt_nhds hr'').mono (fun t ht => hzero t ht.le)
          rw [he.deriv_eq, deriv_const]
      simp only [hz, mul_zero, abs_zero]
      exact abs_nonneg _

open private upper_open from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
open private embedded_det primitive_kernel_smooth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

/-- Each metric-normalized coordinate derivative of a row kernel is
bounded by the spectral parameter times the norm of that kernel. -/
theorem kernel_metric_partial_bound (v : PrimitiveRow) (s : ℂ) {p : Coordinates}
    (hp : p ∈ upper) (j : Fin 3) :
    ‖(p 2 : ℂ) * partialDerivative j (fun q => kernelTerm v q s) p‖ ≤
      ‖s‖ * ‖kernelTerm v p s‖ := by
  obtain ⟨a, hC, hD⟩ := v.property.exists_SL2_row 1
  let A := a.val.map embedding
  have ha : A.det = 1 := embedded_det a
  let q := action A p
  have hq : q ∈ upper := (Hyperbolic.Implementation.actionFormula A p ha hp).1
  have hform : (fun x => kernelTerm v x s) =ᶠ[𝓝 p]
      (fun x => (action A x 2 : ℂ) ^ s) := by
    filter_upwards [upper_open.mem_nhds hp] with x hx
    have H := Hyperbolic.Implementation.heightFormula A x ha hx
    rw [show A 1 0 = embedding (v.val 0) from congrArg embedding hC,
      show A 1 1 = embedding (v.val 1) from congrArg embedding hD] at H
    simp only [kernelTerm, H]
  obtain ⟨hsmooth, hisometry⟩ := Hyperbolic.Implementation.metricInvariance A p ha hp
  let w := fderiv ℝ (action A) p (Pi.single j 1)
  let P : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hP : HasFDerivAt (fun x => action A x 2)
      (P.comp (fderiv ℝ (action A) p)) p :=
    P.hasFDerivAt.comp p (hsmooth.differentiableAt (by simp)).hasFDerivAt
  have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ s)
      (s * (q 2 : ℂ) ^ (s - 1)) (q 2) :=
    (Complex.hasStrictDerivAt_cpow_const (c := s)
      (Complex.ofReal_mem_slitPlane.mpr hq)).hasDerivAt.comp_ofReal
  have hchain := hpow.hasFDerivAt.comp p hP
  change HasFDerivAt (fun x => (action A x 2 : ℂ) ^ s)
    ((ContinuousLinearMap.toSpanSingleton ℝ (s * (q 2 : ℂ) ^ (s - 1))).comp
      (P.comp (fderiv ℝ (action A) p))) p at hchain
  have hformula : partialDerivative j (fun x => kernelTerm v x s) p =
      (w 2 : ℂ) * (s * (q 2 : ℂ) ^ (s - 1)) := by
    unfold partialDerivative
    rw [hform.fderiv_eq (𝕜 := ℝ), hchain.fderiv]
    change (w 2 : ℂ) * _ = _
    rfl
  have hp' : 0 < p 2 := hp
  have hq' : 0 < q 2 := hq
  have hsquares : (∑ i, w i ^ 2) / q 2 ^ 2 = 1 / p 2 ^ 2 := by
    have hsingle : (∑ i : Fin 3, ((Pi.single j (1 : ℝ) : Coordinates) i) * ((Pi.single j (1 : ℝ) : Coordinates) i)) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    simpa only [metric, w, q, pow_two, hsingle] using hisometry (Pi.single j 1) (Pi.single j 1)
  have hbound : p 2 * |w 2| ≤ q 2 := by
    have hsum : w 2 ^ 2 ≤ ∑ i, w i ^ 2 :=
      Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 2)
    have hsq : (p 2 * |w 2|) ^ 2 ≤ q 2 ^ 2 := by
      have he : (∑ i, w i ^ 2) * p 2 ^ 2 = q 2 ^ 2 := by
        have h := hsquares
        field_simp at h
        exact h
      rw [mul_pow, sq_abs, ← he, mul_comm (p 2 ^ 2)]
      exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero hq'.le hsq
  have hqne : (q 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq'.ne'
  rw [hformula, hform.eq_of_nhds, Complex.cpow_sub _ _ hqne, Complex.cpow_one]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp', abs_of_pos hq']
  calc
    _ = (p 2 * |w 2| / q 2) * (‖s‖ * ‖(q 2 : ℂ) ^ s‖) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hq').mpr hbound)

/-- A shifted one-dimensional lattice estimate with a constant independent
of the shift and of the scale. -/
private theorem shifted_integer_sum (σ R u : ℝ) (hσ : 1 < σ) (hR : 1 ≤ R) :
    Summable (fun n : ℤ => (R + |(n : ℝ) + u|) ^ (-σ)) ∧
    (∑' n : ℤ, (R + |(n : ℝ) + u|) ^ (-σ)) ≤
      (2 : ℝ) ^ σ * (1 + 2 / (σ - 1)) * R ^ (1 - σ) := by
  have hRp : 0 < R := by linarith
  let f : ℝ → ℝ := fun t => (t + R) ^ (-σ)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by change 0 ≤ x at hx; positivity)
      (by linarith) (by linarith)
  have hpres := measurePreserving_add_right (volume : Measure ℝ) R
  have hemb := measurableEmbedding_addRight R
  have himg : (fun x : ℝ => x + R) '' Set.Ioi 0 = Set.Ioi R := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < t at ht
      exact lt_add_of_pos_left _ ht
    · intro hx
      exact ⟨x - R, by change R < x at hx; exact sub_pos.mpr hx, sub_add_cancel _ _⟩
  have hfint : IntegrableOn f (Set.Ioi 0) := by
    change IntegrableOn ((fun t : ℝ => t ^ (-σ)) ∘ fun t : ℝ => t + R) (Set.Ioi 0)
    apply (hpres.integrableOn_image hemb).mp
    rw [himg]
    exact integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) hRp
  have hfpos (t : ℝ) (ht : t ∈ Set.Ioi 0) : 0 ≤ f t :=
    Real.rpow_nonneg (add_nonneg ht.le hRp.le) _
  have hfint_eq : (∫ t in Set.Ioi 0, f t) = R ^ (1 - σ) / (σ - 1) := by
    rw [← hpres.setIntegral_image_emb hemb (fun t => t ^ (-σ)) (Set.Ioi 0),
      himg, integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hRp,
      show -σ + 1 = -(σ - 1) by ring, div_neg, neg_div, neg_neg,
      show -(σ - 1) = 1 - σ by ring]
  let F : ℤ → ℝ := fun n => (R + |(n : ℝ)|) ^ (-σ)
  have Fpos (n : ℤ) : 0 ≤ F n := Real.rpow_nonneg (add_nonneg hRp.le (abs_nonneg _)) _
  have hnat := hanti.summable_of_integrableOn_Ioi_zero hfint hfpos
  have hsum : Summable F := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · simpa only [F, Int.cast_natCast, Nat.abs_cast, add_comm R, f] using hnat
    · simpa only [F, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, add_comm R, f] using hnat
  have hsum_bound : (∑' n, F n) ≤ (1 + 2 / (σ - 1)) * R ^ (1 - σ) := by
    rw [← tsum_nat_add_neg_add_one hsum]
    have hf0 : f 0 ≤ R ^ (1 - σ) := by
      dsimp [f]
      rw [zero_add]
      exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    calc
      (∑' n : ℕ, (F n + F (-((n : ℤ) + 1)))) =
          (∑' n : ℕ, f n) + (∑' n : ℕ, f (n + 1 : ℕ)) := by
        have he (n : ℕ) : F n + F (-((n : ℤ) + 1)) = f n + f (n + 1 : ℕ) := by
          simp only [F, f, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
            abs_neg, Nat.cast_add, Nat.cast_one, Nat.abs_cast, add_comm R]
          rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
        simp_rw [he]
        exact hnat.tsum_add ((summable_nat_add_iff 1).mpr hnat)
      _ ≤ (f 0 + ∫ t in Set.Ioi 0, f t) + ∫ t in Set.Ioi 0, f t :=
        add_le_add (hanti.tsum_le_integral hfint hfpos) (hanti.tsum_add_one_le_integral hfint hfpos)
      _ ≤ _ := by
        rw [hfint_eq]
        calc
          _ ≤ (R ^ (1 - σ) + R ^ (1 - σ) / (σ - 1)) + R ^ (1 - σ) / (σ - 1) := by linarith
          _ = _ := by ring
  let k := ⌊u⌋
  let e : ℤ ≃ ℤ := Equiv.addRight k
  have hmajor (n : ℤ) : (R + |(n : ℝ) + u|) ^ (-σ) ≤ (2 : ℝ) ^ σ * F (e n) := by
    have hdiff : |(k : ℝ) - u| ≤ 1 := by
      rw [abs_le]
      exact ⟨by have := Int.lt_floor_add_one u; dsimp [k]; linarith,
        by have := Int.floor_le u; dsimp [k]; linarith⟩
    have htri : |(e n : ℝ)| ≤ |(n : ℝ) + u| + 1 := by
      change |((n + k : ℤ) : ℝ)| ≤ _
      rw [Int.cast_add, show (n : ℝ) + k = (n + u) + ((k : ℝ) - u) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    calc
      _ ≤ ((1 / 2 : ℝ) * (R + |(e n : ℝ)|)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith [abs_nonneg ((n : ℝ) + u)]) (by linarith)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), one_div, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  have hF := (hsum.comp_injective e.injective).mul_left ((2 : ℝ) ^ σ)
  have hh := hF.of_nonneg_of_le
    (fun n : ℤ => Real.rpow_nonneg (add_nonneg hRp.le (abs_nonneg ((n : ℝ) + u))) _) hmajor
  refine ⟨hh, (hh.tsum_le_tsum hmajor hF).trans ?_⟩
  rw [tsum_mul_left, e.tsum_eq]
  calc
    _ ≤ (2 : ℝ) ^ σ * ((1 + 2 / (σ - 1)) * R ^ (1 - σ)) :=
      mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = _ := by ring

open private embedding_re embedding_im from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions

/-- Compare the radial kernel to a product of one-dimensional kernels
in the two coefficient coordinates of the Eisenstein lattice. -/
private theorem shifted_eisenstein_sum (σ R : ℝ) (z : ℂ) (hσ : 1 < σ) (hR : 1 ≤ R) :
    let M := (2 : ℝ) ^ σ * (1 + 2 / (σ - 1))
    Summable (fun D : Integer => (‖embedding D + z‖ ^ 2 + R ^ 2) ^ (-σ)) ∧
    (∑' D : Integer, (‖embedding D + z‖ ^ 2 + R ^ 2) ^ (-σ)) ≤
      (5 : ℝ) ^ σ * M ^ 2 * R ^ (2 - 2 * σ) := by
  let M := (2 : ℝ) ^ σ * (1 + 2 / (σ - 1))
  let u := z.re + z.im / Real.sqrt 3
  let v := 2 * z.im / Real.sqrt 3
  let e : Integer ≃ ℤ × ℤ :=
    ⟨fun D => (D.re, D.im), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  let f : ℤ → ℝ := fun n => (R + |(n : ℝ) + u|) ^ (-σ)
  let g : ℤ → ℝ := fun n => (R + |(n : ℝ) + v|) ^ (-σ)
  have hRp : 0 < R := by linarith
  have hf₀ : ∀ n, 0 ≤ f n := fun n =>
    Real.rpow_nonneg (add_nonneg hRp.le (abs_nonneg ((n : ℝ) + u))) _
  have hg₀ : ∀ n, 0 ≤ g n := fun n =>
    Real.rpow_nonneg (add_nonneg hRp.le (abs_nonneg ((n : ℝ) + v))) _
  obtain ⟨hf, hfb⟩ := shifted_integer_sum σ R u hσ hR
  obtain ⟨hg, hgb⟩ := shifted_integer_sum σ R v hσ hR
  let G : ℤ × ℤ → ℝ := fun p => f p.1 * g p.2
  have hG : Summable G := hf.mul_of_nonneg hg hf₀ hg₀
  have hmajor (D : Integer) :
      (‖embedding D + z‖ ^ 2 + R ^ 2) ^ (-σ) ≤ (5 : ℝ) ^ σ * G (e D) := by
    let w := embedding D + z
    let r := Real.sqrt 3
    have hr : 1 ≤ r := by
      dsimp [r]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hre : (D.re : ℝ) + u = w.re + w.im / r := by
      dsimp [w, u, r]
      rw [embedding_re, embedding_im]
      field_simp [show Real.sqrt 3 ≠ 0 by positivity]
      ring
    have him : (D.im : ℝ) + v = 2 * w.im / r := by
      dsimp [w, v, r]
      rw [embedding_im]
      field_simp [show Real.sqrt 3 ≠ 0 by positivity]
    have h₁ : |(D.re : ℝ) + u| ≤ 2 * ‖w‖ := by
      rw [hre]
      refine (abs_add_le _ _).trans ?_
      have h := Complex.abs_im_le_norm w
      rw [abs_div, abs_of_pos (by linarith : 0 < r)]
      have : |w.im| / r ≤ ‖w‖ :=
        (div_le_iff₀ (by linarith : 0 < r)).mpr (h.trans (le_mul_of_one_le_right (norm_nonneg _) hr))
      linarith [Complex.abs_re_le_norm w]
    have h₂ : |(D.im : ℝ) + v| ≤ 2 * ‖w‖ := by
      rw [him, abs_div, abs_mul, abs_of_pos (by linarith : 0 < r), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply (div_le_iff₀ (by linarith : 0 < r)).mpr
      exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) (by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) hr)
    have hle : (R + |(D.re : ℝ) + u|) * (R + |(D.im : ℝ) + v|) ≤
        5 * (‖w‖ ^ 2 + R ^ 2) := by
      calc
        _ ≤ (R + 2 * ‖w‖) * (R + 2 * ‖w‖) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [sq_nonneg (2 * R - ‖w‖)]
    calc
      _ ≤ ((1 / 5 : ℝ) * ((R + |(D.re : ℝ) + u|) * (R + |(D.im : ℝ) + v|))) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), one_div,
          Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), inv_inv,
          Real.mul_rpow (by positivity) (by positivity)]
        rfl
  have hGe := (hG.comp_injective e.injective).mul_left ((5 : ℝ) ^ σ)
  have hsum := hGe.of_nonneg_of_le (fun D => Real.rpow_nonneg (by positivity) _) hmajor
  refine ⟨hsum, (hsum.tsum_le_tsum hmajor hGe).trans ?_⟩
  rw [tsum_mul_left, e.tsum_eq, hG.tsum_prod' (fun n => hg.mul_left (f n))]
  change (5 : ℝ) ^ σ * (∑' a : ℤ, ∑' b : ℤ, f a * g b) ≤ _
  simp_rw [tsum_mul_left, tsum_mul_right]
  calc
    _ ≤ (5 : ℝ) ^ σ * ((M * R ^ (1 - σ)) * (M * R ^ (1 - σ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hfb hgb (tsum_nonneg hg₀) (by dsimp [M]; positivity)) (by positivity)
    _ = _ := by
      rw [show (2 - 2 * σ : ℝ) = (1 - σ) + (1 - σ) by ring, Real.rpow_add hRp]
      ring

open private norm_positive from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private abs_re_im_le eWeight_norm_le uWeight_norm_le vWeight_norm_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
open private primitiveRowsPerm familyWeight from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp

private theorem one_le_embedding_norm {C : Integer} (hC : C ≠ 0) : 1 ≤ ‖embedding C‖ := by
  have h : (1 : ℝ) ≤ (C.norm : ℝ) := by exact_mod_cast (norm_positive hC)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [one_pow]
  change 1 ≤ normSquared (embedding C)
  rwa [(embedding_norm C).1]

private abbrev PlaneLattice := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

private def planeLatticePoint (C : Integer) : PlaneLattice :=
  ⟨fun i => ((![(C.re), (C.im)] : Fin 2 → ℤ) i : ℝ),
    ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ _).mpr
      (fun i => ⟨(![C.re, C.im] : Fin 2 → ℤ) i, by simp⟩)⟩

private theorem planeLatticePoint_injective : Function.Injective planeLatticePoint := by
  intro C D h
  apply QuadraticAlgebra.ext
  · have hh := congrArg (fun x : PlaneLattice => x.val 0) h
    change (C.re : ℝ) = (D.re : ℝ) at hh
    exact_mod_cast hh
  · have hh := congrArg (fun x : PlaneLattice => x.val 1) h
    change (C.im : ℝ) = (D.im : ℝ) at hh
    exact_mod_cast hh

private theorem summable_embedding_rpow (r : ℝ) (hr : r < -2) :
    Summable (fun C : {C : Integer // C ≠ 0} => ‖embedding C.val‖ ^ r) := by
  have hrank : Module.finrank ℤ PlaneLattice = 2 := by
    rw [ZLattice.rank ℝ]
    simp
  have hl := ZLattice.summable_norm_rpow PlaneLattice r (by rw [hrank]; exact hr)
  have hi : Function.Injective (fun C : {C : Integer // C ≠ 0} => planeLatticePoint C.val) :=
    planeLatticePoint_injective.comp Subtype.val_injective
  have hs := (hl.comp_injective hi).mul_left ((1 / 2 : ℝ) ^ r)
  refine hs.of_nonneg_of_le (fun C => Real.rpow_nonneg (norm_nonneg (embedding C.val)) _) ?_
  intro C
  have hne : planeLatticePoint C.val ≠ 0 := fun h =>
    C.property (planeLatticePoint_injective (h.trans (by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [planeLatticePoint])))
  have hle : ‖planeLatticePoint C.val‖ ≤ 2 * ‖embedding C.val‖ := by
    change ‖(fun i => ((![(C.val.re), (C.val.im)] : Fin 2 → ℤ) i : ℝ))‖ ≤ _
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (abs_re_im_le C.val).1
    · exact (abs_re_im_le C.val).2
  change _ ≤ (1 / 2 : ℝ) ^ r * ‖planeLatticePoint C.val‖ ^ r
  rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (norm_pos_iff.mpr hne))
    (by linarith) (by linarith)

private theorem nonzero_kernel_sum (s : ℂ) (hs : 2 < s.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Coordinates, 1 ≤ p 2 →
      Summable (fun v : {v : PrimitiveRow // v.1 0 ≠ 0} => ‖kernelTerm v.val p s‖) ∧
      (∑' v : {v : PrimitiveRow // v.1 0 ≠ 0}, ‖kernelTerm v.val p s‖) ≤
        C * p 2 ^ (2 - s.re) := by
  let σ := s.re
  let M := (2 : ℝ) ^ σ * (1 + 2 / (σ - 1))
  let A := (5 : ℝ) ^ σ * M ^ 2
  let I := {C : Integer // C ≠ 0}
  let F : I → ℝ := fun C => ‖embedding C.val‖ ^ (2 - 2 * σ)
  have hs' : 2 < σ := hs
  have hF : Summable F := summable_embedding_rpow _ (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * (∑' C, F C), mul_nonneg hA (tsum_nonneg fun C => by
    dsimp [F]; positivity), ?_⟩
  intro p hp
  let y := p 2
  have hy : 0 < y := by dsimp [y]; linarith
  let G : I × Integer → ℝ := fun x => y ^ σ *
    (‖embedding x.2 + embedding x.1.val * horizontal p‖ ^ 2 +
      (‖embedding x.1.val‖ * y) ^ 2) ^ (-σ)
  have hG₀ : ∀ x, 0 ≤ G x := fun x => by dsimp [G]; positivity
  have hrow (C : I) : Summable (fun D => G (C,D)) ∧
      (∑' D, G (C,D)) ≤ A * y ^ (2 - σ) * F C := by
    have hC := one_le_embedding_norm C.property
    have hR : 1 ≤ ‖embedding C.val‖ * y :=
      one_le_mul_of_one_le_of_one_le hC hp
    obtain ⟨hS, hB⟩ := shifted_eisenstein_sum σ _ (embedding C.val * horizontal p)
      (by linarith) hR
    refine ⟨hS.mul_left _, ?_⟩
    simp only [G, tsum_mul_left]
    calc
      _ ≤ y ^ σ * (A * (‖embedding C.val‖ * y) ^ (2 - 2 * σ)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (norm_nonneg _) hy.le]
        have hyP : y ^ (2 - σ) = y ^ σ * y ^ (2 - 2 * σ) := by
          rw [← Real.rpow_add hy]
          congr 1
          ring
        rw [hyP]
        unfold F
        ring
  have hbound : Summable (fun C : I => A * y ^ (2 - σ) * F C) := hF.mul_left _
  have houter : Summable (fun C : I => ∑' D, G (C,D)) :=
    hbound.of_nonneg_of_le (fun C => tsum_nonneg (fun D => hG₀ (C,D))) (fun C => (hrow C).2)
  have hG := (summable_prod_of_nonneg hG₀).mpr ⟨fun C => (hrow C).1, houter⟩
  let e : {v : PrimitiveRow // v.1 0 ≠ 0} → I × Integer :=
    fun v => (⟨v.val.val 0, v.property⟩, v.val.val 1)
  have he : Function.Injective e := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg (fun x : I × Integer => x.1.val) h
    · exact congrArg Prod.snd h
  have hEq (v : {v : PrimitiveRow // v.1 0 ≠ 0}) : ‖kernelTerm v.val p s‖ = G (e v) := by
    have hd : 0 < ‖embedding (v.val.val 0)‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_embedding_norm v.property)
    have hp' : 0 < p 2 := hy
    have hden : 0 < ‖embedding (v.val.val 0) * horizontal p + embedding (v.val.val 1)‖ ^ 2 +
      ‖embedding (v.val.val 0)‖ ^ 2 * p 2 ^ 2 := by positivity
    have hpos : 0 < rowHeight (embedding (v.val.val 0)) (embedding (v.val.val 1)) p :=
      div_pos hy hden
    rw [kernelTerm, Complex.norm_cpow_eq_rpow_re_of_pos hpos, rowHeight, normSquared, normSquared,
      Real.div_rpow hy.le hden.le]
    change _ = y ^ σ * (‖embedding (v.val.val 1) + embedding (v.val.val 0) * horizontal p‖ ^ 2 +
      (‖embedding (v.val.val 0)‖ * y) ^ 2) ^ (-σ)
    rw [Real.rpow_neg (by positivity), div_eq_mul_inv, mul_pow,
      add_comm (embedding (v.val.val 1))]
  refine ⟨(hG.comp_injective he).congr (fun v => (hEq v).symm), ?_⟩
  calc
    _ = ∑' v, (G ∘ e) v := tsum_congr hEq
    _ ≤ ∑' v, G v := tsum_comp_le_tsum_of_inj hG hG₀ he
    _ = ∑' C : I, ∑' D, G (C,D) := hG.tsum_prod' (fun C => (hrow C).1)
    _ ≤ ∑' C : I, A * y ^ (2 - σ) * F C :=
      houter.tsum_le_tsum (fun C => (hrow C).2) hbound
    _ = _ := by rw [tsum_mul_left]; ring

private theorem translatedWeight_norm_le (ν : Character) (f : CuspSpec.Family)
    (g : Group) (v : PrimitiveRow) : ‖CuspSpec.translatedWeight ν f g v.val‖ ≤ 1 := by
  have he : CuspSpec.translatedWeight ν f g v.val = familyWeight ν f (primitiveRowsPerm g⁻¹ v) := by
    cases f with
    | base => simp [familyWeight, eWeight, CuspSpec.translatedWeight, CuspSpec.extra, primitiveRowsPerm]
    | u π => rfl
    | v π =>
      simp only [familyWeight, vWeight, eWeight, CuspSpec.translatedWeight, CuspSpec.extra,
        primitiveRowsPerm, Equiv.coe_fn_mk]
      split <;> simp_all [mul_assoc]
  rw [he]
  cases f with
  | base => exact eWeight_norm_le ν _
  | u π => exact uWeight_norm_le ν π _
  | v π => exact vWeight_norm_le ν π _

theorem decay_conditional : decayStatement := by
  intro ν π a g s hs
  obtain ⟨C, hC, hker⟩ := nonzero_kernel_sum s hs
  let A := ‖a 0‖ + ‖a 1‖ + ‖a 2‖
  let B := A * (1 + 3 * ‖s‖)
  have hB : 0 ≤ B := by dsimp [B, A]; positivity
  refine ⟨B * C, mul_nonneg hB hC, ?_⟩
  intro p hp
  have hpu : p ∈ upper := by change 0 < p 2; linarith
  obtain ⟨hS, hSum⟩ := hker p hp
  have hpos (v : {v : PrimitiveRow // v.1 0 ≠ 0}) :
      0 ≤ translatedSize ν π a g p s v := by unfold translatedSize; positivity
  have hle (v : {v : PrimitiveRow // v.1 0 ≠ 0}) :
      translatedSize ν π a g p s v ≤ B * ‖kernelTerm v.val p s‖ := by
    let w := a 0 * CuspSpec.translatedWeight ν .base g v.val.val +
      a 1 * CuspSpec.translatedWeight ν (.u π) g v.val.val +
      a 2 * CuspSpec.translatedWeight ν (.v π) g v.val.val
    have hw : ‖w‖ ≤ A := by
      have hterm (i : Fin 3) (f : CuspSpec.Family) :
          ‖a i * CuspSpec.translatedWeight ν f g v.val.val‖ ≤ ‖a i‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (translatedWeight_norm_le ν f g v.val)
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hterm 0 .base) (hterm 1 (.u π)))) (hterm 2 (.v π)))
    have hpartial (j : Fin 3) :
        partialDerivative j (fun q => translatedTerm ν π a g v.val q s) p =
          w * partialDerivative j (fun q => kernelTerm v.val q s) p := by
      unfold partialDerivative
      change fderiv ℝ (fun q => w * kernelTerm v.val q s) p _ = _
      rw [fderiv_const_mul ((primitive_kernel_smooth s v.val hpu).differentiableAt (by simp))]
      rfl
    change ‖w * kernelTerm v.val p s‖ + _ ≤ _
    have hderiv j :
        ‖(p 2 : ℂ) * partialDerivative j (fun q => translatedTerm ν π a g v.val q s) p‖ ≤
          A * (‖s‖ * ‖kernelTerm v.val p s‖) := by
      rw [hpartial, mul_left_comm, norm_mul]
      exact mul_le_mul hw (kernel_metric_partial_bound v.val s hpu j)
        (norm_nonneg _) (by dsimp [A]; positivity)
    calc
      _ ≤ A * ‖kernelTerm v.val p s‖ + ∑ j : Fin 3, A * (‖s‖ * ‖kernelTerm v.val p s‖) :=
        add_le_add (by rw [norm_mul]; gcongr) (Finset.sum_le_sum (fun j _ => hderiv j))
      _ = _ := by simp [B]; ring
  have hMaj := hS.mul_left B
  have h := hMaj.of_nonneg_of_le hpos hle
  refine ⟨h, (h.tsum_le_tsum hle hMaj).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ B * (C * p 2 ^ (2 - s.re)) := mul_le_mul_of_nonneg_left hSum hB
    _ = _ := by ring

open private act_upper from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

open private kernelTerm_integralAction kernelTerm_zero_row primitiveRowsByFirst zeroFirstRows
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp

private theorem family_translation (ν : Character) (f : CuspSpec.Family) (g : Group)
    (s : ℂ) (hs : s ∈ convergenceDomain) {p : Coordinates} (hp : p ∈ upper) :
    let A := fun v : PrimitiveRow => CuspSpec.translatedWeight ν f g v.val * kernelTerm v p s
    Summable A ∧ CuspSpec.familySeries ν f (integralAction g p) s =
      CuspSpec.constantCoefficient ν f g * (p 2 : ℂ) ^ s +
        ∑' v : {v : PrimitiveRow // v.1 0 ≠ 0}, A v.val := by
  let A := fun v : PrimitiveRow => CuspSpec.translatedWeight ν f g v.val * kernelTerm v p s
  let F := fun v : PrimitiveRow => summand (familyWeight ν f) s v (integralAction g p)
  have hn : NormalSpatial (familyWeight ν f) s := by
    obtain ⟨hE, hUV⟩ := ZSeries.normal_convergence.1 ν s hs
    cases f with
    | base => exact hE
    | u π => exact (hUV π).1
    | v π => exact (hUV π).2
  have hP : integralAction g p ∈ upper := act_upper g hp
  obtain ⟨bound, hbound, hbound_le⟩ := hn.2.1 {integralAction g p}
    (isCompact_singleton) (Set.singleton_subset_iff.mpr hP) 0
  have hF : Summable F := hbound.of_norm_bounded (fun v => by
    simpa only [F, norm_iteratedFDeriv_zero] using hbound_le v _ (Set.mem_singleton _))
  have hAeq (v : PrimitiveRow) : A v = F (primitiveRowsPerm g⁻¹ v) := by
    have he : primitiveRowsPerm g (primitiveRowsPerm g⁻¹ v) = v := (primitiveRowsPerm g).right_inv v
    have hw : CuspSpec.translatedWeight ν f g v.val = familyWeight ν f (primitiveRowsPerm g⁻¹ v) := by
      cases f with
      | base => simp [familyWeight, eWeight, CuspSpec.translatedWeight, CuspSpec.extra, primitiveRowsPerm]
      | u π => rfl
      | v π =>
        simp only [familyWeight, vWeight, eWeight, CuspSpec.translatedWeight, CuspSpec.extra,
          primitiveRowsPerm, Equiv.coe_fn_mk]
        split <;> simp_all [mul_assoc]
    simp only [A, F, summand, kernelTerm_integralAction g _ p hp s, he, hw]
  have hA : Summable A := (hF.comp_injective (primitiveRowsPerm g⁻¹).injective).congr
    (fun v => (hAeq v).symm)
  refine ⟨hA, ?_⟩
  have ha : CuspSpec.familySeries ν f (integralAction g p) s = ∑' v, A v := by
    simp_rw [hAeq]
    rw [(primitiveRowsPerm g⁻¹).tsum_eq]
    cases f <;> rfl
  let e : Integerˣ ≃ {v : PrimitiveRow // v.1 0 = 0} :=
    { toFun := fun D => ⟨primitiveRowsByFirst ⟨0, zeroFirstRows D⟩, rfl⟩
      invFun := fun v => zeroFirstRows.symm ⟨v.val.val 1, by have h := v.val.property; change IsCoprime (v.val.val 0) (v.val.val 1) at h; rwa [v.property] at h⟩
      left_inv := by intro D; exact zeroFirstRows.symm_apply_apply D
      right_inv := by
        intro v
        apply Subtype.ext
        apply Subtype.ext
        funext i
        fin_cases i
        · exact v.property.symm
        · exact congrArg Subtype.val (zeroFirstRows.apply_symm_apply _) }
  have hz : (∑' v : {v : PrimitiveRow // v.1 0 = 0}, A v.val) =
      CuspSpec.constantCoefficient ν f g * (p 2 : ℂ) ^ s := by
    rw [← e.tsum_eq]
    unfold CuspSpec.constantCoefficient
    rw [← tsum_mul_right]
    apply tsum_congr
    intro D
    change CuspSpec.translatedWeight ν f g ![0,(D : Integer)] *
      kernelTerm (e D).val p s = _
    rw [kernelTerm_zero_row _ (e D).property]
  rw [ha, ← hz]
  exact (hA.tsum_subtype_add_tsum_subtype_compl {v : PrimitiveRow | v.val 0 = 0}).symm

/-- The translated Eisenstein combination has the same growing term
as the computed horizontal mean. -/
private theorem translated_combination_expansion_aux (ν : Character) (π : PrimaryPrime)
    (a : Fin 3 → ℂ) (g : Group) (s : ℂ) (hs : s ∈ convergenceDomain)
    {p : Coordinates} (hp : p ∈ upper) :
    combination ν π a (integralAction g p) s =
      meanLeading ν π a g * (p 2 : ℂ) ^ s +
        ∑' v : {v : PrimitiveRow // v.1 0 ≠ 0}, translatedTerm ν π a g v.val p s := by
  let I := {v : PrimitiveRow // v.1 0 ≠ 0}
  let A (f : CuspSpec.Family) (v : I) :=
    CuspSpec.translatedWeight ν f g v.val.val * kernelTerm v.val p s
  have hS (f : CuspSpec.Family) : Summable (A f) :=
    (family_translation ν f g s hs hp).1.comp_injective Subtype.val_injective
  have hExpand (f : CuspSpec.Family) :
      CuspSpec.familySeries ν f (integralAction g p) s =
        CuspSpec.constantCoefficient ν f g * (p 2 : ℂ) ^ s + ∑' v, A f v :=
    (family_translation ν f g s hs hp).2
  have hTsum : (∑' v : I, translatedTerm ν π a g v.val p s) =
      a 0 * (∑' v, A .base v) + a 1 * (∑' v, A (.u π) v) + a 2 * (∑' v, A (.v π) v) := by
    have hEq (v : I) : translatedTerm ν π a g v.val p s =
        a 0 * A .base v + a 1 * A (.u π) v + a 2 * A (.v π) v := by unfold translatedTerm A; ring
    simp_rw [hEq]
    rw [((hS .base).mul_left (a 0) |>.add ((hS (.u π)).mul_left (a 1))).tsum_add
        ((hS (.v π)).mul_left (a 2)),
      ((hS .base).mul_left (a 0)).tsum_add ((hS (.u π)).mul_left (a 1))]
    simp only [tsum_mul_left]
  rw [hTsum]
  change a 0 * CuspSpec.familySeries ν .base (integralAction g p) s +
    a 1 * CuspSpec.familySeries ν (.u π) (integralAction g p) s +
    a 2 * CuspSpec.familySeries ν (.v π) (integralAction g p) s = _
  rw [hExpand, hExpand, hExpand]
  unfold meanLeading
  ring


/-- Subtracting the computed mean cancels the growing term and leaves
a uniformly decaying function in every translated end. -/
theorem translated_remainder_bound_conditional (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ)
    (g : Group) (s : ℂ) (hs : s ∈ convergenceDomain) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Coordinates, 1 ≤ p 2 →
      ‖combination ν π a (integralAction g p) s - combinationMean ν π a g (p 2) s‖ ≤
        C * p 2 ^ (2 - s.re) := by
  let coeff (f : CuspSpec.Family) :=
    CuspSpec.planeFactor 1 s *
      (CuspSpec.deletedZeta f (3 * s - 3) / CuspSpec.deletedZeta f (3 * s - 2)) *
      CuspSpec.localSeries ν f g s
  let d := a 0 * coeff .base + a 1 * coeff (.u π) + a 2 * coeff (.v π)
  have hmean (f : CuspSpec.Family) (y : ℝ) (hy : 0 < y) :
      CuspSpec.average ν f g y s =
        CuspSpec.constantCoefficient ν f g * (y : ℂ) ^ s +
          coeff f * (y : ℂ) ^ (2 - s) := by
    rw [Cusp.factorization ν f g y s hy hs]
    simp only [coeff, CuspSpec.planeFactor, Complex.ofReal_one, Complex.one_cpow]
    ring
  have hb (y : ℝ) (hy : 0 < y) :
      combinationMean ν π a g y s = meanLeading ν π a g * (y : ℂ) ^ s +
        d * (y : ℂ) ^ (2 - s) := by
    rw [combinationMean, hmean .base y hy, hmean (.u π) y hy, hmean (.v π) y hy]
    unfold meanLeading d
    ring
  obtain ⟨C, hC, hdecay⟩ := decay_conditional ν π a g s hs
  refine ⟨C + ‖d‖, add_nonneg hC (norm_nonneg _), ?_⟩
  intro p hp
  have hp' : 0 < p 2 := by linarith
  obtain ⟨hS, hsum⟩ := hdecay p hp
  let I := {v : PrimitiveRow // v.1 0 ≠ 0}
  have hle (v : I) : ‖translatedTerm ν π a g v.val p s‖ ≤
      translatedSize ν π a g p s v := by
    unfold translatedSize
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => norm_nonneg _))
  have hnorm : Summable (fun v : I => ‖translatedTerm ν π a g v.val p s‖) :=
    hS.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have htsum : ‖∑' v : I, translatedTerm ν π a g v.val p s‖ ≤ C * p 2 ^ (2 - s.re) :=
    (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hle hS).trans hsum)
  rw [translated_combination_expansion_aux ν π a g s hs hp', hb (p 2) hp']
  simp only [add_sub_add_left_eq_sub]
  change ‖(∑' v : I, translatedTerm ν π a g v.val p s) - d * (p 2 : ℂ) ^ (2 - s)‖ ≤ _
  calc
    _ ≤ ‖∑' v : I, translatedTerm ν π a g v.val p s‖ + ‖d * (p 2 : ℂ) ^ (2 - s)‖ :=
      norm_sub_le _ _
    _ ≤ C * p 2 ^ (2 - s.re) + ‖d‖ * p 2 ^ (2 - s.re) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp', Complex.sub_re, Complex.re_ofNat]
      exact add_le_add_left htsum _
    _ = _ := by ring


private theorem partialDerivative_linear (j : Fin 3) (c : ℂ) {f g : Coordinates → ℂ}
    {p : Coordinates} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDerivative j (fun q => c * f q + g q) p =
      c * partialDerivative j f p + partialDerivative j g p := by
  unfold partialDerivative
  change (fderiv ℝ ((fun q => c * f q) + g) p) _ = _
  rw [fderiv_add (hf.const_mul c) hg, fderiv_const_mul hf]
  rfl

private theorem laplacian_linear (c : ℂ) {f g : Coordinates → ℂ} {p : Coordinates}
    (hp : p ∈ upper) (hf : ContDiffOn ℝ ∞ f upper) (hg : ContDiffOn ℝ ∞ g upper) :
    laplacian (fun q => c * f q + g q) p = c * laplacian f p + laplacian g p := by
  have hd (u : Coordinates → ℂ) (hu : ContDiffOn ℝ ∞ u upper) {x : Coordinates}
      (hx : x ∈ upper) : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (upper_open.mem_nhds hx)).differentiableAt (by simp)
  have hd' (u : Coordinates → ℂ) (hu : ContDiffOn ℝ ∞ u upper) (j : Fin 3) :
      DifferentiableAt ℝ (partialDerivative j u) p := by
    have h := hu.fderiv_of_isOpen upper_open (by simp : (1 : ℕ∞ω) + 1 ≤ ((⊤ : ℕ∞) : ℕ∞ω))
    exact ((h.contDiffAt (upper_open.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have he (j : Fin 3) : partialDerivative j (fun q => c * f q + g q) =ᶠ[𝓝 p]
      (fun q => c * partialDerivative j f q + partialDerivative j g q) := by
    filter_upwards [upper_open.mem_nhds hp] with x hx
    exact partialDerivative_linear j c (hd f hf hx) (hd g hg hx)
  have h₂ j : partialDerivative j (partialDerivative j (fun q => c * f q + g q)) p =
      c * partialDerivative j (partialDerivative j f) p +
        partialDerivative j (partialDerivative j g) p := by
    have h := (he j).fderiv_eq (𝕜 := ℝ)
    change (fderiv ℝ (partialDerivative j (fun q => c * f q + g q)) p) _ = _
    rw [h]
    exact partialDerivative_linear j c (hd' f hf j) (hd' g hg j)
  simp only [laplacian, (he 2).eq_of_nhds, h₂, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem quotient_eigenfunction_aux (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ)
    (H : Subgroup Group) (hH : CommonInvariance ν π H) {s : ℂ} (hs : s ∈ convergenceDomain) :
    ∃ f : OrbitSpace H → ℂ, (∀ p : Upper, f (project H p) = combination ν π a p.val s) ∧
      ContDiffOn ℝ ∞ (liftScalar f) upper ∧
      ∀ p : Upper, laplacian (liftScalar f) p.val = eigenvalue s * f (project H p) := by
  let f : OrbitSpace H → ℂ := Quot.lift (fun p : Upper => combination ν π a p.val s) (by
    rintro p q ⟨g, hg, he⟩
    unfold combination
    rw [← he,
      hH (E ν) (by simp) g hg s hs p.val p.property,
      hH (U ν π) (by simp) g hg s hs p.val p.property,
      hH (V ν π) (by simp) g hg s hs p.val p.property])
  have hEq : ∀ p : Upper, f (project H p) = combination ν π a p.val s := fun _ => rfl
  have hEqOn : Set.EqOn (liftScalar f) (fun q => combination ν π a q s) upper := by
    intro p hp
    simp only [liftScalar, dite_eq_left hp, hEq]
  obtain ⟨hE, hrest⟩ := ZSeries.normal_convergence.1 ν s hs
  obtain ⟨hU, hV⟩ := hrest π
  let F₀ : Coordinates → ℂ := fun p => E ν p s
  let F₁ : Coordinates → ℂ := fun p => U ν π p s
  let F₂ : Coordinates → ℂ := fun p => V ν π p s
  have h₀ : ContDiffOn ℝ ∞ F₀ upper := hE.2.2.1
  have h₁ : ContDiffOn ℝ ∞ F₁ upper := hU.2.2.1
  have h₂ : ContDiffOn ℝ ∞ F₂ upper := hV.2.2.1
  have hscaled : ContDiffOn ℝ ∞ (fun q => a 2 * F₂ q) upper := contDiffOn_const.mul h₂
  have hsum : ContDiffOn ℝ ∞ (fun q => a 1 * F₁ q + a 2 * F₂ q) upper :=
    (contDiffOn_const.mul h₁).add hscaled
  have htotal : ContDiffOn ℝ ∞ (fun q => a 0 * F₀ q + (a 1 * F₁ q + a 2 * F₂ q)) upper :=
    (contDiffOn_const.mul h₀).add hsum
  have hEqOn' : Set.EqOn (liftScalar f) (fun q => a 0 * F₀ q + (a 1 * F₁ q + a 2 * F₂ q)) upper := by
    intro q hq
    exact (hEqOn hq).trans (by unfold combination; change (_ + _) + _ = _; rw [add_assoc])
  refine ⟨f, hEq, htotal.congr hEqOn', ?_⟩
  intro p
  obtain ⟨hE, hR⟩ := ZSeries.laplacian_eigenvalue ν s hs
  obtain ⟨hU, hV⟩ := hR π
  have he (j : Fin 3) : partialDerivative j (liftScalar f) =ᶠ[𝓝 p.val]
      partialDerivative j (fun q => a 0 * F₀ q + (a 1 * F₁ q + a 2 * F₂ q)) := by
    have heq := hEqOn'.eventuallyEq_of_mem (upper_open.mem_nhds p.property)
    filter_upwards [heq.fderiv (𝕜 := ℝ)] with q hq
    exact congrArg (fun L : Coordinates →L[ℝ] ℂ => L (Pi.single j 1)) hq
  have he₂ j : partialDerivative j (partialDerivative j (liftScalar f)) p.val =
      partialDerivative j (partialDerivative j
        (fun q => a 0 * F₀ q + (a 1 * F₁ q + a 2 * F₂ q))) p.val := by
    change (fderiv ℝ (partialDerivative j (liftScalar f)) p.val) _ =
      (fderiv ℝ (partialDerivative j
        (fun q => a 0 * F₀ q + (a 1 * F₁ q + a 2 * F₂ q))) p.val) _
    rw [(he j).fderiv_eq (𝕜 := ℝ)]
  have hLap : laplacian (liftScalar f) p.val =
      laplacian (fun q => a 0 * F₀ q + (a 1 * F₁ q + a 2 * F₂ q)) p.val := by
    simp only [laplacian, he₂, (he 2).eq_of_nhds]
  have hscaledLap : laplacian (fun q => a 2 * F₂ q) p.val = a 2 * laplacian F₂ p.val := by
    have hz : ∀ j : Fin 3, partialDerivative j (fun _ => (0 : ℂ)) = fun _ => 0 := by
      intro j
      funext x
      simp [partialDerivative]
    have hL : laplacian (fun _ => (0 : ℂ)) p.val = 0 := by simp [laplacian, hz]
    simpa only [add_zero, hL] using
      (laplacian_linear (f := F₂) (g := fun _ => 0) (a 2) p.property h₂ contDiffOn_const)
  rw [hLap, laplacian_linear _ p.property h₀ hsum, laplacian_linear _ p.property h₁ hscaled,
    hscaledLap, hEq]
  change a 0 * laplacian (fun q => E ν q s) p.val +
      (a 1 * laplacian (fun q => U ν π q s) p.val + a 2 * laplacian (fun q => V ν π q s) p.val) = _
  rw [hE p.val p.property, hU p.val p.property, hV p.val p.property]
  unfold combination eigenvalue
  ring

theorem translated_combination_expansion_conditional : translatedExpansionStatement := by
  intro ν π a g s hs p hp
  exact translated_combination_expansion_aux ν π a g s hs hp

theorem original_quotient_eigenfunction_conditional : quotientEigenfunctionStatement := by
  intro ν π a H hH s hs
  exact quotient_eigenfunction_aux ν π a H hH hs

open ZEnergyCuspMeasureSpec in
/-- A smooth quotient function with zero pointwise horizontal means on the
high ends also has zero means as an energy-space representative. -/
private theorem zero_means_of_representative {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T) (geom : Geometry H m) (hT : 2 ≤ T)
    (u : EnergySpace d) (f : OrbitSpace H → ℂ) (hf : Represents u f)
    (hmean : ∀ i (y : Set.Ioi T), 2 * T < y.val → horizontalMean (e.endAt i) f y = 0) :
    HasZeroMeans e u := by
  intro i
  let E := e.endAt i
  obtain ⟨p, _, _, hpos, _, _, _⟩ := ZEnergy.horizontal_period E
  let τ := (p.covolume • (heightVolume T).restrict (Subtype.val ⁻¹' Set.Ioi (2 * T)))
  let : SFinite (heightVolume T) := ZEnergy.heightVolume_sFinite T
  let : IsProbabilityMeasure E.horizontalMeasure := ⟨E.probability⟩
  have hvol : Measure.map (cuspMap E) (τ.prod E.horizontalMeasure) ≤ d.measure := by
    have hle : τ.prod E.horizontalMeasure ≤ p.covolume •
        (heightVolume T).prod E.horizontalMeasure := by
      change (p.covolume • (heightVolume T).restrict (Subtype.val ⁻¹' Set.Ioi (2 * T))).prod
        E.horizontalMeasure ≤ _
      rw [← Measure.prod_smul_left]
      exact Measure.prod_mono (_root_.smul_le_smul_left p.covolume Measure.restrict_le_self) le_rfl
    exact (Measure.map_mono hle (ZEnergy.cuspMap_measurable E)).trans (by
      rw [ZEnergy.cusp_volume E d p geom hT]
      exact Measure.restrict_le_self)
  have hq : QuasiMeasurePreserving (cuspMap E) (τ.prod E.horizontalMeasure)
      d.measure := ⟨ZEnergy.cuspMap_measurable E, Measure.absolutelyContinuous_of_le hvol⟩
  have hfh : ∀ᵐ y ∂τ, horizontalMean E (fun x => scalarMap d u x) y =
      horizontalMean E f y :=
    (Measure.ae_ae_of_ae_prod (hq.ae_eq_comp hf)).mono fun y hy => integral_congr_ae hy
  have hτ : ae τ = ae (Measure.comap Subtype.val (volume.restrict (Set.Ioi (2 * T)))) := by
    rw [show τ = _ from rfl, Measure.ae_ennreal_smul_measure_eq hpos.ne']
    exact ZEnergy.height_null T hT
  have hy : ∀ᵐ y ∂τ, 2 * T < y.val := by
    dsimp only [τ]
    rw [Measure.ae_ennreal_smul_measure_eq hpos.ne']
    exact ae_restrict_mem (measurable_subtype_coe (measurableSet_Ioi (a := 2 * T)))
  rw [← hτ]
  exact (hfh.and hy).mono fun y h => h.1.trans (hmean i y h.2)


open ZContinuationCutoffSpec (endHeightFunction) in
private theorem quotient_high_cutoff
    (hcoord : ZContinuationCutoffSpec.endHeightFunction_coordStatement)
    (hsmooth : ZContinuationCutoffSpec.endHeightFunction_smoothStatement)
    (hzeroLoc : ZContinuationCutoffSpec.endHeightFunction_local_zeroStatement)
    {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : Ends H m T) (hchart : QuotientCharts H) (hT : 0 < T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hone : ∀ t ≤ 1, η t = 1)
    (hzero : ∀ t ≥ 2, η t = 0) {Y : ℝ} (hY : 2 * T < Y) :
    ∃ θ : OrbitSpace H → ℝ,
      (∀ i z (y : Set.Ioi T), θ ((e.endAt i).coord (z, y)).val = η (y.val / Y)) ∧
      (∀ x ∉ tail e T, θ x = 1) ∧ SmoothTest (fun x => (θ x : ℂ)) ∧
      ∀ p : Upper, project H p ∉ tail e T →
        liftScalar (fun x => (θ x : ℂ)) =ᶠ[𝓝 p.val] (fun _ => 1) := by
  classical
  let : T2Space (OrbitSpace H) := hchart.1
  have hYpos : 0 < Y := by linarith
  let P : ℝ → ℂ := fun y => ((1 - η (y / Y) : ℝ) : ℂ)
  let φ (i : Fin e.count) := endHeightFunction (e.endAt i) P
  let θ (x : OrbitSpace H) := 1 - (∑ i, φ i x).re
  have hend (i : Fin e.count) (z : ℂ ⧸ (e.endAt i).lattice) (y : Set.Ioi T) :
      (∑ j, φ j ((e.endAt i).coord (z, y)).val) = P y.val := by
    rw [Finset.sum_eq_single i]
    · exact hcoord _ _ _ _
    · intro j _ hji
      have hn : ((e.endAt i).coord (z, y)).val ∉
          cuspRegion H (e.endAt j).representative T :=
        fun h => Set.disjoint_left.mp (e.disjoint hji) h ((e.endAt i).coord (z, y)).property
      simp [φ, endHeightFunction, hn]
    · simp
  have hout (x : OrbitSpace H) (hx : x ∉ tail e T) : (∑ i, φ i x) = 0 := by
    have hi (i : Fin e.count) : x ∉ cuspRegion H (e.endAt i).representative T :=
      fun h => hx (Set.mem_iUnion.mpr ⟨i, h⟩)
    simp [φ, endHeightFunction, hi]
  have hθ (i : Fin e.count) (z : ℂ ⧸ (e.endAt i).lattice) (y : Set.Ioi T) :
      θ ((e.endAt i).coord (z, y)).val = η (y.val / Y) := by
    dsimp only [θ]
    rw [hend]
    simp [P]
  refine ⟨θ, hθ, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [θ]
    rw [hout x hx]
    simp
  · apply HasCompactSupport.of_support_subset_isCompact
      (ZEnergy.compact_truncation e hT (show T ≤ 2 * Y by linarith))
    intro x hx htail
    obtain ⟨i, p, hp, q, hq, rfl⟩ := Set.mem_iUnion.mp htail
    have hpT : p ∈ high T := lt_trans (by linarith : T < 2 * Y) hp
    rw [← (e.endAt i).coord_lift p hpT q hq] at hx
    exact hx (by
      simp only [hθ, Complex.ofReal_eq_zero]
      exact hzero _ ((le_div_iff₀ hYpos).mpr hp.le))
  · have hP : ContDiff ℝ ∞ P :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub (hη.comp (contDiff_id.div_const Y)))
    have hφ (i : Fin e.count) : ContDiffOn ℝ ∞ (liftScalar (φ i)) upper :=
      hsmooth _ hchart P hP.contDiffOn (show T < Y by linarith)
        (fun y hy => by simp [P, hone _ ((div_le_iff₀ hYpos).mpr (by simpa using hy))])
    have hsum := ContDiffOn.sum (s := Finset.univ) (fun i _ => hφ i)
    have hreal := Complex.reCLM.contDiff.comp_contDiffOn hsum
    have hc : ContDiffOn ℝ ∞ (fun _ : Coordinates => (1 : ℝ)) upper := contDiffOn_const
    have hcast := Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.sub hreal)
    refine hcast.congr fun p hp => ?_
    simp [liftScalar, hp, θ]

  · intro p hp
    have hφ (i : Fin e.count) :
        liftScalar (φ i) =ᶠ[𝓝 p.val] (fun _ => (0 : ℂ)) :=
      hzeroLoc (e.endAt i) hchart P (show T < Y by linarith)
        (fun y hy => by simp [P, hone _ ((div_le_iff₀ hYpos).mpr (by simpa using hy))])
        p.property (fun hi => hp (Set.mem_iUnion.mpr ⟨i, hi⟩))
    have hall : ∀ᶠ q in 𝓝 p.val, ∀ i, liftScalar (φ i) q = 0 :=
      Filter.eventually_all.mpr hφ
    filter_upwards [upper_open.mem_nhds p.property, hall] with q hq hz
    have hqz (i : Fin e.count) : φ i (project H ⟨q, hq⟩) = 0 := by
      simpa [liftScalar, hq] using hz i
    simp [liftScalar, hq, θ, hqz]

/-- A square-integrable majorant for the errors makes local stabilization
convergence in the L² norm. -/
private theorem lp_tendsto_of_eventually_eq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {F : ℝ → X → E}
    (hf : MemLp f 2 μ) (hF : ∀ Y, MemLp (F Y) 2 μ)
    {b : X → ℝ} (hb : MemLp b 2 μ)
    (hbound : ∀ᶠ Y in atTop, ∀ᵐ x ∂μ, ‖F Y x - f x‖ ≤ ‖b x‖)
    (hlocal : ∀ᵐ x ∂μ, ∀ᶠ Y in atTop, F Y x = f x) :
    Tendsto (fun Y => (hF Y).toLp (F Y)) atTop (𝓝 (hf.toLp f)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf]
  have h₂ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have bfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h₂ htop hb.eLpNorm_lt_top
  have hdom : Tendsto
      (fun Y => ∫⁻ x, ‖F Y x - f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence'
      (l := (atTop : Filter ℝ)) (f := fun _ : X => (0 : ℝ≥0∞))
      (F := fun Y x => ‖F Y x - f x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun x => ‖b x‖ₑ ^ (2 : ℝ≥0∞).toReal) ?_ ?_ bfin.ne ?_
    · simpa only [lintegral_zero] using h
    · exact Eventually.of_forall fun Y =>
        ((hF Y).sub hf).aestronglyMeasurable.enorm.pow_const _
    · filter_upwards [hbound] with Y hY
      filter_upwards [hY] with x hx
      apply ENNReal.rpow_le_rpow _ ENNReal.toReal_nonneg
      simpa only [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm] using hx
    · filter_upwards [hlocal] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with Y hY
      simp [hY]
  have hpow := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp hdom
  have hh (Y : ℝ) := eLpNorm_eq_lintegral_rpow_enorm_toReal h₂ htop
    ((hF Y).sub hf).aestronglyMeasurable
  change Tendsto (fun Y => (∫⁻ x, ‖F Y x - f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^
    (1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal))) at hpow
  simpa only [hh, Pi.sub_apply,
    ENNReal.zero_rpow_of_pos (by norm_num : 0 < 1 / (2 : ℝ≥0∞).toReal)] using hpow

open private kernel_compact_estimate summable_rowSize rowSize from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

/-- The series after deleting the zero first entries may still be
differentiated spatially, on every compactly contained coordinate ball. -/
private theorem partialDerivative_translated_sum (ν : Character) (π : PrimaryPrime)
    (a : Fin 3 → ℂ) (g : Group) (s : ℂ) (hs : s ∈ convergenceDomain)
    {p : Coordinates} (hp : p ∈ upper) (j : Fin 3) :
    partialDerivative j
        (fun q => ∑' v : {v : PrimitiveRow // v.1 0 ≠ 0}, translatedTerm ν π a g v.val q s) p =
      ∑' v : {v : PrimitiveRow // v.1 0 ≠ 0},
        partialDerivative j (fun q => translatedTerm ν π a g v.val q s) p := by
  let I := {v : PrimitiveRow // v.1 0 ≠ 0}
  let w (v : I) := a 0 * CuspSpec.translatedWeight ν .base g v.val.val +
    a 1 * CuspSpec.translatedWeight ν (.u π) g v.val.val +
    a 2 * CuspSpec.translatedWeight ν (.v π) g v.val.val
  let F (v : I) (q : Coordinates) := w v * kernelTerm v.val q s
  let A := ‖a 0‖ + ‖a 1‖ + ‖a 2‖
  have hw (v : I) : ‖w v‖ ≤ A := by
    have ht (i : Fin 3) (f : CuspSpec.Family) :
        ‖a i * CuspSpec.translatedWeight ν f g v.val.val‖ ≤ ‖a i‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (translatedWeight_norm_le ν f g v.val)
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (ht 0 .base) (ht 1 (.u π)))) (ht 2 (.v π)))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (upper_open.mem_nhds hp)
  let U := Metric.ball p (r / 2)
  let K := Metric.closedBall p (r / 2)
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hKu : K ⊆ upper := (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  have hpU : p ∈ U := Metric.mem_ball_self (by positivity)
  have hsm (v : I) (q : Coordinates) (hq : q ∈ upper) : ContDiffAt ℝ ∞ (F v) q :=
    contDiffAt_const.mul (primitive_kernel_smooth s v.val hq)
  have hmaj (n : ℕ) : ∃ b : I → ℝ, Summable b ∧
      ∀ v q, q ∈ K → ‖iteratedFDeriv ℝ n (F v) q‖ ≤ b v := by
    obtain ⟨B, _, hB⟩ := kernel_compact_estimate n (isCompact_closedBall _ _) hKu
      (J := {s}) isCompact_singleton
    refine ⟨fun v => A * (B * rowSize v.val ^ (-2 * s.re)),
      (((summable_rowSize s hs).comp_injective (Subtype.val_injective (p := fun v : PrimitiveRow =>
        v.val 0 ≠ 0))).mul_left B).mul_left A, ?_⟩
    intro v q hq
    change ‖iteratedFDeriv ℝ n (fun x => w v • kernelTerm v.val x s) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((primitive_kernel_smooth s v.val (hKu hq)).of_le
      (by simp)), norm_smul]
    exact mul_le_mul (hw v) (hB v.val q s hq rfl) (norm_nonneg _) (by dsimp [A]; positivity)
  obtain ⟨b₀, hb₀, h₀⟩ := hmaj 0
  obtain ⟨b₁, hb₁, h₁⟩ := hmaj 1
  have hF₀ : Summable (fun v : I => F v p) :=
    hb₀.of_norm_bounded (fun v => by simpa using h₀ v p (hUK hpU))
  have hF₁ (v : I) {q : Coordinates} (hq : q ∈ U) : ‖fderiv ℝ (F v) q‖ ≤ b₁ v := by
    simpa only [norm_iteratedFDeriv_one] using h₁ v q (hUK hq)
  have hd := hasFDerivAt_tsum_of_isPreconnected hb₁ Metric.isOpen_ball
    (convex_ball p (r / 2)).isPreconnected
    (fun v q hq => ((hsm v q (hKu (hUK hq))).differentiableAt (by simp)).hasFDerivAt)
    (fun v _ hq => hF₁ v hq) hpU hF₀ hpU
  let L : (Coordinates →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)
  change fderiv ℝ (fun q => ∑' v : I, F v q) p (Pi.single j 1) =
    ∑' v : I, fderiv ℝ (F v) p (Pi.single j 1)
  rw [hd.fderiv]
  exact L.map_tsum (hb₁.of_norm_bounded (fun v => hF₁ v hpU))

open private cpow_smooth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

open ZContinuationCutoffSpec (endHeightFunction) in
private theorem cutoff_mean_properties
    (hcoord : ZContinuationCutoffSpec.endHeightFunction_coordStatement)
    (hsmooth : ZContinuationCutoffSpec.endHeightFunction_smoothStatement)
    {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : Ends H m T) (hchart : QuotientCharts H) (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : IsHeightCutoff T χ)
    (c : Fin e.count → ℂ) (b : Fin e.count → ℂ → ℂ) (s : ℂ) :
    (∀ i z (y : Set.Ioi T), cutoffMean e χ c b s ((e.endAt i).coord (z, y)).val =
      (χ y : ℂ) * (c i * (y.val : ℂ) ^ s +
        (b i s / (s - criticalParameter)) * (y.val : ℂ) ^ (2 - s))) ∧
    ContDiffOn ℝ ∞ (liftScalar (cutoffMean e χ c b s)) upper := by
  classical
  let P (i : Fin e.count) (y : ℝ) :=
    (χ y : ℂ) * (c i * (y : ℂ) ^ s +
      (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s))
  constructor
  · intro i z y
    let x := ((e.endAt i).coord (z,y)).val
    change (∑ j, endHeightFunction (e.endAt j) (P j) x) = P i y.val
    rw [Finset.sum_eq_single i]
    · exact hcoord _ _ _ _
    · intro j _ hji
      have hj : x ∉ cuspRegion H (e.endAt j).representative T :=
        fun hj => Set.disjoint_left.mp (e.disjoint hji) hj ((e.endAt i).coord (z,y)).property
      simp [endHeightFunction, hj]
    · simp
  · obtain ⟨t, ht, htzero⟩ := hχ.2.2.1
    have hP (i : Fin e.count) : ContDiffOn ℝ ∞ (P i) (Set.Ioi T) := by
      intro y hy
      have hpow (r : ℂ) : ContDiffAt ℝ ∞ (fun y : ℝ => (y : ℂ) ^ r) y :=
        cpow_smooth contDiffAt_id (hT.trans hy) r
      have hCast : ContDiffAt ℝ ∞ (fun y => (χ y : ℂ)) y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y hχ.1.contDiffAt
      exact (hCast.mul ((contDiffAt_const.mul (hpow s)).add
        (contDiffAt_const.mul (hpow (2 - s))))).contDiffWithinAt
    have he (i : Fin e.count) :
        ContDiffOn ℝ ∞ (liftScalar (endHeightFunction (e.endAt i) (P i))) upper :=
      hsmooth (e.endAt i) hchart _ (hP i) ht.1 (fun y hy => by simp [P, htzero y hy])
    refine (ContDiffOn.sum (s := Finset.univ) (fun i _ => he i)).congr ?_
    intro p hp
    simp only [cutoffMean, liftScalar, dite_eq_left hp, P]

/-- Close a smooth value-gradient pair using convergence of compact
smooth pairs in the two L² components. -/
private theorem close_smooth_graph {H : Subgroup Group} {d : VolumeFrame H}
    {f : OrbitSpace H → ℂ} {g : OrbitSpace H → Gradient}
    (hf : MemLp f 2 d.measure) (hg : MemLp g 2 d.measure)
    (uY : ℝ → EnergySpace d)
    (hs : Tendsto (fun Y => scalarMap d (uY Y)) atTop (𝓝 (hf.toLp f)))
    (hgrad : Tendsto (fun Y => gradientMap d (uY Y)) atTop (𝓝 (hg.toLp g))) :
    ∃ u : EnergySpace d, Represents u f ∧ (fun x => gradientMap d u x) =ᵐ[d.measure] g ∧
      Tendsto uY atTop (𝓝 u) := by
  let v : Ambient d := WithLp.toLp 2 (hf.toLp f, hg.toLp g)
  have hlim : Tendsto (fun Y => (uY Y).val) atTop (𝓝 v) :=
    ((WithLp.prod_continuous_toLp 2 (ScalarL2 d) (GradientL2 d)).tendsto _).comp
      (hs.prodMk_nhds hgrad)
  have hm : v ∈ energySubmodule d :=
    (Submodule.span ℂ {a | SmoothGraph d a}).isClosed_topologicalClosure.mem_of_tendsto hlim
      (Eventually.of_forall fun Y => (uY Y).property)
  exact ⟨⟨v, hm⟩, hf.coeFn_toLp, hg.coeFn_toLp, tendsto_subtype_rng.mpr hlim⟩

private theorem height_power_partial_bound (r : ℂ) {p : Coordinates}
    (hp : p ∈ upper) (j : Fin 3) :
    ‖(p 2 : ℂ) * partialDerivative j (fun q => (q 2 : ℂ) ^ r) p‖ ≤
      ‖r‖ * (p 2) ^ r.re := by
  have hp' : 0 < p 2 := hp
  let P : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ r)
      (r * (p 2 : ℂ) ^ (r - 1)) (p 2) :=
    (Complex.hasStrictDerivAt_cpow_const (c := r)
      (Complex.ofReal_mem_slitPlane.mpr hp')).hasDerivAt.comp_ofReal
  have h := hpow.hasFDerivAt.comp p P.hasFDerivAt
  change HasFDerivAt (fun q : Coordinates => (q 2 : ℂ) ^ r) _ p at h
  unfold partialDerivative
  rw [h.fderiv]
  by_cases hj : j = 2
  · subst j
    change ‖(p 2 : ℂ) * ((P (Pi.single 2 1)) • (r * (p 2 : ℂ) ^ (r - 1)))‖ ≤ _
    rw [show P (Pi.single 2 1) = 1 by simp [P], one_smul,
      Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hp'.ne'), Complex.cpow_one]
    rw [mul_left_comm, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp'.ne'),
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp']
  · have hz : P (Pi.single j 1) = 0 := by simp [P, Pi.single_eq_of_ne (Ne.symm hj)]
    change ‖(p 2 : ℂ) * ((P (Pi.single j 1)) • (r * (p 2 : ℂ) ^ (r - 1)))‖ ≤ _
    rw [hz, zero_smul, mul_zero, norm_zero]
    positivity

private theorem translated_tail_gradient_bound (ν : Character) (π : PrimaryPrime)
    (a : Fin 3 → ℂ) (g : Group) (s : ℂ) (hs : s ∈ convergenceDomain) (d : ℂ) :
    let R := fun p => combination ν π a (integralAction g p) s -
      (meanLeading ν π a g * (p 2 : ℂ) ^ s + d * (p 2 : ℂ) ^ (2 - s))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Coordinates, 1 ≤ p 2 → ∀ j : Fin 3,
      ‖(p 2 : ℂ) * partialDerivative j R p‖ ≤ C * (p 2) ^ (2 - s.re) := by
  dsimp only
  obtain ⟨C, hC, hdecay⟩ := decay_conditional ν π a g s hs
  refine ⟨C + ‖d‖ * ‖2 - s‖, by positivity, ?_⟩
  intro p hp j
  have hp' : p ∈ upper := by change 0 < p 2; linarith
  let I := {v : PrimitiveRow // v.1 0 ≠ 0}
  let S (q : Coordinates) := ∑' v : I, translatedTerm ν π a g v.val q s
  let power (q : Coordinates) := (q 2 : ℂ) ^ (2 - s)
  let R := fun q => combination ν π a (integralAction g q) s -
    (meanLeading ν π a g * (q 2 : ℂ) ^ s + d * (q 2 : ℂ) ^ (2 - s))
  have he : R =ᶠ[𝓝 p] fun q => S q - d * power q := by
    filter_upwards [upper_open.mem_nhds hp'] with q hq
    change combination ν π a (integralAction g q) s -
      (meanLeading ν π a g * (q 2 : ℂ) ^ s + d * power q) = _
    rw [translated_combination_expansion_aux ν π a g s hs hq]
    unfold S
    ring
  have hc : ContDiffAt ℝ ∞ (fun q : Coordinates => q 2) p :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).contDiffAt
  have hpower : DifferentiableAt ℝ power p :=
    (cpow_smooth hc hp' (2 - s)).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ S p := by
    obtain ⟨hE, hUV⟩ := ZSeries.normal_convergence.1 ν s hs
    obtain ⟨hU, hV⟩ := hUV π
    have hE' : ContDiffOn ℝ ∞ (fun q => E ν q s) upper := hE.2.2.1
    have hU' : ContDiffOn ℝ ∞ (fun q => U ν π q s) upper := hU.2.2.1
    have hV' : ContDiffOn ℝ ∞ (fun q => V ν π q s) upper := hV.2.2.1
    have hF : ContDiffOn ℝ ∞ (fun q => combination ν π a q s) upper :=
      ((contDiffOn_const.mul hE').add (contDiffOn_const.mul hU')).add
        (contDiffOn_const.mul hV')
    have hact : DifferentiableAt ℝ (integralAction g) p :=
      ((Hyperbolic.Implementation.metricInvariance _ _ (embedded_det g) hp').1.differentiableAt (by simp))
    have hd := ((hF.contDiffAt (upper_open.mem_nhds (act_upper g hp'))).differentiableAt
      (by simp)).comp p hact
    have hpows : DifferentiableAt ℝ (fun q : Coordinates => (q 2 : ℂ) ^ s) p :=
      (cpow_smooth hc hp' s).differentiableAt (by simp)
    apply (hd.sub (hpows.const_mul (meanLeading ν π a g))).congr_of_eventuallyEq
    filter_upwards [upper_open.mem_nhds hp'] with q hq
    change S q = combination ν π a (integralAction g q) s -
      meanLeading ν π a g * (q 2 : ℂ) ^ s
    rw [translated_combination_expansion_aux ν π a g s hs hq]
    unfold S
    ring
  have hdR : partialDerivative j R p =
      partialDerivative j S p - d * partialDerivative j power p := by
    unfold partialDerivative
    rw [he.fderiv_eq (𝕜 := ℝ)]
    change fderiv ℝ (S - fun q => d * power q) p _ = _
    rw [fderiv_sub hS (hpower.const_mul d), fderiv_const_mul hpower]
    rfl
  let W (v : I) := (p 2 : ℂ) *
    partialDerivative j (fun q => translatedTerm ν π a g v.val q s) p
  obtain ⟨hSum, hB⟩ := hdecay p hp
  have hle (v : I) : ‖W v‖ ≤ translatedSize ν π a g p s v := by
    unfold W translatedSize
    exact (Finset.single_le_sum (f := fun k => ‖(p 2 : ℂ) *
      partialDerivative k (fun q => translatedTerm ν π a g v.val q s) p‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  have hnorm := hSum.of_nonneg_of_le (fun v => norm_nonneg (W v)) hle
  have hSbound : ‖(p 2 : ℂ) * partialDerivative j S p‖ ≤ C * p 2 ^ (2 - s.re) := by
    unfold S
    rw [partialDerivative_translated_sum ν π a g s hs hp' j, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hle hSum).trans hB)
  change ‖(p 2 : ℂ) * partialDerivative j R p‖ ≤ _
  rw [hdR, mul_sub, mul_left_comm (p 2 : ℂ) d]
  calc
    _ ≤ ‖(p 2 : ℂ) * partialDerivative j S p‖ +
        ‖d * ((p 2 : ℂ) * partialDerivative j power p)‖ := norm_sub_le _ _
    _ ≤ C * p 2 ^ (2 - s.re) + ‖d‖ * (‖2 - s‖ * p 2 ^ (2 - s.re)) := by
      rw [norm_mul d]
      exact add_le_add hSbound (mul_le_mul_of_nonneg_left
        (by simpa only [Complex.sub_re, Complex.re_ofNat] using
          height_power_partial_bound (2 - s) hp' j) (norm_nonneg _))
    _ = _ := by ring

open ZEnergyCuspMeasureSpec in
private theorem quotient_finite_volume {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T) (geom : Geometry H m) (hT : 2 ≤ T) :
    IsFiniteMeasure d.measure := by
  let : IsLocallyFiniteMeasure d.measure := ZEnergy.volume_locallyFinite geom.2.2.1 d
  have hheight : heightVolume T Set.univ < ⊤ := by
    rw [heightVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_subtype_comap (μ := volume) measurableSet_Ioi
        (fun y : ℝ => ENNReal.ofReal (1 / y ^ (3 : ℕ)))]
    have hI := integrableOn_Ioi_rpow_of_lt (a := -3) (c := T) (by norm_num) (by linarith)
    have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioi T)] fun y : ℝ => y ^ (-3 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y hy => Real.rpow_nonneg (by
        change T < y at hy
        linarith) _
    have hfin := (hasFiniteIntegral_iff_ofReal hpos).mp hI.hasFiniteIntegral
    apply lt_of_le_of_lt _ hfin
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hnonneg : 0 ≤ y := by change T < y at hy; linarith
    rw [Real.rpow_neg hnonneg, Real.rpow_ofNat, one_div]
  have hend (i : Fin e.count) : d.measure (cuspRegion H (e.endAt i).representative T) < ⊤ := by
    let E := e.endAt i
    obtain ⟨p, _, _, _, hfin, _, _⟩ := ZEnergy.horizontal_period E
    have h := congrArg (fun μ : Measure (OrbitSpace H) => μ Set.univ)
      (ZEnergy.cusp_volume E d p geom hT)
    let : SFinite (heightVolume T) := ZEnergy.heightVolume_sFinite T
    let : IsProbabilityMeasure E.horizontalMeasure := ⟨E.probability⟩
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.map_apply (ZEnergy.cuspMap_measurable E) MeasurableSet.univ,
      Set.preimage_univ, Measure.smul_apply, smul_eq_mul] at h
    -- The horizontal Haar measure in the product has total mass one.
    rw [← h, ← Set.univ_prod_univ, Measure.prod_prod, E.probability, mul_one]
    exact ENNReal.mul_lt_top hfin hheight
  have htail : d.measure (tail e T) < ⊤ :=
    (measure_iUnion_fintype_le d.measure (fun i => cuspRegion H (e.endAt i).representative T)).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ => hend i)
  refine ⟨?_⟩
  rw [← Set.union_compl_self (tail e T)]
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨htail, e.compact_core.measure_lt_top⟩)

open private smoothGradient_norm_sq normalizedJacobian normalizedDerivative framed_norm_sq
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
open private normalizedJacobian_orthogonal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

/-- In normalized coordinates the action changes the components by an
orthogonal matrix, so the squared gradient can be computed in the
untranslated height coordinates. -/
private theorem gradient_norm_in_translate {H : Subgroup Group} (d : VolumeFrame H)
    {f : OrbitSpace H → ℂ} (hf : ContDiffOn ℝ ∞ (liftScalar f) upper)
    (g : Group) (p : Upper) :
    let q : Upper := ⟨integralAction g p.val, act_upper g p.property⟩
    ‖smoothGradient d f q‖ ^ 2 =
      ∑ j, ‖(p.val 2 : ℂ) * partialDerivative j (liftScalar f ∘ integralAction g) p.val‖ ^ 2 := by
  dsimp only
  let q : Upper := ⟨integralAction g p.val, act_upper g p.property⟩
  rw [smoothGradient_norm_sq d f q]
  let v (i : Fin 3) := (q.val 2 : ℂ) * partialDerivative i (liftScalar f) q.val
  let A := normalizedJacobian g p.val
  have hA : Aᵀ * A = 1 := normalizedJacobian_orthogonal g p
  have htranspose : (Aᵀ)ᵀ * Aᵀ = 1 := by
    rw [Matrix.transpose_transpose, mul_eq_one_comm]
    exact hA
  let D := fderiv ℝ (integralAction g) p.val
  let L := fderiv ℝ (liftScalar f) q.val
  have hact : DifferentiableAt ℝ (integralAction g) p.val :=
    (Hyperbolic.Implementation.metricInvariance _ _ (embedded_det g) p.property).1.differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (liftScalar f) q.val :=
    (hf.contDiffAt (upper_open.mem_nhds q.property)).differentiableAt (by simp)
  have hcoord (j : Fin 3) :
      (p.val 2 : ℂ) * partialDerivative j (liftScalar f ∘ integralAction g) p.val =
        ∑ i, ((Aᵀ) j i : ℂ) * v i := by
    unfold partialDerivative
    rw [fderiv_comp p.val hh hact, ContinuousLinearMap.comp_apply]
    change (p.val 2 : ℂ) * L (D (Pi.single j 1)) =
      ∑ i, (A i j : ℂ) * ((q.val 2 : ℂ) * L (Pi.single i 1))
    have hvec (w : Coordinates) : (∑ i : Fin 3, w i • Pi.single i 1) = w := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hvec (D (Pi.single j 1)), map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change (p.val 2 : ℂ) * (_ • _) =
      ((((p.val 2 / q.val 2) * D (Pi.single j 1) i : ℝ) : ℂ)) *
        ((q.val 2 : ℂ) * _)
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div]
    have hq0 : (q.val 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt q.property)
    field_simp
  simp_rw [hcoord]
  change ∑ i, ‖v i‖ ^ 2 = _
  rw [← framed_norm_sq htranspose v, EuclideanSpace.norm_sq_eq]

open private smoothGradient_component frame_mulVec_row from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

private theorem lift_at_end_eventually {H : Subgroup Group} {m : Integer} {T : ℝ}
    (E : End H m T) {f : OrbitSpace H → ℂ} {P : ℝ → ℂ}
    (hf : ∀ z (y : Set.Ioi T), f (E.coord (z, y)).val = P y.val)
    (p : Coordinates) (hp : p ∈ upper) (hT : T < p 2) :
    (liftScalar f ∘ integralAction E.representative) =ᶠ[𝓝 p] fun q => P (q 2) := by
  filter_upwards [upper_open.mem_nhds hp,
    (continuous_apply 2).continuousAt.tendsto.eventually (eventually_gt_nhds hT)]
      with x hx hxT
  let xp : Upper := ⟨x, hx⟩
  let xq : Upper := ⟨integralAction E.representative x, act_upper E.representative hx⟩
  have hl := E.coord_lift xp hxT xq rfl
  change liftScalar f xq.val = P (x 2)
  rw [show liftScalar f xq.val = f (project H xq) by simp [liftScalar, xq.property],
    ← hl, hf]

private theorem liftScalar_smooth_sub {H : Subgroup Group} {f g : OrbitSpace H → ℂ}
    (hf : ContDiffOn ℝ ∞ (liftScalar f) upper) (hg : ContDiffOn ℝ ∞ (liftScalar g) upper) :
    ContDiffOn ℝ ∞ (liftScalar (f - g)) upper :=
  (hf.sub hg).congr (fun p hp => by simp [liftScalar, hp])

private theorem smoothGradient_mul {H : Subgroup Group} (d : VolumeFrame H)
    {f g : OrbitSpace H → ℂ}
    (hf : ContDiffOn ℝ ∞ (liftScalar f) upper)
    (hg : ContDiffOn ℝ ∞ (liftScalar g) upper) (p : Upper) :
    smoothGradient d (f * g) p =
      f (project H p) • smoothGradient d g p + g (project H p) • smoothGradient d f p := by
  have hloc : liftScalar (f * g) =ᶠ[𝓝 p.val] liftScalar f * liftScalar g := by
    filter_upwards [upper_open.mem_nhds p.property] with x hx
    simp [liftScalar, hx]
  have hf' := (hf.contDiffAt (upper_open.mem_nhds p.property)).differentiableAt (by simp)
  have hg' := (hg.contDiffAt (upper_open.mem_nhds p.property)).differentiableAt (by simp)
  apply PiLp.ext
  intro i
  simp only [smoothGradient_component, hloc.fderiv_eq (𝕜 := ℝ), fderiv_mul hf' hg',
    add_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hp := p.property
  simp [liftScalar, hp]

private theorem smoothGradient_respects_orbits' {H : Subgroup Group} (d : VolumeFrame H)
    {u : OrbitSpace H → ℂ} (hu : ContDiffOn ℝ ∞ (liftScalar u) upper) {p q : Upper}
    (hpq : OrbitRelation H p q) : smoothGradient d u p = smoothGradient d u q := by
  obtain ⟨h, hh, hq⟩ := hpq
  let Dh := fderiv ℝ (integralAction h) p.val
  have hloc : liftScalar u ∘ integralAction h =ᶠ[𝓝 p.val] liftScalar u := by
    filter_upwards [upper_open.mem_nhds p.property] with x hx
    have hax := act_upper h hx
    have heq : project H ⟨x, hx⟩ = project H ⟨integralAction h x, hax⟩ :=
      Quot.sound ⟨h, hh, rfl⟩
    simp [liftScalar, hx, hax, heq]
  have haq := (hu.contDiffAt (upper_open.mem_nhds q.property)).differentiableAt (by simp)
  have hap : DifferentiableAt ℝ (integralAction h) p.val :=
    (Hyperbolic.Implementation.metricInvariance _ _ (embedded_det h) p.property).1.differentiableAt
      (by simp)
  rw [← hq] at haq
  have hchain := (hloc.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp p.val haq hap, hq] at hchain
  apply PiLp.ext
  intro i
  let v : Coordinates := p.val 2 • d.frame p i
  have he : Dh v = q.val 2 • d.frame q i := by
    have ht := d.transition h hh p q hq (d.frame p i)
    rw [frame_mulVec_row, ← frame_mulVec_row d q i] at ht
    have ht' := congrArg (d.frame q)ᵀ.mulVec ht
    simp only [Matrix.mulVec_mulVec, d.orthogonal, Matrix.one_mulVec] at ht'
    change (p.val 2 / q.val 2) • Dh (d.frame p i) = _ at ht'
    have hscale : q.val 2 * (p.val 2 / q.val 2) = p.val 2 := by
      have hq0 : q.val 2 ≠ 0 := ne_of_gt (show 0 < q.val 2 from q.property)
      field_simp [hq0]
    rw [← ht', smul_smul, hscale, ← map_smul]
  rw [smoothGradient_component, smoothGradient_component, ← hchain, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (liftScalar u) q.val) he

open private measurable_of_chartwise from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

private theorem smooth_value_gradient {H : Subgroup Group} (d : VolumeFrame H)
    (hchart : QuotientCharts H) {u : OrbitSpace H → ℂ}
    (hu : ContDiffOn ℝ ∞ (liftScalar u) upper) :
    ∃ G : OrbitSpace H → Gradient,
      (∀ p : Upper, G (project H p) = smoothGradient d u p) ∧
      Measurable G ∧ Continuous (fun x => ‖G x‖) ∧ Continuous u := by
  let G : OrbitSpace H → Gradient := Quot.lift (smoothGradient d u)
    (fun _ _ hr => smoothGradient_respects_orbits' d hu hr)
  have hg (p : Upper) : G (project H p) = smoothGradient d u p := rfl
  have hpart (i : Fin 3) :
      Continuous (fun p : Upper => partialDerivative i (liftScalar u) p.val) :=
    continuousOn_iff_continuous_domRestrict.mp <|
      (hu.continuousOn_fderiv_of_isOpen upper_open (by simp)).clm_apply continuousOn_const
  have hy : Continuous (fun p : Upper => (p.val 2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply 2).comp continuous_subtype_val)
  refine ⟨G, hg, ?_, ?_, ?_⟩
  · have hgChartFun : Measurable (fun p : Upper => smoothGradient d u p) := by
      unfold smoothGradient
      apply (PiLp.continuous_toLp 2 _).measurable.comp
      apply Measurable.of_eval
      intro i
      exact Finset.measurable_sum _ fun j _ =>
        ((Complex.continuous_ofReal.measurable.comp (d.measurable_frame i j)).mul
          hy.measurable).mul (hpart j).measurable
    apply measurable_of_chartwise hchart
    intro c
    let j (x : c.domain) : Upper := ⟨x.val, c.upper_domain x.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    exact hgChartFun.comp hj.measurable
  · apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (fun p : Upper => ‖G (project H p)‖)
    have hsq : Continuous (fun p : Upper => ‖G (project H p)‖ ^ 2) := by
      simp_rw [hg, smoothGradient_norm_sq]
      exact continuous_finsetSum _ fun i _ => ((hy.mul (hpart i)).norm).pow 2
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  · apply isQuotientMap_quot_mk.continuous_iff.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp (hu.continuousOn)).congr
      (fun p => by simp [liftScalar, p.property])

private theorem vertical_partial (f : ℝ → ℂ) (j : Fin 3) {p : Coordinates}
    (hf : DifferentiableAt ℝ f (p 2)) :
    partialDerivative j (fun q => f (q 2)) p = if j = 2 then deriv f (p 2) else 0 := by
  let P : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have h := hf.hasDerivAt.hasFDerivAt.comp p P.hasFDerivAt
  change HasFDerivAt (fun q : Coordinates => f (q 2)) _ p at h
  unfold partialDerivative
  rw [h.fderiv]
  by_cases hj : j = 2
  · subst j
    simp [P]
  · simp [P, hj]

private theorem quotient_cutoff_bounds {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T) (hc : QuotientCharts H)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hrange : ∀ t, η t ∈ Set.Icc 0 1)
    (hone : ∀ t ≤ 1, η t = 1) {C : ℝ} (hC : 0 ≤ C)
    {Y : ℝ} (hY : 0 < Y)
    (hder : ∀ y > (0 : ℝ), |y * deriv (fun t => η (t / Y)) y| ≤ C)
    {θ : OrbitSpace H → ℝ}
    (hθ : ∀ i z (y : Set.Ioi T), θ ((e.endAt i).coord (z, y)).val = η (y.val / Y))
    (hs : ContDiffOn ℝ ∞ (liftScalar (fun x => (θ x : ℂ))) upper)
    (hcore : ∀ p : Upper, project H p ∉ tail e T →
        liftScalar (fun x => (θ x : ℂ)) =ᶠ[𝓝 p.val] (fun _ => 1)) :
    (∀ x, θ x ∈ Set.Icc 0 1) ∧
    (∀ p : Upper, ‖smoothGradient d (fun x => (θ x : ℂ)) p‖ ≤ C) ∧
    ∀ p : Upper,
      (∀ i (r : Upper) (q : Upper), r ∈ high T →
        q.val = integralAction (e.endAt i).representative r.val →
        project H q = project H p → r.val 2 < Y) →
      θ (project H p) = 1 ∧ smoothGradient d (fun x => (θ x : ℂ)) p = 0 := by
  let θC (x : OrbitSpace H) : ℂ := θ x
  have hconst (p : Upper) (hp : project H p ∉ tail e T) :
      θ (project H p) = 1 ∧ smoothGradient d θC p = 0 := by
    have hloc := hcore p hp
    constructor
    · have h := hloc.eq_of_nhds
      simpa [liftScalar, p.property] using h
    · apply PiLp.ext
      intro i
      rw [smoothGradient_component, hloc.fderiv_eq (𝕜 := ℝ)]
      simp
  have hcusp (p : Upper) (hp : project H p ∈ tail e T) :
      ∃ (i : Fin e.count) (r q : Upper), ∃ _ : r ∈ high T,
        q.val = integralAction (e.endAt i).representative r.val ∧
        project H q = project H p ∧
        θ (project H p) = η (r.val 2 / Y) ∧
        ‖smoothGradient d θC p‖ ^ 2 = |r.val 2 * deriv (fun t => η (t / Y)) (r.val 2)| ^ 2 := by
    obtain ⟨i, r, hr, q, hq, hpq⟩ := Set.mem_iUnion.mp hp
    refine ⟨i, r, q, hr, hq, hpq, ?_, ?_⟩
    · rw [← hpq, ← (e.endAt i).coord_lift r hr q hq, hθ]
    · obtain ⟨h, hh, hact, _⟩ := hc.2.2.2 q p hpq
      rw [← smoothGradient_respects_orbits' d hs ⟨h, hh, hact⟩]
      let q' : Upper := ⟨integralAction (e.endAt i).representative r.val,
        act_upper _ r.property⟩
      have hqq : q = q' := Subtype.ext hq
      rw [hqq, gradient_norm_in_translate d hs (e.endAt i).representative r]
      let φ : ℝ → ℝ := fun y => η (y / Y)
      let φC : ℝ → ℂ := fun y => φ y
      have hloc := lift_at_end_eventually (e.endAt i)
        (f := θC) (P := φC) (fun z y => congrArg Complex.ofReal (hθ i z y))
        r.val r.property hr
      have hφ : DifferentiableAt ℝ φ (r.val 2) :=
        (hη.comp (contDiff_id.div_const Y)).differentiable (by simp) _
      have hderiv : HasDerivAt φC (Complex.ofReal (deriv φ (r.val 2))) (r.val 2) :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (r.val 2) hφ.hasDerivAt
      have hj (j : Fin 3) : partialDerivative j (liftScalar θC ∘
          integralAction (e.endAt i).representative) r.val =
          if j = 2 then (Complex.ofReal (deriv φ (r.val 2))) else 0 := by
        calc
          _ = partialDerivative j (fun z => φC (z 2)) r.val :=
            congrArg (fun D : Coordinates →L[ℝ] ℂ => D (Pi.single j 1)) (hloc.fderiv_eq (𝕜 := ℝ))
          _ = _ := by rw [vertical_partial _ j hderiv.differentiableAt, hderiv.deriv]
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · rw [hj, ite_eq_left rfl, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      · intro j _ hj'
        change ‖(r.val 2 : ℂ) * partialDerivative j
          (liftScalar θC ∘ integralAction (e.endAt i).representative) r.val‖ ^ 2 = 0
        rw [hj, ite_eq_right hj']
        simp
      · simp
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    by_cases hp : project H p ∈ tail e T
    · obtain ⟨i, r, q, _, _, _, he, _⟩ := hcusp p hp
      exact he ▸ hrange _
    · rw [(hconst p hp).1]
      exact ⟨zero_le_one, le_rfl⟩
  · intro p
    by_cases hp : project H p ∈ tail e T
    · obtain ⟨i, r, q, hr, _, _, _, he⟩ := hcusp p hp
      exact le_of_pow_le_pow_left₀ two_ne_zero hC
        (he.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hder _ r.property) 2))
    · rw [(hconst p hp).2, norm_zero]
      exact hC
  · intro p hhigh
    by_cases hp : project H p ∈ tail e T
    · obtain ⟨i, r, q, hr, hq, hqp, hval, hgrad⟩ := hcusp p hp
      have hlt := hhigh i r q hr hq hqp
      refine ⟨hval.trans (hone _ ((div_le_iff₀ hY).mpr (by simpa using hlt.le))), ?_⟩
      have he : (fun t => η (t / Y)) =ᶠ[𝓝 (r.val 2)] (fun _ => (1 : ℝ)) :=
        (eventually_lt_nhds hlt).mono fun t ht =>
          hone _ ((div_le_iff₀ hY).mpr (by simpa using ht.le))
      rw [he.deriv_eq, deriv_const, mul_zero, abs_zero, zero_pow two_ne_zero] at hgrad
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hgrad)
    · exact hconst p hp

private theorem bound_end_height_at_point {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : Ends H m T) (p : Upper) :
    ∃ t : ℝ, ∀ i (r q : Upper), r ∈ high T →
      q.val = integralAction (e.endAt i).representative r.val →
      project H q = project H p → r.val 2 ≤ t := by
  classical
  let ht (i : Fin e.count) : ℝ :=
    if h : project H p ∈ cuspRegion H (e.endAt i).representative T
    then ((e.endAt i).coord.symm ⟨project H p, h⟩).2.val else 0
  refine ⟨∑ i, max (ht i) 0, ?_⟩
  intro i r q hr hq hqp
  have h := (e.endAt i).coord_lift r hr q hq
  rw [hqp] at h
  have hi : project H p ∈ cuspRegion H (e.endAt i).representative T :=
    h ▸ ((e.endAt i).coord _).property
  have he : ht i = r.val 2 := by
    dsimp only [ht]
    rw [dite_eq_left hi]
    have hpair : (e.endAt i).coord
        (QuotientAddGroup.mk (horizontal r.val), ⟨r.val 2, hr⟩) = ⟨project H p, hi⟩ :=
      Subtype.ext h
    rw [← hpair, Homeomorph.symm_apply_apply]
  rw [← he]
  exact (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (ht i) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ i))

private theorem smooth_truncations_converge
    (hcoord : ZContinuationCutoffSpec.endHeightFunction_coordStatement)
    (hsmooth : ZContinuationCutoffSpec.endHeightFunction_smoothStatement)
    (hzeroLoc : ZContinuationCutoffSpec.endHeightFunction_local_zeroStatement)
    {H : Subgroup Group} {m : Integer} {T : ℝ}
    (geom : Geometry H m) (hT : 0 < T) (d : VolumeFrame H) (e : Ends H m T)
    {f : OrbitSpace H → ℂ} {G : OrbitSpace H → Gradient}
    (hs : ContDiffOn ℝ ∞ (liftScalar f) upper)
    (hf : MemLp f 2 d.measure) (hg : MemLp G 2 d.measure)
    (hG : ∀ p : Upper, G (project H p) = smoothGradient d f p) :
    ∃ u : EnergySpace d, Represents u f ∧ (fun x => gradientMap d u x) =ᵐ[d.measure] G ∧
      TruncatedInEnergy e f u := by
  classical
  let hc := geom.2.2.1
  obtain ⟨η, C, hη, hηRange, hηOne, hηZero, hC, hηD⟩ := exists_high_cutoff_conditional
  choose θ₀ hθ₀ hcore₀ ht₀ hLoc₀ using fun Y : Set.Ioi (2 * T) =>
    quotient_high_cutoff hcoord hsmooth hzeroLoc e hc hT η hη hηOne hηZero Y.property
  let θ (Y : ℝ) : OrbitSpace H → ℝ := if hY : 2 * T < Y then θ₀ ⟨Y, hY⟩ else 0
  let θC (Y : ℝ) (x : OrbitSpace H) : ℂ := θ Y x
  have htest (Y : ℝ) : SmoothTest (θC Y) := by
    by_cases hY : 2 * T < Y
    · simpa only [θC, θ, dite_eq_left hY] using ht₀ ⟨Y, hY⟩
    · simp only [θC, θ, dite_eq_right hY, Pi.zero_apply, Complex.ofReal_zero]
      exact ⟨HasCompactSupport.zero, ContDiffOn.congr (contDiffOn_const (c := (0 : ℂ)))
        (fun p hp => by simp [liftScalar, hp])⟩
  let fY (Y : ℝ) := θC Y * f
  have hftest (Y : ℝ) : SmoothTest (fY Y) := by
    refine ⟨(htest Y).1.mul_right, ((htest Y).2.mul hs).congr ?_⟩
    intro p hp
    simp [fY, liftScalar, hp]
  choose GY hfY hGY hproj using fun Y => ZEnergy.smooth_graph H m geom d (fY Y) (hftest Y)
  let uY (Y : ℝ) : EnergySpace d :=
    ⟨WithLp.toLp 2 ((hfY Y).toLp (fY Y), (hGY Y).toLp (GY Y)),
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨fY Y, GY Y, hfY Y, hGY Y, hftest Y, hproj Y, rfl⟩)⟩
  have hbounds (Y : ℝ) (hY : 2 * T < Y) :=
    quotient_cutoff_bounds d e hc hη hηRange hηOne hC (show 0 < Y by linarith)
      (hηD Y (by linarith)) (hθ₀ ⟨Y, hY⟩) (ht₀ ⟨Y, hY⟩).2 (hLoc₀ ⟨Y, hY⟩)
  have hmul (Y : ℝ) (p : Upper) :
      GY Y (project H p) = θC Y (project H p) • G (project H p) +
        f (project H p) • smoothGradient d (θC Y) p := by
    rw [hproj, hG]
    exact smoothGradient_mul d (htest Y).2 hs p
  have hloc (x : OrbitSpace H) :
      ∀ᶠ Y in atTop, fY Y x = f x ∧ GY Y x = G x := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨t, ht⟩ := bound_end_height_at_point e p
    filter_upwards [eventually_gt_atTop (max (2 * T) t)] with Y hY
    have hY' : 2 * T < Y := (le_max_left _ _).trans_lt hY
    have h := (hbounds Y hY').2.2 p fun i r q hr hq hqp =>
      (ht i r q hr hq hqp).trans_lt ((le_max_right _ _).trans_lt hY)
    have hOne : θC Y (project H p) = 1 := by simpa [θC, θ, dite_eq_left hY'] using h.1
    have hGrad : smoothGradient d (θC Y) p = 0 := by
      simpa only [θC, θ, dite_eq_left hY'] using h.2
    simp [fY, hmul, hOne, hGrad]
  have hdiff (Y : ℝ) (hY : 2 * T < Y) (x : OrbitSpace H) : ‖θC Y x - 1‖ ≤ 1 := by
    have hx : θ Y x ∈ Set.Icc 0 1 := by simpa only [θ, dite_eq_left hY] using (hbounds Y hY).1 x
    change ‖(θ Y x : ℂ) - 1‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1]
  have hval : Tendsto (fun Y => scalarMap d (uY Y)) atTop (𝓝 (hf.toLp f)) := by
    change Tendsto (fun Y => (hfY Y).toLp (fY Y)) atTop _
    refine lp_tendsto_of_eventually_eq hf hfY hf.norm ?_
      (Eventually.of_forall fun x => (hloc x).mono fun _ hx => hx.1)
    filter_upwards [eventually_gt_atTop (2 * T)] with Y hY
    refine Eventually.of_forall fun x => ?_
    change ‖θC Y x * f x - f x‖ ≤ _
    rw [show θC Y x * f x - f x = (θC Y x - 1) * f x by ring,
      norm_mul, Real.norm_eq_abs, abs_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hdiff Y hY x)
  have hgrad : Tendsto (fun Y => gradientMap d (uY Y)) atTop (𝓝 (hg.toLp G)) := by
    change Tendsto (fun Y => (hGY Y).toLp (GY Y)) atTop _
    let b (x : OrbitSpace H) := ‖G x‖ + C * ‖f x‖
    have hb : MemLp b 2 d.measure := hg.norm.add (hf.norm.const_mul C)
    refine lp_tendsto_of_eventually_eq hg hGY hb ?_
      (Eventually.of_forall fun x => (hloc x).mono fun _ hx => hx.2)
    filter_upwards [eventually_gt_atTop (2 * T)] with Y hY
    refine Eventually.of_forall fun x => ?_
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    rw [hmul, add_sub_right_comm,
      show θC Y (project H p) • G (project H p) - G (project H p) =
        (θC Y (project H p) - 1) • G (project H p) by rw [sub_smul, one_smul]]
    have hgradY : ‖smoothGradient d (θC Y) p‖ ≤ C := by
      simpa only [θC, θ, dite_eq_left hY] using (hbounds Y hY).2.1 p
    rw [Real.norm_of_nonneg (by dsimp [b]; positivity)]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul]
      apply add_le_add
      · exact mul_le_of_le_one_left (norm_nonneg _) (hdiff Y hY _)
      · rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left hgradY (norm_nonneg _))
  obtain ⟨u, hu, huG, hlim⟩ := close_smooth_graph hf hg uY hval hgrad
  refine ⟨u, hu, huG, η, C, θ, uY, hη, hηRange, hηOne, hηZero, hC, ?_, hlim⟩
  intro Y hY
  refine ⟨?_, ?_, htest Y, ?_, ?_, (hfY Y).coeFn_toLp⟩
  · simpa only [θ, dite_eq_left hY] using hθ₀ ⟨Y, hY⟩
  · simpa only [θ, dite_eq_left hY] using hcore₀ ⟨Y, hY⟩
  · simpa only [θ, dite_eq_left hY] using (hbounds Y hY).2.1
  · exact ⟨fY Y, GY Y, hfY Y, hGY Y, hftest Y, hproj Y, rfl⟩

private theorem remainder_value_gradient_L2
    (hcoord : ZContinuationCutoffSpec.endHeightFunction_coordStatement)
    (hsmooth : ZContinuationCutoffSpec.endHeightFunction_smoothStatement)
    {H : Subgroup Group} {ν : Character} {π : PrimaryPrime} {a : Fin 3 → ℂ}
    {T : ℝ} (hT : 2 ≤ T) (d : VolumeFrame H) (e : Ends H (level * π.val) T)
    (geom : Geometry H (level * π.val)) {χ : ℝ → ℝ} (hχ : IsHeightCutoff T χ)
    (b : Fin e.count → ℂ → ℂ) (s : ℂ) (hs : s ∈ convergenceDomain)
    (hmean : ∀ i, ∀ y > (0 : ℝ),
      combinationMean ν π a (e.endAt i).representative y s =
        meanLeading ν π a (e.endAt i).representative * (y : ℂ) ^ s +
          (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s))
    {f : OrbitSpace H → ℂ} (hf : ContDiffOn ℝ ∞ (liftScalar f) upper)
    (hfval : ∀ p : Upper, f (project H p) = combination ν π a p.val s) :
    let V₀ := cutoffMean e χ (fun i => meanLeading ν π a (e.endAt i).representative) b s
    ∃ G : OrbitSpace H → Gradient, ContDiffOn ℝ ∞ (liftScalar (f - V₀)) upper ∧
      (∀ p : Upper, G (project H p) = smoothGradient d (f - V₀) p) ∧
      MemLp (f - V₀) 2 d.measure ∧ MemLp G 2 d.measure := by
  classical
  dsimp only
  let hc := geom.2.2.1
  let : BorelSpace (OrbitSpace H) := ⟨rfl⟩
  have hTpos : 0 < T := by linarith
  let c i := meanLeading ν π a (e.endAt i).representative
  let V₀ := cutoffMean e χ c b s
  let U₀ := f - V₀
  obtain ⟨hVval, hV⟩ := cutoff_mean_properties hcoord hsmooth e hc hTpos hχ c b s
  have hUs := liftScalar_smooth_sub hf hV
  obtain ⟨G, hG, hGm, hGn, hUc⟩ := smooth_value_gradient d hc hUs
  let : IsFiniteMeasure d.measure := quotient_finite_volume d e geom hT
  have hcompact : IsCompact (tail e (2 * T))ᶜ :=
    ZEnergy.compact_truncation e hTpos (by linarith)
  obtain ⟨D₀, hD₀⟩ := hcompact.exists_bound_of_continuousOn hUc.continuousOn
  obtain ⟨D₁, hD₁⟩ := hcompact.exists_bound_of_continuousOn hGn.continuousOn
  choose A hA hAb using fun i : Fin e.count =>
    translated_remainder_bound_conditional ν π a (e.endAt i).representative s hs
  choose B hB hBb using fun i : Fin e.count =>
    translated_tail_gradient_bound ν π a (e.endAt i).representative s hs
      (b i s / (s - criticalParameter))
  have hend (i : Fin e.count) (p q : Upper) (hp : p ∈ high (2 * T))
      (hq : q.val = integralAction (e.endAt i).representative p.val) :
      ‖U₀ (project H q)‖ ≤ A i ∧ ‖G (project H q)‖ ≤ 2 * B i := by
    let g := (e.endAt i).representative
    have hp1 : 1 ≤ p.val 2 := by change 2 * T < p.val 2 at hp; linarith
    have hpT : p ∈ high T := lt_trans (by linarith : T < 2 * T) hp
    have hrpow : p.val 2 ^ (2 - s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (sub_nonpos.mpr (show 2 < s.re from hs).le)
    have hVq : V₀ (project H q) = combinationMean ν π a g (p.val 2) s := by
      rw [← (e.endAt i).coord_lift p hpT q hq]
      have hVq := hVval i (QuotientAddGroup.mk (horizontal p.val)) ⟨p.val 2, hpT⟩
      change V₀ _ = _ at hVq
      rw [hVq]
      simp only [hχ.2.2.2 _ hp.le, Complex.ofReal_one, one_mul]
      exact (hmean i _ p.property).symm
    constructor
    · change ‖f (project H q) - V₀ (project H q)‖ ≤ _
      rw [hVq, hfval, hq]
      exact (hAb i _ hp1).trans (mul_le_of_le_one_right (hA i) hrpow)
    · have hqq : q = (⟨integralAction g p.val, act_upper _ p.property⟩ : Upper) := Subtype.ext hq
      apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (hB i))
      rw [hG, hqq, gradient_norm_in_translate d hUs g p]
      let P (y : ℝ) := (χ y : ℂ) *
        (c i * (y : ℂ) ^ s + (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s))
      have hVe := lift_at_end_eventually (e.endAt i) (f := V₀) (P := P) (hVval i) p.val p.property hpT
      have hloc : liftScalar U₀ ∘ integralAction g =ᶠ[𝓝 p.val] fun x =>
          combination ν π a (integralAction g x) s -
            (c i * (x 2 : ℂ) ^ s + (b i s / (s - criticalParameter)) * (x 2 : ℂ) ^ (2 - s)) := by
        have hp' : ∀ᶠ x in 𝓝 p.val, 2 * T < x 2 :=
          (continuous_apply 2).continuousAt.tendsto.eventually
          (eventually_gt_nhds (show 2 * T < p.val 2 from hp))
        filter_upwards [hVe, hp', upper_open.mem_nhds p.property] with x hxV hxH hx
        have hxu := act_upper g hx
        change liftScalar U₀ (integralAction g x) = _
        change liftScalar V₀ (integralAction g x) = P (x 2) at hxV
        rw [show liftScalar U₀ (integralAction g x) = f (project H ⟨_, hxu⟩) -
          liftScalar V₀ (integralAction g x) from by simp [liftScalar, U₀, hxu],
          hfval, hxV]
        simp [P, hχ.2.2.2 _ hxH.le]
      have hbd j : ‖(p.val 2 : ℂ) *
            partialDerivative j (liftScalar U₀ ∘ integralAction g) p.val‖ ≤ B i := by
        unfold partialDerivative
        rw [hloc.fderiv_eq (𝕜 := ℝ)]
        exact (hBb i _ hp1 j).trans (mul_le_of_le_one_right (hB i) hrpow)
      calc
        _ ≤ ∑ _j : Fin 3, (B i) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hbd j) 2
        _ ≤ (2 * B i) ^ 2 := by simp; nlinarith [sq_nonneg (B i)]
  let CA := max D₀ 0 + ∑ i, A i
  let CB := max D₁ 0 + ∑ i, 2 * B i
  have hbound (x : OrbitSpace H) : ‖U₀ x‖ ≤ CA ∧ ‖G x‖ ≤ CB := by
    by_cases hx : x ∈ tail e (2 * T)
    · obtain ⟨i, p, hp, q, hq, rfl⟩ := Set.mem_iUnion.mp hx
      obtain ⟨ha, hb⟩ := hend i p q hp hq
      exact ⟨ha.trans ((Finset.single_le_sum (f := A) (fun j _ => hA j)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (le_max_right _ _))),
        hb.trans ((Finset.single_le_sum (f := fun j => 2 * B j) (fun j _ => mul_nonneg (by norm_num) (hB j))
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left (le_max_right _ _)))⟩
    · exact ⟨(hD₀ x hx).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i))),
        (by simpa only [Real.norm_eq_abs, abs_norm] using hD₁ x hx :
          ‖G x‖ ≤ D₁).trans ((le_max_left _ _).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hB i))))⟩
  exact ⟨G, hUs, hG,
    (memLp_const CA).of_le hUc.aestronglyMeasurable (Eventually.of_forall fun x => (hbound x).1.trans (le_abs_self _)),
    (memLp_const CB).of_le hGm.aestronglyMeasurable (Eventually.of_forall fun x => (hbound x).2.trans (le_abs_self _))⟩

open MeasureTheory.Measure in
private theorem normalized_period_integral
    (Λ : AddSubgroup ℂ) [CompactSpace (ℂ ⧸ Λ)] [T2Space (ℂ ⧸ Λ)]
    [SecondCountableTopology (ℂ ⧸ Λ)] (μ : Measure (ℂ ⧸ Λ))
    (hhaar : μ.IsAddHaarMeasure) (hμ : μ Set.univ = 1)
    (α β : ℂ) (hα : α ∈ Λ) (hβ : β ∈ Λ)
    (hsurj : Function.Surjective (fun x : ℝ × ℝ => (x.1 : ℂ) * α + (x.2 : ℂ) * β))
    (f : (ℂ ⧸ Λ) → ℂ) (hf : Continuous f) :
    (∫ z, f z ∂μ) = ∫ t in Set.Ico (0 : ℝ) 1, ∫ u in Set.Ico (0 : ℝ) 1,
      f (QuotientAddGroup.mk ((t : ℂ) * α + (u : ℂ) * β)) := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : BorelSpace (ℂ ⧸ Λ) := ⟨rfl⟩
  let Q := AddCircle (1 : ℝ)
  let q := QuotientAddGroup.mk' Λ
  let mul (a : ℂ) : ℝ →+ ℂ :=
    { toFun := fun t => (t : ℂ) * a
      map_zero' := by simp
      map_add' := fun _ _ => by push_cast; ring }
  have hker (a : ℂ) (ha : a ∈ Λ) : AddSubgroup.zmultiples (1 : ℝ) ≤ (q.comp (mul a)).ker := by
    intro x hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change q (((k • (1 : ℝ) : ℝ) : ℂ) * a) = 0
    have hh : ((k • (1 : ℝ) : ℝ) : ℂ) * a = k • a := by simp [zsmul_eq_mul]
    rw [hh]
    rw [QuotientAddGroup.mk'_apply, ← (QuotientAddGroup.mk' Λ).map_zero]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using Λ.zsmul_mem ha k)
  let F (a : ℂ) (ha : a ∈ Λ) : Q →+ (ℂ ⧸ Λ) :=
    QuotientAddGroup.lift _ (q.comp (mul a)) (hker a ha)
  have hF (a : ℂ) (ha : a ∈ Λ) : Continuous (F a ha) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientAddGroup.continuous_mk.comp (Complex.continuous_ofReal.mul continuous_const))
  let L : Q × Q →+ (ℂ ⧸ Λ) :=
    { toFun := fun x => F α hα x.1 + F β hβ x.2
      map_zero' := by simp
      map_add' := fun x y => by simp; abel }
  have hL : Continuous L := ((hF α hα).comp continuous_fst).add ((hF β hβ).comp continuous_snd)
  have hLmk (x : ℝ × ℝ) : L (QuotientAddGroup.mk x.1, QuotientAddGroup.mk x.2) =
      q ((x.1 : ℂ) * α + (x.2 : ℂ) * β) := by
    change q ((x.1 : ℂ) * α) + q ((x.2 : ℂ) * β) = _
    exact (map_add q _ _).symm
  have hLsurj : Function.Surjective L := by
    intro z
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective Λ z
    obtain ⟨x, rfl⟩ := hsurj w
    exact ⟨(QuotientAddGroup.mk x.1, QuotientAddGroup.mk x.2), hLmk x⟩
  let ν : Measure Q := volume
  let ξ := ν.prod ν
  have hν : ν Set.univ = 1 := by simp [ν, Q]
  let : IsProbabilityMeasure ν := ⟨hν⟩
  let : IsProbabilityMeasure μ := ⟨hμ⟩
  let : ξ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ν ν
  let : (Measure.map L ξ).IsAddHaarMeasure :=
    isAddHaarMeasure_map ξ L hL hLsurj (by rw [cocompact_eq_bot]; exact tendsto_bot)
  let : IsProbabilityMeasure (Measure.map L ξ) := ⟨by simp [Measure.map_apply hL.measurable]⟩
  let K : TopologicalSpace.PositiveCompacts (ℂ ⧸ Λ) := ⊤
  have hpush : Measure.map L ξ = μ := by
    rw [addHaarMeasure_unique (Measure.map L ξ) K, addHaarMeasure_unique μ K]
    simp [K, TopologicalSpace.PositiveCompacts.coe_top, hμ]
  let v : Measure ℝ := volume.restrict (Set.Ico 0 1)
  have hmk : MeasurePreserving (QuotientAddGroup.mk : ℝ → Q) v ν := by
    simpa only [v, ν, Q, restrict_Ico_eq_restrict_Ioc, zero_add] using
      AddCircle.measurePreserving_mk 1 0
  have hprod := hmk.prod hmk
  have hm := (show MeasurePreserving L ξ μ from ⟨hL.measurable, hpush⟩).comp hprod
  let F (x : ℝ × ℝ) := f (L (Prod.map QuotientAddGroup.mk QuotientAddGroup.mk x))
  have hInt : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hI : Integrable F (v.prod v) :=
    (hm.integrable_comp (hf.aestronglyMeasurable (μ := μ))).mpr hInt
  calc
    _ = ∫ x, F x ∂v.prod v := by
      have hi := integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hf.aestronglyMeasurable (μ := μ))
      rw [hm.map_eq] at hi
      exact hi
    _ = ∫ t, ∫ u, F (t, u) ∂v ∂v := integral_prod F hI
    _ = _ := integral_congr_ae (Eventually.of_forall fun t =>
      integral_congr_ae (Eventually.of_forall fun u => congrArg f (hLmk (t, u))))

open private omega_im from MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions

private theorem eisenstein_period_surjective {m : Integer} (hm : m ≠ 0) :
    Function.Surjective (fun x : ℝ × ℝ =>
      (x.1 : ℂ) * embedding m + (x.2 : ℂ) * (embedding m * omega)) := by
  intro z
  let w := z / embedding m
  have ho : omega.im ≠ 0 := by
    rw [omega_im]
    positivity
  let u := w.im / omega.im
  let t := w.re - u * omega.re
  have h : (t : ℂ) + (u : ℂ) * omega = w := by
    apply Complex.ext
    · simp [t, Complex.mul_re]
    · simp [u, Complex.mul_im, ho]
  have hmn : embedding m ≠ 0 := by simpa using embedding_injective.ne hm
  refine ⟨(t, u), ?_⟩
  change (t : ℂ) * embedding m + (u : ℂ) * (embedding m * omega) = z
  rw [show (t : ℂ) * embedding m + (u : ℂ) * (embedding m * omega) =
    ((t : ℂ) + (u : ℂ) * omega) * embedding m by ring, h]
  exact div_mul_cancel₀ _ hmn

open private cuspLattice cusp_lattice_at action_of_shear act_mul smooth_action
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

private theorem translated_family_period {s : ℂ} {y : ℝ}
    (hy : 0 < y) (g : Group) {F : Series} {K : Subgroup Group}
    (hF : ∀ k ∈ K, ∀ p ∈ upper, F (integralAction k p) s = F p s)
    (t : Integer) (ht : g * KubSpec.upperShear t * g⁻¹ ∈ K) (z : ℂ) :
    F (integralAction g (CuspSpec.coordinatesAt (z + embedding t) y)) s =
      F (integralAction g (CuspSpec.coordinatesAt z y)) s := by
  let p := CuspSpec.coordinatesAt z y
  have hp : p ∈ upper := hy
  have he : integralAction (KubSpec.upperShear t) p =
      CuspSpec.coordinatesAt (z + embedding t) y := by
    rw [action_of_shear _ hp]
    ext j
    fin_cases j <;> simp [translate, p, CuspSpec.coordinatesAt]
  rw [← he, ← act_mul _ _ hp,
    ← show (g * KubSpec.upperShear t * g⁻¹) * g = g * KubSpec.upperShear t by simp [mul_assoc],
    act_mul _ _ hp]
  exact hF _ ht _ (act_upper _ hp)

private theorem family_spatial_continuous (ν : Character) (f : CuspSpec.Family)
    (s : ℂ) (hs : s ∈ convergenceDomain) :
    ContinuousOn (fun p => CuspSpec.familySeries ν f p s) upper := by
  obtain ⟨hE, hUV⟩ := ZSeries.normal_convergence.1 ν s hs
  cases f with
  | base => exact hE.2.2.1.continuousOn
  | u π => exact (hUV π).1.2.2.1.continuousOn
  | v π => exact (hUV π).2.2.2.1.continuousOn

private theorem continuous_family_on_torus (ν : Character) (f : CuspSpec.Family)
    (s : ℂ) (hs : s ∈ convergenceDomain) (g : Group) {y : ℝ} (hy : 0 < y)
    (Λ : AddSubgroup ℂ)
    (hperiod : ∀ w ∈ Λ, ∀ z : ℂ,
      CuspSpec.familySeries ν f (integralAction g (CuspSpec.coordinatesAt (z + w) y)) s =
        CuspSpec.familySeries ν f (integralAction g (CuspSpec.coordinatesAt z y)) s) :
    ∃ F : (ℂ ⧸ Λ) → ℂ, Continuous F ∧ ∀ z : ℂ,
      F (QuotientAddGroup.mk z) =
        CuspSpec.familySeries ν f (integralAction g (CuspSpec.coordinatesAt z y)) s := by
  let G (z : ℂ) := CuspSpec.familySeries ν f (integralAction g (CuspSpec.coordinatesAt z y)) s
  let F : (ℂ ⧸ Λ) → ℂ := Quotient.lift G (by
    intro z w h
    have hz := QuotientAddGroup.eq_iff_sub_mem.mp
      (show (QuotientAddGroup.mk z : ℂ ⧸ Λ) = QuotientAddGroup.mk w from Quotient.sound h)
    have hh := hperiod (z - w) hz w
    simpa only [add_sub_cancel, add_comm w (z - w), sub_add_cancel] using hh)
  refine ⟨F, (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr ?_, fun _ => rfl⟩
  change Continuous G
  have hpc : Continuous (fun z : ℂ => CuspSpec.coordinatesAt z y) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
  have hpu (z : ℂ) : CuspSpec.coordinatesAt z y ∈ upper := hy
  have hact : ContinuousOn (integralAction g) upper :=
    fun p hp => (smooth_action g hp).1.continuousAt.continuousWithinAt
  exact (family_spatial_continuous ν f s hs).comp_continuous
    (hact.comp_continuous hpc hpu) (fun z => act_upper g (hpu z))

private theorem eisenstein_cell_average
    (ν : Character) (f : CuspSpec.Family) (s : ℂ) (g : Group) (y : ℝ)
    (Λ : AddSubgroup ℂ) [CompactSpace (ℂ ⧸ Λ)] [T2Space (ℂ ⧸ Λ)]
    [SecondCountableTopology (ℂ ⧸ Λ)] (μ : Measure (ℂ ⧸ Λ))
    (hhaar : μ.IsAddHaarMeasure) (hμ : μ Set.univ = 1)
    (F : (ℂ ⧸ Λ) → ℂ) (hF : Continuous F)
    (hp : ∀ z : ℂ, F (QuotientAddGroup.mk z) =
      CuspSpec.familySeries ν f (integralAction g (CuspSpec.coordinatesAt z y)) s)
    (m : Integer) (hm : m ≠ 0) (hper : ∀ t, m ∣ t → embedding t ∈ Λ) :
    (∫ z, F z ∂μ) = CuspSpec.mean (CuspSpec.familySeries ν f) m g y s := by
  have hω : embedding (⟨0, 1⟩ : Integer) = omega := by
    rw [embedding_apply]
    simp
  have hβ : embedding m * omega ∈ Λ := by
    rw [← hω, ← map_mul]
    exact hper _ (dvd_mul_right _ _)
  rw [normalized_period_integral Λ μ hhaar hμ _ _ (hper _ (dvd_refl _)) hβ
    (eisenstein_period_surjective hm) F hF]
  unfold CuspSpec.mean
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with u
  rw [hp]
  exact congrArg (fun z => CuspSpec.familySeries ν f (integralAction g
    (CuspSpec.coordinatesAt z y)) s) (by ring)

private theorem base_refine_period (ν : Character) (π : PrimaryPrime) (g : Group)
    {y : ℝ} (hy : 0 < y) (s : ℂ) (hs : s ∈ convergenceDomain) :
    CuspSpec.mean (E ν) (level * π.val) g y s = CuspSpec.average ν .base g y s := by
  obtain ⟨_, K, _, _, _, _, _, htrans, hInv⟩ := ZSeries.base_normal_subgroup ν
  let Λ := cuspLattice K g
  have hΛ := cusp_lattice_at (show level ≠ 0 by decide) htrans g
  let : DiscreteTopology Λ := hΛ.1
  let : CompactSpace (ℂ ⧸ Λ) := hΛ.2.1
  let : IsClosed (Λ : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  let : BorelSpace (ℂ ⧸ Λ) := ⟨rfl⟩
  let μ : Measure (ℂ ⧸ Λ) := Measure.addHaarMeasure ⊤
  have hμ : μ Set.univ = 1 := by
    simpa only [μ, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (ℂ ⧸ Λ))))
  obtain ⟨F, hF, hEval⟩ := continuous_family_on_torus ν .base s hs g hy Λ
    (fun w hw z => by
      obtain ⟨t, rfl, ht⟩ := (hΛ.2.2.1 w).mp hw
      exact translated_family_period (F := E ν) (s := s) hy g
        (fun k hk p hp => hInv (E ν) (Set.mem_singleton _) k hk s hs p hp) t ht z)
  have hl := eisenstein_cell_average ν .base s g y Λ μ inferInstance hμ F hF hEval level
    (by decide) hΛ.2.2.2
  have hm : level * π.val ≠ 0 := mul_ne_zero (by decide) π.property.2.ne_zero
  have hr := eisenstein_cell_average ν .base s g y Λ μ inferInstance hμ F hF hEval
    _ hm (fun t ht => hΛ.2.2.2 t ((dvd_mul_right level π.val).trans ht))
  exact hr.symm.trans hl

private theorem horizontal_mean_combination
    {H : Subgroup Group} {ν : Character} {π : PrimaryPrime} {a : Fin 3 → ℂ}
    {T : ℝ} (hT : 0 < T) (E' : End H (level * π.val) T)
    (hInv : CommonInvariance ν π H) (s : ℂ) (hs : s ∈ convergenceDomain)
    {f : OrbitSpace H → ℂ}
    (hfval : ∀ p : Upper, f (project H p) = combination ν π a p.val s)
    (y : Set.Ioi T) :
    horizontalMean E' f y = combinationMean ν π a E'.representative y.val s := by
  let Λ := E'.lattice
  let : DiscreteTopology Λ := E'.lattice_at.1
  let : IsClosed (Λ : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  let : CompactSpace (ℂ ⧸ Λ) := E'.lattice_at.2.1
  let : BorelSpace (ℂ ⧸ Λ) := ⟨rfl⟩
  let : IsProbabilityMeasure E'.horizontalMeasure := ⟨E'.probability⟩
  let g := E'.representative
  let I (b : Fin 3) : CuspSpec.Family := ![.base, .u π, .v π] b
  have hmem (j : Fin 3) : CuspSpec.familySeries ν (I j) ∈ ({E ν, U ν π, V ν π} : Set Series) := by
    fin_cases j <;> simp [I, CuspSpec.familySeries]
  have hy : 0 < y.val := hT.trans y.property
  choose F hF hEval using fun j : Fin 3 =>
    continuous_family_on_torus ν (I j) s hs g hy Λ (fun w hw z => by
      obtain ⟨t, rfl, ht⟩ := (E'.lattice_at.2.2.1 w).mp hw
      exact translated_family_period (F := CuspSpec.familySeries ν (I j)) (s := s) hy g
        (fun k hk p hp => hInv _ (hmem j) k hk s hs p hp) t ht z)
  have hI (j : Fin 3) : Integrable (fun z => a j * F j z) E'.horizontalMeasure :=
    (continuous_const.mul (hF j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEq (z : ℂ ⧸ Λ) : f (E'.coord (z, y)).val =
      a 0 * F 0 z + a 1 * F 1 z + a 2 * F 2 z := by
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective Λ z
    let p : Upper := ⟨CuspSpec.coordinatesAt w y.val, hy⟩
    let q : Upper := ⟨integralAction g p.val, act_upper g p.property⟩
    have hor : horizontal p.val = w := by
      apply Complex.ext <;> simp [p, CuspSpec.coordinatesAt, horizontal]
    have hcoord := E'.coord_lift p (by exact y.property) q rfl
    rw [hor] at hcoord
    have hcoord' : (E'.coord (QuotientAddGroup.mk w, y)).val = project H q := hcoord
    simp only [QuotientAddGroup.mk'_apply]
    rw [hcoord', hfval, hEval, hEval, hEval]
    rfl
  have hm : level * π.val ≠ 0 := mul_ne_zero (by decide) π.property.2.ne_zero
  have hcell (j : Fin 3) : ∫ z, F j z ∂E'.horizontalMeasure =
      CuspSpec.mean (CuspSpec.familySeries ν (I j)) (level * π.val) g y.val s :=
    eisenstein_cell_average ν (I j) s g y.val Λ E'.horizontalMeasure E'.haar E'.probability
      (F j) (hF j) (hEval j) _ hm E'.lattice_at.2.2.2
  unfold horizontalMean
  simp_rw [hEq]
  have hsum := integral_add ((hI 0).add (hI 1)) (hI 2)
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add (hI 0) (hI 1)]
  rw [integral_const_mul (a 0) (F 0), integral_const_mul (a 1) (F 1),
    integral_const_mul (a 2) (F 2), hcell 0, hcell 1, hcell 2]
  change a 0 * CuspSpec.mean (E ν) (level * π.val) g y.val s +
    a 1 * CuspSpec.average ν (.u π) g y.val s +
    a 2 * CuspSpec.average ν (.v π) g y.val s = _
  rw [base_refine_period ν π g hy s hs]
  rfl

theorem initial_energy_conditional
    (hcoord : ZContinuationCutoffSpec.endHeightFunction_coordStatement)
    (hsmooth : ZContinuationCutoffSpec.endHeightFunction_smoothStatement)
    (hzeroLoc : ZContinuationCutoffSpec.endHeightFunction_local_zeroStatement) :
    initialEnergyStatement := by
  intro ν π a H
  dsimp only
  intro geom hInv T hT d e χ b hχ s hs hmean
  have hTpos : 0 < T := by linarith
  let V₀ := cutoffMean e χ (fun i => meanLeading ν π a (e.endAt i).representative) b s
  obtain ⟨f, hfval, hfs, hEigen⟩ := original_quotient_eigenfunction_conditional ν π a H hInv s hs
  obtain ⟨G, hUs, hG, hU, hGLp⟩ :=
    remainder_value_gradient_L2 hcoord hsmooth hT d e geom hχ b s hs hmean hfs hfval
  obtain ⟨u, hu, huG, htrunc⟩ :=
    smooth_truncations_converge hcoord hsmooth hzeroLoc geom hTpos d e hUs hU hGLp hG
  refine ⟨u, f, G, hfval, hfs, hEigen, hUs, hu, hG, huG,
    zero_means_of_representative d e geom hT u (f - V₀) hu ?_, htrunc⟩
  intro i y hy
  let E' := e.endAt i
  have hV (z : ℂ ⧸ E'.lattice) : V₀ (E'.coord (z, y)).val =
      combinationMean ν π a E'.representative y.val s := by
    have h := (cutoff_mean_properties hcoord hsmooth e geom.2.2.1 hTpos hχ
      (fun i => meanLeading ν π a (e.endAt i).representative) b s).1 i z y
    change V₀ _ = _ at h
    rw [h, hχ.2.2.2 _ hy.le, Complex.ofReal_one, one_mul, hmean i _ (hTpos.trans y.property)]
  have hFcont : Continuous f := (isQuotientMap_quot_mk.continuous_iff).mpr
    ((continuousOn_iff_continuous_domRestrict.mp hfs.continuousOn).congr
      (fun p => by simp [liftScalar, p.property]))
  let : CompactSpace (ℂ ⧸ E'.lattice) := E'.lattice_at.2.1
  let : IsProbabilityMeasure E'.horizontalMeasure := ⟨E'.probability⟩
  let : BorelSpace (ℂ ⧸ E'.lattice) := ⟨rfl⟩
  have hFc : Continuous (fun z => f (E'.coord (z, y)).val) :=
    hFcont.comp (continuous_subtype_val.comp
      (E'.coord.continuous.comp (continuous_id.prodMk continuous_const)))
  have hFi : Integrable (fun z => f (E'.coord (z, y)).val) E'.horizontalMeasure :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : horizontalMean E' (f - V₀) y =
      horizontalMean E' f y - combinationMean ν π a E'.representative y.val s := by
    unfold horizontalMean
    simp_rw [Pi.sub_apply, hV]
    rw [integral_sub hFi (integrable_const _), integral_const]
    simp
  rw [hsplit, horizontal_mean_combination hTpos E' hInv s hs hfval y, sub_self]

end
end LocalUniformity.Eisenstein.ZContinuationInitialEnergy

theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«decay» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergySpec».«decayStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«decay_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«exists_high_cutoff» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergySpec».«existsHighCutoffStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«exists_high_cutoff_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«initial_energy» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergySpec».«initialEnergyStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«initial_energy_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZContinuationCutoff».«endHeightFunction_coord») (@_root_.«LocalUniformity».«Eisenstein».«ZContinuationCutoff».«endHeightFunction_smooth») (@_root_.«LocalUniformity».«Eisenstein».«ZContinuationCutoff».«endHeightFunction_local_zero»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«original_quotient_eigenfunction» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergySpec».«quotientEigenfunctionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«original_quotient_eigenfunction_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«translated_combination_expansion» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergySpec».«translatedExpansionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«translated_combination_expansion_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«translated_remainder_bound» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergySpec».«translatedRemainderBoundStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«translated_remainder_bound_conditional»
