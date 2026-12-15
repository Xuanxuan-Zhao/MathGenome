import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongIntegral
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.MangoldtSquare
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ghal
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.LongIntegral

open Set MeasureTheory LocalUniformity
open GhalSpec LongConvolutionSpec CommonIntegralSpec PerronSpec
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped BigOperators

open private onLine_re from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongConvolution
open private large_scales continuous_polynomial continuousOn_integral_prod continuousOn_contour
  contourIntegrand integral₂_mono norm_integral₂_le summable_rough continuousOn_series
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonIntegral
open private polynomialSupport polynomial_square_bound weighted_sum_bounds
  shared_integrand_bound continuousOn_heightMaximum le_heightMaximum
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ghal

private theorem widthPositive : 0 < delta0 := by
  norm_num [delta0, rho0]

private theorem widthLe : delta0 ≤ WidthSpec.delta := by
  norm_num [delta0, rho0, WidthSpec.delta]

private theorem splitPoint_ge_height {X w : ℝ} (hL : 0 ≤ Real.log X) :
    truncationHeight X ^ (2 / WidthSpec.rho0 delta0) ≤ splitPoint delta0 X w := by
  unfold truncationHeight splitPoint
  rw [← Real.rpow_ofNat, ← Real.rpow_mul hL,
    show (3 : ℝ) * (2 / WidthSpec.rho0 delta0) = 6 / WidthSpec.rho0 delta0 by ring]
  exact le_max_right _ _

/-- Apply the quadratic inequality after scaling the first factor by `K⁻¹`. -/
private theorem integral_mul_le_of_square {T K D : ℝ} {A B : ℝ → ℝ}
    (hT : -T ≤ T) (hK : 0 < K) (hD : 0 ≤ D)
    (hA : Continuous A) (hB : Continuous B)
    (ha : (∫ t in -T..T, A t ^ 2) ≤ 2 * D * K ^ 2)
    (hb : (∫ t in -T..T, B t ^ 2) ≤ D) :
    (∫ t in -T..T, A t * B t) ≤ 2 * D * K := by
  have ha' : IntervalIntegrable (fun t => K⁻¹ * A t ^ 2) volume (-T) T :=
    (continuous_const.mul (hA.pow 2)).intervalIntegrable _ _
  have hb' : IntervalIntegrable (fun t => K * B t ^ 2) volume (-T) T :=
    (continuous_const.mul (hB.pow 2)).intervalIntegrable _ _
  have hpoint (t : ℝ) : A t * B t ≤ (K⁻¹ * A t ^ 2 + K * B t ^ 2) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply le_of_mul_le_mul_left _ hK
    rw [mul_add, ← mul_assoc K K⁻¹, mul_inv_cancel₀ hK.ne', one_mul]
    nlinarith [sq_nonneg (A t - K * B t)]
  calc
    _ ≤ ∫ t in -T..T, (K⁻¹ * A t ^ 2 + K * B t ^ 2) / 2 :=
      intervalIntegral.integral_mono_on hT ((hA.mul hB).intervalIntegrable _ _)
        ((ha'.add hb').div_const _) (fun t _ => hpoint t)
    _ = (K⁻¹ * (∫ t in -T..T, A t ^ 2) + K * (∫ t in -T..T, B t ^ 2)) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add ha' hb',
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (K⁻¹ * (2 * D * K ^ 2) + K * D) / 2 := by
      exact div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hK.le))
          (mul_le_mul_of_nonneg_left hb hK.le)) (by norm_num)
    _ = 3 / 2 * D * K := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_nonneg hD hK.le]

theorem polynomialProduct : LongIntegralSpec.polynomialProductStatement := by
  obtain ⟨Cm, hCm, hm⟩ := MangoldtSquare.mangoldtMeanSquare
  obtain ⟨Cw, hCw, hwgt⟩ := LocalUniformity.Ordinary.weightedMangoldt
  obtain ⟨Xb, hscales⟩ := Filter.eventually_atTop.mp
    (large_scales (Y := 2) widthPositive (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨2 * (Cm * Cw), max 2 Xb, by positivity, le_max_left _ _, ?_⟩
  intro X w hX hw hw' f hf _ _
  dsimp only
  intro u hu
  obtain ⟨hL, hs⟩ := hscales X ((le_max_right _ _).trans hX)
  obtain ⟨_, _, _, _, _, hM, _, hT, _, hd, _, _, _, hdu⟩ := hs w X hw hw' (Or.inl rfl)
  let y := splitPoint delta0 X w
  let M := X / y
  let T := truncationHeight X
  let d := (Real.log X)⁻¹
  have hsub : polynomialSupport M y ⊆ Finset.Ioc 0 ⌊M⌋₊ := by
    intro n hn
    exact Finset.mem_Ioc.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1)
  have hMean : ∀ σ : ℝ,
      (∫ t in -T..T, ‖roughPolynomial f X y (onLine σ t)‖ ^ 2) ≤
        Cm * ∑ n ∈ Finset.Ioc 0 ⌊M⌋₊, vonMangoldt n * (n : ℝ) ^ (1 - 2 * σ) := by
    intro σ
    refine (polynomial_square_bound (Δ := delta0) ?_ hCm.le hT
      (splitPoint_ge_height (zero_le_one.trans hL)) f hf).trans
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hCm.le)
    have hr : WidthSpec.rho0 delta0 = rho0 := by
      norm_num [WidthSpec.rho0, delta0, rho0, min_def]
    simpa only [hr] using hm
  obtain ⟨hminus, hplus⟩ := weighted_sum_bounds hwgt hCw.le hM hd hu.1
    (show d + u ≤ 1 / 4 by linarith [hu.2])
  have hcont (σ : ℝ) : Continuous (fun t => ‖roughPolynomial f X y (onLine σ t)‖) :=
    ((continuous_polynomial f X y).comp (by unfold onLine; fun_prop)).norm
  have hD : 0 ≤ Cm * Cw * (d + u)⁻¹ :=
    mul_nonneg (mul_nonneg hCm.le hCw.le) (inv_nonneg.mpr (add_nonneg hd.le hu.1))
  simp only [integrationLine, reciprocalShift, one_div, norm_mul]
  convert integral_mul_le_of_square (T := T) (K := M ^ u) (D := Cm * Cw * (d + u)⁻¹)
    (by linarith) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _) hD
    (hcont (1 + d - u)) (hcont (1 + d + u)) ?_ ?_ using 1
  · ring
  · exact (hMean _).trans ((mul_le_mul_of_nonneg_left hminus hCm.le).trans_eq (by ring))
  · exact (hMean _).trans ((mul_le_mul_of_nonneg_left hplus hCm.le).trans_eq (by ring))

theorem sharedUpper : LongIntegralSpec.sharedUpperStatement := by
  obtain ⟨Ca, Xa, hCa, _, hpoly⟩ := polynomialProduct
  obtain ⟨Cr, Xr, hCr, _, hcommon⟩ :=
    LocalUniformity.CommonIntegral.common_integral delta0 widthPositive widthLe
  obtain ⟨_, Y, _, hY, hsmooth⟩ := LocalUniformity.LongConvolution.smoothAbsolute
  obtain ⟨Xb, hscales⟩ := Filter.eventually_atTop.mp
    (large_scales (Y := Y) widthPositive (show (0 : ℝ) < 1 / 4 by norm_num))
  let C := 3 * Cr * Real.exp 1 * Ca
  refine ⟨C / Real.pi, max 2 (max Xa (max Xr Xb)), by dsimp [C]; positivity,
    le_max_left _ _, ?_⟩
  intro X w hX hw hw' f hf hm hf1
  dsimp only
  intro V hV
  have hlarge := (max_le_iff.mp hX).2
  have hXa := (max_le_iff.mp hlarge).1
  obtain ⟨hXr, hXb⟩ := max_le_iff.mp (max_le_iff.mp hlarge).2
  obtain ⟨_, hs⟩ := hscales X hXb
  obtain ⟨hyY, _, hx, _, _, _, _, hT, _, hd, _, hη, hη', _⟩ := hs w X hw hw' (Or.inl rfl)
  let y := splitPoint delta0 X w
  let η := shiftLimit y
  let T := truncationHeight X
  let c := integrationLine X
  let D := Icc (0 : ℝ) η ×ˢ Icc 0 η
  let g := fun p : (ℝ × ℝ) × ℝ => contourIntegrand f X y X p.1.1 p.1.2 p.2 * V p
  let s := fun p : (ℝ × ℝ) × ℝ => onLine (c + p.1.2) p.2
  let F := fun p => ‖EulerSpec.dirichletSeries f (s p) * V p / s p‖
  let M := fun p : ℝ × ℝ => heightMaximum T (fun t => F (p, t))
  let U := fun p : ℝ × ℝ => X ^ (-p.1) * reciprocalShift X p.2 * M p
  have hy : 1 ≤ y := (show (1 : ℝ) ≤ 2 by norm_num).trans (hY.trans hyY)
  have hXpos : 0 < X := zero_lt_one.trans hx
  have hab : -T ≤ T := by linarith
  have hratio := (hcommon X w hXr hw hw' f hf hm hf1 X (Or.inl rfl)).2.2.2.2.2
  have hc : 1 < c := by simpa [c, integrationLine, one_div] using add_lt_add_left hd 1
  have hSA : LSeriesSummable (smoothPart f y) ((c - 2 * η : ℝ) : ℂ) :=
    (hsmooth y hyY f hf _ (by rw [Complex.ofReal_re]; linarith)).1.of_norm
  have hRA := summable_rough f hf y (c : ℂ) (by rwa [Complex.ofReal_re])
  have hg : ContinuousOn g (D ×ˢ Icc (-T) T) :=
    (continuousOn_contour f X y X hSA hRA (by linarith)).mul hV
  have hsc : Continuous s := by unfold s onLine; fun_prop
  have hsr (p : (ℝ × ℝ) × ℝ) (hp : p ∈ D ×ˢ Icc (-T) T) : c ≤ (s p).re := by
    simpa only [s, onLine_re] using le_add_of_nonneg_right hp.1.2.1
  have hfA : LSeriesSummable f (c : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => hf n (Nat.pos_of_ne_zero hn))
      (by rwa [Complex.ofReal_re])
  have hF : ContinuousOn F (D ×ˢ Icc (-T) T) := by
    apply ContinuousOn.norm
    refine (((continuousOn_series f c hfA).comp hsc.continuousOn hsr).mul hV).div
      hsc.continuousOn (fun p hp => ?_)
    exact fun he => (ne_of_gt (zero_lt_one.trans (hc.trans_le (hsr p hp)))) (by simp [he])
  have hShift (u : ℝ) (hu : 0 ≤ u) : 0 < 1 / Real.log X + u :=
    add_pos_of_pos_of_nonneg (by simpa only [one_div] using hd) hu
  have hUc : ContinuousOn U D :=
    (((continuous_const.rpow continuous_fst.neg (fun _ => Or.inl hXpos.ne')).continuousOn).mul
      ((continuous_const.add continuous_snd).continuousOn.inv₀
        (fun p hp => (hShift p.2 hp.2.1).ne'))).mul
        (continuousOn_heightMaximum (by linarith) hF)
  have hB (p : ℝ × ℝ) (hp : p ∈ D) :
      ‖∫ t in -T..T, g (p, t)‖ ≤ (X * C) * U p := by
    let P := fun t => ‖roughPolynomial f X y (onLine (c - p.2) t) *
      roughPolynomial f X y (onLine (c + p.2) t)‖
    let R := 3 * Cr * (X * Real.exp 1) * X ^ (-p.1 - p.2)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hsection : MapsTo (fun t => (p, t)) (Icc (-T) T) (D ×ˢ Icc (-T) T) :=
      fun _ ht => ⟨hp, ht⟩
    have hsection_cont : Continuous (fun t : ℝ => (p, t)) :=
      continuous_const.prodMk continuous_id
    have hslice := hg.comp hsection_cont.continuousOn hsection
    have hFslice := hF.comp hsection_cont.continuousOn hsection
    have hmax (t : ℝ) (ht : t ∈ Icc (-T) T) : F (p, t) ≤ M p :=
      le_heightMaximum hFslice ht
    have hm0 : 0 ≤ M p := (norm_nonneg _).trans (hmax 0 (by constructor <;> linarith))
    have hPc : Continuous P := by
      dsimp [P]
      apply Continuous.norm
      apply Continuous.mul <;> exact (continuous_polynomial f X y).comp (by unfold onLine; fun_prop)
    have hpa := hpoly X w hXa hw hw' f hf hm hf1 p.2 hp.2
    have hpow : X ^ (-p.1 - p.2) * (X / y) ^ p.2 ≤ X ^ (-p.1) := by
      have hdiv : X / y ≤ X := div_le_self hXpos.le hy
      calc
        _ ≤ X ^ (-p.1 - p.2) * X ^ p.2 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv hp.2.1)
            (Real.rpow_nonneg hXpos.le _)
        _ = _ := by rw [← Real.rpow_add hXpos]; ring_nf
    calc
      _ ≤ ∫ t in -T..T, ‖g (p, t)‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in -T..T, (R * M p) * P t := by
        apply intervalIntegral.integral_mono_on hab
          (hslice.norm.intervalIntegrable_of_Icc hab)
          ((continuous_const.mul hPc).intervalIntegrable _ _)
        intro t ht
        obtain ⟨hn, hh⟩ := hratio p.1 p.2 t hp.1 hp.2
        refine (shared_integrand_bound hx hd ⟨hp.1.1, hp.1.2.trans hη'⟩
          ⟨hp.2.1, hp.2.2.trans hη'⟩ f hf hm (V (p, t)) hn hh).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmax t ht) hR) (norm_nonneg _)
      _ = (R * M p) * ∫ t in -T..T, P t := intervalIntegral.integral_const_mul _ _
      _ ≤ (R * M p) * (Ca * (X / y) ^ p.2 * reciprocalShift X p.2) :=
        mul_le_mul_of_nonneg_left hpa (mul_nonneg hR hm0)
      _ ≤ _ := by
        have hrec : 0 ≤ reciprocalShift X p.2 := inv_nonneg.mpr (hShift p.2 hp.2.1).le
        dsimp only [R, C, U]
        calc
          _ = (3 * Cr * X * Real.exp 1 * M p * Ca * reciprocalShift X p.2) *
              (X ^ (-p.1 - p.2) * (X / y) ^ p.2) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  have hgc := continuousOn_integral_prod hab hg
  have hI := (norm_integral₂_le hη.le hgc).trans
    (integral₂_mono hη.le hgc.norm (continuousOn_const.mul hUc) hB)
  change ‖∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T, g ((α, u), t)‖ ≤
    (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, (X * C) * U (α, u)) at hI
  simp_rw [intervalIntegral.integral_const_mul] at hI
  change ‖(∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T, g ((α, u), t)) /
    ((Real.pi : ℂ) * (X : ℂ))‖ ≤
      (C / Real.pi) * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, U (α, u))
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg hXpos.le, div_le_iff₀ (mul_pos Real.pi_pos hXpos)]
  exact hI.trans_eq (by field_simp)

end OrdinaryV89.LongIntegral
