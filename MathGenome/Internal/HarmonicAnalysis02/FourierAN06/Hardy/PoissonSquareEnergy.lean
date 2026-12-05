import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonCarlesonData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonSquareEnergy
import MathGenome.Internal.LinearPDE.P201.Elliptic.HalfSpaceLift

noncomputable section

open MeasureTheory hiding convolution
open Set Filter Metric
open scoped ENNReal Topology ContDiff FourierTransform

namespace FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Convolution (convolution)

abbrev poissonSpatialDerivativeKernel :=
  Specs.FourierAN06.Hardy.poissonSpatialDerivativeKernel

theorem poissonKernelMassAndFourier :
    Specs.FourierAN06.Hardy.poissonKernelMassAndFourierStatement := by
  intro d hd t ht
  obtain ⟨hi, hm, hp, _⟩ := (P201.Elliptic.HalfSpaceLift.kernelBasic hd).2 t ht
  exact ⟨hi, hm, hp, (P201.Elliptic.HalfSpaceLift.kernelSemigroup hd).2.2.1 t ht⟩

private abbrev kernelConstant := P201Specs.Elliptic.HalfSpaceLift.poissonConstant

private def radialPower {d : ℕ} (t p : ℝ) (z : Euclidean d) : ℝ :=
  (t ^ 2 + ‖z‖ ^ 2) ^ p

private def radius {d : ℕ} (t : ℝ) (z : Euclidean d) : ℝ :=
  Real.sqrt (t ^ 2 + ‖z‖ ^ 2)

private lemma radius_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Euclidean d) :
    0 < radius t z := Real.sqrt_pos.2 (by positivity)

private lemma radius_sq {d : ℕ} (t : ℝ) (z : Euclidean d) :
    radius t z ^ 2 = t ^ 2 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)

private lemma radius_ge {d : ℕ} (t : ℝ) (z : Euclidean d) :
    t ≤ radius t z ∧ ‖z‖ ≤ radius t z := by
  have hs := radius_sq t z
  have hr : 0 ≤ radius t z := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq_nonneg t, sq_nonneg ‖z‖]

private lemma radialPower_eq_radius {d : ℕ} (t p : ℝ) (z : Euclidean d) :
    radialPower t p z = radius t z ^ (2*p) := by
  have hq : 0 ≤ radius t z := Real.sqrt_nonneg _
  rw [radialPower, ← radius_sq, Real.rpow_mul hq, Real.rpow_two]

private lemma hasFDerivAt_radialPower {d : ℕ} {t : ℝ} (ht : 0 < t) (p : ℝ)
    (z : Euclidean d) :
    HasFDerivAt (radialPower t p) ((2*p*radialPower t (p-1) z) • innerSL ℝ z) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add (t^2)).rpow_const
    (p := p) (Or.inl (show t^2 + ‖z‖^2 ≠ 0 by positivity))
  simp only [two_nsmul, ← two_smul ℝ] at h
  change HasFDerivAt (radialPower t p)
    ((p * radialPower t (p-1) z) • (2 : ℝ) • innerSL ℝ z) z at h
  rw [smul_smul, show (p * radialPower t (p-1) z) * 2 =
    2 * p * radialPower t (p-1) z by ring] at h
  exact h

private lemma norm_fderiv_radialPower_le {d : ℕ} {t : ℝ} (ht : 0 < t) (p : ℝ)
    (z : Euclidean d) :
    ‖fderiv ℝ (radialPower t p) z‖ ≤ |2*p| * radius t z ^ (2*p-1) := by
  have hq := radius_pos ht z
  rw [(hasFDerivAt_radialPower ht p z).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    radialPower_eq_radius, abs_of_nonneg (Real.rpow_nonneg hq.le _), innerSL_apply_norm]
  calc
    _ ≤ (|2*p| * radius t z ^ (2*(p-1))) * radius t z :=
      mul_le_mul_of_nonneg_left (radius_ge t z).2 (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_one hq.ne']
      congr 2
      ring

private lemma heightDerivative_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Euclidean d) :
    poissonHeightDerivativeKernel d t z =
      kernelConstant d * t * radialPower t (-((d : ℝ)+1)/2) z -
      kernelConstant d * ((d : ℝ)+1) * t^3 * radialPower t (-((d : ℝ)+1)/2-1) z := by
  change t * deriv (fun s => P201.Elliptic.HalfSpaceLift.poissonKernel d s z) t = _
  rw [(P201.Elliptic.HalfSpaceLift.hasDerivAt_kernel_height d ht z).deriv]
  unfold P201.Elliptic.HalfSpaceLift.normalKernel radialPower
  rw [Real.rpow_sub_one (by positivity : t^2+‖z‖^2 ≠ 0)]
  dsimp only [kernelConstant, P201.Elliptic.HalfSpaceLift.poissonConstant]
  ring

private lemma radius_inv_pow_le {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Euclidean d) (n : ℕ) :
    radius t z ^ (-(n : ℝ)) ≤ (2 : ℝ)^n / (t + ‖z‖)^n := by
  have hq := radius_pos ht z
  have hz : 0 < t + ‖z‖ := by positivity
  have hbase : t + ‖z‖ ≤ 2 * radius t z := by
    have := radius_ge t z
    linarith [this.1, this.2]
  rw [Real.rpow_neg hq.le, Real.rpow_natCast]
  apply (le_div_iff₀ (by positivity : 0 < (t+‖z‖)^n)).mpr
  have hp := pow_le_pow_left₀ hz.le hbase n
  rw [mul_pow] at hp
  calc
    _ ≤ (radius t z ^ n)⁻¹ * (2^n * radius t z ^ n) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by field_simp

private lemma mul_radius_pow (q : ℝ) (hq : 0 < q) (n : ℕ) (p : ℝ) :
    q^n * q^p = q^((n : ℝ)+p) := by rw [Real.rpow_add hq, Real.rpow_natCast]

private lemma kernel_bound {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Euclidean d) :
    ‖poissonKernel d t z‖ ≤ kernelConstant d * 2^(d+1) * t / (t+‖z‖)^(d+1) := by
  have hc := (P201.Elliptic.HalfSpaceLift.constant_pos d).le
  have hq := radius_pos ht z
  change ‖kernelConstant d * t * radialPower t (-((d : ℝ)+1)/2) z‖ ≤ _
  rw [radialPower_eq_radius, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show 2 * (-((d : ℝ)+1)/2) = -((d+1 : ℕ) : ℝ) by push_cast; ring]
  calc
    _ ≤ kernelConstant d * t * (2^(d+1) / (t+‖z‖)^(d+1)) :=
      mul_le_mul_of_nonneg_left (radius_inv_pow_le ht z (d+1)) (by positivity)
    _ = _ := by ring

private lemma scaledSpatial_bound_radius {d : ℕ} {t : ℝ} (ht : 0 < t)
    (z : Euclidean d) :
    ‖t • fderiv ℝ (poissonKernel d t) z‖ ≤
      kernelConstant d * ((d : ℝ)+1) * t * radius t z ^ (-(d:ℝ)-1) := by
  let p := -((d : ℝ)+1)/2
  let q := radius t z
  have hq : 0 < q := radius_pos ht z
  have hq' : t ≤ q := (radius_ge t z).1
  have hc := (P201.Elliptic.HalfSpaceLift.constant_pos d).le
  have hn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hf := (hasFDerivAt_radialPower ht p z).const_mul (kernelConstant d * t)
  have he : poissonKernel d t = fun y => kernelConstant d * t * radialPower t p y := rfl
  have hd : fderiv ℝ (poissonKernel d t) z =
      (kernelConstant d * t) • fderiv ℝ (radialPower t p) z := by
    rw [he, hf.fderiv, (hasFDerivAt_radialPower ht p z).fderiv]
  rw [hd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht.le, abs_of_nonneg (mul_nonneg hc ht.le)]
  have hb := norm_fderiv_radialPower_le ht p z
  change _ ≤ kernelConstant d * ((d : ℝ)+1) * t * q ^ (-(d:ℝ)-1)
  change ‖fderiv ℝ (radialPower t p) z‖ ≤ |2*p| * q ^ (2*p-1) at hb
  rw [show 2*p = -((d : ℝ)+1) by dsimp [p]; ring, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)+1)] at hb
  calc
    _ ≤ t * (kernelConstant d * t * (((d : ℝ)+1) * q^(-((d:ℝ)+1)-1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) ht.le
    _ = kernelConstant d * ((d : ℝ)+1) * t * (t * q^(-((d:ℝ)+1)-1)) := by ring
    _ ≤ kernelConstant d * ((d : ℝ)+1) * t * (q * q^(-((d:ℝ)+1)-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' (by positivity)) (by positivity)
    _ = _ := by rw [mul_comm q, ← Real.rpow_add_one hq.ne']; congr 2; ring

private lemma scaledHeight_bound_radius {d : ℕ} {t : ℝ} (ht : 0 < t)
    (z : Euclidean d) :
    ‖poissonHeightDerivativeKernel d t z‖ ≤
      kernelConstant d * ((d : ℝ)+2) * t * radius t z ^ (-(d:ℝ)-1) := by
  let q := radius t z
  have hq : 0 < q := radius_pos ht z
  have hc := (P201.Elliptic.HalfSpaceLift.constant_pos d).le
  have hq' : t^2 ≤ q^2 := by rw [show q^2 = _ from radius_sq t z]; nlinarith [sq_nonneg ‖z‖]
  rw [heightDerivative_eq ht, radialPower_eq_radius, radialPower_eq_radius]
  have h1 : 2 * (-((d : ℝ)+1)/2) = -(d:ℝ)-1 := by ring
  have h2 : 2 * (-((d : ℝ)+1)/2-1) = -(d:ℝ)-3 := by ring
  rw [h1, h2]
  change ‖kernelConstant d * t * q^(-(d:ℝ)-1) -
    kernelConstant d * ((d:ℝ)+1) * t^3 * q^(-(d:ℝ)-3)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hmul : t^2 * q^(-(d:ℝ)-3) ≤ q^(-(d:ℝ)-1) := by
    calc
      _ ≤ q^2 * q^(-(d:ℝ)-3) := mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by rw [mul_radius_pow q hq]; congr 1; push_cast; ring
  calc
    _ = kernelConstant d * t * q^(-(d:ℝ)-1) +
        (kernelConstant d * ((d:ℝ)+1) * t) * (t^2 * q^(-(d:ℝ)-3)) := by ring
    _ ≤ kernelConstant d * t * q^(-(d:ℝ)-1) +
        (kernelConstant d * ((d:ℝ)+1) * t) * q^(-(d:ℝ)-1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmul (by positivity))
    _ = _ := by ring

private lemma spatialHeight_bound_radius {d : ℕ} {t : ℝ} (ht : 0 < t)
    (z : Euclidean d) :
    ‖fderiv ℝ (poissonHeightDerivativeKernel d t) z‖ ≤
      kernelConstant d * (((d:ℝ)+1) + ((d:ℝ)+1)*((d:ℝ)+3)) * t *
        radius t z ^ (-(d:ℝ)-2) := by
  let p := -((d:ℝ)+1)/2
  let q := radius t z
  have hq : 0 < q := radius_pos ht z
  have hc := (P201.Elliptic.HalfSpaceLift.constant_pos d).le
  have hq' : t^2 ≤ q^2 := by rw [show q^2 = _ from radius_sq t z]; nlinarith [sq_nonneg ‖z‖]
  let c := kernelConstant d
  have hc' : 0 ≤ c := hc
  have he : poissonHeightDerivativeKernel d t = fun y =>
      c * t * radialPower t p y - c * ((d:ℝ)+1) * t^3 * radialPower t (p-1) y :=
    funext (heightDerivative_eq ht)
  have hA := hasFDerivAt_radialPower ht p z
  have hB := hasFDerivAt_radialPower ht (p-1) z
  have hsub := (hA.const_mul (c*t)).sub (hB.const_mul (c*((d:ℝ)+1)*t^3))
  change HasFDerivAt (fun y : Euclidean d =>
    c*t*radialPower t p y - c*((d:ℝ)+1)*t^3*radialPower t (p-1) y) _ z at hsub
  rw [← he] at hsub
  rw [hsub.fderiv, ← hA.fderiv, ← hB.fderiv]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have h1 := norm_fderiv_radialPower_le ht p z
  have h2 := norm_fderiv_radialPower_le ht (p-1) z
  change _ ≤ |2*p| * q^(2*p-1) at h1
  change _ ≤ |2*(p-1)| * q^(2*(p-1)-1) at h2
  rw [show 2*p = -((d:ℝ)+1) by dsimp [p]; ring, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)+1),
    show -((d:ℝ)+1)-1 = -(d:ℝ)-2 by ring] at h1
  rw [show 2*(p-1) = -((d:ℝ)+3) by dsimp [p]; ring, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)+3),
    show -((d:ℝ)+3)-1 = -(d:ℝ)-4 by ring] at h2
  have hmul : t^2 * q^(-(d:ℝ)-4) ≤ q^(-(d:ℝ)-2) := by
    calc
      _ ≤ q^2 * q^(-(d:ℝ)-4) := mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by rw [mul_radius_pow q hq]; congr 1; push_cast; ring
  calc
    _ ≤ c*t * (((d:ℝ)+1) * q^(-(d:ℝ)-2)) +
        c*((d:ℝ)+1)*t^3 * (((d:ℝ)+3) * q^(-(d:ℝ)-4)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = c*t * (((d:ℝ)+1) * q^(-(d:ℝ)-2)) +
        (c*((d:ℝ)+1)*((d:ℝ)+3)*t) * (t^2 * q^(-(d:ℝ)-4)) := by ring
    _ ≤ c*t * (((d:ℝ)+1) * q^(-(d:ℝ)-2)) +
        (c*((d:ℝ)+1)*((d:ℝ)+3)*t) * q^(-(d:ℝ)-2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmul (by positivity))
    _ = _ := by change _ = c * _ * t * q^(-(d:ℝ)-2); ring

theorem poissonKernelGradientBounds :
    Specs.FourierAN06.Hardy.poissonKernelGradientBoundsStatement := by
  intro d _
  let c := kernelConstant d
  let C₁ := c * (2*(d:ℝ)+3) * 2^(d+1)
  let C₂ := c * (((d:ℝ)+1) + ((d:ℝ)+1)*((d:ℝ)+3)) * 2^(d+2)
  have hc : 0 ≤ c := (P201.Elliptic.HalfSpaceLift.constant_pos d).le
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁+C₂, by positivity, ?_⟩
  intro t ht z
  constructor
  · have hs := scaledSpatial_bound_radius ht z
    have hh := scaledHeight_bound_radius ht z
    have hsum : Real.sqrt (‖t • fderiv ℝ (poissonKernel d t) z‖^2 +
        ‖poissonHeightDerivativeKernel d t z‖^2) ≤
        ‖t • fderiv ℝ (poissonKernel d t) z‖ + ‖poissonHeightDerivativeKernel d t z‖ := by
      apply Real.sqrt_le_iff.mpr
      have hprod := mul_nonneg (norm_nonneg (t • fderiv ℝ (poissonKernel d t) z))
        (norm_nonneg (poissonHeightDerivativeKernel d t z))
      exact ⟨by positivity, by nlinarith⟩
    apply hsum.trans ((add_le_add hs hh).trans ?_)
    have h := radius_inv_pow_le ht z (d+1)
    rw [show (-((d+1:ℕ):ℝ)) = -(d:ℝ)-1 by push_cast; ring] at h
    calc
      _ = c * (2*(d:ℝ)+3) * t * radius t z ^ (-(d:ℝ)-1) := by dsimp [c]; ring
      _ ≤ c * (2*(d:ℝ)+3) * t * (2^(d+1)/(t+‖z‖)^(d+1)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = C₁*t/(t+‖z‖)^(d+1) := by dsimp [C₁]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) ht.le) (by positivity)
  · apply (spatialHeight_bound_radius ht z).trans
    have h := radius_inv_pow_le ht z (d+2)
    rw [show (-((d+2:ℕ):ℝ)) = -(d:ℝ)-2 by push_cast; ring] at h
    calc
      _ ≤ c * (((d:ℝ)+1) + ((d:ℝ)+1)*((d:ℝ)+3)) * t *
          (2^(d+2)/(t+‖z‖)^(d+2)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = C₂*t/(t+‖z‖)^(d+2) := by dsimp [C₂]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) ht.le) (by positivity)

private lemma weight_eq {d : ℕ} (y : Euclidean d) :
    poissonWeight y = ((1+‖y‖)^(d+1))⁻¹ := by
  change (1+‖y‖)^(-((d:ℝ)+1)) = _
  rw [Real.rpow_neg (by positivity), ← Nat.cast_add_one, Real.rpow_natCast]

private lemma weight_integrable (d : ℕ) :
    Integrable (poissonWeight : Euclidean d → ℝ) volume := by
  change Integrable (fun x : Euclidean d => (1+‖x‖)^(-((d:ℝ)+1))) volume
  apply integrable_one_add_norm
  rw [finrank_euclideanSpace_fin]
  linarith

private lemma inv_distance_pow_le_weight {d : ℕ} {a R t : ℝ}
    (ha : 0 < a) (ht : a ≤ t) (hR : 0 ≤ R) {x : Euclidean d} (hx : ‖x‖ ≤ R)
    (y : Euclidean d) :
    ((t+‖x-y‖)^(d+1))⁻¹ ≤ ((1+R)/a+1)^(d+1) * poissonWeight y := by
  let K := (1+R)/a+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht0 := ha.trans_le ht
  have h0 : ((1+R)/a) * a = 1+R := div_mul_cancel₀ _ ha.ne'
  have h1 : ((1+R)/a) * a ≤ ((1+R)/a) * t :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    simpa [norm_sub_rev y x] using (norm_sub_le x (x-y))
  have h3 : 1+‖y‖ ≤ K*(t+‖x-y‖) := by
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ (1+R)/a by positivity) (norm_nonneg (x-y))]
  have hp := pow_le_pow_left₀ (show 0 ≤ 1+‖y‖ by positivity) h3 (d+1)
  rw [mul_pow] at hp
  rw [weight_eq]
  change ((t+‖x-y‖)^(d+1))⁻¹ ≤ K^(d+1) * ((1+‖y‖)^(d+1))⁻¹
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul] using hp

theorem poissonKernelCompactDomination :
    Specs.FourierAN06.Hardy.poissonKernelCompactDominationStatement := by
  intro d hd a A R ha haA hR
  obtain ⟨C, hC, hgrad⟩ := poissonKernelGradientBounds hd
  let c := kernelConstant d * 2^(d+1)
  let K := (1+R)/a+1
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (P201.Elliptic.HalfSpaceLift.constant_pos d).le (by positivity)
  have hA := ha.trans_le haA
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(c*A+C)*K^(d+1), by positivity, ?_⟩
  intro t ht x hx y
  have ht0 := ha.trans_le ht.1
  let z := x-y
  have hdecay := inv_distance_pow_le_weight ha ht.1 hR hx y
  have hkp : ‖poissonKernel d t z‖ ≤ (c*A+C) * ((t+‖z‖)^(d+1))⁻¹ := by
    refine (kernel_bound ht0 z).trans ?_
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left ht.2 hc).trans (le_add_of_nonneg_right hC)
  have hg := (hgrad ht0 z).1
  have hs := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
    (sq_nonneg ‖poissonHeightDerivativeKernel d t z‖))).trans hg
  have hh := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left
    (sq_nonneg ‖t • fderiv ℝ (poissonKernel d t) z‖))).trans hg
  change ‖t • fderiv ℝ (poissonKernel d t) z‖ ≤ _ at hs
  change ‖t * deriv (fun s => poissonKernel d s z) t‖ ≤ _ at hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hs
  rw [norm_mul, Real.norm_eq_abs t, abs_of_pos ht0] at hh
  rw [div_eq_mul_inv, mul_right_comm C t, mul_comm _ t, mul_le_mul_iff_right₀ ht0] at hs hh
  have hcA : C ≤ c*A+C := le_add_of_nonneg_left (mul_nonneg hc hA.le)
  have hsz := hs.trans (mul_le_mul_of_nonneg_right hcA
    (show 0 ≤ ((t+‖z‖)^(d+1))⁻¹ by positivity))
  have hhz := hh.trans (mul_le_mul_of_nonneg_right hcA
    (show 0 ≤ ((t+‖z‖)^(d+1))⁻¹ by positivity))
  have hfinal := mul_le_mul_of_nonneg_left hdecay (show 0 ≤ c*A+C by positivity)
  rw [← mul_assoc] at hfinal
  exact ⟨hkp.trans hfinal, hsz.trans hfinal, hhz.trans hfinal⟩

private lemma kernel_contDiff {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ⊤ (poissonKernel d t) :=
  P201.Elliptic.HalfSpaceLift.kernel_spatial_contDiff ht

private lemma deriv_kernel_eq_normal {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Euclidean d) :
    deriv (fun s => poissonKernel d s z) t = P201.Elliptic.HalfSpaceLift.normalKernel d t z :=
  (P201.Elliptic.HalfSpaceLift.hasDerivAt_kernel_height d ht z).deriv

private lemma convolution_fixed {d : ℕ} (k : Euclidean d → ℝ) (b : Euclidean d → ℂ)
    (x : Euclidean d) :
    convolution k b x = ∫ y, k (x-y) • b y := by
  simpa only [Specs.AN06.Convolution.convolution, sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z => k z • b (x-z)) volume x).symm

private lemma convolution_integrable_fixed {d : ℕ}
    {k : Euclidean d → ℝ} {b : Euclidean d → ℂ} {x : Euclidean d}
    (h : Integrable (fun y => k (x-y) • b y) volume) :
    Integrable (fun z => k z • b (x-z)) volume := by
  apply (integrable_comp_sub_left (fun z => k z • b (x-z)) x).1
  simpa only [sub_sub_cancel] using h

theorem poissonExtensionDerivatives :
    Specs.FourierAN06.Hardy.poissonExtensionDerivativesStatement := by
  intro d hd b hb t ht x
  have hbmeas := hb.1.aestronglyMeasurable
  let a := t/2
  let A := 2*t
  let R := ‖x‖+1
  have ha : 0 < a := half_pos ht
  have haA : a ≤ A := by dsimp [a, A]; linarith
  have htmem : t ∈ Icc a A := by dsimp [a,A]; constructor <;> linarith
  have hxmem : ‖x‖ ≤ R := by dsimp [R]; linarith
  obtain ⟨C, hC, hB⟩ := poissonKernelCompactDomination hd ha haA
    (show 0 ≤ R from by dsimp [R]; positivity)
  let F (s : ℝ) (q y : Euclidean d) : ℂ := poissonKernel d s (q-y) • b y
  let Fs (q y : Euclidean d) : Euclidean d →L[ℝ] ℂ :=
    (fderiv ℝ (poissonKernel d t) (q-y)).smulRight (b y)
  let Ft (s : ℝ) (y : Euclidean d) : ℂ :=
    deriv (fun u => poissonKernel d u (x-y)) s • b y
  let bound (y : Euclidean d) : ℝ := C * (‖b y‖ * poissonWeight y)
  have hbound : Integrable bound volume := hb.2.const_mul C
  have hmeas (s : ℝ) (hs : 0 < s) (q : Euclidean d) : AEStronglyMeasurable (F s q) volume :=
    ((kernel_contDiff hs).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hbmeas
  have hFint : Integrable (F t x) volume := by
    apply hbound.mono' (hmeas t ht x) (Eventually.of_forall fun y => ?_)
    change ‖poissonKernel d t (x-y) • b y‖ ≤ bound y
    rw [norm_smul]
    calc
      _ ≤ (C * poissonWeight y) * ‖b y‖ :=
        mul_le_mul_of_nonneg_right (hB htmem hxmem y).1 (norm_nonneg _)
      _ = _ := by dsimp [bound]; ring
  have hFsmeas : AEStronglyMeasurable (Fs x) volume :=
    (ContinuousLinearMap.smulRightL ℝ (Euclidean d) ℂ).continuous₂.comp_aestronglyMeasurable₂
      (((kernel_contDiff ht).continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable hbmeas
  have hFsbound (q : Euclidean d) (hq : ‖q‖ ≤ R) (y : Euclidean d) :
      ‖Fs q y‖ ≤ bound y := by
    change ‖(fderiv ℝ (poissonKernel d t) (q-y)).smulRight (b y)‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc
      _ ≤ (C * poissonWeight y) * ‖b y‖ :=
        mul_le_mul_of_nonneg_right (hB htmem hq y).2.1 (norm_nonneg _)
      _ = _ := by dsimp [bound]; ring
  have hFsint : Integrable (Fs x) volume :=
    hbound.mono' hFsmeas (Eventually.of_forall (hFsbound x hxmem))
  have hqnear : {q : Euclidean d | ‖q‖ ≤ R} ∈ 𝓝 x := by
    apply mem_of_superset (ball_mem_nhds x zero_lt_one)
    intro q hq
    have hnorm : ‖q-x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hq
    have := norm_sub_le (q-x) (-x)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    dsimp [R]
    linarith
  have hsp := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (F := F t) (F' := Fs) (bound := bound) hqnear
    (Eventually.of_forall (hmeas t ht)) hFint hFsmeas
    (Eventually.of_forall fun y q hq => hFsbound q hq y) hbound
    (Eventually.of_forall fun y q _ => by
      have hK := ((kernel_contDiff ht).differentiable (by simp) (q-y)).hasFDerivAt
      have hQ : HasFDerivAt (fun q : Euclidean d => q-y) (ContinuousLinearMap.id ℝ _) q :=
        (hasFDerivAt_id q).sub_const y
      have hD := hK.comp q hQ
      rw [ContinuousLinearMap.comp_id] at hD
      exact hD.smul_const (b y))
  have hFtrep : ∀ {s}, 0 < s → Ft s =
      fun y => P201.Elliptic.HalfSpaceLift.normalKernel d s (x-y) • b y := by
    intro s hs
    funext y
    change deriv (fun u => poissonKernel d u (x-y)) s • b y = _
    rw [deriv_kernel_eq_normal hs]
  have hFtmeas : AEStronglyMeasurable (Ft t) volume := by
    rw [hFtrep ht]
    exact ((P201.Elliptic.HalfSpaceLift.normalKernel_continuous d ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hbmeas
  have htnear : Ioo a A ∈ 𝓝 t :=
    Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [A]; linarith)
  obtain ⟨hFtint, hth⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s => F s x) (F' := Ft) (bound := bound) htnear
    (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs => hmeas s hs x) hFint hFtmeas
    (Eventually.of_forall fun y s hs => by
      change ‖deriv (fun u => poissonKernel d u (x-y)) s • b y‖ ≤ bound y
      rw [norm_smul]
      calc
        _ ≤ (C * poissonWeight y) * ‖b y‖ :=
          mul_le_mul_of_nonneg_right (hB ⟨hs.1.le, hs.2.le⟩ hxmem y).2.2 (norm_nonneg _)
        _ = _ := by dsimp [bound]; ring)
    hbound (Eventually.of_forall fun y s hs => by
      rw [hFtrep (ha.trans hs.1)]
      exact (P201.Elliptic.HalfSpaceLift.hasDerivAt_kernel_height d
        (ha.trans hs.1) (x-y)).smul_const (b y))
  have hsp' : HasFDerivAt (poissonExtension b t) (∫ y, Fs x y) x := by
    have he : poissonExtension b t = fun q => ∫ y, F t q y :=
      funext (convolution_fixed (poissonKernel d t) b)
    rw [he]
    exact hsp
  have hth' : HasDerivAt (fun s => poissonExtension b s x) (∫ y, Ft t y) t := by
    have he : (fun s => poissonExtension b s x) = fun s => ∫ y, F s x y :=
      funext fun s => convolution_fixed (poissonKernel d s) b x
    rw [he]
    exact hth
  change Integrable (fun z => poissonKernel d t z • b (x-z)) volume ∧
    DifferentiableAt ℝ (poissonExtension b t) x ∧ _
  refine ⟨convolution_integrable_fixed hFint, hsp'.differentiableAt, ?_, ?_,
    hth'.differentiableAt, ?_⟩
  · intro i
    let e := P201Specs.coordinate d i
    have hi : Integrable (fun y => Fs x y e) volume :=
      (ContinuousLinearMap.apply ℝ ℂ e).integrable_comp hFsint
    refine ⟨convolution_integrable_fixed ?_, ?_⟩
    · change Integrable (fun y =>
        (t * fderiv ℝ (poissonKernel d t) (x-y) e) • b y) volume
      rw [show (fun y => (t * fderiv ℝ (poissonKernel d t) (x-y) e) • b y) =
        t • (fun y => Fs x y e) from funext fun y => by simp [Fs, mul_smul]]
      exact hi.smul t
    · change t • fderiv ℝ (poissonExtension b t) x e =
        convolution (poissonSpatialDerivativeKernel d i t) b x
      rw [hsp'.fderiv, ContinuousLinearMap.integral_apply hFsint, convolution_fixed,
        ← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change t • (fderiv ℝ (poissonKernel d t) (x-y) e • b y) =
          (t * fderiv ℝ (poissonKernel d t) (x-y) e) • b y
        rw [mul_smul]
  · apply convolution_integrable_fixed
    change Integrable (fun y => (t * deriv (fun s => poissonKernel d s (x-y)) t) • b y) volume
    rw [show (fun y => (t * deriv (fun s => poissonKernel d s (x-y)) t) • b y) =
      t • Ft t from funext fun y => by simp [Ft, mul_smul]]
    exact hFtint.smul t
  · change t • deriv (fun s => poissonExtension b s x) t =
      convolution (poissonHeightDerivativeKernel d t) b x
    rw [hth'.deriv, convolution_fixed, ← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change t • (deriv (fun s => poissonKernel d s (x-y)) t • b y) =
        (t * deriv (fun s => poissonKernel d s (x-y)) t) • b y
      rw [mul_smul]

private lemma kernel_fderiv_integrable {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    Integrable (fderiv ℝ (poissonKernel d t)) volume := by
  obtain ⟨C, hC, hbound⟩ := poissonKernelCompactDomination hd ht le_rfl (R := 0) le_rfl
  refine ((weight_integrable d).const_mul C).mono'
    ((kernel_contDiff ht).continuous_fderiv (by simp)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have h := (hbound (x := 0) ⟨le_rfl, le_rfl⟩ (by simp) (-z)).2.1
  simpa only [zero_sub, neg_neg, weight_eq, norm_neg] using h

private lemma fourier_real_scale {d : ℕ} (k : Euclidean d → ℝ) (t : ℝ) (ξ : Euclidean d) :
    P201Specs.fourierIntegral (fun z => ((t * k z : ℝ) : ℂ)) ξ =
      (t : ℂ) * P201Specs.fourierIntegral (fun z => (k z : ℂ)) ξ := by
  unfold P201Specs.fourierIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Complex.ofReal_mul]
  ring

theorem poissonDerivativeMultipliers :
    Specs.FourierAN06.Hardy.poissonDerivativeMultipliersStatement := by
  intro d hd t ht
  obtain ⟨hk, _, _, hkF⟩ := poissonKernelMassAndFourier hd ht
  let k : Euclidean d → ℂ := fun z => (poissonKernel d t z : ℂ)
  have hkd : ContDiff ℝ 1 k := Complex.ofRealCLM.contDiff.comp ((kernel_contDiff ht).of_le (by simp))
  have hdf := kernel_fderiv_integrable hd ht
  have hder (z : Euclidean d) :
      fderiv ℝ k z = Complex.ofRealCLM.comp (fderiv ℝ (poissonKernel d t) z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z ((kernel_contDiff ht).differentiable
      (by simp) z).hasFDerivAt).fderiv
  have hdk : Integrable (fderiv ℝ k) volume := by
    refine hdf.mono (hkd.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [hder]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    change ‖(fderiv ℝ (poissonKernel d t) z y : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (fderiv ℝ (poissonKernel d t) z).le_opNorm y
  have hkF' (ξ : Euclidean d) : 𝓕 k ξ = (Real.exp (-2 * Real.pi * t * ‖ξ‖) : ℂ) :=
    (P201.fourierNormalization k ξ).symm.trans (hkF ξ)
  constructor
  · intro i
    let e := P201Specs.coordinate d i
    have hdi : Integrable (fun z => fderiv ℝ (poissonKernel d t) z e) volume :=
      (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp hdf
    refine ⟨hdi.const_mul t, ?_⟩
    intro ξ
    have hbase : 𝓕 (fun z => (fderiv ℝ (poissonKernel d t) z e : ℂ)) ξ =
        (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ) * 𝓕 k ξ := by
      rw [← show (fun z => fderiv ℝ k z e) =
          (fun z => (fderiv ℝ (poissonKernel d t) z e : ℂ)) from funext fun z => by
          rw [hder]; rfl,
        ← Real.fourier_continuousLinearMap_apply hdk, Real.fourier_fderiv hk.ofReal
          (hkd.differentiable one_ne_zero) hdk, VectorFourier.fourierSMulRight_apply]
      change -(2 * (Real.pi : ℂ) * Complex.I) •
        (-(innerSL ℝ ξ (P201Specs.coordinate d i)) • 𝓕 k ξ) = _
      rw [P201.Elliptic.HalfSpaceLift.inner_coordinate]
      simp only [smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    change P201Specs.fourierIntegral
      (fun z => ((t * fderiv ℝ (poissonKernel d t) z e : ℝ) : ℂ)) ξ = _
    rw [fourier_real_scale, P201.fourierNormalization, hbase, hkF']
    push_cast
    ring
  · let N := P201.Elliptic.HalfSpaceLift.normalKernel d t
    have he : poissonHeightDerivativeKernel d t = fun z => t * N z := by
      funext z
      change t * deriv (fun s => poissonKernel d s z) t = _
      rw [deriv_kernel_eq_normal ht]
    change Integrable (poissonHeightDerivativeKernel d t) volume ∧ _
    refine ⟨he ▸ (P201.Elliptic.HalfSpaceLift.normalKernel_integrable d ht).const_mul t, ?_⟩
    intro ξ
    change P201Specs.fourierIntegral (fun z => (poissonHeightDerivativeKernel d t z : ℂ)) ξ = _
    rw [show (fun z : Euclidean d => (poissonHeightDerivativeKernel d t z : ℂ)) =
      (fun z => ((t*N z : ℝ) : ℂ)) from congrArg (fun f : Euclidean d → ℝ =>
        fun z => (f z : ℂ)) he, fourier_real_scale]
    have hN : P201Specs.fourierIntegral (fun z => (N z : ℂ)) ξ =
        ((-2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * (Real.exp (-2*Real.pi*t*‖ξ‖) : ℂ) :=
      P201.Elliptic.HalfSpaceLift.normalKernel_fourier ht ξ
    rw [hN]
    push_cast
    ring

private lemma lp_weighted {d : ℕ} {v : Euclidean d → ℂ} (hv : MemLp v 2 volume) :
    PoissonWeightedIntegrable v := by
  refine ⟨hv.locallyIntegrable (by norm_num), ?_⟩
  have hw := weight_integrable d
  have hw2 : MemLp (poissonWeight : Euclidean d → ℝ) 2 volume := by
    apply (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).2
    apply hw.mono' (hw.aestronglyMeasurable.pow 2)
    filter_upwards [] with y
    have h0 : 0 ≤ poissonWeight y := by rw [weight_eq]; positivity
    have h1 : poissonWeight y ≤ 1 := by
      rw [weight_eq, inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (by linarith [norm_nonneg y] : 1 ≤ 1+‖y‖)
    change ‖poissonWeight y ^ 2‖ ≤ poissonWeight y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  exact hv.norm.integrable_mul hw2

private def squareProfile (a t : ℝ) : ℝ :=
  (a*t)^2 * Real.exp (-(2*a*t))

private lemma squareProfile_nonneg (a t : ℝ) : 0 ≤ squareProfile a t := by
  unfold squareProfile
  positivity

private lemma squareProfile_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ t, ENNReal.ofReal (squareProfile a t) ∂poissonScaleMeasure) ≤ ENNReal.ofReal (1/4) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [squareProfile]
  let g : ℝ → ℝ := fun t => t ^ ((2 : ℝ)-1) * Real.exp (-(2*a*t))
  have hgi : IntegrableOn g (Ioi 0) := by
    simpa only [g, Real.rpow_one, neg_mul, show (2 : ℝ)-1 = 1 by norm_num] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2*a)
        (by norm_num) (by norm_num) (by positivity))
  have hΓ : Real.Gamma 2 = 1 := by simp
  have hg : (∫ t in Ioi 0, g t) = (1/(2*a))^2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2*a)
      (by norm_num) (by positivity)
    rw [hΓ, mul_one, Real.rpow_two] at h
    exact h
  have hmeas : Measurable (fun t => ENNReal.ofReal (squareProfile a t)) := by
    unfold squareProfile
    fun_prop
  change (∫⁻ t, ENNReal.ofReal (squareProfile a t)
    ∂((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal t⁻¹)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas]
  have he : (∫⁻ t in Ioi 0, ENNReal.ofReal t⁻¹ * ENNReal.ofReal (squareProfile a t)) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (a^2 * g t) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    change ENNReal.ofReal t⁻¹ * ENNReal.ofReal (squareProfile a t) = _
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht0.le)]
    congr 1
    dsimp [g, squareProfile]
    rw [show (2 : ℝ)-1 = 1 by norm_num, Real.rpow_one]
    field_simp
  change (∫⁻ t in Ioi 0, ENNReal.ofReal t⁻¹ * ENNReal.ofReal (squareProfile a t)) ≤ _
  rw [he, ← ofReal_integral_eq_lintegral_ofReal (hgi.const_mul (a^2))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => show 0 ≤ a^2 * g t by
      have : 0 < t := ht
      dsimp [g]
      positivity)]
  rw [integral_const_mul, hg]
  apply ENNReal.ofReal_le_ofReal
  have h : a^2 * (1/(2*a))^2 = 1/4 := by field_simp; norm_num
  exact h.le

private lemma norm_sq_mul_exp (a t : ℝ) :
    (a*t * Real.exp (-(a*t)))^2 = squareProfile a t := by
  rw [squareProfile, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private def spatialSymbol {d : ℕ} (i : Fin d) (t : ℝ) (ξ : Euclidean d) : ℂ :=
  ((2 * Real.pi * t * ξ i : ℝ) : ℂ) * Complex.I *
    (Real.exp (-2 * Real.pi * t * ‖ξ‖) : ℂ)

private def heightSymbol {d : ℕ} (t : ℝ) (ξ : Euclidean d) : ℂ :=
  ((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * (Real.exp (-2 * Real.pi * t * ‖ξ‖) : ℂ)

private lemma spatial_symbol_sq_le {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 < t)
    (ξ : Euclidean d) :
    ‖spatialSymbol i t ξ‖ ^ 2 ≤ squareProfile (2 * Real.pi * ‖ξ‖) t := by
  have hξ : |ξ i| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
  have h : ‖spatialSymbol i t ξ‖ ≤
      2 * Real.pi * ‖ξ‖ * t * Real.exp (-(2 * Real.pi * ‖ξ‖ * t)) := by
    unfold spatialSymbol
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * t),
      show -2 * Real.pi * t * ‖ξ‖ = -(2 * Real.pi * ‖ξ‖ * t) by ring,
      show 2 * Real.pi * ‖ξ‖ * t = 2 * Real.pi * t * ‖ξ‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ (by positivity))
      (Real.exp_pos _).le
  rw [← norm_sq_mul_exp]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private lemma height_symbol_sq_le {d : ℕ} {t : ℝ} (ht : 0 < t) (ξ : Euclidean d) :
    ‖heightSymbol t ξ‖ ^ 2 ≤ squareProfile (2 * Real.pi * ‖ξ‖) t := by
  rw [← norm_sq_mul_exp]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold heightSymbol
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    show -2 * Real.pi * t * ‖ξ‖ = -(2 * Real.pi * ‖ξ‖ * t) by ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖ * t)]

open P102.Specs.U3.Riesz (F2)

private lemma lintegral_norm_sq_eq {d : ℕ} {v : Euclidean d → ℂ} (hv : MemLp v 2 volume) :
    (∫⁻ x, ENNReal.ofReal (‖v x‖^2) ∂volume) = (eLpNorm v 2 volume)^2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hv.aestronglyMeasurable
  push_cast at h
  simp only [ENNReal.rpow_two] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h.symm

private lemma lintegral_plancherel {d : ℕ} {v : Euclidean d → ℂ} (hv : MemLp v 2 volume) :
    (∫⁻ x, ENNReal.ofReal (‖v x‖^2) ∂volume) =
      ∫⁻ ξ, ENNReal.ofReal (‖F2 d (hv.toLp v) ξ‖^2) ∂volume := by
  rw [lintegral_norm_sq_eq hv, lintegral_norm_sq_eq (Lp.memLp _)]
  congr 1
  rw [← Lp.enorm_def, (F2 d).enorm_map, Lp.enorm_def, eLpNorm_congr_ae hv.coeFn_toLp]

private lemma convolution_energy_bound {d : ℕ} {k : Euclidean d → ℝ}
    {v : Euclidean d → ℂ} (hv : MemLp v 2 volume) (hk : Integrable k)
    {m : Euclidean d → ℂ} (hm : ∀ ξ, P201Specs.fourierIntegral (fun z => (k z : ℂ)) ξ = m ξ)
    {p : Euclidean d → ℝ} (hp : ∀ ξ, ‖m ξ‖^2 ≤ p ξ) :
    MemLp (convolution k v) 2 volume ∧
    (∫⁻ x, ENNReal.ofReal (‖convolution k v x‖^2) ∂volume) ≤
      ∫⁻ ξ, ENNReal.ofReal (p ξ) * ENNReal.ofReal (‖F2 d (hv.toLp v) ξ‖^2) ∂volume := by
  have he : (fun x => ∫ z, (k z : ℂ) * v (x-z)) = convolution k v := by
    funext x
    apply integral_congr_ae
    exact Eventually.of_forall fun z => Complex.real_smul.symm
  obtain ⟨hc, hcf⟩ := P201.Elliptic.HalfSpaceLift.convolution_L2_fourier_general
    (fun z => (k z : ℂ)) v m hk.ofReal hv
    (funext fun ξ => (P201.fourierNormalization _ ξ).symm.trans (hm ξ))
  revert hc
  rw [he]
  intro hc hcf
  refine ⟨hc, ?_⟩
  rw [lintegral_plancherel hc]
  apply lintegral_mono_ae
  filter_upwards [hcf] with ξ hξ
  rw [hξ, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hp ξ)) _

private lemma ae_scale_pos : ∀ᵐ t ∂poissonScaleMeasure, 0 < t := by
  change ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal t⁻¹), t ∈ Ioi 0
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private lemma gradient_sq_eq_convolutions {d : ℕ} (hd : 1 ≤ d)
    {v : Euclidean d → ℂ} (hv : PoissonWeightedIntegrable v) {t : ℝ} (ht : 0 < t)
    (x : Euclidean d) :
    ENNReal.ofReal (poissonGradientSq v t x) =
      (∑ i : Fin d, ENNReal.ofReal (‖convolution (poissonSpatialDerivativeKernel d i t) v x‖^2)) +
        ENNReal.ofReal (‖convolution (poissonHeightDerivativeKernel d t) v x‖^2) := by
  obtain ⟨_, _, hsp, _, _, hhgt⟩ := poissonExtensionDerivatives hd hv ht x
  change ENNReal.ofReal ((∑ i : Fin d, ‖t • fderiv ℝ (poissonExtension v t) x
    (P201Specs.coordinate d i)‖^2) + ‖t • deriv (fun s => poissonExtension v s x) t‖^2) = _
  have hh : t • deriv (fun s => poissonExtension v s x) t =
      convolution (poissonHeightDerivativeKernel d t) v x := hhgt
  have hs (i : Fin d) : t • fderiv ℝ (poissonExtension v t) x (P201Specs.coordinate d i) =
      convolution (poissonSpatialDerivativeKernel d i t) v x := (hsp i).2
  simp only [hs, hh, ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

private lemma square_energy_slice {d : ℕ} (hd : 1 ≤ d)
    {v : Euclidean d → ℂ} (hv : MemLp v 2 volume) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (poissonGradientSq v t x) ∂volume) ≤
      ((d:ℝ≥0∞)+1) * (∫⁻ ξ, ENNReal.ofReal (squareProfile (2*Real.pi*‖ξ‖) t) *
        ENNReal.ofReal (‖F2 d (hv.toLp v) ξ‖^2) ∂volume) := by
  let V := F2 d (hv.toLp v)
  let w (ξ : Euclidean d) : ℝ≥0∞ := ENNReal.ofReal (‖V ξ‖^2)
  let p (t : ℝ) (ξ : Euclidean d) : ℝ≥0∞ :=
    ENNReal.ofReal (squareProfile (2*Real.pi*‖ξ‖) t)
  change _ ≤ ((d:ℝ≥0∞)+1) * ∫⁻ ξ, p t ξ * w ξ ∂volume
  obtain ⟨hs, hh, hhF⟩ := poissonDerivativeMultipliers hd ht
  let S (i : Fin d) := convolution (poissonSpatialDerivativeKernel d i t) v
  let D := convolution (poissonHeightDerivativeKernel d t) v
  have hs' (i : Fin d) := convolution_energy_bound hv (hs i).1 (m := spatialSymbol i t)
    (hs i).2 (spatial_symbol_sq_le i ht)
  have hh' := convolution_energy_bound hv hh (m := heightSymbol t) hhF (height_symbol_sq_le ht)
  have hSmeas (i : Fin d) : AEMeasurable (fun x => ENNReal.ofReal (‖S i x‖^2)) volume :=
    ((hs' i).1.aemeasurable.norm.pow_const 2).ennreal_ofReal
  have hDmeas : AEMeasurable (fun x => ENNReal.ofReal (‖D x‖^2)) volume :=
    (hh'.1.aemeasurable.norm.pow_const 2).ennreal_ofReal
  calc
    _ = (∑ i : Fin d, ∫⁻ x, ENNReal.ofReal (‖S i x‖^2) ∂volume) +
        ∫⁻ x, ENNReal.ofReal (‖D x‖^2) ∂volume := by
      simp only [gradient_sq_eq_convolutions hd (lp_weighted hv) ht]
      rw [lintegral_add_right' _ hDmeas,
        lintegral_finsetSum' _ (fun i _ => hSmeas i)]
    _ ≤ (∑ _i : Fin d, ∫⁻ ξ, p t ξ * w ξ ∂volume) +
        ∫⁻ ξ, p t ξ * w ξ ∂volume := by
      exact add_le_add (Finset.sum_le_sum fun i _ => (hs' i).2) hh'.2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_mul, one_mul]

private def frequencyProfile {d : ℕ} (t : ℝ) (ξ : Euclidean d) : ℝ≥0∞ :=
  ENNReal.ofReal (squareProfile (2*Real.pi*‖ξ‖) t)

private lemma measurable_frequencyProfile (d : ℕ) :
    Measurable (Function.uncurry (@frequencyProfile d)) := by
  unfold frequencyProfile Function.uncurry squareProfile
  fun_prop

private lemma measurable_frequencyIntegral {d : ℕ} {w : Euclidean d → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun t => ∫⁻ ξ, frequencyProfile t ξ * w ξ ∂volume) := by
  have hm : Measurable (Function.uncurry fun t ξ => frequencyProfile t ξ * w ξ) :=
    (measurable_frequencyProfile d).mul (hw.comp measurable_snd)
  exact hm.lintegral_prod_right

private lemma integrate_frequencyProfile {d : ℕ} {w : Euclidean d → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ t, ∫⁻ ξ, frequencyProfile t ξ * w ξ ∂volume ∂poissonScaleMeasure) ≤
      ∫⁻ ξ, w ξ ∂volume := by
  have hm : Measurable (Function.uncurry fun t ξ => frequencyProfile t ξ * w ξ) :=
    (measurable_frequencyProfile d).mul (hw.comp measurable_snd)
  have hswap := lintegral_lintegral_swap (μ := poissonScaleMeasure)
    (ν := (volume : Measure (Euclidean d))) (f := fun t ξ => frequencyProfile t ξ * w ξ)
    hm.aemeasurable
  refine hswap.le.trans (lintegral_mono ?_)
  intro ξ
  have hh : (∫⁻ t, frequencyProfile t ξ ∂poissonScaleMeasure) ≤ ENNReal.ofReal (1/4) :=
    squareProfile_integral (a := 2*Real.pi*‖ξ‖) (by positivity)
  have hmeas : Measurable (fun t : ℝ => frequencyProfile t ξ) := by
    unfold frequencyProfile squareProfile
    fun_prop
  have he := lintegral_mul_const (μ := poissonScaleMeasure) (w ξ) hmeas
  change (∫⁻ t, frequencyProfile t ξ * w ξ ∂poissonScaleMeasure) ≤ w ξ
  rw [he]
  have hquarter : ENNReal.ofReal (1/4) ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  exact (mul_le_mul_left (hh.trans hquarter) (w ξ)).trans_eq (one_mul _)

theorem poissonSquareEnergy : Specs.FourierAN06.Hardy.poissonSquareEnergyStatement := by
  intro d hd
  refine ⟨(d:ℝ)+1, by positivity, ?_⟩
  intro v hv
  let V := F2 d (hv.toLp v)
  let w (ξ : Euclidean d) : ℝ≥0∞ := ENNReal.ofReal (‖V ξ‖^2)
  have hw : Measurable w :=
    ((Lp.stronglyMeasurable V).measurable.norm.pow_const 2).ennreal_ofReal
  have hV : (∫⁻ ξ, w ξ ∂volume) = (eLpNorm v 2 volume)^2 :=
    (lintegral_plancherel hv).symm.trans (lintegral_norm_sq_eq hv)
  change (∫⁻ t, ∫⁻ x, ENNReal.ofReal (poissonGradientSq v t x) ∂volume
    ∂poissonScaleMeasure) ≤ _
  calc
    _ ≤ ∫⁻ t, ((d:ℝ≥0∞)+1) *
        (∫⁻ ξ, frequencyProfile t ξ * w ξ ∂volume) ∂poissonScaleMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_scale_pos] with t ht
      exact square_energy_slice hd hv ht
    _ = ((d:ℝ≥0∞)+1) * (∫⁻ t, ∫⁻ ξ, frequencyProfile t ξ * w ξ ∂volume ∂poissonScaleMeasure) :=
      lintegral_const_mul _ (measurable_frequencyIntegral hw)
    _ ≤ ((d:ℝ≥0∞)+1) * (∫⁻ ξ, w ξ ∂volume) :=
      mul_le_mul_right (integrate_frequencyProfile hw) _
    _ = _ := by
      rw [hV, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]

end FourierAN06.Hardy
