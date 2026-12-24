import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDensityError
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPeriodizedGreen
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.LIntegral

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CDensityError
open private latticeSq lattice_im_abs_le latticeSq_pos halfPlaneGreenTerm_toReal
  halfPlaneGreenTerm_summable diskGreen_tsum from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPeriodizedGreen

abbrev greenDensityError : greenDensityError_type :=
  Specs.YeChenExp.CDensityError.greenDensityError

private abbrev stripGreen (u t θ : ℝ) : ℝ :=
  Specs.YeChenExp.Green.planeGreen Specs.YeChenExp.Base.unitDisk
    (Complex.exp (-(u : ℂ))) (Complex.exp (-(⟨t, θ⟩ : ℂ)))

private abbrev liftGreen (u t θ : ℝ) (j : ℤ) : ℝ :=
  (halfPlaneGreenTerm u t θ j).toReal

private theorem liftGreen_le {u t θ : ℝ} {j : ℤ} (hu : 0 < u) (ht : 0 < t)
    (hd : 0 < latticeSq (t-u) θ j) :
    liftGreen u t θ j ≤ 2 * u * t / latticeSq (t-u) θ j := by
  rw [liftGreen, halfPlaneGreenTerm_toReal hu ht hd]
  have h := Real.log_le_sub_one_of_pos (x := 1 + 4*u*t/latticeSq (t-u) θ j)
    (by positivity)
  linarith [show 4*u*t/latticeSq (t-u) θ j = 2*(2*u*t/latticeSq (t-u) θ j) by ring]

private def liftTailWeight (j : ℤ) : ℝ := (2 / Real.pi ^ 2) * (1 / (j : ℝ) ^ 2)

private theorem liftTailWeight_summable : Summable liftTailWeight :=
  (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left _

private def liftTailConstant : ℝ := ∑' j : ℤ, liftTailWeight j

private theorem liftTailConstant_nonneg : 0 ≤ liftTailConstant :=
  tsum_nonneg fun j => by unfold liftTailWeight; positivity

/-- Bound the noncentral lifts by a fixed summable lattice weight times `u*t`. -/
private theorem stripGreen_bounds {u t θ : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hl : -Real.pi < θ) (hr : θ ≤ Real.pi) (hoff : t ≠ u ∨ θ ≠ 0) :
    liftGreen u t θ 0 ≤ stripGreen u t θ ∧
      stripGreen u t θ - liftGreen u t θ 0 ≤ liftTailConstant * u * t := by
  let f := liftGreen u t θ
  have hf : Summable f := halfPlaneGreenTerm_summable hu ht hl hr
  have hsum : ∑' j, f j = stripGreen u t θ := diskGreen_tsum hu ht hl hr hoff
  have hfirst : ∀ j, f j ≤ stripGreen u t θ := fun j =>
    hsum ▸ hf.le_tsum j (fun _ _ => ENNReal.toReal_nonneg)
  refine ⟨hfirst 0, ?_⟩
  let single : ℤ → ℝ := fun j => if j = 0 then f 0 else 0
  have hs : HasSum single (f 0) := hasSum_ite_eq 0 (f 0)
  have hdom (j : ℤ) : f j ≤ single j + (u*t)*liftTailWeight j := by
    by_cases hj : j = 0
    · subst j
      simp [single, liftTailWeight]
    · simp only [single, ite_eq_right hj, zero_add]
      have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      have hsquared := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi * |(j : ℝ)|)
        (lattice_im_abs_le hl hr hj) 2
      rw [mul_pow, sq_abs, sq_abs] at hsquared
      have hden := hsquared.trans (le_add_of_nonneg_left (sq_nonneg (t-u)))
      calc
        _ ≤ 2*u*t / latticeSq (t-u) θ j :=
          liftGreen_le hu ht (latticeSq_pos hl hr (hoff.imp_left sub_ne_zero.mpr) j)
        _ ≤ 2*u*t / (Real.pi^2 * (j : ℝ)^2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = _ := by unfold liftTailWeight; ring
  have h := hf.tsum_le_tsum hdom (hs.summable.add (liftTailWeight_summable.mul_left (u*t)))
  rw [hsum, hs.summable.tsum_add (liftTailWeight_summable.mul_left (u*t)), hs.tsum_eq,
    tsum_mul_left] at h
  unfold liftTailConstant
  linarith [show u*t*(∑' j, liftTailWeight j) = (∑' j, liftTailWeight j)*u*t by ring]

private theorem stripGreen_power_bounds {p u t θ : ℝ} (hp : 1 < p) (hu : 0 < u) (ht : 0 < t)
    (hl : -Real.pi < θ) (hr : θ ≤ Real.pi) :
    (liftGreen u t θ 0)^p ≤ ∑' j, (liftGreen u t θ j)^p := by
  let f := liftGreen u t θ
  have hf : Summable f := halfPlaneGreenTerm_summable hu ht hl hr
  have hn (j : ℤ) : 0 ≤ f j := ENNReal.toReal_nonneg
  let g := ∑' j, f j
  have hg (j : ℤ) : f j ≤ g := hf.le_tsum j (fun i _ => hn i)
  have hdom (j : ℤ) : (f j)^p ≤ f j * g^(p-1) := by
    have heq := Real.rpow_add_of_nonneg (hn j) (show (0:ℝ) ≤ 1 by norm_num)
      (show 0 ≤ p-1 by linarith)
    rw [Real.rpow_one, show 1+(p-1) = p by ring] at heq
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn j) (hg j) (by linarith)) (hn j)
  have hs : Summable fun j => (f j)^p :=
    .of_nonneg_of_le (fun j => Real.rpow_nonneg (hn j) _) hdom (hf.mul_right _)
  exact hs.le_tsum 0 (fun j _ => Real.rpow_nonneg (hn j) _)

private theorem rpow_sub_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    b^p - a^p ≤ p * b^(p-1) * (b-a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (Real.continuous_rpow_const (by linarith)).continuousOn
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hp.le)).differentiableAt.differentiableWithinAt)
    ?_ a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab
  intro x hx
  rw [interior_Icc] at hx
  rw [(Real.hasDerivAt_rpow_const (Or.inr hp.le) (x := x)).deriv]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (ha.trans hx.1.le) hx.2.le (by linarith)) (by linarith)

private def centralSq (u t θ : ℝ) : ℝ := (t-u)^2 + θ^2

private theorem centralSq_pos {u t θ : ℝ} (h : t ≠ u ∨ θ ≠ 0) :
    0 < centralSq u t θ := by
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

private theorem central_le {u t θ : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hoff : t ≠ u ∨ θ ≠ 0) :
    liftGreen u t θ 0 ≤ 2*u*t / centralSq u t θ := by
  have h : latticeSq (t-u) θ 0 = centralSq u t θ := by simp [latticeSq, centralSq]
  simpa only [h] using liftGreen_le hu ht (h ▸ centralSq_pos hoff : 0 < latticeSq (t-u) θ 0)

private def nearGreenConstant : ℝ := 2 + (4 + Real.pi^2)*liftTailConstant

private theorem nearGreenConstant_pos : 0 < nearGreenConstant := by
  have := liftTailConstant_nonneg
  unfold nearGreenConstant
  positivity

private theorem stripGreen_near_bound {u t θ : ℝ} (hu : 0 < u) (hu' : u < 1)
    (ht : 0 < t) (ht' : t ≤ 2) (hl : -Real.pi < θ) (hr : θ ≤ Real.pi)
    (hoff : t ≠ u ∨ θ ≠ 0) :
    stripGreen u t θ ≤ nearGreenConstant*u*t / centralSq u t θ := by
  have hd := centralSq_pos hoff
  have hd' : centralSq u t θ ≤ 4 + Real.pi^2 := by
    unfold centralSq
    have h₁ := pow_le_pow_left₀ (abs_nonneg (t-u)) (abs_le.mpr ⟨by linarith, by linarith⟩ : |t-u| ≤ 2) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg θ) (abs_le.mpr ⟨hl.le, hr⟩) 2
    simp only [sq_abs] at h₁ h₂
    linarith
  have h := (stripGreen_bounds hu ht hl hr hoff).2
  have h₀ := central_le hu ht hoff
  have hle := mul_le_mul_of_nonneg_left hd'
    (show 0 ≤ liftTailConstant*u*t from mul_nonneg (mul_nonneg liftTailConstant_nonneg hu.le) ht.le)
  apply (le_div_iff₀ hd).mpr
  have hh := mul_le_mul_of_nonneg_right (show stripGreen u t θ ≤
      2*u*t / centralSq u t θ + liftTailConstant*u*t by linarith) hd.le
  rw [add_mul, div_mul_cancel₀ _ hd.ne'] at hh
  unfold nearGreenConstant
  linarith [show (2 + (4+Real.pi^2)*liftTailConstant)*u*t =
    2*u*t + (liftTailConstant*u*t)*(4+Real.pi^2) by ring]

private def nearErrorConstant (p : ℝ) : ℝ := p * liftTailConstant * nearGreenConstant^(p-1)

private theorem nearErrorConstant_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ nearErrorConstant p :=
  mul_nonneg (mul_nonneg (by linarith) liftTailConstant_nonneg) (Real.rpow_nonneg nearGreenConstant_pos.le _)

private theorem density_near {p u t θ : ℝ} (hp : 1 < p) (hu : 0 < u) (hu' : u < 1)
    (ht : 0 < t) (ht' : t ≤ 2) (hl : -Real.pi < θ) (hr : θ ≤ Real.pi)
    (hoff : t ≠ u ∨ θ ≠ 0) :
    greenDensityError p u (t, θ) ≤ ENNReal.ofReal
      (nearErrorConstant p * u^p * t^(p-2) * centralSq u t θ ^ (1-p)) := by
  let g := stripGreen u t θ
  let g₀ := liftGreen u t θ 0
  let D := centralSq u t θ
  have hd : 0 < D := centralSq_pos hoff
  have ⟨h₀, htail⟩ := stripGreen_bounds hu ht hl hr hoff
  have hg₀ : 0 ≤ g₀ := ENNReal.toReal_nonneg
  have hg : 0 ≤ g := hg₀.trans h₀
  have hsinh := Real.self_le_sinh_iff.mpr ht.le
  have hpow := stripGreen_power_bounds hp hu ht hl hr
  change ENNReal.ofReal (g^p / Real.sinh t^2 - (∑' j, (liftGreen u t θ j)^p)/t^2) ≤ _
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (g^p - g₀^p)/t^2 := by
      rw [sub_div]
      exact sub_le_sub
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hg _) (sq_pos_of_pos ht)
          (pow_le_pow_left₀ ht.le hsinh 2))
        (div_le_div_of_nonneg_right hpow (sq_nonneg t))
    _ ≤ (p*g^(p-1)*(liftTailConstant*u*t))/t^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      exact (rpow_sub_le hp hg₀ h₀).trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ ≤ (p*(nearGreenConstant*u*t/D)^(p-1)*(liftTailConstant*u*t))/t^2 := by
      gcongr
      · exact mul_nonneg (mul_nonneg liftTailConstant_nonneg hu.le) ht.le
      · exact stripGreen_near_bound hu hu' ht ht' hl hr hoff
    _ = _ := by
      have hK := nearGreenConstant_pos
      have hu' : u^(p-1)*u = u^p := by
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu]
        congr 1
        ring
      have ht' : t^(p-1) = t^(p-2)*t := by
        conv_rhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]
        congr 1
        ring
      rw [Real.div_rpow (by positivity) hd.le, Real.mul_rpow (by positivity) ht.le,
        Real.mul_rpow hK.le hu.le, show 1-p = -(p-1) by ring, Real.rpow_neg hd.le, ht']
      unfold nearErrorConstant
      rw [← hu']
      field_simp


private theorem sinh_quadratic {t : ℝ} (ht : 0 ≤ t) : t^2 / 2 ≤ Real.sinh t := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ t/2 by positivity)
  have h₁ := h.trans (Real.sinh_lt_cosh (x := t/2)).le
  have hm := mul_le_mul h h₁ (show 0 ≤ t/2 by positivity) ((show 0 ≤ t/2 by positivity).trans h)
  rw [show t = 2*(t/2) by ring, Real.sinh_two_mul]
  linarith

/-- A polynomial majorant suffices at large height. The comparison
`sinh t ≥ t^2 / 2` makes the resulting density bounded by an inverse square. -/
private theorem density_tail {p u t θ : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hu : 0 < u) (hu' : u < 1) (ht : 2 < t) (hl : -Real.pi < θ) (hr : θ ≤ Real.pi) :
    greenDensityError p u (t, θ) ≤
      ENNReal.ofReal (4 * (2 + liftTailConstant)^p * u^p * t^(-2 : ℝ)) := by
  have ht₀ : 0 < t := by linarith
  have hoff : t ≠ u ∨ θ ≠ 0 := Or.inl (by linarith)
  let g := stripGreen u t θ
  have ⟨h₀, htail⟩ := stripGreen_bounds hu ht₀ hl hr hoff
  have hg : 0 ≤ g := ENNReal.toReal_nonneg.trans h₀
  have hD : 1 ≤ centralSq u t θ := by
    unfold centralSq
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ t-u by linarith) 2
    nlinarith [sq_nonneg θ]
  have h₁ := (central_le hu ht₀ hoff).trans
    (div_le_self (show 0 ≤ 2*u*t by positivity) hD)
  have hg' : g ≤ (2 + liftTailConstant) * u * t := by linarith [show
    (2 + liftTailConstant)*u*t = 2*u*t + liftTailConstant*u*t by ring]
  have hC := liftTailConstant_nonneg
  have hsinh := sinh_quadratic ht₀.le
  have hpow : t^p ≤ t^2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t by linarith) hp'.le).trans_eq
      (Real.rpow_natCast t 2)
  change ENNReal.ofReal (g^p/Real.sinh t^2 - (∑' j, (liftGreen u t θ j)^p)/t^2) ≤ _
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ g^p/Real.sinh t^2 := sub_le_self _ (div_nonneg
      (tsum_nonneg fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _) (sq_nonneg _))
    _ ≤ ((2 + liftTailConstant)*u*t)^p / (t^2/2)^2 :=
      div_le_div₀ (by positivity) (Real.rpow_le_rpow hg hg' (by linarith))
        (by positivity) (pow_le_pow_left₀ (by positivity) hsinh 2)
    _ ≤ ((2+liftTailConstant)^p*u^p*t^2)/(t^2/2)^2 := by
      rw [Real.mul_rpow (by positivity) ht₀.le, Real.mul_rpow (by positivity) hu.le]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg ht₀.le,
        show t^(2:ℝ) = t^2 from Real.rpow_natCast t 2]
      field_simp
      ring

private theorem lintegral_rpow_Ioc_zero {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    (∫⁻ x in Ioc 0 b, ENNReal.ofReal (x^q)) = ENNReal.ofReal (b^(q+1)/(q+1)) := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) hq).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) b)] (fun x => x^q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl hq),
    Real.zero_rpow (by linarith : q+1 ≠ 0), sub_zero]

/-- Translate an interval of length `b` to the origin, where the decreasing power
has its largest integral among such intervals in the positive half-line. -/
private theorem lintegral_shifted_rpow_le {q a b : ℝ} (hq : -1 < q) (hq' : q ≤ 0)
    (ha : 0 ≤ a) (hb : 0 < b) :
    (∫⁻ x in Ioc a (a+b), ENNReal.ofReal (x^q)) ≤ ENNReal.ofReal (b^(q+1)/(q+1)) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x^q)
  have hf : Measurable f := by unfold f; fun_prop
  have hpre : (fun x : ℝ => a+x) ⁻¹' Ioc a (a+b) = Ioc 0 b := by
    ext x
    simp
  calc
    _ = ∫⁻ x in Ioc 0 b, f (a+x) := by
      rw [← hpre]
      exact ((measurePreserving_add_left volume a).setLIntegral_comp_preimage measurableSet_Ioc hf).symm
    _ ≤ ∫⁻ x in Ioc 0 b, f x := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx.1 (by linarith) hq')
    _ = _ := lintegral_rpow_Ioc_zero hq hb

private theorem lintegral_rectangle {q : ℝ} {A B : Set ℝ} {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x in A ×ˢ B, ENNReal.ofReal (c*x.1^q) ∂volume) =
      ENNReal.ofReal c * (∫⁻ t in A, ENNReal.ofReal (t^q)) * volume B := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x^q)
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ x in A ×ˢ B, ENNReal.ofReal (c*x.1^q) ∂(volume.prod volume)) = _
  simp_rw [ENNReal.ofReal_mul hc]
  rw [← Measure.prod_restrict]
  have h := lintegral_prod_mul (μ := volume.restrict A) (ν := volume.restrict B)
    (f := fun t => ENNReal.ofReal c * f t) (g := fun _ => (1 : ℝ≥0∞))
    (measurable_const.mul hf).aemeasurable measurable_const.aemeasurable
  simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  rw [h, lintegral_const_mul _ hf]

private def nearStrip (u : ℝ) : Set (ℝ × ℝ) :=
  (Ioc 0 2 ×ˢ Ioc (-Real.pi) Real.pi) \ {(u,0)}

private def stripRadius (u : ℝ) (x : ℝ × ℝ) : ℝ := max |x.1-u| |x.2|

private def stripShell (u s : ℝ) : Set (ℝ × ℝ) :=
  nearStrip u ∩ {x | s/2 ≤ stripRadius u x ∧ stripRadius u x < s}

private theorem measurableSet_stripShell (u s : ℝ) : MeasurableSet (stripShell u s) := by
  have hr : Continuous (stripRadius u) := by unfold stripRadius; fun_prop
  exact ((measurableSet_Ioc.prod measurableSet_Ioc).diff (measurableSet_singleton _)).inter
    ((measurableSet_le measurable_const hr.measurable).inter
      (measurableSet_lt hr.measurable measurable_const))

private def shellConstant (p : ℝ) : ℝ :=
  nearErrorConstant p * (1/2 : ℝ)^(2*(1-p)) * 2^p / (p-1)

private theorem shellConstant_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ shellConstant p := by
  unfold shellConstant
  have := nearErrorConstant_nonneg hp
  positivity

/-- A shell lies in a rectangle with both side lengths at most `2*s`. The
negative power of the squared distance is bounded using the inner radius. -/
private theorem density_shell_integral {p u s : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hu : 0 < u) (hu' : u < 1) (hs : 0 < s) :
    (∫⁻ x in stripShell u s, greenDensityError p u x ∂volume) ≤
      ENNReal.ofReal (shellConstant p * u^p * s^(2-p)) := by
  let a := max 0 (u-s)
  let C := nearErrorConstant p * u^p * ((s/2)^2)^(1-p)
  have hC : 0 ≤ C := by
    have := nearErrorConstant_nonneg hp
    unfold C
    positivity
  have hsub : stripShell u s ⊆ Ioc a (a+2*s) ×ˢ Icc (-s) s := by
    intro x hx
    have hrad := hx.2.2
    unfold stripRadius at hrad
    have ⟨h₁,h₂⟩ := max_lt_iff.mp hrad
    have ha := le_max_right 0 (u-s)
    have h₁' := abs_lt.mp h₁
    have h₂' := abs_lt.mp h₂
    exact ⟨⟨max_lt hx.1.1.1.1 (by linarith), by dsimp [a]; linarith⟩, h₂'.1.le, h₂'.2.le⟩
  calc
    _ ≤ ∫⁻ x in stripShell u s, ENNReal.ofReal (C*x.1^(p-2)) ∂volume := by
      apply setLIntegral_mono' (measurableSet_stripShell u s)
      rintro ⟨t,θ⟩ hx
      have hnear := hx.1
      have hr := hx.2.1
      have hoff : t ≠ u ∨ θ ≠ 0 := by
        by_contra! h
        exact hnear.2 (by simp [h.1, h.2])
      refine (density_near hp hu hu' hnear.1.1.1 hnear.1.1.2 hnear.1.2.1 hnear.1.2.2 hoff).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hd : (s/2)^2 ≤ centralSq u t θ := by
        change s/2 ≤ max |t-u| |θ| at hr
        rcases le_max_iff.mp hr with h|h
        · have hsq := pow_le_pow_left₀ (show 0 ≤ s/2 by positivity) h 2
          unfold centralSq
          rw [sq_abs] at hsq
          nlinarith [sq_nonneg θ]
        · have hsq := pow_le_pow_left₀ (show 0 ≤ s/2 by positivity) h 2
          unfold centralSq
          rw [sq_abs] at hsq
          nlinarith [sq_nonneg (t-u)]
      calc
        _ ≤ nearErrorConstant p * u^p * t^(p-2) * ((s/2)^2)^(1-p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hd (by linarith))
            (mul_nonneg (mul_nonneg (nearErrorConstant_nonneg hp) (Real.rpow_nonneg hu.le _))
              (Real.rpow_nonneg hnear.1.1.1.le _))
        _ = _ := by dsimp [C]; ring
    _ ≤ ∫⁻ x in Ioc a (a+2*s) ×ˢ Icc (-s) s, ENNReal.ofReal (C*x.1^(p-2)) ∂volume :=
      lintegral_mono_set hsub
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((2*s)^(p-2+1)/(p-2+1)) * ENNReal.ofReal (s-(-s)) := by
      rw [lintegral_rectangle hC, Real.volume_Icc]
      gcongr
      exact lintegral_shifted_rpow_le (by linarith) (by linarith) (le_max_left _ _) (by positivity)
    _ = _ := by
      have hq : 0 < p-1 := by linarith
      have hq' : 0 < p-2+1 := by linarith
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hs' : s/2 = (1/2)*s := by ring
      have hrad : ((s/2)^2)^(1-p) = (1/2 : ℝ)^(2*(1-p)) * s^(2*(1-p)) := by
        rw [← Real.rpow_natCast_mul (by positivity) 2, Nat.cast_ofNat, hs',
          Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hs.le]
      have hcombine : (2*s)^(p-2+1) * (s-(-s)) = 2^p*s^p := by
        rw [show s-(-s) = (2*s)^(1:ℝ) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add (by positivity),
          show p-2+1+1 = p by ring, Real.mul_rpow (by norm_num) hs.le]
      have hfinal : s^(2*(1-p))*s^p = s^(2-p) := by
        rw [← Real.rpow_add hs, show 2*(1-p)+p = 2-p by ring]
      change (nearErrorConstant p * u^p * ((s/2)^2)^(1-p)) *
        ((2*s)^(p-2+1)/(p-2+1)) * (s-(-s)) = _
      calc
        _ = (nearErrorConstant p * u^p * ((s/2)^2)^(1-p)) *
            ((2*s)^(p-2+1) * (s-(-s))) / (p-2+1) := by ring
        _ = (nearErrorConstant p * (1/2 : ℝ)^(2*(1-p)) * 2^p / (p-1)) *
            u^p * (s^(2*(1-p))*s^p) := by
          rw [hcombine, hrad, show p-2+1 = p-1 by ring]
          ring
        _ = _ := by rw [hfinal]; rfl

private def dyadicRadius (n : ℕ) : ℝ := (2 + Real.pi) * (1/2 : ℝ)^n

private theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := by
  unfold dyadicRadius
  positivity

private theorem dyadicRadius_succ (n : ℕ) : dyadicRadius (n+1) = dyadicRadius n / 2 := by
  unfold dyadicRadius
  rw [pow_succ]
  ring

private theorem nearStrip_subset_shells {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    nearStrip u ⊆ ⋃ n : ℕ, stripShell u (dyadicRadius n) := by
  intro x hx
  let r := stripRadius u x
  have hr : 0 < r := by
    by_contra! h
    have h₁ := (le_max_left |x.1-u| |x.2|).trans h
    have h₂ := (le_max_right |x.1-u| |x.2|).trans h
    have ht := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _)))
    have hθ := abs_eq_zero.mp (le_antisymm h₂ (abs_nonneg _))
    exact hx.2 (Set.mem_singleton_iff.mpr (Prod.ext ht hθ))
  have hr' : r < dyadicRadius 0 := by
    have ht := hx.1.1
    have hθ := hx.1.2
    change 0 < x.1 ∧ x.1 ≤ 2 at ht
    change -Real.pi < x.2 ∧ x.2 ≤ Real.pi at hθ
    simp only [r, stripRadius, dyadicRadius, pow_zero, mul_one, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith [Real.pi_pos, ht.1, ht.2, hθ.1, hθ.2]
  have hlim : Tendsto dyadicRadius atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (2 + Real.pi) * (1/2 : ℝ)^n) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (2 + Real.pi)
  have hex : ∃ n : ℕ, dyadicRadius (n+1) ≤ r := by
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
    exact ⟨n, by rw [dyadicRadius_succ]; linarith [dyadicRadius_pos n]⟩
  classical
  let n := Nat.find hex
  refine mem_iUnion.mpr ⟨n, hx, ?_, ?_⟩
  · rw [← dyadicRadius_succ]
    exact Nat.find_spec hex
  · change r < dyadicRadius n
    by_cases hn : n = 0
    · simpa [hn] using hr'
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hk]
      exact lt_of_not_ge (Nat.find_min hex (show k < n by rw [hk]; omega))

private def nearIntegralConstant (p : ℝ) : ℝ :=
  shellConstant p * (2+Real.pi)^(2-p) * (1-(1/2 : ℝ)^(2-p))⁻¹

private theorem nearIntegralConstant_nonneg {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    0 ≤ nearIntegralConstant p := by
  have := shellConstant_nonneg hp
  have h := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (show 0 < 2-p by linarith)
  unfold nearIntegralConstant
  exact mul_nonneg (mul_nonneg ‹0 ≤ shellConstant p› (by positivity))
    (inv_nonneg.mpr (sub_nonneg.mpr h.le))

private theorem density_near_integral {p u : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hu : 0 < u) (hu' : u < 1) :
    (∫⁻ x in nearStrip u, greenDensityError p u x ∂volume) ≤
      ENNReal.ofReal (nearIntegralConstant p * u^p) := by
  let q := (1/2 : ℝ)^(2-p)
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hq₁ : q < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hm : ∀ n : ℕ, dyadicRadius n ^ (2-p) = (2+Real.pi)^(2-p)*q^n := by
    intro n
    unfold dyadicRadius q
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n : ℝ) (2-p), Real.rpow_mul_natCast (by norm_num)]
  have hC := shellConstant_nonneg hp
  calc
    _ ≤ ∫⁻ x in ⋃ n : ℕ, stripShell u (dyadicRadius n), greenDensityError p u x ∂volume :=
      lintegral_mono_set (nearStrip_subset_shells hu hu')
    _ ≤ ∑' n : ℕ, ∫⁻ x in stripShell u (dyadicRadius n), greenDensityError p u x ∂volume :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (shellConstant p * u^p * dyadicRadius n ^ (2-p)) :=
      ENNReal.tsum_le_tsum fun n => density_shell_integral hp hp' hu hu' (dyadicRadius_pos n)
    _ = _ := by
      let c := shellConstant p * u^p * (2+Real.pi)^(2-p)
      have hseq (n : ℕ) : shellConstant p * u^p * dyadicRadius n ^ (2-p) = c*q^n := by
        rw [hm, ← mul_assoc]
      simp_rw [hseq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left c), tsum_mul_left,
        tsum_geometric_of_lt_one hq₀ hq₁]
      congr 1
      unfold c q nearIntegralConstant
      ring

private def tailIntegralConstant (p : ℝ) : ℝ := 4*(2 + liftTailConstant)^p*Real.pi

private theorem tailIntegralConstant_pos (p : ℝ) : 0 < tailIntegralConstant p := by
  have := liftTailConstant_nonneg
  unfold tailIntegralConstant
  positivity

private theorem lintegral_inverse_square_tail :
    (∫⁻ t in Ioi (2:ℝ), ENNReal.ofReal (t^(-2:ℝ))) = ENNReal.ofReal (1/2) := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ) < 2)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (2:ℝ))] (fun t => t^(-2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (show 0 ≤ t by exact le_trans (by norm_num) ht.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ) < 2)]
  norm_num [Real.rpow_neg_one]

private theorem density_tail_integral {p u : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hu : 0 < u) (hu' : u < 1) :
    (∫⁻ x in Ioi (2:ℝ) ×ˢ Ioc (-Real.pi) Real.pi, greenDensityError p u x ∂volume) ≤
      ENNReal.ofReal (tailIntegralConstant p * u^p) := by
  let c := 4 * (2 + liftTailConstant)^p * u^p
  have hK := liftTailConstant_nonneg
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∫⁻ x in Ioi (2:ℝ) ×ˢ Ioc (-Real.pi) Real.pi,
        ENNReal.ofReal (c*x.1^(-2:ℝ)) ∂volume := by
      apply setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioc)
      rintro ⟨t,θ⟩ hx
      exact density_tail hp hp' hu hu' hx.1 hx.2.1 hx.2.2
    _ = _ := by
      rw [lintegral_rectangle hc, lintegral_inverse_square_tail, Real.volume_Ioc,
        ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold c tailIntegralConstant
      ring

theorem greenDensityError_integral : greenDensityError_integral_type := by
  intro p hp hp'
  have hN := nearIntegralConstant_nonneg hp hp'
  have hT := tailIntegralConstant_pos p
  refine ⟨nearIntegralConstant p + tailIntegralConstant p, by positivity, ?_⟩
  intro u hu hu'
  let T := Ioi (2:ℝ) ×ˢ Ioc (-Real.pi) Real.pi
  let pole : Set (ℝ × ℝ) := {(u,0)}
  have hs : Ioi (0:ℝ) ×ˢ Ioc (-Real.pi) Real.pi ⊆ (nearStrip u ∪ T) ∪ pole := by
    intro x hx
    by_cases h : x ∈ pole
    · exact Or.inr h
    · apply Or.inl
      by_cases ht : x.1 ≤ 2
      · exact Or.inl ⟨⟨⟨hx.1,ht⟩,hx.2⟩,h⟩
      · exact Or.inr ⟨lt_of_not_ge ht,hx.2⟩
  have hpole : (volume : Measure (ℝ × ℝ)).restrict pole = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton _)
  change (∫⁻ x in Ioi (0:ℝ) ×ˢ Ioc (-Real.pi) Real.pi, greenDensityError p u x ∂volume) ≤ _
  calc
    _ ≤ ∫⁻ x in (nearStrip u ∪ T) ∪ pole, greenDensityError p u x ∂volume := lintegral_mono_set hs
    _ ≤ (∫⁻ x in nearStrip u ∪ T, greenDensityError p u x ∂volume) +
        ∫⁻ x in pole, greenDensityError p u x ∂volume := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in nearStrip u, greenDensityError p u x ∂volume) +
        ∫⁻ x in T, greenDensityError p u x ∂volume := by
      rw [hpole, lintegral_zero_measure, add_zero]
      exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (nearIntegralConstant p*u^p) +
        ENNReal.ofReal (tailIntegralConstant p*u^p) :=
      add_le_add (density_near_integral hp hp' hu hu') (density_tail_integral hp hp' hu hu')
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end YeChenExp
