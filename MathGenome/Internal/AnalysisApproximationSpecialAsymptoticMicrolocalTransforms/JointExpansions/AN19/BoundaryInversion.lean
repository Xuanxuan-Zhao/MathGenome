import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BoundaryInversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BoundaryJets
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open MeasureTheory Complex Filter
open scoped ContDiff
namespace JointExpansions.AN19.BoundaryInversion
open Flat Transmission BoundaryJets

private def ft (μ : Measure ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  ∫ s, exp (-I * s * t) * f s ∂μ

private lemma ft_deriv (μ : Measure ℝ) {f g : ℝ → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ s : ℝ, g s = -I * s * f s) (t : ℝ) :
    HasDerivAt (ft μ f) (ft μ g t) t := by
  let F := fun (v : ℝ → ℂ) (x s : ℝ) => exp (-I * s * x) * v s
  have hn (v x s) : ‖F v x s‖ = ‖v s‖ := by
    simp [F, norm_exp, neg_mul]
  have hi {v : ℝ → ℂ} (hv : Integrable v μ) (x : ℝ) : Integrable (F v x) μ := by
    refine hv.norm.mono' (Continuous.aestronglyMeasurable (f := fun s : ℝ =>
      exp (-I * s * x)) (by fun_prop) |>.mul hv.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun s => (hn v x s).le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F f) (F' := F g) (s := Set.univ) (x₀ := t) univ_mem
    (Eventually.of_forall fun x => (hi hf x).aestronglyMeasurable) (hi hf t)
    (hi hg t).aestronglyMeasurable ?_ hg.norm ?_).2
  · exact Eventually.of_forall fun s x _ => (hn g x s).le
  · filter_upwards [] with s x _
    have h := ((hasDerivAt_id' x).ofReal_comp.const_mul (-I * (s : ℂ))).cexp
    convert h.mul_const (f s) using 1
    simp only [F, he, ofReal_one, mul_one]
    ring

theorem polynomial : Expected.polynomial := by
  intro j φ
  let f := fun (k : ℕ) (s : ℝ) => (-I * s)^k * φ s
  have hi (k : ℕ) : Integrable (f k) := by
    refine (φ.integrable_pow_mul volume k).mono' (by unfold f; fun_prop) ?_
    filter_upwards [] with s
    simp [f, norm_pow]
  have hd (k : ℕ) : iteratedDeriv k (ft volume φ) = ft volume (f k) := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun t => (ft_deriv volume (hi k) (hi (k+1))
        (fun s => by simp [f, pow_succ', mul_assoc]) t).deriv
  change (-1 : ℂ)^j * iteratedDeriv j (ft volume φ) 0 = _
  rw [hd, ft, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [f, ofReal_zero, mul_zero, exp_zero, one_mul, ← mul_assoc, ← mul_pow]
  simp

lemma profile_integrable (j : ℕ) : IntegrableOn (profile j) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (j : ℝ) + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  unfold IntegrableOn at *
  unfold profile
  apply Integrable.div_const
  refine h.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  simp [norm_exp, norm_pow, abs_of_pos hx', mul_comm]

lemma pole_ne (t : ℝ) : 1 + I * t ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

theorem pole : Expected.pole := by
  intro j
  refine ⟨profile_integrable j, ?_⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  suffices h : ∀ τ : ℝ, ft μ (profile j) τ = ((1 + I * τ) ^ (j+1))⁻¹ by
    intro τ
    rw [← h τ]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [mul_right_comm (-I)]
  induction j with
  | zero =>
    intro τ
    have h := integral_exp_mul_complex_Ioi (a := -(1 + I * τ)) (by simp) 0
    unfold ft μ
    refine Eq.trans ?_ (h.trans ?_)
    · apply integral_congr_ae
      filter_upwards [] with x
      simp [profile, ← exp_add]
      ring_nf
    · rw [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, one_div, pow_one]
  | succ j ih =>
    intro τ
    let c : ℂ := -I * (↑(j+1 : ℕ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by exact_mod_cast Nat.succ_ne_zero j)
    have he (s : ℝ) : c * profile (j+1) s = -I * s * profile j s := by
      have hj : (↑(j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      simp only [c, profile, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
    have hd := ft_deriv μ (f := profile j) (g := fun s => c * profile (j+1) s)
      (profile_integrable j) ((profile_integrable (j+1)).integrable.const_mul c) he τ
    rw [show ft μ (fun s => c * profile (j+1) s) τ = c * ft μ (profile (j+1)) τ by
          unfold ft
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [] with x
          ring, funext ih] at hd
    have hz : HasDerivAt (fun x : ℝ => 1 + I * x) I τ := by
      simpa using (((hasDerivAt_id' τ).ofReal_comp.const_mul I).const_add 1)
    have hp := (hz.pow (j+1)).inv (pow_ne_zero _ (pole_ne τ))
    apply mul_left_cancel₀ hc
    refine (hd.unique hp).trans ?_
    simp only [Pi.pow_apply, Nat.add_sub_cancel, c, pow_succ]
    have hτ := pole_ne τ
    field_simp

/-- Error in replacing an inverse monomial by shifted poles.
Both indices start at zero except Q, the number of poles retained. -/
def poleError (Q l : ℕ) (τ : ℝ) :=
  ((I * τ)^(l+1))⁻¹ -
    ∑ j ∈ Finset.range Q, (j.choose l : ℂ) * ((1 + I * τ)^(j+1))⁻¹

lemma poleError_step (Q l : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    (1 + I * τ) * poleError (Q+1) l τ =
      poleError Q l τ + (match l with
        | 0 => 0
        | k+1 => poleError Q k τ) := by
  have h := pole_ne τ
  have ht : I * τ ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hτ)
  have hs (j : ℕ) : (1 + I * τ) * ((1 + I * τ)^(j+1))⁻¹ =
      ((1 + I * τ)^j)⁻¹ := by rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  unfold poleError
  rw [mul_sub, Finset.mul_sum]
  simp_rw [mul_left_comm (1 + I * (τ : ℂ)) (↑(Nat.choose _ _) : ℂ), hs]
  rw [Finset.sum_range_succ']
  cases l with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, inv_one, one_mul,
      zero_add, pow_one, add_zero]
    rw [add_mul, one_mul, mul_inv_cancel₀ ht]
    ring
  | succ k =>
    simp only [Nat.choose_succ_succ, Nat.choose_zero_succ, Nat.cast_zero, zero_mul,
      add_zero, Nat.cast_add, add_mul, Finset.sum_add_distrib, one_mul]
    rw [pow_succ _ (k+1), mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ht]
    ring

lemma pole_lower (τ : ℝ) : |τ| ≤ ‖1 + I * τ‖ := by
  simpa using abs_im_le_norm (1 + I * τ)

lemma poleError_bound (Q l : ℕ) {τ : ℝ} (hτ : 1 ≤ |τ|) :
    ‖poleError Q l τ‖ * |τ|^(Q+1) ≤ 2^Q := by
  have ht : 0 < |τ| := lt_of_lt_of_le zero_lt_one hτ
  induction Q generalizing l with
  | zero =>
    simp only [poleError, Finset.range_zero, Finset.sum_empty, sub_zero, norm_inv,
      norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, pow_zero]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ hτ (by omega)
  | succ Q ih =>
    rw [pow_succ _ (Q+1), mul_comm (|τ|^(Q+1)), ← mul_assoc]
    calc
      _ ≤ ‖(1 + I * τ) * poleError (Q+1) l τ‖ * |τ|^(Q+1) := by
        rw [norm_mul, mul_comm ‖1 + I * τ‖]
        gcongr
        exact pole_lower τ
      _ ≤ _ := by
        rw [poleError_step Q l (abs_pos.mp ht), pow_succ (2 : ℝ)]
        refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
        rw [add_mul, mul_two]
        apply add_le_add (ih l)
        cases l with
        | zero => simp
        | succ k => exact ih k

variable {n : ℕ}

def polyCoeff (m : ℤ) (a : Coeff n) : Coeff n :=
  fun j => a (m.toNat - 1 - j)

def poleCoeff (m : ℤ) (a : Coeff n) (Q : ℕ) : Coeff n :=
  fun j η y => ∑ l ∈ Finset.range Q, a (m.toNat + l) η y *
    (j.choose ((-m).toNat + l) : ℂ)

lemma residual_identity (m : ℤ) (a : Coeff n) (p : Sym (n+1)) (u : E (n+1) → ℂ)
    (k Q : ℕ) (η : E n) (τ : ℝ) :
    residual p u k (polyCoeff m a) (poleCoeff m a Q) m.toNat Q (η, τ) =
      fun y => productError m p u k a (m.toNat + Q) η τ y +
        ∑ l ∈ Finset.range Q, a (m.toNat + l) η y * poleError Q ((-m).toNat + l) τ := by
  funext y
  have hp : (∑ i ∈ Finset.range m.toNat, a i η y * (I * τ)^(m - 1 - i)) =
      ∑ j ∈ Finset.range m.toNat, polyCoeff m a j η y * (I * τ)^j := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have he : m - 1 - (↑(m.toNat - 1 - j) : ℤ) = j := by omega
    rw [he, zpow_natCast]
    rfl
  have hn (l : ℕ) : (I * τ)^(m - 1 - (↑(m.toNat + l) : ℤ)) =
      ((I * τ)^((-m).toNat+l+1))⁻¹ := by
    rw [show m - 1 - (↑(m.toNat + l) : ℤ) = -(↑((-m).toNat+l+1) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  simp only [residual, productError, Finset.sum_range_add _ m.toNat Q, hp, hn,
    poleCoeff, poleError, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib,
    mul_assoc]
  rw [Finset.sum_comm (s := Finset.range Q) (t := Finset.range Q)]
  ring

def Expansion (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ) (k : ℕ) (a : Coeff n) :=
  (∀ j η, ContDiff ℝ ∞ (a j η)) ∧
    ∀ K : Set (E n), IsCompact K → ∀ (α : MI n) (B : ℕ),
      (∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ η, ∀ y ∈ K,
        ‖partials (coords α) (a j η) y‖ * rho η ^ B ≤ C) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, 2 * rho η ≤ |τ| → ∀ y ∈ K,
        ‖partials (coords α) (productError m p u k a L η τ) y‖ * rho η ^ B ≤
          C * |τ| ^ (m - 1 - L)

variable {m : ℤ} {p : Sym (n+1)} {u : E (n+1) → ℂ} {k : ℕ} {a : Coeff n}

lemma cone_residual (hp : IsClosedSymbol m p) (ha : Expansion m p u k a)
    (Q : ℕ) {K : Set (E n)} (hK : IsCompact K) (α : MI n) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, 2 * rho η ≤ |τ| → ∀ y ∈ K,
      ‖partials (coords α)
        (residual p u k (polyCoeff m a) (poleCoeff m a Q) m.toNat Q (η,τ)) y‖ *
          rho η^B * |τ|^(Q+1) ≤ C := by
  obtain ⟨hc,he⟩ := ha.2 K hK α B
  choose D hD hd using hc
  obtain ⟨C,hC,hb⟩ := he (m.toNat + Q)
  refine ⟨C + ∑ l ∈ Finset.range Q, D (m.toNat + l) * 2^Q, add_nonneg hC (Finset.sum_nonneg fun l _ => mul_nonneg (hD _) (by positivity)), ?_⟩
  intro η τ ht y hy
  have ht1 := cone_one ht
  have ht0 : 0 < |τ| := zero_lt_one.trans_le ht1
  have hr := rho_pos η
  have hs : ContDiff ℝ ∞ (productError m p u k a (m.toNat + Q) η τ) :=
    ((smooth_jet hp k η τ).mul contDiff_const).sub
      (ContDiff.sum fun j _ => (ha.1 j η).mul contDiff_const)
  let f := fun (l : ℕ) (z : E n) =>
    a (m.toNat + l) η z * poleError Q ((-m).toNat+l) τ
  have hf (l) : ContDiff ℝ ∞ (f l) := (ha.1 _ η).mul contDiff_const
  rw [residual_identity, partials_add hs (ContDiff.sum fun l _ => hf l),
    partials_sum _ f hf]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (norm_add_le _ _) (by positivity)) (by positivity)).trans ?_
  rw [add_mul, add_mul]
  apply add_le_add
  · rw [← le_div_iff₀ (by positivity)]
    refine (hb η τ ht y hy).trans ?_
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ ht1 (by omega)) hC
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_sum_le _ _) (by positivity)) (by positivity)).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    unfold f
    rw [partials_mul_const (ha.1 _ η), norm_mul, mul_right_comm _ _ (rho η ^ B), mul_assoc]
    exact mul_le_mul (hd _ η y hy) (poleError_bound Q _ ht1) (by positivity) (hD _)

lemma input_rapid (hu : compactSmoothUpTo u) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, ‖input u η τ‖ * rho η ^ B ≤ C := by
  obtain ⟨R,hR,hz⟩ := jet_support hu
  obtain ⟨D,hD,hd⟩ := (slices u hu).2 0 B
  refine ⟨D * R, by positivity, ?_⟩
  intro η τ
  have hw := pow_pos (rho_pos η) B
  have hi : ‖tailIntegral u R 0 η τ‖ ≤ D / rho η ^ B * |R - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le hR.le] at hs
    rw [norm_mul, norm_osc, one_mul]
    exact (le_div_iff₀ hw).mpr (hd η s hs.1.le)
  rw [tail_zero hu hR hz, sub_zero, abs_of_pos hR, div_mul_eq_mul_div] at hi
  exact (le_div_iff₀ hw).mp hi

lemma sum_bound (b : Coeff n) (hb : ∀ j η, ContDiff ℝ ∞ (b j η))
    {K : Set (E n)} (α : MI n) (B : ℕ)
    (hd : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ η, ∀ y ∈ K,
      ‖partials (coords α) (b j η) y‖ * rho η ^ B ≤ C)
    (Q : ℕ) (w : ℕ → ℝ → ℂ) (P : ℕ)
    (hw : ∀ j < Q, ∀ (η : E n) τ, ‖w j τ‖ ≤ rho (point η τ)^P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, ∀ y ∈ K,
      ‖partials (coords α) (fun z => ∑ j ∈ Finset.range Q, b j η z * w j τ) y‖ *
        rho η ^ B ≤ C * rho (point η τ)^P := by
  choose D hD hd' using hd
  refine ⟨∑ j ∈ Finset.range Q, D j, Finset.sum_nonneg fun j _ => hD j, ?_⟩
  intro η τ y hy
  have hr := rho_pos η
  rw [partials_sum _ (fun j z => b j η z * w j τ) (fun j => (hb j η).mul contDiff_const)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [partials_mul_const (hb j η), norm_mul, mul_right_comm]
  exact mul_le_mul (hd' _ η y hy) (hw j (Finset.mem_range.mp hj) η τ) (norm_nonneg _) (hD j)

lemma poleCoeff_estimates (ha : Expansion m p u k a) (Q : ℕ) :
    (∀ j η, ContDiff ℝ ∞ (poleCoeff m a Q j η)) ∧
    ∀ K : Set (E n), IsCompact K → ∀ (α : MI n) (B j : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η, ∀ y ∈ K,
        ‖partials (coords α) (poleCoeff m a Q j η) y‖ * rho η ^ B ≤ C := by
  refine ⟨fun j η => ContDiff.sum fun l _ => (ha.1 _ η).mul contDiff_const, ?_⟩
  intro K hK α B j
  choose D hD hd using (ha.2 K hK α B).1
  let w := fun l => (j.choose ((-m).toNat + l) : ℂ)
  refine ⟨∑ l ∈ Finset.range Q, D (m.toNat+l) * ‖w l‖,
    Finset.sum_nonneg fun l _ => mul_nonneg (hD _) (norm_nonneg _), ?_⟩
  intro η y hy
  have hr := rho_pos η
  unfold poleCoeff
  rw [partials_sum _ (fun l z => a (m.toNat+l) η z * w l)
    (fun l => (ha.1 _ η).mul contDiff_const)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  rw [partials_mul_const (ha.1 _ η), norm_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hd _ η y hy) (norm_nonneg _)

lemma bracket_one {d : ℕ} (ξ : E d) : 1 ≤ rho ξ :=
  Real.one_le_sqrt.mpr (by simp)

lemma global_residual (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (Q : ℕ) {K : Set (E n)} (hK : IsCompact K)
    (α : MI n) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, ∀ y ∈ K,
      ‖partials (coords α)
        (residual p u k (polyCoeff m a) (poleCoeff m a Q) m.toNat Q (η,τ)) y‖ *
          rho η^B ≤ C * rho (point η τ)^m.toNat := by
  have hb : ∀ j η, ContDiff ℝ ∞ (polyCoeff m a j η) := fun j η => ha.1 _ η
  obtain ⟨hc,hd⟩ := poleCoeff_estimates ha Q
  have hw (j : ℕ) (hj : j < m.toNat) (η : E n) (τ : ℝ) :
      ‖(I * τ)^j‖ ≤ rho (point η τ)^m.toNat := by
    rw [norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    have h : |τ| ≤ rho (point η τ) := by
      have hr := rho_pos (point η τ)
      nlinarith [rho_point_sq η τ, sq_nonneg (rho η)]
    exact (pow_le_pow_left₀ (abs_nonneg τ) h _).trans
      (pow_le_pow_right₀ (bracket_one _) hj.le)
  have hv (j : ℕ) (_ : j < Q) (η : E n) (τ : ℝ) :
      ‖((1 + I * τ)^(j+1))⁻¹‖ ≤ rho (point η τ)^m.toNat := by
    have h : 1 ≤ ‖1 + I * τ‖ := by simpa using abs_re_le_norm (1 + I * τ)
    rw [norm_inv, norm_pow]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ h)).trans (one_le_pow₀ (bracket_one _))
  obtain ⟨C,hC,h1⟩ := sum_bound _ hb α B (K := K)
    (fun j => (ha.2 K hK α B).1 _) _ _ _ hw
  obtain ⟨D,hD,h2⟩ := sum_bound _ hc α B (hd K hK α B) _ _ _ hv
  obtain ⟨A,hA,h3⟩ := input_rapid hu B
  obtain ⟨H,hH,h4⟩ := jet_bound hp k hK α
  refine ⟨H * A + C + D, by positivity, ?_⟩
  intro η τ y hy
  have hr := rho_pos η
  have hf := (smooth_jet hp k η τ).mul (contDiff_const (c := input u η τ))
  have hg : ContDiff ℝ ∞ (fun z => ∑ j ∈ Finset.range m.toNat,
      polyCoeff m a j η z * (I * τ)^j) :=
    ContDiff.sum fun j _ => (hb j η).mul contDiff_const
  have hi : ContDiff ℝ ∞ (fun z => ∑ j ∈ Finset.range Q,
      poleCoeff m a Q j η z * ((1 + I * τ)^(j+1))⁻¹) :=
    ContDiff.sum fun j _ => (hc j η).mul contDiff_const
  unfold residual
  rw [partials_sub (hf.sub hg) hi, partials_sub hf hg,
    partials_mul_const (smooth_jet hp k η τ), add_mul, add_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  apply add_le_add _ (h2 η τ y hy)
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  apply add_le_add _ (h1 η τ y hy)
  rw [norm_mul, mul_assoc, mul_right_comm H A]
  exact mul_le_mul ((h4 η τ y hy).trans (mul_le_mul_of_nonneg_left
    (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (bracket_one _) (by omega)) hH))
    (h3 η τ) (by positivity) (mul_nonneg hH (pow_nonneg (rho_pos _).le _))

lemma rapid_residual (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (Q : ℕ) {K : Set (E n)} (hK : IsCompact K)
    (α : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E n × ℝ, ∀ y ∈ K,
      ‖partials (coords α)
        (residual p u k (polyCoeff m a) (poleCoeff m a Q) m.toNat Q w) y‖ *
          rho (point w.1 w.2)^Q ≤ C := by
  obtain ⟨D,hD,hd⟩ := cone_residual hp ha Q hK α 0
  obtain ⟨C,hC,hc⟩ := global_residual hp hu ha Q hK α (m.toNat+Q)
  refine ⟨max (D * 2^Q) (C * 3^(m.toNat+Q)), by positivity, ?_⟩
  rintro ⟨η,t⟩ y hy
  dsimp only
  have hr := rho_pos η
  have he := rho_point_sq η t
  rcases le_total (2 * rho η) |t| with ht|ht
  · apply le_max_of_le_left
    have h := hd η t ht y hy
    rw [pow_zero, mul_one] at h
    have hs : rho (point η t) ≤ |t| * 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_pos _).le hs Q)
      (norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (cone_one ht) (Nat.le_succ Q)) (norm_nonneg _)).trans h) (by positivity)
  · apply le_max_of_le_right
    have hs : rho (point η t) ≤ 3 * rho η := by nlinarith [abs_nonneg t]
    apply le_of_mul_le_mul_right _ (pow_pos hr (m.toNat+Q))
    rw [mul_right_comm, mul_assoc C]
    refine (mul_le_mul_of_nonneg_right (hc η t y hy)
      (pow_nonneg (rho_pos _).le Q)).trans ?_
    rw [mul_assoc, ← pow_add, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_pos _).le hs _) hC

lemma residual_majorant (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (d : ℕ) {K : Set (E n)} (hK : IsCompact K)
    (α : MI n) :
    let Q := d + (Module.finrank ℝ (E n × ℝ) + 1)
    ∃ g : E n × ℝ → ℝ, Integrable g ∧ ∀ y ∈ K, ∀ w : E n × ℝ,
      ‖partials (coords α)
        (residual p u k (polyCoeff m a) (poleCoeff m a Q) m.toNat Q w) y‖ *
          rho (point w.1 w.2)^d ≤ g w := by
  let N := Module.finrank ℝ (E n × ℝ) + 1
  obtain ⟨C,hC,hc⟩ := rapid_residual hp hu ha (d+N) hK α
  have hi : Integrable (fun w : E n × ℝ => (1 + ‖w‖)^(-(N : ℝ))) :=
    integrable_one_add_norm (μ := (volume : Measure (E n)).prod (volume : Measure ℝ)) (by unfold N; simp)
  refine ⟨_, hi.const_mul (C * 2^N), ?_⟩
  intro y hy w
  have hr := rho_pos (point w.1 w.2)
  have hs : 1 + ‖w‖ ≤ 2 * rho (point w.1 w.2) := by
    have h := rho_point_sq w.1 w.2
    have he : ‖w.1‖ ≤ rho w.1 := by
      unfold rho
      exact Real.le_sqrt_of_sq_le (by linarith)
    rw [Prod.norm_def, Real.norm_eq_abs]
    have h1 := bracket_one (point w.1 w.2)
    rcases max_choice ‖w.1‖ |w.2| with h'|h' <;> rw [h'] <;>
      nlinarith [sq_nonneg (rho w.1), sq_nonneg |w.2|, norm_nonneg w.1]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs N)
    (by positivity)).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ)^N), ← mul_assoc, mul_assoc _ _ (rho _ ^ N), ← pow_add]
  exact mul_le_mul_of_nonneg_right (hc w y hy) (by positivity)

open Topology

lemma measurable_partials {W : Type} [MeasurableSpace W] (r : W → E n → ℂ)
    (hr : ∀ w, ContDiff ℝ ∞ (r w)) (hm : ∀ y, Measurable (fun w => r w y))
    (ds : List (E n)) (y : E n) : Measurable (fun w => partials ds (r w) y) := by
  induction ds generalizing y with
  | nil => exact hm y
  | cons v ds ih =>
    refine measurable_of_tendsto_metrizable' (f := fun (t : ℝ) w =>
      t⁻¹ • (partials ds (r w) (y + t • v) - partials ds (r w) y))
      (𝓝[≠] 0) (fun t => (measurable_const (a := t⁻¹)).smul ((ih (y + t • v)).sub (ih y))) ?_
    apply tendsto_pi_nhds.mpr
    intro w
    exact (((smooth_partials (hr w) ds).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt
      v).tendsto_slope_zero

lemma point_cont (n : ℕ) : Continuous (fun w : E n × ℝ => point w.1 w.2) := by
  refine ContDiff.continuous (𝕜 := ℝ) (n := ∞) ?_
  apply (contDiff_piLp 2).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [point_last]; exact contDiff_snd
  · simp only [point_cast]; fun_prop

lemma product_measurable (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (k : ℕ) (y : E n) : Measurable (fun w : E n × ℝ =>
      jet p k w.1 w.2 y * input u w.1 w.2) := by
  have hf := Real.contDiff_fourier (N := ⊤) (f := ePlus (rPlus u))
    (fun j _ => weighted_integrable hu (fun x z => ‖x‖ ^ j * ‖z‖)
      (by unfold Function.uncurry; fun_prop) (by simp))
  apply Continuous.measurable
  apply Continuous.mul
  · exact (smooth_closedPartials isOpen_univ hp.1
      (List.replicate k (point (0 : E n) 1, 0))).continuousOn.comp_continuous
      (continuous_const.prodMk (point_cont n)) (fun w => ⟨by simp [Xclosed, point_last], trivial⟩)
  · have he (w : E n × ℝ) : input u w.1 w.2 =
        Specs.AN06.Fourier.integralFourier (ePlus (rPlus u))
          ((2 * Real.pi)⁻¹ • point w.1 w.2) := (FourierScale.scaling _ _).1
    simp_rw [he]
    exact hf.continuous.comp ((continuous_const (y := (2 * Real.pi)⁻¹)).smul (point_cont n))

lemma coefficient_measurable (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (y : E n) (j : ℕ) :
    Measurable (fun η => a j η y) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let F := fun (t : ℝ) (η : E n) =>
      productError m p u k a j η t y / (I * t)^(m - 1 - j)
    refine measurable_of_tendsto_metrizable' (f := F) atTop ?_ ?_
    · intro t
      have h := (product_measurable hp hu k y).comp
        (measurable_id.prodMk (measurable_const (a := t)))
      apply Measurable.div_const
      apply h.sub
      apply Finset.measurable_fun_sum
      intro l hl
      exact (ih l (Finset.mem_range.mp hl)).mul_const _
    apply tendsto_pi_nhds.mpr
    intro η
    obtain ⟨C,hC,hb⟩ := (ha.2 {y} isCompact_singleton 0 0).2 (j+1)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop (2 * rho η), eventually_gt_atTop (C / ε),
      eventually_gt_atTop 0] with t ht he ht0
    have hz : I * t ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht0.ne')
    have h := hb η t (by rwa [abs_of_pos ht0]) y rfl
    have hc : coords (0 : MI n) = [] := by simp [coords]
    rw [hc, pow_zero, mul_one, abs_of_pos ht0] at h
    change ‖productError m p u k a (j+1) η t y‖ ≤ _ at h
    have ee : F t η - a j η y =
        productError m p u k a (j+1) η t y / (I * t)^(m - 1 - j) := by
      unfold F productError
      rw [Finset.sum_range_succ, div_sub' (zpow_ne_zero _ hz)]
      ring
    rw [dist_eq_norm, ee, norm_div, norm_zpow, norm_mul, norm_I, one_mul,
      norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    refine (div_le_div_of_nonneg_right h (by positivity)).trans_lt ?_
    rw [mul_div_assoc, ← zpow_sub₀ ht0.ne', show m - 1 - (↑(j+1 : ℕ) : ℤ) -
      (m - 1 - j) = -1 by omega, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_lt_iff₀ ht0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp he)

lemma rapid_coefficients (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (Q : ℕ) :
    Rapid (polyCoeff m a) ∧ Rapid (poleCoeff m a Q) := by
  obtain ⟨hs,he⟩ := poleCoeff_estimates ha Q
  constructor
  · refine ⟨fun j η => ha.1 _ η, fun j y =>
      ⟨coefficient_measurable hp hu ha y _, ?_⟩⟩
    intro K hK α B
    obtain ⟨C,_,hb⟩ := (ha.2 K hK α B).1 (m.toNat-1-j)
    exact ⟨C,hb⟩
  · refine ⟨hs,fun j y => ⟨?_,?_⟩⟩
    · apply Finset.measurable_fun_sum
      intro i _
      exact (coefficient_measurable hp hu ha y _).mul_const _
    · intro K hK α B
      obtain ⟨C,_,hb⟩ := he K hK α B j
      exact ⟨C,hb⟩

lemma residual_regular (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    {b c : Coeff n} (hb : Rapid b) (hc : Rapid c) (k P Q : ℕ) :
    let r := residual p u k b c P Q
    (∀ w, ContDiff ℝ ∞ (r w)) ∧ (∀ y, Measurable (fun w => r w y)) := by
  constructor
  · intro w
    exact (((smooth_jet hp k w.1 w.2).mul contDiff_const).sub
      (ContDiff.sum fun j _ => (hb.1 j w.1).mul contDiff_const)).sub
        (ContDiff.sum fun j _ => (hc.1 j w.1).mul contDiff_const)
  · intro y
    unfold residual
    apply Measurable.sub
    · apply (product_measurable hp hu k y).sub
      apply Finset.measurable_fun_sum
      intro j _
      exact (((hb.2 j y).1.comp measurable_fst)).mul (by fun_prop)
    · apply Finset.measurable_fun_sum
      intro j _
      exact (((hc.2 j y).1.comp measurable_fst)).mul (by fun_prop)

lemma residual_integrability (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (d : ℕ) {K : Set (E n)} (hK : IsCompact K)
    (α : MI n) :
    let Q := d + (Module.finrank ℝ (E n × ℝ) + 1)
    let r := residual p u k (polyCoeff m a) (poleCoeff m a Q) m.toNat Q
    ∃ g : E n × ℝ → ℝ, Integrable g ∧ ∀ y ∈ K,
      let f := fun w : E n × ℝ =>
        ‖partials (coords α) (r w) y‖ * rho (point w.1 w.2)^d
      (∀ w, f w ≤ g w) ∧ IntegrableOn f {w | |w.2| ≤ 2 * rho w.1} ∧
        IntegrableOn f {w | 2 * rho w.1 ≤ |w.2|} := by
  intro Q r
  obtain ⟨g,hg,h⟩ := residual_majorant hp hu ha d hK α
  refine ⟨g,hg,?_⟩
  intro y hy f
  obtain ⟨hb,hc⟩ := rapid_coefficients hp hu ha Q
  obtain ⟨hs,hm⟩ := residual_regular hp hu hb hc k m.toNat Q
  have hf : Integrable f := by
    have hρ : Continuous (fun w : E n × ℝ => rho (point w.1 w.2)) :=
      (show Continuous (@rho (n+1)) by unfold rho; fun_prop).comp (point_cont n)
    refine hg.mono' (((measurable_partials r hs hm (coords α) y).norm.mul
      (hρ.pow d).measurable).aestronglyMeasurable) ?_
    filter_upwards [] with w
    have hn : 0 ≤ f w := mul_nonneg (norm_nonneg _) (pow_nonneg (rho_pos _).le d)
    rw [Real.norm_of_nonneg hn]
    exact h y hy w
  exact ⟨h y hy, hf.integrableOn, hf.integrableOn⟩

def multiplier (j : ℕ) (t : ℝ) := ((1 + I * t)^(j+1))⁻¹

lemma multiplier_integrable {j : ℕ} (hj : 0 < j) : Integrable (multiplier j) := by
  refine integrable_inv_one_add_sq.mono' (by unfold multiplier; fun_prop) ?_
  filter_upwards [] with t
  have h : 1 ≤ ‖1 + I * t‖ := by simpa using abs_re_le_norm (1 + I * t)
  have he : ‖1 + I * t‖^2 = 1 + t^2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [sq]
  rw [multiplier, norm_inv, norm_pow, ← he]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h (show 2 ≤ j+1 by omega))

lemma inverse_pole {j : ℕ} (hj : 0 < j) {t : ℝ} (ht : 0 ≤ t) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ s : ℝ, exp (I * ↑(s * t)) * multiplier j s) =
      profile j t := by
  let f := (Set.Ioi (0 : ℝ)).indicator (profile j)
  have hf : Integrable f := (pole j).1.integrable_indicator measurableSet_Ioi
  have h0 : profile j 0 = 0 := by simp [profile, zero_pow hj.ne']
  have he : f = fun s => profile j (max s 0) := by
    ext s : 1
    by_cases hs : 0 < s
    · simp [f, hs, max_eq_left hs.le]
    · simp [f, hs, max_eq_right (le_of_not_gt hs), h0]
  have hc : Continuous f := by rw [he]; unfold profile; fun_prop
  have hF : fourier (fun x : E 1 => f (x 0)) = fun ξ => multiplier j (ξ 0) := by
    funext ξ
    rw [(FourierScale.realCoordinates f ξ).1, multiplier, ← (pole j).2]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [f, Set.indicator, ofReal_mul]
    split <;> ring
  have hv : MeasurePreserving (fun x : E 1 => x 0) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  have hi := hv.integrable_comp_of_integrable hf
  have hfi : Integrable (fourier (fun x : E 1 => f (x 0))) := by
    rw [hF]
    exact hv.integrable_comp_of_integrable (multiplier_integrable hj)
  let x : E 1 := WithLp.toLp 2 (fun _ => t)
  have hh := ((FourierScale.l1 (fun x : E 1 => f (x 0)) hi).2.2.2 hfi).2 x
    (hc.comp (by fun_prop : Continuous (fun x : E 1 => x 0))).continuousAt
  rw [hF, (FourierScale.realCoordinates (multiplier j) x).2] at hh
  change _ = profile j t
  change f t = _ at hh
  simp only [he, max_eq_left ht] at hh
  exact hh.symm

def remJet (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ) (k : ℕ) (a : Coeff n) (Q : ℕ) :=
  residual p u k (polyCoeff m a) (poleCoeff m a Q) m.toNat Q

def output (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ) (k : ℕ) (a : Coeff n)
    (Q : ℕ) (y : E n) (t : ℝ) :=
  invert (remJet m p u k a Q) y t +
    ∑ j ∈ Finset.range Q, inverseFourier (fun η => poleCoeff m a Q j η y) y * profile j t

lemma coeff_stable {Q j : ℕ} (hj : j < Q) :
    poleCoeff m a (Q+1) j = poleCoeff m a Q j := by
  funext η y
  simp [poleCoeff, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt
    (show j < (-m).toNat + Q by omega)]

lemma rem_step (Q : ℕ) (w : E n × ℝ) (y : E n) :
    remJet m p u k a Q w y - remJet m p u k a (Q+1) w y =
      poleCoeff m a (Q+1) Q w.1 y * multiplier Q w.2 := by
  unfold remJet residual multiplier
  rw [Finset.sum_range_succ (n := Q)]
  have he := Finset.sum_congr (s₁ := Finset.range Q) (s₂ := Finset.range Q) rfl
    (f := fun j => poleCoeff m a (Q+1) j w.1 y * ((1 + I * w.2)^(j+1))⁻¹)
    (g := fun j => poleCoeff m a Q j w.1 y * ((1 + I * w.2)^(j+1))⁻¹)
    (fun j hj => by rw [coeff_stable (Finset.mem_range.mp hj)])
  rw [he]
  ring

lemma inverse_tensor (b : E n → ℂ) (y : E n) {t : ℝ} (ht : 0 ≤ t)
    {j : ℕ} (hj : 0 < j) :
    invert (fun w _ => b w.1 * multiplier j w.2) y t =
      inverseFourier b y * profile j t := by
  unfold invert inverseFourier euclideanVolume
  rw [← inverse_pole hj ht, pow_succ, mul_inv]
  let f := fun η => exp (I * (dot y η : ℂ)) * b η
  let g := fun s => exp (I * ↑(s * t)) * multiplier j s
  have he : (fun w : E n × ℝ => exp (I * (dot (point y t) (point w.1 w.2) : ℂ)) *
      (b w.1 * multiplier j w.2)) = fun w => f w.1 * g w.2 := by
    funext w
    simp only [f, g, dot_point, mul_comm t, ofReal_add, mul_add, exp_add]
    ring
  rw [he, Measure.volume_eq_prod, integral_prod_mul f g]
  unfold f g
  ring

abbrev baseOrder (n : ℕ) := Module.finrank ℝ (E n × ℝ) + 1

lemma phase_integrable (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (d : ℕ) (y : E n) (t : ℝ) :
    Integrable (fun w : E n × ℝ => exp (I * (dot (point y t) (point w.1 w.2) : ℂ)) *
      remJet m p u k a (d + baseOrder n) w y) := by
  obtain ⟨g,hg,h⟩ := residual_majorant hp hu ha d (isCompact_singleton (x := y)) 0
  obtain ⟨hb,hc⟩ := rapid_coefficients hp hu ha (d + baseOrder n)
  have hm := (residual_regular hp hu hb hc k m.toNat (d + baseOrder n)).2 y
  have he : Continuous (fun w : E n × ℝ =>
      exp (I * (dot (point y t) (point w.1 w.2) : ℂ))) := by
    have := point_cont n
    unfold dot
    fun_prop
  refine hg.mono' (he.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards [] with w
  have h' := h y rfl w
  rw [show coords (0 : MI n) = [] by simp [coords]] at h'
  simp only [norm_mul, norm_exp, mul_re, I_re, I_im, ofReal_re, ofReal_im,
    zero_mul, mul_zero, sub_zero, Real.exp_zero, one_mul]
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (bracket_one _) (n := d))).trans h'

lemma output_step (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (d : ℕ) (y : E n) {t : ℝ} (ht : 0 ≤ t) :
    output m p u k a (d + baseOrder n) y t =
      output m p u k a (d + baseOrder n + 1) y t := by
  let Q := d + baseOrder n
  have hQ : 0 < Q := by unfold Q baseOrder; omega
  change output m p u k a Q y t = output m p u k a (Q+1) y t
  have hs : invert (remJet m p u k a Q) y t - invert (remJet m p u k a (Q+1)) y t =
      inverseFourier (fun η => poleCoeff m a (Q+1) Q η y) y * profile Q t := by
    rw [← inverse_tensor _ _ ht hQ]
    have hi := phase_integrable hp hu ha (d+1) y t
    rw [show d+1+baseOrder n = Q+1 by unfold Q; omega] at hi
    unfold invert
    rw [← mul_sub, ← integral_sub (phase_integrable hp hu ha d y t) hi]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with w
    rw [← mul_sub, rem_step]
  unfold output
  rw [Finset.sum_range_succ (n := Q)]
  have he : (∑ j ∈ Finset.range Q, inverseFourier (fun η => poleCoeff m a (Q+1) j η y) y *
      profile j t) = ∑ j ∈ Finset.range Q,
        inverseFourier (fun η => poleCoeff m a Q j η y) y * profile j t := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [coeff_stable (Finset.mem_range.mp hj)]
  rw [he, ← hs]
  ring

lemma output_stable (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (d : ℕ) (y : E n) {t : ℝ} (ht : 0 ≤ t) :
    output m p u k a (baseOrder n) y t =
      output m p u k a (d + baseOrder n) y t := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_add]
    exact ih.trans (output_step hp hu ha d y ht)

section Dom
variable {W : Type} [MeasureSpace W] {q : ℕ}

def Controlled (F : W → E q → ℂ) : Prop :=
  ∀ K : Set (E q), IsCompact K → ∃ g : W → ℝ, Integrable g ∧ ∀ w, ∀ x ∈ K, ‖F w x‖ ≤ g w

def Regular (F : W → E q → ℂ) (d : ℕ) : Prop :=
  (∀ w, ContDiff ℝ ∞ (F w)) ∧ (∀ x, Measurable (fun w => F w x)) ∧
  ∀ ds : List (E q), ds.length ≤ d → Controlled (fun w => partials ds (F w))

local notation "e" => fun i : Fin q => EuclideanSpace.single i (1 : ℝ)

lemma decompose (T : E q →L[ℝ] ℂ) :
    T = ∑ i : Fin q, (EuclideanSpace.proj i).smulRight (T (e i)) := by
  ext x : 1
  have h : x = ∑ i, x i • e i := by ext j; simp [Pi.single_apply]
  conv => lhs; rw [h, map_sum]
  simp

lemma regular_integral {F : W → E q → ℂ} {d : ℕ} (hf : Regular F d) :
    ContDiff ℝ d (fun x => ∫ w, F w x) := by
  obtain ⟨hs,hm,hb⟩ := hf
  induction d generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g,hg,h⟩ := hb [] (by simp) _ (isCompact_closedBall x 1)
    exact continuousAt_of_dominated (Eventually.of_forall fun z => (hm z).aestronglyMeasurable)
      (by filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with z hz
          exact Eventually.of_forall fun w => h w z hz) hg
      (Eventually.of_forall fun w => (hs w).continuous.continuousAt)
  | succ d ih =>
    let D := fun x w => fderiv ℝ (F w) x
    have hd (x) : Measurable (D x) := by
      have he : D x = fun w => ∑ i : Fin q,
          (EuclideanSpace.proj i).smulRight (D x w (e i)) := funext fun w => decompose _
      rw [he]
      apply Finset.measurable_fun_sum
      intro i _
      exact (ContinuousLinearMap.smulRightL ℝ (E q) ℂ (EuclideanSpace.proj i)).continuous.measurable.comp
        (measurable_partials F hs hm [e i] x)
    have hder (x : E q) : Integrable (D x) ∧ HasFDerivAt (fun z => ∫ w, F w z)
        (∫ w, D x w) x := by
      let K := Metric.closedBall x 1
      have hK := isCompact_closedBall x (1 : ℝ)
      have hx : x ∈ K := Metric.mem_closedBall_self zero_le_one
      choose g hg h using fun i : Fin q => hb [e i] (by simp) K hK
      let c := fun i : Fin q => ‖(EuclideanSpace.proj i : E q →L[ℝ] ℝ)‖
      let G := fun w => ∑ i : Fin q, c i * g i w
      have hG : Integrable G := integrable_finsetSum _ fun i _ => (hg i).const_mul _
      have hu' (w) (z) (hz : z ∈ K) : ‖D z w‖ ≤ G w := by
        rw [decompose (D z w)]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_left (h i w z hz) (norm_nonneg _)
      obtain ⟨b,hb',h'⟩ := hb [] (by simp) K hK
      exact ⟨hG.mono' (hd x).aestronglyMeasurable (Eventually.of_forall fun w => hu' w x hx),
        hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z w => F w z) (F' := D)
          (Metric.closedBall_mem_nhds x zero_lt_one)
          (Eventually.of_forall fun z => (hm z).aestronglyMeasurable)
          (hb'.mono' (hm x).aestronglyMeasurable (Eventually.of_forall fun w => h' w x hx))
          (hd x).aestronglyMeasurable (Eventually.of_forall hu') hG
          (Eventually.of_forall fun w z _ => ((hs w).differentiable (by simp) z).hasFDerivAt)⟩
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hder x).2.differentiableAt, by simp, ?_⟩
    intro v
    simp_rw [fun x => (hder x).2.fderiv, fun x => ContinuousLinearMap.integral_apply (hder x).1 v]
    apply ih (F := fun w => partials [v] (F w)) (fun w => smooth_partials (hs w) _)
      (measurable_partials F hs hm [v])
    intro ds hds
    simpa only [partials, List.foldr_append] using hb (ds ++ [v]) (by simp [hds])

lemma partials_perm {f : E n → ℂ} (hf : ContDiff ℝ ∞ f)
    {ds es : List (E n)} (h : ds.Perm es) : partials ds f = partials es f := by
  induction h with
  | nil => rfl
  | cons v _ ih =>
    change (fun x => fderiv ℝ (partials _ f) x v) = fun x => fderiv ℝ (partials _ f) x v
    rw [ih]
  | trans _ _ ih ih' => exact ih.trans ih'
  | swap v w ds =>
    funext x
    have hs := smooth_partials hf ds
    have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have he (v w : E n) : partials (v :: w :: ds) f x =
        fderiv ℝ (fderiv ℝ (partials ds f)) x v w := by
      change fderiv ℝ (fun z => fderiv ℝ (partials ds f) z w) x v = _
      rw [fderiv_clm_apply hd (differentiableAt_const w)]
      simp
    rw [he, he]
    exact (hs.contDiffAt.isSymmSndFDerivAt (by simp)) w v

def Weighted (R : W → ℝ) (F : W → E n → ℂ) :=
  ∀ K : Set (E n), IsCompact K → ∃ g : W → ℝ, Integrable g ∧
    ∀ w, ∀ x ∈ K, ‖F w x‖ * R w ≤ g w

lemma weighted_words {R : W → ℝ} {F : W → E n → ℂ}
    (hr : ∀ w, 0 ≤ R w) (hs : ∀ w, ContDiff ℝ ∞ (F w))
    (hb : ∀ α : MI n, Weighted R (fun w => partials (coords α) (F w)))
    (ds : List (E n)) (l : List (Fin n)) :
    Weighted R (fun w => partials (ds ++ l.map (fun i => EuclideanSpace.single i 1)) (F w)) := by
  induction ds generalizing l with
  | nil =>
    let L := (List.finRange n).flatMap fun i => List.replicate (l.count i) i
    have h : l.Perm L := by
      apply List.perm_iff_count.mpr
      intro i
      simp [L, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _),
        List.count_replicate, Function.comp_def]
    have he : (l.map (fun i => EuclideanSpace.single i (1 : ℝ))).Perm
        (coords (fun i => l.count i)) := by
      simpa [coords, L, List.map_flatMap, Function.comp_def] using
        h.map (fun i => EuclideanSpace.single i (1 : ℝ))
    simp only [List.nil_append]
    simp_rw [fun w => partials_perm (hs w) he]
    exact hb _
  | cons v ds ih =>
    intro K hK
    choose g hg h using fun i => ih (i::l) K hK
    refine ⟨fun w => ∑ i, |v i| * g i w,
      integrable_finsetSum _ (fun i _ => (hg i).const_mul _), ?_⟩
    intro w x hx
    let L := l.map (fun i => EuclideanSpace.single i (1 : ℝ))
    let T := fderiv ℝ (partials (ds ++ L) (F w)) x
    change ‖T v‖ * R w ≤ _
    have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv => lhs; rw [hv, map_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hr w)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hp := List.perm_middle (a := EuclideanSpace.single i (1 : ℝ)) (l₁ := ds) (l₂ := L)
    have hi := h i w x hx
    simp only [List.map_cons] at hi
    rw [partials_perm (hs w) hp] at hi
    exact hi

def wave (ξ x : E q) := exp (I * (dot x ξ : ℂ))

lemma wave_smooth (ξ : E q) : ContDiff ℝ ∞ (wave ξ) := by
  unfold wave dot
  exact (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const))).cexp

lemma wave_deriv (ξ x v : E q) :
    fderiv ℝ (wave ξ) x v = wave ξ x * (I * (dot v ξ : ℂ)) := by
  let L : E q →L[ℝ] ℂ := I • (ofRealCLM.comp (innerSL ℝ ξ))
  have h (z : E q) : L z = I * (dot z ξ : ℂ) := by
    simp [L, dot, real_inner_comm ξ z]
  have he : wave ξ = fun z => exp (L z) := by ext z : 1; rw [h]; rfl
  rw [he, (L.hasFDerivAt (x := x)).cexp.fderiv]
  simp [h]

lemma wave_bound (ξ : W → E q) (L : E q →L[ℝ] E n)
    {F : W → E n → ℂ} (hs : ∀ w, ContDiff ℝ ∞ (F w))
    (d : ℕ) (hb : ∀ α : MI n, Weighted (fun w => rho (ξ w)^d)
      (fun w => partials (coords α) (F w)))
    (ds : List (E q)) (l : List (E n)) (j : ℕ) (hj : ds.length + j ≤ d) :
    Weighted (fun w => rho (ξ w)^j) (fun w =>
      partials ds (fun x => wave (ξ w) x * partials l (F w) (L x))) := by
  induction ds generalizing l j with
  | nil =>
    intro K hK
    have hh := weighted_words (fun w => pow_nonneg (rho_pos (ξ w)).le d) hs hb l []
    simp only [List.map_nil, List.append_nil] at hh
    obtain ⟨g,hg,h⟩ := hh _ (hK.image L.continuous)
    refine ⟨g,hg,?_⟩
    intro w x hx
    change ‖wave (ξ w) x * partials l (F w) (L x)‖ * rho (ξ w)^j ≤ _
    have hw : ‖wave (ξ w) x‖ = 1 := by simp [wave, norm_exp]
    rw [norm_mul,hw,one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_one _) (by simpa using hj))
      (norm_nonneg _)).trans (h w _ ⟨x,hx,rfl⟩)
  | cons v ds ih =>
    intro K hK
    simp only [List.length_cons] at hj
    obtain ⟨b,hb',h1⟩ := ih l (j+1) (by omega) K hK
    obtain ⟨c,hc,h2⟩ := ih (L v :: l) j (by omega) K hK
    refine ⟨fun w => b w * ‖v‖ + c w, (hb'.mul_const _).add hc, ?_⟩
    intro w x hx
    let A := fun (r : List (E n)) (z : E q) => wave (ξ w) z * partials r (F w) (L z)
    have ha (r) : ContDiff ℝ ∞ (A r) :=
      (wave_smooth _).mul ((smooth_partials (hs w) r).comp L.contDiff)
    let z : ℂ := I * (dot v (ξ w) : ℂ)
    have he : partials [v] (A l) = fun y => A l y * z + A (L v :: l) y := by
      funext y
      have h := ((wave_smooth (ξ w)).differentiable (by simp) y).hasFDerivAt.mul
        ((((smooth_partials (hs w) l).differentiable (by simp) (L y)).hasFDerivAt).comp y
          L.hasFDerivAt)
      change fderiv ℝ (A l) y v = _
      rw [show fderiv ℝ (A l) y = _ from h.fderiv]
      simp only [A, z, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, wave_deriv, Function.comp_apply,
        partials, List.foldr_cons]
      ring
    have hh : partials (v::ds) (A l) = partials ds (partials [v] (A l)) := by
      have hperm : (v :: ds).Perm (ds ++ [v]) := by simpa using (List.perm_middle (a := v) (l₁ := ds) (l₂ := [])).symm
      rw [partials_perm (ha l) hperm]
      simp [partials, List.foldr_append]
    change ‖partials (v::ds) (A l) x‖ * rho (ξ w)^j ≤ _
    rw [hh, he, partials_add ((ha l).mul contDiff_const) (ha _), partials_mul_const (ha l)]
    have hr := rho_pos (ξ w)
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    apply add_le_add _ (h2 w x hx)
    have hz : ‖z‖ ≤ ‖v‖ * rho (ξ w) := by
      simp only [z, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm v (ξ w)).trans (mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le (by linarith)) (norm_nonneg _))
    rw [norm_mul]
    calc
      _ ≤ ‖partials ds (A l) x‖ * (‖v‖ * rho (ξ w)) * rho (ξ w)^j := by gcongr
      _ = ‖partials ds (A l) x‖ * rho (ξ w)^(j+1) * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 w x hx) (norm_nonneg _)

lemma wave_integral (ξ : W → E q) (hξ : Measurable ξ) (L : E q →L[ℝ] E n)
    {F : W → E n → ℂ} (hs : ∀ w, ContDiff ℝ ∞ (F w))
    (hm : ∀ y, Measurable (fun w => F w y))
    (d : ℕ) (hb : ∀ α : MI n, Weighted (fun w => rho (ξ w)^d)
      (fun w => partials (coords α) (F w))) :
    ContDiff ℝ d (fun x => ∫ w, wave (ξ w) x * F w (L x)) := by
  apply regular_integral (F := fun w x => wave (ξ w) x * F w (L x))
  refine ⟨fun w => (wave_smooth _).mul ((hs w).comp L.contDiff), ?_, ?_⟩
  · intro x
    exact ((show Continuous (fun z => wave z x) by unfold wave dot; fun_prop).measurable.comp
      hξ).mul (hm _)
  · intro ds hds K hK
    obtain ⟨g,hg,h⟩ := wave_bound ξ L hs d hb ds [] 0 (by omega) K hK
    refine ⟨g,hg,fun w x hx => ?_⟩
    simpa only [pow_zero, mul_one, partials, List.foldr_nil] using h w x hx

end Dom

lemma smooth_coeff {b : Coeff n} (hb : Rapid b) (j d : ℕ) :
    ContDiff ℝ d (fun y => inverseFourier (fun η => b j η y) y) := by
  have h : ∀ α : MI n, Weighted (fun η : E n => rho η^d)
      (fun η => partials (coords α) (b j η)) := by
    intro α K hK
    let N := Module.finrank ℝ (E n) + 1
    obtain ⟨C,hc⟩ := (hb.2 j 0).2 K hK α (d+N)
    have hi : Integrable (fun η : E n => (1 + ‖η‖)^(-(N : ℝ))) :=
      integrable_one_add_norm (by unfold N; simp)
    refine ⟨_, hi.const_mul (C * 2^N), ?_⟩
    intro η x hx
    have hr := rho_pos η
    have hs : 1 + ‖η‖ ≤ 2 * rho η := by
      have hη : ‖η‖ ≤ rho η := Real.le_sqrt_of_sq_le (by linarith)
      linarith [bracket_one η]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs N)
      (by positivity)).trans ?_
    rw [mul_pow, mul_comm ((2 : ℝ)^N), ← mul_assoc, mul_assoc _ _ (rho _ ^ N), ← pow_add]
    exact mul_le_mul_of_nonneg_right (hc η x hx) (by positivity)
  exact contDiff_const.mul (wave_integral id measurable_id (ContinuousLinearMap.id ℝ (E n))
    (hb.1 j) (fun y => (hb.2 j y).1) d h)

def tangential (n : ℕ) : E (n+1) →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i : Fin n => x i.castSucc)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma tangential_point (y : E n) (t : ℝ) : tangential n (point y t) = y := by
  ext i
  exact point_cast y t i

lemma point_recover (x : E (n+1)) : point (tangential n x) (x (Fin.last n)) = x := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [point_last]
  | cast j => rw [point_cast]; rfl

lemma smooth_invert (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (d : ℕ) :
    ContDiff ℝ d (fun x : E (n+1) =>
      invert (remJet m p u k a (d + baseOrder n)) (tangential n x) (x (Fin.last n))) := by
  obtain ⟨hb,hc⟩ := rapid_coefficients hp hu ha (d + baseOrder n)
  obtain ⟨hs,hm⟩ := residual_regular hp hu hb hc k m.toNat (d + baseOrder n)
  unfold invert
  simp_rw [point_recover]
  apply ContDiff.mul contDiff_const
  apply wave_integral _ (point_cont n).measurable (tangential n) hs hm d
  intro α K hK
  obtain ⟨g,hg,h⟩ := residual_majorant hp hu ha d hK α
  exact ⟨g,hg,fun w x hx => h x hx w⟩

lemma smooth_output (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (ha : Expansion m p u k a) (d : ℕ) :
    ContDiff ℝ d (fun x : E (n+1) =>
      output m p u k a (d + baseOrder n) (tangential n x) (x (Fin.last n))) := by
  have hc := (rapid_coefficients hp hu ha (d + baseOrder n)).2
  refine (smooth_invert hp hu ha d).add (ContDiff.sum fun j _ => ?_)
  have ht : ContDiff ℝ d (fun x : E (n+1) => (x (Fin.last n) : ℂ)) :=
    ofRealCLM.contDiff.comp (EuclideanSpace.proj (Fin.last n) : E (n+1) →L[ℝ] ℝ).contDiff
  exact ((smooth_coeff hc j d).comp (tangential n).contDiff).mul
    (((ht.pow j).mul ht.neg.cexp).div_const _)

theorem inversion : Expected.inversion := by
  intro n m p u ht hu k
  obtain ⟨a,h⟩ : ∃ a, Expansion m p u k a := productExpansion m p u ht hu k
  obtain ⟨χ,b,hp,_⟩ := ht
  let v := fun x : E (n+1) =>
    output m p u k a (baseOrder n) (tangential n x) (x (Fin.last n))
  refine ⟨v, contDiffOn_infty.mpr ?_, ?_⟩
  · intro d
    exact (smooth_output hp.1 hu h d).contDiffOn.congr fun x hx =>
      output_stable hp.1 hu h d (tangential n x) hx
  · intro d
    obtain ⟨hb,hc⟩ := rapid_coefficients hp.1 hu h (d + baseOrder n)
    refine ⟨_,_,d + baseOrder n,hb,hc,?_⟩
    constructor
    · intro K hK α _
      exact residual_integrability hp.1 hu h d hK α
    · intro y t ht
      unfold v
      rw [tangential_point, point_last]
      exact output_stable hp.1 hu h d y ht

end JointExpansions.AN19.BoundaryInversion
