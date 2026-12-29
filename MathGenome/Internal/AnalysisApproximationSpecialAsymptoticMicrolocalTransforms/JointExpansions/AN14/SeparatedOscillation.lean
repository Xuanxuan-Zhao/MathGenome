import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeparatedOscillation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderLaurent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_STATIONARY
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open MeasureTheory Set Real
open Complex (I)
open scoped ContDiff Real
namespace JointExpansions.AN14.Debye

/-- Differencing the two translates gives a compact window whose periodization is one. -/
def rise (x : ℝ) := smoothTransition (2 * (x + π) / π)
def weight (x : ℝ) : ℂ := ↑(rise x - rise (x - 2 * π))
def phase (z x : ℝ) := x - z * sin x
def integrand (n : ℕ) (z x : ℝ) := Complex.exp (I * n * phase z x)

lemma rise_zero {x : ℝ} (hx : x ≤ -π) : rise x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) pi_pos.le)

lemma rise_one {x : ℝ} (hx : -π / 2 ≤ x) : rise x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ pi_pos).mpr (by linarith))

lemma weight_one {x : ℝ} (hx : x ∈ Icc (-π/2) π) : weight x = 1 := by
  simp [weight, rise_one hx.1, rise_zero (show x - 2 * π ≤ -π by linarith [hx.2])]

lemma weight_support : tsupport weight ⊆ Icc (-π) (3*π/2) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change weight x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (by simp [weight, rise_zero h.le, rise_zero (show x - 2 * π ≤ -π by linarith [pi_pos])])
  · by_contra! h
    exact hx (by simp [weight, rise_one (show -π/2 ≤ x by linarith [pi_pos]),
      rise_one (show -π/2 ≤ x - 2 * π by linarith)])

lemma weight_smooth : ContDiff ℝ ∞ weight := by
  have hr : ContDiff ℝ ∞ rise := smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 2 * (x + π) / π) by fun_prop)
  unfold weight
  exact Complex.ofRealCLM.contDiff.comp (hr.sub (hr.comp (contDiff_id.sub contDiff_const)))

lemma periodic (n : ℕ) (z x : ℝ) : integrand n z (x + 2 * π) = integrand n z x := by
  unfold integrand phase
  rw [sin_add_two_pi]
  push_cast
  rw [show I * n * ((x : ℂ) + 2 * π - z * Complex.sin x) =
    I * n * ((x : ℂ) - z * Complex.sin x) + n * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

open intervalIntegral in
lemma unfold_circle (n : ℕ) (z : ℝ) :
    (∫ x, integrand n z x * weight x) = ∫ x in -π..π, integrand n z x := by
  let f := integrand n z
  let g := fun x => f x * weight x
  have hf : Continuous f := by unfold f integrand phase; fun_prop
  have hg : Continuous g := hf.mul weight_smooth.continuous
  have hπ := pi_pos
  have hint (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable _ _
  have ht : (∫ x in π..3*π/2, g x) = ∫ x in -π..-π/2, f x - g x := by
    have h := integral_comp_add_right (a := -π) (b := -π/2) g (2*π)
    rw [show -π + 2*π = π by ring, show -π/2 + 2*π = 3*π/2 by ring] at h
    rw [← h]
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : -π ≤ -π/2)] at hx
    unfold g f weight
    dsimp only
    rw [periodic, add_sub_cancel_right, rise_one (show -π/2 ≤ x + 2*π by linarith [hx.1]),
      rise_zero (show x - 2*π ≤ -π by linarith [hx.2])]
    push_cast
    ring
  have hm : (∫ x in -π/2..π, g x) = ∫ x in -π/2..π, f x := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : -π/2 ≤ π)] at hx
    simp [g, weight_one hx]
  change (∫ x, g x) = ∫ x in -π..π, f x
  have hs : ∀ x, x ∉ Icc (-π) (3*π/2) → g x = 0 := by
    intro x hx
    have hw : weight x = 0 := by
      by_contra h
      exact hx (weight_support (subset_tsupport weight h))
    simp [g, hw]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, integral_Icc_eq_integral_Ioc,
    ← integral_of_le (by linarith : -π ≤ 3*π/2),
    ← integral_add_adjacent_intervals (hint _ π) (hint _ _), ht,
    ← integral_add_adjacent_intervals (hint _ (-π/2)) (hint _ π), hm,
    integral_sub (hf.intervalIntegrable _ _) (hint _ _),
    ← integral_add_adjacent_intervals (hf.intervalIntegrable (-π) (-π/2)) (hf.intervalIntegrable _ π)]
  abel

lemma bessel_integral (n : ℕ) (z : ℝ) :
    Complex.besselJ n (n * (z : ℂ)) = (2 * (π : ℂ))⁻¹ *
      ∫ x, integrand n z x * weight x := by
  rw [(cylinder_integer_series n _).1, AN15.besselJ_circle, unfold_circle]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold integrand phase
  push_cast
  congr 1
  ring

def angle (z : ℝ) := arccos (1/z)
def curvature (z : ℝ) := √(z^2 - 1)
def slope (z x : ℝ) := 1 - z * cos x

lemma phase_deriv (z x : ℝ) : HasDerivAt (phase z) (slope z x) x :=
  (hasDerivAt_id' x).sub ((hasDerivAt_sin x).const_mul z)

lemma slope_deriv (z x : ℝ) : HasDerivAt (slope z) (z * sin x) x := by
  have h := ((hasDerivAt_cos x).const_mul z).const_sub (1 : ℝ)
  rw [mul_neg, neg_neg] at h
  exact h

variable {z : ℝ}

lemma angle_bounds (hz : 1 < z) : 0 < angle z ∧ angle z < π/2 := by
  have hp : 0 < z := by linarith
  exact ⟨arccos_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith)),
    arccos_lt_pi_div_two.mpr (by positivity)⟩

lemma angle_cos (hz : 1 < z) : cos (angle z) = 1/z := by
  have hp : 0 < z := by linarith
  exact cos_arccos (by linarith [one_div_pos.mpr hp]) ((div_le_iff₀ hp).mpr (by linarith))

lemma angle_sin (hz : 1 < z) : z * sin (angle z) = curvature z := by
  have hp : 0 < z := by linarith
  unfold curvature angle
  rw [sin_arccos, ← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg z)]
  simp only [Real.sqrt_sq hp.le]
  congr 1
  field_simp

lemma critical_iff (hz : 1 < z) {x : ℝ} (hx : x ∈ Icc (-π) (3*π/2)) :
    slope z x = 0 ↔ x = angle z ∨ x = -angle z := by
  have hp : 0 < z := by linarith
  unfold slope
  constructor
  · intro h
    have he : cos x = 1 / z := (eq_div_iff hp.ne').mpr (by linarith)
    have hu : x ≤ π := by
      by_contra! hh
      have := cos_nonpos_of_pi_div_two_le_of_le (show π/2 ≤ x by linarith [pi_pos])
        (show x ≤ π + π/2 by linarith [hx.2])
      linarith [one_div_pos.mpr hp]
    unfold angle
    rw [← he]
    rcases le_total 0 x with h'|h'
    · exact Or.inl (arccos_cos h' hu).symm
    · right
      rw [← cos_neg x, arccos_cos (by linarith) (by linarith [hx.1]), neg_neg]
  · rintro (rfl|rfl) <;> simp only [cos_neg, angle_cos hz] <;> field_simp <;> ring

lemma center_data (hz : 1 < z) :
    weight (angle z) = 1 ∧ weight (-angle z) = 1 ∧
    phase z (angle z) = -(curvature z - angle z) ∧
    phase z (-angle z) = curvature z - angle z ∧
    z * sin (-angle z) = -curvature z ∧ 0 < curvature z := by
  obtain ⟨h,k⟩ := angle_bounds hz
  refine ⟨weight_one ⟨by linarith, by linarith⟩, weight_one ⟨by linarith, by linarith⟩,
    ?_, ?_, ?_, Real.sqrt_pos.mpr (by nlinarith)⟩ <;>
    simp only [phase, sin_neg, mul_neg, angle_sin hz] <;> ring

lemma positive_lower {X : Type} [TopologicalSpace X] {S : Set X} (hc : IsCompact S)
    (f : X → ℝ) (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < f x) :
    ∃ c > 0, ∀ x ∈ S, c ≤ f x := by
  rcases S.eq_empty_or_nonempty with he | hn
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hn hf
  exact ⟨f x,hp x hx,fun _ hy => hm hy⟩

variable {K : Set ℝ}

lemma angle_cont (hk : K ⊆ Ioi 1) : ContinuousOn angle K := by
  apply continuous_arccos.comp_continuousOn
  exact continuousOn_const.div continuousOn_id fun x hx =>
    ne_of_gt (zero_lt_one.trans (hk hx : 1 < x))

lemma separation (hc : IsCompact K) (hk : K ⊆ Ioi 1) :
    ∃ r > 0, ∀ z ∈ K, r ≤ angle z ∧ r ≤ curvature z := by
  obtain ⟨r,hr,h⟩ := positive_lower hc (fun z => min (angle z) (curvature z))
    ((angle_cont hk).inf (g := curvature) (by unfold curvature; fun_prop))
    (fun z hz => lt_min (angle_bounds (hk hz)).1 (center_data (hk hz)).2.2.2.2.2)
  exact ⟨r,hr,fun z hz => le_min_iff.mp (h z hz)⟩

lemma slope_gap (hc : IsCompact K) (hk : K ⊆ Ioi 1) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ z ∈ K, ∀ x ∈ Icc (-π) (3*π/2),
      r ≤ |x - angle z| → r ≤ |x + angle z| → c ≤ |slope z x| := by
  let S := K ×ˢ Icc (-π) (3*π/2)
  let g := fun p : ℝ × ℝ => min |p.2 - angle p.1| |p.2 + angle p.1|
  have ha : ContinuousOn (fun p : ℝ × ℝ => angle p.1) S :=
    (angle_cont hk).comp continuous_fst.continuousOn (fun _ h => h.1)
  have hg : ContinuousOn g S := (continuous_snd.continuousOn.sub ha).abs.inf
    (continuous_snd.continuousOn.add ha).abs
  have hS : IsCompact S := hc.prod isCompact_Icc
  have ht : IsCompact {p ∈ S | r ≤ g p} := hS.of_isClosed_subset (hS.isClosed.isClosed_le continuousOn_const hg) (fun _ h => h.1)
  obtain ⟨c,hc',h⟩ := positive_lower ht (fun p => |slope p.1 p.2|)
    (by unfold slope; fun_prop) (by
      rintro ⟨z,x⟩ ⟨⟨hz,hx⟩,hg'⟩
      apply abs_pos.mpr
      intro he
      change slope z x = 0 at he
      rcases (critical_iff (x := x) (hk hz) hx).mp he with h|h
      · have hh : r ≤ |x - angle z| := (le_min_iff.mp hg').1
        simp [h,hr.not_ge] at hh
      · have hh : r ≤ |x + angle z| := (le_min_iff.mp hg').2
        simp [h,hr.not_ge] at hh)
  exact ⟨c,hc',fun z hz x hx h₁ h₂ => h (z,x) ⟨⟨hz,hx⟩,le_min h₁ h₂⟩⟩

open AN15 AN15.Stationary
abbrev Line := Space 1

def axis : Line ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

def coord := axis.toContinuousLinearEquiv.toContinuousLinearMap

def Φ (z : ℝ) (x : Line) := phase z (coord x)
def amp (x : Line) := weight (coord x)

lemma bessel_osc (n : ℕ) (z : ℝ) :
    Complex.besselJ n (n * (z : ℂ)) = (2 * (π : ℂ))⁻¹ * osc (Φ z) amp n := by
  rw [bessel_integral, ← axis.measurePreserving.integral_comp axis.toHomeomorph.measurableEmbedding
    (fun x => integrand n z x * weight x)]
  unfold osc wave integrand Φ amp
  simp only [Complex.ofReal_natCast]
  rfl

lemma phase_fderiv (z : ℝ) (x : Line) :
    fderiv ℝ (Φ z) x = slope z (coord x) • coord := by
  exact ((phase_deriv z (coord x)).comp_hasFDerivAt x coord.hasFDerivAt).fderiv

lemma phase_hess (z : ℝ) (x u v : Line) :
    hess (fun y => Φ z (x+y)) 0 u v = (z * sin (coord x)) * coord u * coord v := by
  have he : fderiv ℝ (fun y => Φ z (x+y)) =
      fun y => slope z (coord (x+y)) • coord := by
    ext y : 1
    rw [fderiv_comp_add_left, phase_fderiv]
  unfold hess
  rw [he]
  have h := ((slope_deriv z (coord x)).comp_hasFDerivAt x coord.hasFDerivAt).smul_const coord
  rw [fderiv_comp_add_left (f := fun y => slope z (coord y) • coord) x, add_zero]
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp [smul_eq_mul]

@[simp] lemma coord_symm (x : ℝ) : coord (axis.symm x) = x := axis.apply_symm_apply x

lemma coord_inj : Function.Injective coord := axis.injective

lemma regular {x : Line} (hs : slope z (coord x) = 0) (hd : z * sin (coord x) ≠ 0) :
    RegularCenter (fun y => Φ z (x+y)) := by
  refine ⟨by rw [fderiv_comp_add_left, add_zero, phase_fderiv, hs, zero_smul], ?_, ?_⟩
  · intro u v
    rw [phase_hess, phase_hess]
    ring
  · let H := hess (fun y => Φ z (x+y)) 0
    let e := axis.symm 1
    have he : coord e = 1 := coord_symm 1
    have hi : Function.Injective H := by
      intro u v h
      have h' := DFunLike.congr_fun h e
      dsimp only [H] at h'
      rw [phase_hess, phase_hess, he, mul_one, mul_one] at h'
      exact coord_inj (mul_left_cancel₀ hd h')
    have hu : Function.Surjective H := by
      intro f
      refine ⟨axis.symm (f e / (z * sin (coord x))), ?_⟩
      ext v
      have hv : coord v • e = v := coord_inj (by rw [map_smul, he, smul_eq_mul, mul_one])
      dsimp only [H]
      rw [phase_hess, coord_symm, mul_div_cancel₀ _ hd, mul_comm, ← smul_eq_mul,
        ← map_smul, hv]
    exact ⟨ContinuousLinearEquiv.ofBijective H (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hu), rfl⟩

lemma support_amp : tsupport amp ⊆ axis ⁻¹' Icc (-π) (3*π/2) := by
  apply closure_minimal _ (isClosed_Icc.preimage axis.continuous)
  intro x hx
  exact weight_support (subset_tsupport weight (show weight (axis x) ≠ 0 from hx))

lemma amp_compact : HasCompactSupport amp :=
  (axis.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc (a := -π) (b := 3*π/2))).of_isClosed_subset
    (isClosed_tsupport _) support_amp

lemma critical_coord (hz : 1 < z) {x : Line} :
    x ∈ critical (Φ z) amp ↔ coord x = angle z ∨ coord x = -angle z := by
  constructor
  · rintro ⟨hx,hf⟩
    apply (critical_iff (x := coord x) hz (support_amp hx)).mp
    rw [phase_fderiv] at hf
    have he := DFunLike.congr_fun hf (axis.symm 1)
    simpa using he
  · intro h
    have hw : amp x = 1 := by
      unfold amp
      rcases h with h|h
      · rw [h, (center_data hz).1]
      · rw [h, (center_data hz).2.1]
    have hx := subset_tsupport amp (show amp x ≠ 0 by rw [hw]; exact one_ne_zero)
    exact ⟨hx, by rw [phase_fderiv, (critical_iff (x := coord x) hz (support_amp hx)).mpr h, zero_smul]⟩

lemma admissible (hz : 1 < z) : Admissible (Φ z) amp := by
  refine ⟨weight_smooth.comp coord.contDiff, amp_compact, fun x _ =>
    Filter.Eventually.of_forall (fun y => (show ContDiff ℝ ∞ (Φ z) by
      unfold Φ phase; fun_prop).contDiffAt), ?_⟩
  intro x hx
  have h := (critical_coord hz).mp hx
  apply regular ((critical_iff hz (support_amp hx.1)).mpr h)
  have hd := (center_data hz).2.2.2.2.2
  rcases h with h|h <;> rw [h] <;> simp [sin_neg, angle_sin hz, hd.ne']

lemma matrix_entry (z : ℝ) (x : Line) :
    HessMatrix (Φ z) x 0 0 = z * sin (coord x) := by
  have h := hess_inner (Φ z) x (axis.symm 1) (axis.symm 1)
  rw [phase_hess, coord_symm, mul_one, mul_one, ← axis.inner_map_map] at h
  rw [axis.apply_symm_apply, Real.inner_apply, mul_one] at h
  change (HessMatrix (Φ z) x).mulVec (axis.symm 1).ofLp 0 = z * sin (coord x) at h
  simpa [Matrix.mulVec, dotProduct,
    show (axis.symm 1) 0 = 1 from coord_symm 1] using h

lemma signature_one (H : Matrix (Fin 1) (Fin 1) ℝ) :
    hessianSignature H = (if 0 < H 0 0 then 1 else 0) - (if H 0 0 < 0 then 1 else 0) := by
  simp [hessianSignature, Matrix.charpoly, Matrix.charmatrix,
    Multiset.countP_eq_card_filter, Multiset.filter_singleton]
  split_ifs <;> simp_all

def centers (z : ℝ) : Finset Line := by
  classical
  exact {axis.symm (angle z),axis.symm (-angle z)}

lemma centers_eq (hz : 1 < z) : (↑(centers z) : Set Line) = critical (Φ z) amp := by
  classical
  ext x
  rw [critical_coord hz]
  simp [centers, ← axis.apply_eq_iff_eq, show ∀ x, axis x = coord x from fun _ => rfl]

def term (z t : ℝ) (x : Line) : ℂ :=
  ↑(√(2 * π / t)) *
    Complex.exp (I * t * Φ z x + I * π * (hessianSignature (HessMatrix (Φ z) x) : ℂ) / 4) /
      ↑(√|(HessMatrix (Φ z) x).det|)

lemma expansion_bound (hz : 1 < z) {p : ∀ x ∈ centers z, Patch (Φ z) x}
    {C : ℝ} (h : Expansion (Φ z) amp (centers z) p 1 C) (t : ℝ) (ht : 1 ≤ t) :
    ‖osc (Φ z) amp t - ∑ x ∈ centers z, term z t x‖ ≤ C * t ^ (-(3:ℝ)/2) := by
  have he : ∀ j : ↥(centers z), mainTerm (Φ z) amp 1 t j (p j j.property) = term z t j := by
    intro j
    have hj : j.val ∈ critical (Φ z) amp := by rw [← centers_eq hz]; exact j.property
    have ha : amp j = 1 := by
      unfold amp
      rcases (critical_coord hz).mp hj with hj|hj
      · rw [hj,(center_data hz).1]
      · rw [hj,(center_data hz).2.1]
    simp [mainTerm, term, quadraticOpIterate, h.1 j, ha, Real.sqrt_eq_rpow]
  have hh := h.2 t ht
  simp_rw [he] at hh
  rw [Finset.sum_attach] at hh
  norm_num at hh
  convert hh using 3
  ring

lemma term_sum (hz : 1 < z) (t : ℝ) :
    (∑ x ∈ centers z, term z t x) =
    ↑(√(2 * π / t)) / ↑(√(curvature z)) *
    (2 * ↑(cos (t * (curvature z - angle z) - π / 4))) := by
  classical
  have hd := (center_data hz).2.2.2.2.2
  have hn : axis.symm (angle z) ≠ axis.symm (-angle z) :=
    axis.symm.injective.ne (by linarith [(angle_bounds hz).1])
  rw [centers, Finset.sum_pair hn]
  simp only [term, Φ, coord_symm, signature_one, Matrix.det_fin_one, matrix_entry,
    (center_data hz).2.2.1, (center_data hz).2.2.2.1, angle_sin hz,
    (center_data hz).2.2.2.2.1, hd, hd.not_gt, neg_pos, neg_neg_iff_pos,
    abs_neg, abs_of_pos hd, if_false, if_true, sub_zero, zero_sub]
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf


lemma normalized (hz : 1 < z) {t : ℝ} (ht : 0 < t) :
    (2 * (π : ℂ))⁻¹ * (∑ x ∈ centers z, term z t x) =
      ↑(√(2 / (π * t * curvature z)) * cos (t * (curvature z - angle z) - π/4)) := by
  have hd := (center_data hz).2.2.2.2.2
  have h : (2 * π)⁻¹ * (√(2 * π / t) / √(curvature z) * 2) =
      √(2 / (π * t * curvature z)) := by
    have hp := pi_pos
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  rw [term_sum hz, ← h]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

open Metric Filter Topology
lemma family_diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun z => fderiv ℝ (f z))) := by
  exact ContDiff.fderiv (f := fun p : ℝ × E => f p.1)
    (hf.comp (show ContDiff ℝ ∞ (fun p : (ℝ × E) × E => (p.1.1,p.2)) by fun_prop))
    contDiff_snd (by simp)

lemma family_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    Continuous (fun p : ℝ × E => ‖iteratedFDeriv ℝ n (f p.1) p.2‖) := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact hf.continuous.norm
  | succ n ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv]
    exact ih (family_diff hf)

lemma smooth_phase : ContDiff ℝ ∞ (Function.uncurry Φ) := by
  unfold Function.uncurry Φ phase
  fun_prop

lemma hess_inverse_bound {x : Line} (hx : x ∈ critical (Φ z) amp) (hz : 1 < z)
    {r : ℝ} (hr : 0 < r) (hd : r ≤ curvature z) :
    ‖(hess (fun y => Φ z (x+y)) 0).inverse‖ ≤ r⁻¹ := by
  obtain ⟨_,_,e,he⟩ := (admissible hz).2.2.2 x hx
  rw [← he, ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let u := e.symm f
  have hv : |z * sin (coord x)| = curvature z := by
    rcases (critical_coord hz).mp hx with h|h <;>
      simp [h,sin_neg,angle_sin hz,abs_of_pos (hr.trans_le hd)]
  have h := f.le_opNorm (axis.symm 1)
  have hu : f (axis.symm 1) = z * sin (coord x) * coord u := by
    have h' := phase_hess z x u (axis.symm 1)
    rw [← he, coord_symm, mul_one] at h'
    simpa [u] using h'
  rw [hu, norm_mul, Real.norm_eq_abs, hv, axis.symm.norm_map, norm_one, mul_one] at h
  change ‖u‖ ≤ r⁻¹ * ‖f‖
  rw [← axis.norm_map u, ← div_eq_inv_mul, le_div_iff₀ hr, mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans h

lemma matrix_bound {x : Line} (hx : x ∈ critical (Φ z) amp) (hz : 1 < z)
    {r : ℝ} (hr : 0 < r) (hd : r ≤ curvature z) :
    ‖((HessMatrix (Φ z) x)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ r⁻¹ := by
  let H := HessMatrix (Φ z) x
  have hv : |H 0 0| = curvature z := by
    unfold H
    rw [matrix_entry]
    rcases (critical_coord hz).mp hx with h|h <;>
      simp [h,sin_neg,angle_sin hz,abs_of_pos (hr.trans_le hd)]
  have hn : H.det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact abs_pos.mp (hv.symm ▸ hr.trans_le hd)
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0)
    (Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hn))
  have hh : H 0 0 * H⁻¹ 0 0 = 1 := by simpa [Matrix.mul_apply] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖(H⁻¹).toEuclideanLin u‖ ≤ _
  rw [← axis.norm_map, ← axis.norm_map u]
  change ‖(H⁻¹).mulVec u.ofLp 0‖ ≤ r⁻¹ * ‖u 0‖
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs, ← one_div r, le_div_iff₀' hr]
  apply (mul_le_mul_of_nonneg_right (hd.trans_eq hv.symm) (abs_nonneg _)).trans
  rw [← abs_mul, hh, abs_one]

/-- Choose a single bump and translate it to each center. The forward charts send
its support into the common domain of the inverse charts. -/
lemma patch_family {ι : Type} (φ : ι → Line → ℝ) (c : ι → Line)
    (hc : ∀ i, c i ∈ tsupport amp) {b δ : ℝ} (hb : 0 < b) (hd : 0 < δ)
    (hchart : QuadraticCharts (fun i y => φ i (c i + y)) b) :
    ∃ s > 0, ∃ p : ∀ i, Patch (φ i) (c i),
      (∀ i, (p i).r ≤ b ∧ (p i).s = s ∧ tsupport (p i).χ ⊆ ball (c i) δ) ∧
      Bounds (fun i => (p i).χ) (fun _ => univ) ∧
      Bounds (fun i => (p i).X) (fun i => ball 0 (p i).r) := by
  obtain ⟨Y,Z,h0,hY,hZ,hyb,hzb⟩ := hchart
  obtain ⟨a,ha,hab,hm⟩ := uniformRadius (A := Y) hb (half_pos hb) (fun i => (h0 i).1)
    (fun i y hy => (hY i y (ball_subset_closedBall hy)).1.contDiffWithinAt)
    (by
      obtain ⟨C,hC⟩ := hyb 1
      exact ⟨C,fun i y hy => hC i y (ball_subset_closedBall hy)⟩)
  let s := min a δ / 2
  have hs : 0 < s := half_pos (lt_min ha hd)
  have hsa : s < a := (half_lt_self (lt_min ha hd)).trans_le (min_le_left _ _)
  have hsd : s < δ := (half_lt_self (lt_min ha hd)).trans_le (min_le_right _ _)
  let κ : ContDiffBump (0 : Line) := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  let χ := fun i (x : Line) => κ (-c i + x)
  let X := fun i (y : Line) => c i + Z i y
  let W := fun i (x : Line) => Y i (x - c i)
  have sub (i) : tsupport (χ i) ⊆ closedBall (c i) s := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have h := subset_tsupport (⇑κ) (show κ (-c i + x) ≠ 0 from hx)
    rw [κ.tsupport_eq,mem_closedBall,dist_zero_right,add_comm, ← sub_eq_add_neg] at h
    rwa [mem_closedBall,dist_eq_norm]
  have build (i) : ∃ p : Patch (φ i) (c i), p.r = b/2 ∧ p.s = s/2 ∧ p.χ = χ i ∧ p.X = X i := by
    obtain ⟨hy,hd',hi⟩ := h0 i
    have hz := hZ i 0 (mem_ball_self (half_pos hb))
    have hz0 : Z i 0 = 0 :=
      hi (ball_subset_closedBall hz.1) (mem_closedBall_self hb.le) (hz.2.1.trans hy.symm)
    have ht : fderiv ℝ (X i) 0 = ContinuousLinearMap.id ℝ _ := by
      have h1 := ((hY i 0 (mem_closedBall_self hb.le)).1.differentiableAt (by simp)).hasFDerivAt
      rw [hd'] at h1
      have h2 := h1
      rw [← hz0] at h2
      have h3 := h2.comp 0 (hz.2.2.1.differentiableAt (by simp)).hasFDerivAt
      have h4 : id =ᶠ[𝓝 (0 : Line)] Y i ∘ Z i := by
        filter_upwards [ball_mem_nhds _ (half_pos hb)] with y hy' using (hZ i y hy').2.1.symm
      unfold X
      rw [fderiv_const_add]
      exact (h3.congr_of_eventuallyEq h4).unique (hasFDerivAt_id _)
    refine ⟨⟨b/2,half_pos hb,X i,W i,by simp [X,hz0],ht,
      fun y h => contDiffAt_const.add (hZ i y h).2.2.1,?_,?_,?_,χ i,
      κ.contDiff.comp (contDiff_const.add contDiff_id),?_,s/2,half_pos hs,?_⟩,
      rfl,rfl,rfl,rfl⟩
    · intro y h
      simpa [W,X] using (hZ i y h).2.1
    · rintro _ ⟨y,h,rfl⟩
      apply ContDiffAt.comp _ _ (contDiffAt_id.sub contDiffAt_const)
      simpa [X] using (hY i _ (ball_subset_closedBall (hZ i y h).1)).1
    · intro y h
      have hz' := hZ i y h
      simpa [X,quad,hz'.2.1] using (hY i _ (ball_subset_closedBall hz'.1)).2.2
    · intro x hx
      have hu : x - c i ∈ ball (0 : Line) a := by
        simpa [mem_ball,dist_eq_norm] using closedBall_subset_ball hsa (sub i hx)
      have hw := hm i hu
      have he := hi (ball_subset_closedBall (hZ i _ hw).1)
        (ball_subset_closedBall (ball_subset_ball hab hu)) (hZ i _ hw).2.1
      exact ⟨_, hw, by simp [X,he]⟩
    · intro x hx
      apply κ.one_of_mem_closedBall
      rw [add_comm, ← sub_eq_add_neg, mem_closedBall,dist_zero_right]
      exact (show ‖x - c i‖ < s/2 by simpa [mem_ball,dist_eq_norm] using hx).le
  choose p hp using build
  refine ⟨s/2,half_pos hs,p,fun i => ⟨(hp i).1.trans_le (half_le_self hb.le),
    (hp i).2.1,by rw [(hp i).2.2.1]; exact (sub i).trans (closedBall_subset_ball hsd)⟩,?_,?_⟩
  · intro n
    obtain ⟨C,hC⟩ := ((show ContDiff ℝ ∞ (⇑κ) from κ.contDiff).continuous_iteratedFDeriv (m := n) (by simp)).bounded_above_of_compact_support
      (κ.hasCompactSupport.iteratedFDeriv n)
    refine ⟨C,fun i x _ => ?_⟩
    dsimp only
    rw [(hp i).2.2.1]
    unfold χ
    rw [iteratedFDeriv_comp_add_left]
    exact hC _
  · simp_rw [fun i => (hp i).2.2.2, fun i => (hp i).1]
    exact translatedBounds amp_compact.isCompact hc hzb

open private Transport.jetBound.mono from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.TransportIBP
open private partialCoords from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_STATIONARY

abbrev R1 := Transport.Space 1
abbrev toLine := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm

lemma partial_smooth {f : ℝ → R1 → ℂ} (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun z => Transport.partialD 0 (f z))) :=
  (family_diff h).clm_apply (contDiff_const (c := Pi.single 0 1))

lemma jet_bound (hc : IsCompact K) {U : Set R1} (hu : IsCompact U)
    (n : ℕ) (f : ℝ → R1 → ℂ) (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ∃ B : ℝ, ∀ z ∈ K, ∀ x ∈ U, Transport.jetBound B x n (f z) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨B,hB⟩ := (hc.prod hu).exists_bound_of_continuousOn h.continuous.continuousOn
    exact ⟨B,fun z hz x hx => hB (z,x) ⟨hz,hx⟩⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := (hc.prod hu).exists_bound_of_continuousOn h.continuous.continuousOn
    obtain ⟨C,hC⟩ := ih _ (partial_smooth h)
    refine ⟨max B C,fun z hz x hx => ⟨(hB (z,x) ⟨hz,hx⟩).trans (le_max_left _ _),?_⟩⟩
    intro j
    rw [Subsingleton.elim j 0]
    exact Transport.jetBound.mono (hC z hz x hx) (le_max_right _ _)

lemma phase_jet (hc : IsCompact K) :
    ∃ B : ℝ, ∀ z ∈ K, ∀ x ∈ tsupport amp, ∀ j,
      Transport.jetBound B x.ofLp 2 (Transport.partialD j (coords (Φ z))) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun z => coords (Φ z))) :=
    Complex.ofRealCLM.contDiff.comp (smooth_phase.comp
      (show ContDiff ℝ ∞ (fun p : ℝ × R1 => (p.1,toLine p.2)) by fun_prop))
  obtain ⟨B,hB⟩ := jet_bound hc (amp_compact.isCompact.image toLine.symm.continuous) 2 _
    (partial_smooth h)
  refine ⟨B,fun z hz x hx j => ?_⟩
  rw [Subsingleton.elim j 0]
  exact hB z hz _ ⟨x,hx,rfl⟩

lemma phase_energy (z : ℝ) (x : Line) :
    Transport.energy (coords (Φ z)) x.ofLp = |slope z (coord x)|^2 := by
  have h : ContDiff ℝ ∞ (Φ z) := by unfold Φ phase; fun_prop
  unfold Transport.energy
  rw [Fin.sum_univ_one, partialCoords ((h.differentiable (by simp)) _),phase_fderiv]
  change ‖((slope z (coord x) * coord (toLine (Pi.single 0 1)) : ℝ) : ℂ)‖^2 = _
  have he : coord (toLine (Pi.single 0 1)) = 1 := by
    change (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 = 1
    simp
  rw [he,mul_one,Complex.norm_real,Real.norm_eq_abs]

abbrev Index (K : Set ℝ) := Σ i : ↥K, ↥(centers i.val)

lemma index_crit (hk : K ⊆ Ioi 1) (j : Index K) :
    j.2.val ∈ critical (Φ j.1.val) amp := by
  rw [← centers_eq (hk j.1.property)]
  exact j.2.property

lemma charts (hc : IsCompact K) (hk : K ⊆ Ioi 1) {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ z ∈ K, δ ≤ angle z ∧ δ ≤ curvature z) :
    ∃ b > 0, b < 1 ∧ QuadraticCharts
      (fun (j : Index K) y => Φ j.1.val (j.2.val + y)) b := by
  apply quadraticFamily (d := 1) (Index K) (fun j => Φ j.1.val) (fun j => j.2.val) 1 one_pos
  · intro j
    refine ⟨?_,(admissible (hk j.1.property)).2.2.2 _ (index_crit hk j)⟩
    unfold Φ phase
    fun_prop
  · intro n _
    have hU := (amp_compact.isCompact.prod (isCompact_closedBall (0 : Line) 1)).image
      (show Continuous (fun p : Line × Line => p.1 + p.2) by fun_prop)
    obtain ⟨C,hC⟩ := (hc.prod hU).exists_bound_of_continuousOn
      (family_norm smooth_phase n).continuousOn
    refine ⟨C,fun j y hy => ?_⟩
    rw [iteratedFDeriv_comp_add_left]
    have hh := hC (j.1.val,j.2.val+y)
      ⟨j.1.property,⟨(j.2.val,y),⟨(index_crit hk j).1,ball_subset_closedBall hy⟩,rfl⟩⟩
    simpa only [norm_norm] using hh
  · exact ⟨δ⁻¹,fun j => hess_inverse_bound (index_crit hk j) (hk j.1.property) hd
      (hl _ j.1.property).2⟩

lemma dist_centers (hz : 1 < z) (i j : ↥(centers z)) (hne : i ≠ j) :
    angle z + angle z ≤ dist i.val j.val := by
  have hi : i.val ∈ critical (Φ z) amp := by rw [← centers_eq hz]; exact i.property
  have hj : j.val ∈ critical (Φ z) amp := by rw [← centers_eq hz]; exact j.property
  have hn : coord i.val ≠ coord j.val := fun h => hne (Subtype.ext (coord_inj h))
  rw [← axis.isometry.dist_eq, Real.dist_eq]
  change _ ≤ |coord i.val - coord j.val|
  rcases (critical_coord hz).mp hi with h|h <;>
    rcases (critical_coord hz).mp hj with k|k <;> rw [h,k] at hn ⊢
  · contradiction
  · rw [sub_neg_eq_add]; exact le_abs_self _
  · linarith [neg_le_abs (-angle z - angle z)]
  · contradiction

lemma outside {s : ℝ} (x : Line) (h : ∀ j : ↥(centers z), x ∉ ball j.val s) :
    s ≤ |coord x - angle z| ∧ s ≤ |coord x + angle z| := by
  classical
  have hh (a : ℝ) (ha : axis.symm a ∈ centers z) : s ≤ |coord x - a| := by
    have he : s ≤ dist x (axis.symm a) := not_lt.mp (h ⟨_,ha⟩)
    rw [← axis.isometry.dist_eq, axis.apply_symm_apply, Real.dist_eq] at he
    exact he
  exact ⟨hh _ (by simp [centers]),by rw [← sub_neg_eq_add]; exact hh _ (by simp [centers])⟩

/-- Uniform stationary phase with one term at each of the two critical points. -/
lemma uniform_osc (hc : IsCompact K) (hk : K ⊆ Ioi 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
      ‖osc (Φ z) amp t - ∑ x ∈ centers z, term z t x‖ ≤ C * t ^ (-(3:ℝ)/2) := by
  obtain ⟨δ,hd,hl⟩ := separation hc hk
  obtain ⟨b,hb,_,hch⟩ := charts hc hk hd hl
  obtain ⟨s,hs,p,hp,hχ,hX⟩ := patch_family (fun j : Index K => Φ j.1.val)
    (fun j => j.2.val) (fun j => (index_crit hk j).1) hb hd hch
  obtain ⟨m,hm⟩ := stationaryPhaseUniform (tsupport amp) amp_compact.isCompact b 1 le_rfl
  let P := fun (i : ↥K) (x : Line) (hx : x ∈ centers i.val) => p ⟨i,x,hx⟩
  have hh := hm (↥K) (fun i => Φ i.val) (fun _ => amp) (fun i => centers i.val) P
  have hu : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ↥K, Expansion (Φ i.val) amp (centers i.val) (P i) 1 C := by
    apply hh
    · intro i
      refine ⟨admissible (hk i.property),Subset.rfl,centers_eq (hk i.property),?_⟩
      intro u v huv
      apply Disjoint.mono (hp ⟨i,u⟩).2.2 (hp ⟨i,v⟩).2.2
      have ha := (hl i.val i.property).1
      exact ball_disjoint_ball ((add_le_add ha ha).trans (dist_centers (hk i.property) u v huv))
    · refine ⟨2,fun i => ?_⟩
      unfold centers
      exact (Finset.card_insert_le _ _).trans (by simp)
    · exact fun j => (hp j).1
    · exact ⟨δ⁻¹,fun j => matrix_bound (index_crit hk j) (hk j.1.property) hd
        (hl _ j.1.property).2⟩
    · intro n _
      have ha : ContDiff ℝ ∞ amp := weight_smooth.comp coord.contDiff
      obtain ⟨A,hA⟩ := (ha.continuous_iteratedFDeriv (m := n) (by simp)).bounded_above_of_compact_support
        (amp_compact.iteratedFDeriv n)
      exact ⟨A,fun _ x _ => hA x⟩
    · exact fun n _ => hχ n
    · exact fun n _ => hX n
    · obtain ⟨c,hc',hgap⟩ := slope_gap hc hk hs
      obtain ⟨B,hB⟩ := phase_jet hc
      refine ⟨c,B,hc',fun i x hx hout => ⟨?_,hB _ i.property x hx⟩⟩
      have ho := outside (z := i.val) (s := s) x (fun j => by
        rw [← (hp ⟨i,j⟩).2.1]; exact hout j)
      rw [phase_energy]
      exact pow_le_pow_left₀ hc'.le (hgap i.val i.property (coord x) (support_amp hx) ho.1 ho.2) 2
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨C,hC,fun z hz => expansion_bound (hk hz) (h ⟨z,hz⟩)⟩

end JointExpansions.AN14.Debye

namespace JointExpansions.AN14
open Debye

theorem separatedOscillation : Specs.separatedOscillation := by
  intro K hc hk
  obtain ⟨C,hC,h⟩ := uniform_osc hc hk
  refine ⟨‖(2 * (π : ℂ))⁻¹‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro n hn z hz
  have ht : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he := normalized (hk hz) (zero_lt_one.trans_le ht)
  rw [bessel_osc]
  dsimp only [curvature, angle] at he
  dsimp only
  rw [← he, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz n ht) (norm_nonneg _)

end JointExpansions.AN14
