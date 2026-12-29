import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_QUADRATIC_STATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TraceTail
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D03_04
noncomputable section
open Complex MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN19.PeriodicTrace
open AN15 TraceTail
open Specs.AN06.Fourier.PoissonSummation (latticePoint)
variable {n : ℕ}
private abbrev H (n : ℕ) (t : ℝ) := (-2*t) • (1 : Matrix (Fin n) (Fin n) ℝ)
private lemma lin (c : ℝ) (y : E n) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin y = c • y := by
  exact congrArg (WithLp.toLp 2) (by rw [Matrix.smul_mulVec, Matrix.one_mulVec] :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec y.ofLp = c • y.ofLp)

private lemma invH {t : ℝ} (ht : t ≠ 0) :
    (H n t)⁻¹ = (-2*t)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  letI := invertibleOfNonzero (show -2*t ≠ 0 by exact mul_ne_zero (by norm_num) ht)
  rw [H, Matrix.inv_smul _ _ (by simp), invOf_eq_inv]
  simp

private lemma herm (t : ℝ) : (H n t).IsHermitian :=
  Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])

private lemma signature {t : ℝ} (ht : t ≠ 0) :
    (hessianSignature (H n t) : ℂ) = -(n : ℂ) * Real.sign t := by
  let e := herm (n := n) t
  have eq (i : Fin n) : e.eigenvalues i = -2*t := by
    have g := Fresnel.eig e i
    apply smul_left_injective ℝ (e.eigenvectorBasis.toBasis.ne_zero i)
    exact g.symm.trans (lin (-2*t) _)
  rw [Fresnel.sig e]
  change (∑ i, (Real.sign (e.eigenvalues i) : ℂ)) = _
  simp_rw [eq]
  rcases ht.lt_or_gt with h|h
  · simp [Real.sign_of_pos (show 0 < -(2*t) by linarith), Real.sign_of_neg h]
  · simp [Real.sign_of_neg (show -(2*t) < 0 by linarith), Real.sign_of_pos h]

private lemma detH {t : ℝ} (ht : t ≠ 0) : (H n t).det ≠ 0 := by
  rw [H, Matrix.det_smul]
  simp [ht]

private lemma coeff {t : ℝ} (ht : t ≠ 0) {b : E n → ℂ} (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) (k : ℕ) :
    quadraticOpIterate (H n t) k b 0 =
    (↑((-2*t)⁻¹ : ℝ) : ℂ)^k * quadraticOpIterate 1 k b 0 := by
  rw [FourierMoments.coefficient _ (herm t).isSymm (isUnit_iff_ne_zero.mpr (detH ht)) b hb hc,
      FourierMoments.coefficient _ (by simp [Matrix.IsSymm]) (by simp) b hb hc,
      invH ht, mul_left_comm _ ((2 * (π : ℂ)) ^ n)⁻¹]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← mul_assoc, ← mul_pow, ← ofReal_mul]
  simp [Matrix.smul_apply, Finset.mul_sum, mul_assoc]

private lemma translated (a : E n → ℂ) (x ξ : E n) :
    ‖fourier (fun y => a (y+x)) ξ‖ = ‖fourier a ξ‖ := by
  have eq : fourier (fun y => a (y+x)) ξ =
      exp (I * (dot x ξ : ℂ)) * fourier a ξ := by
    unfold fourier euclideanVolume
    conv_rhs => rhs; rw [← integral_add_right_eq_self _ x]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [← mul_assoc, ← exp_add]
    unfold dot
    rw [inner_add_left, ofReal_add]
    ring_nf
  rw [eq, norm_mul, norm_exp]
  simp

private lemma pref {t h : ℝ} (ht : t ≠ 0) (hh : 0 < h) :
    (↑((2 * π / h⁻¹) ^ ((n : ℝ) / 2) : ℝ) *
      exp (I * π * ↑(hessianSignature (H n t)) / 4) / ↑(Real.sqrt |(H n t).det|)) =
      factor n t h := by
  have e : Real.sqrt |(H n t).det| = (2*|t|)^((n : ℝ)/2) := by
    rw [H, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_pow,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul (by positivity), div_eq_mul_one_div (n : ℝ)]
  rw [e, signature ht, mul_div_right_comm, ← ofReal_div,
    ← Real.div_rpow (by positivity) (by positivity),
    show 2 * π / h⁻¹ / (2 * |t|) = π*h/|t| by rw [div_inv_eq_mul]; ring, factor]
  ring_nf

private lemma shifted (a : E n → ℂ) (L v t h : ℝ) (ht : t ≠ 0) (j : Fin n → ℤ) :
    term a L v t h j = phase L v t h j *
      ∫ y, exp (I * (h⁻¹ : ℝ) * ↑(dot y ((H n t).toEuclideanLin y)) / 2) *
        a (y + center L t j) := by
  unfold term phase
  rw [← integral_add_right_eq_self _ (center L t j), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc, ← exp_add]
  congr 2
  unfold dot center H
  rw [lin, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  push_cast
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  simp only [div_eq_mul_inv]
  field_simp
  ring

private def weight (a : E n → ℂ) (J : ℕ) (L t : ℝ) :=
  (L/(2*π))^n * (π/|t|)^((n:ℝ)/2) *
    (((2 * π) ^ n)⁻¹ / (2 ^ J * J.factorial) * |(-2*t)⁻¹| ^ J *
     ∫ ξ : E n, ‖ξ‖ ^ (2 * J) * ‖fourier a ξ‖)

private lemma localBound {a : E n → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {J : ℕ} (hJ : 1 ≤ J) {L t h : ℝ} (v : ℝ) (hL : 0 < L) (ht : t ≠ 0)
    (hh : 0 < h) (j : Fin n → ℤ) :
    scale n L h * ‖term a L v t h j - factor n t h *
      (phase L v t h j * series a J t h (center L t j))‖ ≤
    weight a J L t * h ^ ((J : ℝ) - n/2) := by
  let b := fun y => a (y + center L t j)
  have hb : ContDiff ℝ ∞ b := ha.comp (contDiff_id.add contDiff_const)
  have hbc : HasCompactSupport b := hc.comp_homeomorph (Homeomorph.addRight _)
  obtain ⟨R,he,hr⟩ := quadraticStationary (H n t) (herm t) (detH ht)
    b hb hbc J hJ h⁻¹ (by positivity)
  rw [pref ht hh] at he
  have e (k : ℕ) : (I / 2) ^ k / (k.factorial * ((h⁻¹ : ℝ) : ℂ) ^ k) *
       quadraticOpIterate (H n t) k b 0 =
       (-I * h / (4*t))^k / k.factorial * quadraticOpIterate 1 k b 0 := by
    rw [coeff ht hb hbc]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow, ← mul_assoc]
    ring_nf
    rw [mul_assoc _ ((-1 / 2 : ℂ)^k), ← mul_pow]
    norm_num
    left
    rw [← mul_pow]
    norm_num
  simp_rw [e] at he
  have hnorm : ‖((H n t)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ |(-2*t)⁻¹| := by
    rw [invH ht]
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro x
    change ‖Matrix.toEuclideanLin _ x‖ ≤ _
    rw [lin, norm_smul, Real.norm_eq_abs]
  have hm : 0 ≤ ∫ ξ : E n, ‖ξ‖ ^ (2 * J) * ‖fourier a ξ‖ :=
    integral_nonneg fun _ => by positivity
  dsimp only [b] at hr
  simp_rw [translated, inv_pow, inv_inv] at hr
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hnorm J) (by positivity)) hm)
  rw [shifted a L v t h ht j, he]
  change scale n L h * ‖phase L v t h j * (factor n t h *
    (series a J t h (center L t j) + R)) - _‖ ≤ _
  rw [show phase L v t h j * (factor n t h * (series a J t h (center L t j) + R)) -
        factor n t h * (phase L v t h j * series a J t h (center L t j)) =
        phase L v t h j * factor n t h * R by ring, norm_mul, norm_mul]
  have hp : ‖phase L v t h j‖ = 1 := by
    unfold phase
    rw [mul_comm I, norm_exp_ofReal_mul_I]
  have hf : ‖factor n t h‖ = (π*h/|t|)^((n:ℝ)/2) := by
    rw [factor, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp [mul_re, mul_im]
  rw [hp, one_mul, hf]
  unfold scale weight
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' (by positivity))
    (by positivity)).trans
  rw [← div_div, div_pow, mul_div_right_comm π h, Real.mul_rpow (by positivity) hh.le,
    show (J:ℝ) - n/2 = J + (n:ℝ)/2 - n by ring,
    Real.rpow_sub hh, Real.rpow_add hh, Real.rpow_natCast, Real.rpow_natCast]
  exact le_of_eq (by ring)

private lemma outside {a : E n → ℂ} {x : E n} (hx : x ∉ tsupport a)
    (J : ℕ) (t h : ℝ) : series a J t h x = 0 := by
  have part {b : E n → ℂ} (hb : b =ᶠ[nhds 0] 0) (i : Fin n) :
      coordPartial i b =ᶠ[nhds 0] 0 := by
    filter_upwards [hb.fderiv (𝕜 := ℝ)] with y hy
    simp [coordPartial, hy]
  have van (k : ℕ) : quadraticOpIterate 1 k (fun y => a (y+x)) =ᶠ[nhds 0] 0 := by
    induction k with
    | zero =>
      have g : Filter.Tendsto (fun y => y+x) (nhds 0) (nhds x) := by
        simpa using (show Continuous (fun y : E n => y+x) by fun_prop).tendsto 0
      exact (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto g
    | succ k ih =>
      unfold quadraticOpIterate at *
      rw [Function.iterate_succ_apply']
      have u := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
        (show ∀ᶠ y in nhds 0, coordPartial i (coordPartial j _) y = 0 from part (part ih j) i)
      filter_upwards [u] with y hy
      simp [quadraticOp, hy]
  exact Finset.sum_eq_zero fun k _ => by rw [(van k).eq_of_nhds, Pi.zero_apply, mul_zero]

private lemma returns (L t : ℝ) (ht : t ≠ 0) (x : E n) :
    (∃ j : Fin n → ℤ, (2*t) • x = L • latticePoint j) ↔ ∃ j, x = center L t j := by
  have neg (j : Fin n → ℤ) : latticePoint (-j) = -latticePoint j := by
    ext i
    simp [latticePoint]
  have eq (j : Fin n → ℤ) : (2*t) • center L t j = L • latticePoint (-j) := by
    rw [center, smul_smul, mul_div_cancel₀ _ (by exact mul_ne_zero two_ne_zero ht),
      neg, neg_smul, smul_neg]
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨-j, ?_⟩
    have h2 := eq (-j)
    rw [neg_neg, ← hj] at h2
    exact ((smul_right_injective (E n) (show (2:ℝ)*t ≠ 0 from mul_ne_zero two_ne_zero ht)) h2).symm
  · rintro ⟨j,rfl⟩
    exact ⟨-j, eq j⟩

private lemma cutoff {a : E n → ℂ} (hc : HasCompactSupport a) {T : Set ℝ}
    (hT : IsCompact T) (hz : 0 ∉ T) {L : ℝ} (hL : 0 < L) (R : ℝ) :
    ∃ s : Finset (Fin n → ℤ), ∀ j ∉ s, R < ‖latticePoint j‖ ∧
      ∀ t ∈ T, center L t j ∉ tsupport a := by
  let f : ℝ × E n → E n := fun p => (-(2*p.1)/L) • p.2
  obtain ⟨B,hB⟩ := (hT.prod hc).exists_bound_of_continuousOn
    (f := f) (by unfold f; fun_prop)
  refine ⟨(finite_ball (n := n) (max R B)).toFinset, fun j hj => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le, max_lt_iff] at hj
  refine ⟨hj.1, fun t ht hx => ?_⟩
  have ht0 : t ≠ 0 := fun e => hz (e ▸ ht)
  have g := hB (t, center L t j) ⟨ht,hx⟩
  change ‖(-(2*t)/L) • center L t j‖ ≤ B at g
  rw [center, smul_smul, show -(2*t)/L * (-L/(2*t)) = 1 by field_simp, one_smul] at g
  exact hj.2.not_ge g

private lemma continuousWeight (a : E n → ℂ) (J : ℕ) (L : ℝ) {T : Set ℝ} (hz : 0 ∉ T) :
    ContinuousOn (weight a J L) T := by
  intro t ht
  have ht0 : t ≠ 0 := fun e => hz (e ▸ ht)
  apply ContinuousAt.continuousWithinAt
  unfold weight
  fun_prop (disch := first | positivity | simp [ht0])

set_option maxHeartbeats 800000 in
theorem periodicTrace : Expected.periodicTrace := by
  intro n hn a ha hc L v hL T hT hz
  have nz (t : ℝ) (ht : t ∈ T) : t ≠ 0 := fun e => hz (e ▸ ht)
  have full (J : ℕ) (hJ : 1 ≤ J) :
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖trace a L v t h - expansion a J L v t h‖ ≤ C * h ^ ((J : ℝ) - n/2) := by
    obtain ⟨R,_,_,_,tailBound⟩ := tail hn a ha hc L v hL T hT hz
    obtain ⟨C,hC,hb⟩ := tailBound J
    obtain ⟨s,hs⟩ := cutoff hc hT hz hL R
    obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn (continuousWeight a J L hz)
    refine ⟨s.card * |B| + C, by positivity, fun t ht h hh h1 => ?_⟩
    obtain ⟨_,_,hsum,idn⟩ := TraceTail.identity hn a ha hc L v t h hL hh
    let f := term a L v t h
    let g := fun j : Fin n → ℤ => phase L v t h j * series a J t h (center L t j)
    have hg : ∑' j, g j = ∑ j ∈ s, g j := by
      apply tsum_eq_sum
      intro j hj
      unfold g
      rw [outside ((hs j hj).2 t ht), mul_zero]
    have hf : Summable f := hsum.of_norm
    let U := (↑s : Set (Fin n → ℤ))ᶜ
    let V := {j : Fin n → ℤ | R < ‖latticePoint j‖}
    let emb : U → V := fun j => ⟨j.val, (hs j.val j.property).1⟩
    have embinj : Function.Injective emb := fun _ _ e => Subtype.ext (congrArg (fun j : V => j.val) e)
    have hsc : 0 ≤ scale n L h := by unfold scale; positivity
    let p := h ^ ((J : ℝ) - n/2)
    have far : scale n L h * ‖∑' j : U, f j.val‖ ≤ C * p := by
      apply le_trans _ ((hb t ht h hh h1).trans (mul_le_mul_of_nonneg_left
        (show h^J ≤ p by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by simp; positivity)) hC.le))
      apply mul_le_mul_of_nonneg_left _ hsc
      apply (norm_tsum_le_tsum_norm (hsum.subtype U)).trans
      exact (hsum.subtype U).tsum_le_tsum_of_inj emb embinj (fun _ _ => norm_nonneg _)
        (fun _ => le_rfl) (hsum.subtype V)
    have near : scale n L h * ‖∑ j ∈ s, (f j - factor n t h * g j)‖ ≤
        s.card * |B| * p := by
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hsc).trans
      rw [Finset.mul_sum]
      have bw := (le_abs_self (weight a J L t)).trans
        ((show |weight a J L t| ≤ B from hB t ht).trans (le_abs_self B))
      calc
        _ ≤ ∑ _j ∈ s, |B| * p := Finset.sum_le_sum fun j _ =>
          (localBound ha hc hJ v hL (nz t ht) hh j).trans
            (mul_le_mul_of_nonneg_right bw (by positivity))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    change ‖trace a L v t h - (scale n L h : ℂ) * factor n t h * ∑' j, g j‖ ≤ _
    rw [idn, hg, Complex.real_smul, ← hf.sum_add_tsum_compl (s := s),
      mul_assoc, ← mul_sub, add_sub_right_comm, Finset.mul_sum, ← Finset.sum_sub_distrib,
      norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hsc, add_mul]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hsc).trans
    rw [mul_add]
    exact add_le_add near far
  refine ⟨fun t ht => returns L t (nz t ht), full, ?_, ?_⟩
  · intro t _ h
    simp [expansion, series, quadraticOpIterate]
  intro hno N
  obtain ⟨C,hC,hb⟩ := full (N+n) (by omega)
  refine ⟨C,hC,fun t ht h hh h1 => ?_⟩
  have hv (j : Fin n → ℤ) : center L t j ∉ tsupport a := by
    intro hj
    obtain ⟨k,hk⟩ := (returns L t (nz t ht) _).mpr ⟨j,rfl⟩
    exact hno t ht _ hj k hk
  have g := hb t ht h hh h1
  simp [expansion, outside (hv _)] at g
  apply g.trans
  rw [← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)])

end JointExpansions.AN19.PeriodicTrace
