import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiPairing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiData
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Module

noncomputable section
open MeasureTheory Complex Filter
open Specs.AN06.Fourier (L2)
open private pull pull_ae pull_inner pull_comp scaleMem dil from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
namespace JointExpansions.AN19.SemiPairing
open FourierScale
variable {d : ℕ}
private def c (d : ℕ) (h : SemiParam) : ℝ := (2 * Real.pi * h.val) ^ (-(d : ℝ) / 2)
private lemma csq (d : ℕ) (h : SemiParam) :
    (c d h : ℂ)^2 = ((2 * (Real.pi : ℂ))^d)⁻¹ * ((h.val : ℂ)^d)⁻¹ := by
  have hp := h.property.1
  unfold c
  rw [← ofReal_pow, ← Real.rpow_mul_natCast (by positivity)]
  simp only [Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow]
  push_cast
  ring

private lemma cnz (d : ℕ) (h : SemiParam) : (c d h : ℂ) ≠ 0 := by
  have hp := h.property.1
  unfold c
  exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'

private def dilationL2 (d : ℕ) (h : SemiParam) : L2 d ≃ₗ[ℂ] L2 d where
  toFun := pull (inv_ne_zero h.property.1.ne')
  invFun := pull h.property.1.ne'
  left_inv := pull_comp _ _ (inv_mul_cancel₀ h.property.1.ne')
  right_inv := pull_comp _ _ (mul_inv_cancel₀ h.property.1.ne')
  map_add' f g := by
    apply ext_inner_right ℂ
    intro y
    rw [← pull_comp (inv_ne_zero h.property.1.ne') h.property.1.ne'
      (mul_inv_cancel₀ h.property.1.ne') y, inner_add_left, pull_inner, pull_inner,
      pull_inner, inner_add_left, smul_add]
  map_smul' a f := by
    apply ext_inner_right ℂ
    intro y
    rw [← pull_comp (inv_ne_zero h.property.1.ne') h.property.1.ne'
      (mul_inv_cancel₀ h.property.1.ne') y, inner_smul_left, pull_inner, pull_inner,
      inner_smul_left, Complex.real_smul, Complex.real_smul, RingHom.id_apply, mul_left_comm]

private lemma invD (h : SemiParam) (f : E d → ℂ) (x : E d) :
    (c d h : ℂ)⁻¹ * inverseFourier (fun y => f (h.val • y)) x =
      semiInverseFourier h f x := by
  have hp := h.property.1
  unfold semiInverseFourier semiFourier inverseFourier fourier euclideanVolume
  change _ = (c d h : ℂ) * _
  have e := Measure.integral_comp_smul volume
    (fun y : E d => exp (-I * ↑(dot y (h.val⁻¹ • -x))) * f y) h.val
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul] at e
  have q : (fun y : E d => exp (I * ↑(dot x y)) * f (h.val • y)) =
      fun y => exp (-I * ↑(dot (h.val • y) (h.val⁻¹ • -x))) * f (h.val • y) := by
    funext y
    simp only [dot, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
      mul_neg, inv_mul_cancel_left₀ hp.ne', real_inner_comm x y, ofReal_neg, neg_mul, neg_neg]
  rw [q, e, ← mul_assoc, ← mul_assoc, ofReal_inv, ofReal_pow, mul_assoc _ _ ((_ : ℂ)^d)⁻¹, ← csq, sq,
    inv_mul_cancel_left₀ (cnz d h)]

/-- The normalized transform and its inverse on L² agree with both integral formulas. -/
theorem unitary : Expected.unitary := by
  intro d h
  obtain ⟨T, hT, ip⟩ := FourierScale.plancherel d
  let A := (T.toLinearEquiv.trans (dilationL2 d h)).trans
    (LinearEquiv.smulOfNeZero ℂ (L2 d) (c d h : ℂ) (cnz d h))
  have hp := h.property.1
  have iso : ∀ x y, inner ℂ (A x) (A y) = inner ℂ x y := by
    intro x y
    change inner ℂ ((c d h : ℂ) • pull (inv_ne_zero hp.ne') (T x))
      ((c d h : ℂ) • pull (inv_ne_zero hp.ne') (T y)) = _
    rw [inner_smul_left, inner_smul_right, pull_inner, inv_pow, inv_inv,
      abs_of_pos (by positivity), Complex.real_smul, ofReal_pow, conj_ofReal,
      ← mul_assoc, ← sq, csq, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero d (ofReal_ne_zero.mpr hp.ne'))]
    exact (ip y x).symm
  refine ⟨A.isometryOfInner iso, ?_⟩
  intro f hf hi
  constructor
  · let r := inv_ne_zero hp.ne'
    refine (Lp.coeFn_smul (c d h : ℂ) (pull r (T hf.toLp))).trans ?_
    filter_upwards [pull_ae r (T hf.toLp),
      (Measure.quasiMeasurePreserving_smul volume r).ae (hT f hf hi).1] with x hx hy
    change (c d h : ℂ) * _ = _
    rw [hx, hy]
    rfl
  · have he : pull hp.ne' hf.toLp = (scaleMem hp.ne' hf).toLp := by
      apply Lp.ext
      refine (pull_ae hp.ne' hf.toLp).trans (EventuallyEq.trans ?_
        (scaleMem hp.ne' hf).coeFn_toLp.symm)
      exact (Measure.quasiMeasurePreserving_smul volume hp.ne').ae hf.coeFn_toLp
    change ⇑(T.symm ((dilationL2 d h).symm ((c d h : ℂ)⁻¹ • hf.toLp))) =ᵐ[volume] _
    rw [map_smul, map_smul]
    change ⇑((c d h : ℂ)⁻¹ • T.symm (pull hp.ne' hf.toLp)) =ᵐ[volume] _
    rw [he]
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(hT _ (scaleMem hp.ne' hf) (hi.comp_smul hp.ne')).2] with x hx
    exact (congrArg ((c d h : ℂ)⁻¹ * ·) hx).trans (invD h f x)

open scoped FourierTransform ComplexConjugate Topology
local notation "S" => SchwartzMap (E d) ℂ
/- Rescale each test function once. The two factors of the difference-variable
   slice are then translates, so all derivative estimates are uniform in the centre. -/
private def left : S →L[ℝ] S :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dil (-(2 : ℝ)⁻¹) (by norm_num))
private def right : S →L[ℝ] S :=
  (SchwartzMap.postcompCLM conjCLE.toContinuousLinearMap).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dil (2 : ℝ)⁻¹ (by norm_num)))

private def slice (u v : S) (x : E d) : S :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
    (SchwartzMap.compSubConstCLM ℂ ((2:ℝ) • x) (left u))
    (SchwartzMap.compSubConstCLM ℂ (-((2:ℝ) • x)) (right v))

private lemma slice_eq (u v : S) (x s : E d) :
    slice u v x s = hermitian (u (x - (2:ℝ)⁻¹ • s)) (v (x + (2:ℝ)⁻¹ • s)) := by
  rw [hermitian, RCLike.inner_apply]
  change u ((-(2:ℝ)⁻¹) • (s - (2:ℝ) • x)) *
    conj (v ((2:ℝ)⁻¹ • (s - -((2:ℝ) • x)))) = _
  rw [show (-(2:ℝ)⁻¹) • (s - (2:ℝ) • x) = x - (2:ℝ)⁻¹ • s by module,
    show (2:ℝ)⁻¹ • (s - -((2:ℝ) • x)) = x + (2:ℝ)⁻¹ • s by module]

private lemma wt (h : SemiParam) (u v : S) (x ξ : E d) :
    weylTest h u v (x,ξ) = fourier (slice u v x) (-(h.val⁻¹) • ξ) := by
  unfold weylTest fourier
  apply integral_congr_ae
  filter_upwards [] with s
  rw [slice_eq]
  simp only [dot, real_inner_smul_right, div_eq_mul_inv]
  push_cast
  ring_nf

private def W (x : E d) : ℝ := (1 + ‖x‖)^(d+1)
private lemma wp (x : E d) : 0 < W x := by unfold W; positivity
private lemma wi (d : ℕ) : Integrable (fun x : E d => (W x)⁻¹) := by
  have hi := integrable_one_add_norm (μ := (volume : Measure (E d))) (r := ((d+1 : ℕ) : ℝ))
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self d)
  convert hi using 1
  funext x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

/- Decay of the two factors supplies separate integrable weights in s and x. -/
private lemma weights (s x : E d) :
    W s * W x ≤ (1 + ‖s - (2:ℝ) • x‖)^(2*(d+1)) *
      (1 + ‖s - -((2:ℝ) • x)‖)^(2*(d+1)) := by
  let a := s - (2:ℝ) • x
  let b := s - -((2:ℝ) • x)
  have ha := norm_add_le a b
  have hb := norm_sub_le b a
  rw [show a+b = (2:ℝ) • s by unfold a b; module, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ha
  rw [show b-a = (4:ℝ) • x by unfold a b; module, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at hb
  have e : 1 + ‖s‖ ≤ (1+‖a‖)*(1+‖b‖) := by nlinarith [norm_nonneg s, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have f : 1 + ‖x‖ ≤ (1+‖a‖)*(1+‖b‖) := by nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  unfold W
  rw [← mul_pow, ← mul_pow, pow_mul, sq]
  gcongr

private def P (n : ℕ) (u : S) : ℝ :=
  2^(2*(d+1)-1) * (SchwartzMap.seminorm ℝ 0 n u + SchwartzMap.seminorm ℝ (2*(d+1)) n u)

private lemma pc (n : ℕ) : Continuous (P (d:=d) n) :=
  continuous_const.mul (((schwartz_withSeminorms ℝ (E d) ℂ).continuous_seminorm (0,n)).add
    ((schwartz_withSeminorms ℝ (E d) ℂ).continuous_seminorm (2*(d+1),n)))

private lemma pb (n : ℕ) (u : S) (s : E d) :
    (1+‖s‖)^(2*(d+1)) * ‖iteratedFDeriv ℝ n u s‖ ≤ P n u := by
  unfold P
  apply (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg s) _) (norm_nonneg _)).trans
  rw [mul_assoc, add_mul, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ u n s)
    (SchwartzMap.le_seminorm ℝ _ _ u s)) (by positivity)

private def B (n : ℕ) (p : S × S) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * P i (left p.1) * P (n-i) (right p.2)

private lemma bc (n : ℕ) : Continuous (B (d:=d) n) := by
  unfold B
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul
    ((pc i).comp (left.continuous.comp continuous_fst))).mul
    ((pc (n-i)).comp (right.continuous.comp continuous_snd))

private lemma sb (n : ℕ) (p : S × S) (x s : E d) :
    W s * W x * ‖iteratedFDeriv ℝ n (slice p.1 p.2 x) s‖ ≤ B n p := by
  have h := norm_iteratedFDeriv_mul_le
    (f := fun s => left p.1 (s - (2:ℝ) • x)) (g := fun s => right p.2 (s - -((2:ℝ) • x)))
    ((SchwartzMap.compSubConstCLM ℂ ((2:ℝ) • x) (left p.1)).smooth ⊤)
    ((SchwartzMap.compSubConstCLM ℂ (-((2:ℝ) • x)) (right p.2)).smooth ⊤)
    s (n:=n) (by simp)
  apply (mul_le_mul (weights s x) h (norm_nonneg _) (by positivity)).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [iteratedFDeriv_comp_sub]
  have hl := pb i (left p.1) (s - (2:ℝ) • x)
  have hr := pb (n-i) (right p.2) (s - -((2:ℝ) • x))
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (n.choose i))) hr
    (by positivity) (mul_nonneg (by positivity) (le_trans (by positivity) hl)))
  exact le_of_eq (by ring)

private def C (n : ℕ) (p : S × S) : ℝ :=
  2^n * ∑ i ∈ Finset.range (n+1), B i p * ∫ s : E d, (W s)⁻¹

private lemma cc (n : ℕ) : Continuous (C (d:=d) n) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => (bc i).mul continuous_const)

/- Apply the Fourier derivative estimate at output derivative order zero. -/
private lemma cb (n : ℕ) (p : S × S) (x w : E d) :
    W x * (‖w‖^n * ‖𝓕 (⇑(slice p.1 p.2 x)) w‖) ≤ C n p := by
  let f := slice p.1 p.2 x
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K:=⊤) (N:=⊤) (k:=0) (n:=n)
    (f.smooth _) (fun i j _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f i j)
    le_top le_top w
  simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul,
    Finset.sum_product, Finset.sum_range_one] at h
  apply (mul_le_mul_of_nonneg_left h (wp x).le).trans
  unfold C
  rw [mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  have hi := SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f 0 i
  simp only [pow_zero, one_mul] at hi
  refine integral_mono (hi.const_mul _) ((wi d).const_mul _) fun s => ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (wp s), mul_comm _ (W s), ← mul_assoc]
  exact sb i p x s

private def H (p : S × S) : ℝ := 2^d * (C 0 p + C (d+1) p)
private lemma hc : Continuous (H (d:=d)) := continuous_const.mul ((cc 0).add (cc _))

private def r (h : SemiParam) : ℝ := (2 * Real.pi)⁻¹ * -h.val⁻¹
private lemma rn (h : SemiParam) : r h ≠ 0 :=
  mul_ne_zero (inv_ne_zero (by positivity)) (neg_ne_zero.mpr (inv_ne_zero h.property.1.ne'))

private lemma hb (h : SemiParam) (p : S × S) (z : Phase d) :
    ‖weylTest h p.1 p.2 z‖ ≤ H p * ((W z.1)⁻¹ * (W (r h • z.2))⁻¹) := by
  rcases z with ⟨x,ξ⟩
  rw [wt, (FourierScale.scaling _ _).1, smul_smul]
  let w := r h • ξ
  change ‖𝓕 (⇑(slice p.1 p.2 x)) w‖ ≤ H p * ((W x)⁻¹ * (W w)⁻¹)
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos (wp x) (wp w))]
  have h₁ := cb 0 p x w
  rw [pow_zero, one_mul] at h₁
  have h₂ := cb (d+1) p x w
  have e := add_pow_le zero_le_one (norm_nonneg w) (d+1)
  rw [one_pow, Nat.add_sub_cancel] at e
  rw [mul_comm, mul_assoc, mul_left_comm]
  refine (mul_le_mul_of_nonneg_right e (mul_nonneg (wp x).le (norm_nonneg _))).trans ?_
  rw [mul_assoc, add_mul, one_mul, mul_left_comm (‖w‖ ^ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

private lemma phnorm (t : ℝ) : ‖exp (I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma innerInt (h : SemiParam) (u v : S) (z : Phase d) :
    Integrable (fun s : E d => exp (I * ↑(dot s z.2 / h.val)) *
      hermitian (u (z.1 - (2:ℝ)⁻¹ • s)) (v (z.1 + (2:ℝ)⁻¹ • s))) := by
  simp_rw [← slice_eq]
  refine (slice u v z.1).integrable.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable; unfold dot; fun_prop
  · filter_upwards [] with s
    rw [norm_mul, phnorm, one_mul]

private lemma wtmeas (h : SemiParam) (u v : S) :
    StronglyMeasurable (weylTest h u v) := by
  let F := fun p : Phase d × E d => exp (I * ↑(dot p.2 p.1.2 / h.val)) *
    hermitian (u (p.1.1 - (2:ℝ)⁻¹ • p.2)) (v (p.1.1 + (2:ℝ)⁻¹ • p.2))
  have e : Continuous F := by unfold F hermitian dot; fun_prop
  exact e.stronglyMeasurable.integral_prod_right' (ν := volume)

private lemma ev (y : E d) : Continuous (fun u : S => u y) :=
  (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E d) ℂ).continuous.eval_const y

private lemma wtc (h : SemiParam) (z : Phase d) :
    Continuous (fun p : S × S => weylTest h p.1 p.2 z) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  unfold weylTest euclideanVolume
  refine continuousAt_of_dominated (bound := fun s => (W s)⁻¹ * ((B 0 p + 1) / W z.1))
    (Eventually.of_forall fun q => (innerInt h q.1 q.2 z).aestronglyMeasurable)
    ?_ ((wi d).mul_const _) ?_
  · filter_upwards [(bc 0).continuousAt.eventually (gt_mem_nhds (lt_add_one (B 0 p)))] with q hq
    filter_upwards [] with s
    rw [norm_mul, phnorm, one_mul, ← slice_eq, ← div_eq_inv_mul, le_div_iff₀ (wp s),
      le_div_iff₀ (wp z.1), mul_assoc, mul_comm]
    have e := sb 0 q z.1 s
    rw [norm_iteratedFDeriv_zero] at e
    exact e.trans (le_of_lt hq)
  · filter_upwards [] with s
    exact (continuous_const.mul (((ev _).comp continuous_snd).inner (𝕜 := ℂ)
      ((ev _).comp continuous_fst))).continuousAt

private lemma symBound {a : SemiParam → Phase d → ℂ} (ha : IsSemiSymbol a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h z, ‖a h z‖ ≤ M := by
  obtain ⟨M,hM⟩ := ha.2 0
  simp only [norm_iteratedFDeriv_zero] at hM
  exact ⟨|M|, abs_nonneg _, fun h z => (hM h z).trans (le_abs_self _)⟩

/-- Absolute convergence in each integration and joint Schwartz continuity at fixed h. -/
theorem pairing : Expected.pairing := by
  intro d a ha h
  obtain ⟨M,hM,hm⟩ := symBound ha
  let w := fun z : Phase d => (W z.1)⁻¹ * (W (r h • z.2))⁻¹
  have iw : Integrable w (volume.prod volume) := (wi d).mul_prod ((wi d).comp_smul (rn h))
  have bound (p : SchwartzMap (E d) ℂ × SchwartzMap (E d) ℂ) (z : Phase d) :
      ‖a h z * weylTest h p.1 p.2 z‖ ≤ M * H p * w z := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hm h z) (hb h p z) (norm_nonneg _) hM
  have hi (u v : SchwartzMap (E d) ℂ) : Integrable (fun z => a h z * weylTest h u v z) (volume.prod volume) :=
    (iw.const_mul (M * H (u,v))).mono'
      (((ha.1 h).continuous.stronglyMeasurable.mul (wtmeas h u v)).aestronglyMeasurable)
      (Eventually.of_forall (bound (u,v)))
  refine ⟨fun u v => ⟨innerInt h u v, hi u v⟩, ?_⟩
  unfold weylPairing euclideanVolume
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro p
  refine continuousAt_of_dominated (bound := fun z => M * (H p + 1) * w z)
    (Eventually.of_forall fun q => (hi q.1 q.2).aestronglyMeasurable)
    ?_ (iw.const_mul _) (Eventually.of_forall fun z => (continuous_const.mul (wtc h z)).continuousAt)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (H p)))] with q hq
  filter_upwards [] with z
  exact (bound q z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hq) hM)
    (mul_nonneg (inv_nonneg.mpr (wp _).le) (inv_nonneg.mpr (wp _).le)))


private lemma marginal (h : SemiParam) (u v : S) (x : E d) :
    (((2 * Real.pi * h.val)^d : ℝ) : ℂ)⁻¹ * (∫ ξ, weylTest h u v (x,ξ)) =
      hermitian (u x) (v x) := by
  let f := slice u v x
  have e := congrFun (FourierScale.schwartz f).2.2.1 0
  simp [inverseFourier, dot, euclideanVolume] at e
  have q := Measure.integral_comp_smul volume (fourier f) (-h.val⁻¹)
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos h.property.1,
    inv_pow, inv_inv, Complex.real_smul] at q
  simp_rw [wt]
  rw [q, ← mul_assoc]
  push_cast
  rw [mul_pow, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (ofReal_ne_zero.mpr h.property.1.ne')),
    e]
  simp [f, slice_eq]

/-- The frequency marginal gives multiplication by a position symbol. -/
theorem position : Expected.position := by
  intro d b ha h u v
  have hi := ((pairing ha h).1 u v).2
  unfold weylPairing l2Pairing euclideanVolume
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_const_mul, mul_left_comm, marginal, hermitian, hermitian, RCLike.inner_apply,
    RCLike.inner_apply, mul_assoc]

/- The centre and difference coordinates are inverted by two volume-preserving shears. -/
private def coord (z : Phase d) : Phase d :=
  (z.1 - (2:ℝ)⁻¹ • z.2, z.1 + (2:ℝ)⁻¹ • z.2)

private lemma mp (d : ℕ) :
    MeasurePreserving (coord (d:=d)) (volume.prod volume) (volume.prod volume) := by
  have e : MeasurePreserving (fun p : Phase d => (p.1, p.2 - (2:ℝ)⁻¹ • p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun s x => x - (2:ℝ)⁻¹ • s)
      (by fun_prop) (Eventually.of_forall fun s => map_sub_right_eq_self volume _)
  have he := (measurePreserving_prod_add volume volume).comp
    (Measure.measurePreserving_swap.comp (e.comp Measure.measurePreserving_swap))
  convert he using 1
  funext p
  apply Prod.ext
  · rfl
  · change p.1 + (2:ℝ)⁻¹ • p.2 = p.1 - (2:ℝ)⁻¹ • p.2 + p.2
    module

private def K (h : SemiParam) (ξ y : E d) : ℂ := exp (-I * ↑(dot y (h.val⁻¹ • ξ)))
private lemma kn (h : SemiParam) (ξ y : E d) : ‖K h ξ y‖ = 1 := by
  unfold K
  rw [neg_mul, ← mul_neg, ← ofReal_neg, phnorm]

private lemma ki (h : SemiParam) (ξ : E d) (u : S) :
    Integrable (fun y => K h ξ y * u y) := by
  refine u.integrable.mono ?_ (Eventually.of_forall fun y => by rw [norm_mul, kn, one_mul])
  apply Continuous.aestronglyMeasurable
  unfold K dot
  fun_prop

private lemma ke (h : SemiParam) (ξ x s : E d) :
    exp (I * ↑(dot s ξ / h.val)) =
      K h ξ (x - (2:ℝ)⁻¹ • s) * conj (K h ξ (x + (2:ℝ)⁻¹ • s)) := by
  unfold K dot
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, map_neg, conj_I, conj_ofReal, real_inner_smul_right, inner_sub_left,
    inner_add_left, real_inner_smul_left]
  push_cast
  ring_nf

private lemma freqMarginal (h : SemiParam) (u v : S) (ξ : E d) :
    (∫ x, weylTest h u v (x,ξ)) =
      fourier u (h.val⁻¹ • ξ) * conj (fourier v (h.val⁻¹ • ξ)) := by
  let F := fun z : Phase d => K h ξ z.1 * u z.1 * conj (K h ξ z.2 * v z.2)
  have hi : Integrable F (volume.prod volume) := (ki h ξ u).mul_prod (conjCLE.toContinuousLinearMap.integrable_comp (ki h ξ v))
  have eq : (∫ x, weylTest h u v (x,ξ)) = ∫ z, F (coord z) ∂volume.prod volume := by
    rw [integral_prod (fun z => F (coord z)) ((mp d).integrable_comp_of_integrable hi)]
    apply integral_congr_ae
    filter_upwards [] with x
    apply integral_congr_ae
    filter_upwards [] with s
    simp only [F, coord, Function.comp_apply, hermitian, RCLike.inner_apply, map_mul, ke h ξ x s]
    ring
  have hm : AEStronglyMeasurable F (Measure.map coord (volume.prod volume)) := by
    rw [(mp d).map_eq]
    exact hi.aestronglyMeasurable
  rw [eq, ← integral_map (mp d).measurable.aemeasurable hm, (mp d).map_eq]
  unfold F
  rw [integral_prod_mul (fun x => K h ξ x * u x) (fun x => conj (K h ξ x * v x)), integral_conj]
  rfl


private lemma invK (h : SemiParam) (x ξ : E d) :
    exp (-I * ↑(dot ξ (h.val⁻¹ • -x))) = conj (K h ξ x) := by
  unfold K dot
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, conj_I, conj_ofReal, real_inner_smul_right, inner_neg_right,
    real_inner_comm x ξ]
  push_cast
  ring_nf

private lemma dual (h : SemiParam) {f : E d → ℂ} (hf : Integrable f) (v : S) :
    l2Pairing (semiInverseFourier h f) v =
      (c d h : ℂ) * ∫ ξ, f ξ * conj (fourier v (h.val⁻¹ • ξ)) := by
  let F := fun z : Phase d => conj (K h z.2 z.1) * f z.2 * conj (v z.1)
  have hi : Integrable F (volume.prod volume) := by
    refine (v.integrable.mul_prod hf).mono ?_ ?_
    · have hk : Continuous (fun z : Phase d => conj (K h z.2 z.1)) := by
        unfold K dot
        fun_prop
      exact (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).mul
        (show Continuous (fun z : Phase d => conj (v z.1)) by fun_prop).aestronglyMeasurable
    · filter_upwards [] with z
      simp only [F, norm_mul, norm_conj, kn, mul_one, mul_comm, le_refl]
  have e : l2Pairing (semiInverseFourier h f) v =
      (c d h : ℂ) * ∫ z, F z ∂volume.prod volume := by
    unfold l2Pairing euclideanVolume
    rw [integral_prod _ hi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [hermitian, RCLike.inner_apply, semiInverseFourier, semiFourier, fourier,
      euclideanVolume, F, invK, integral_mul_const, c]
    rw [mul_assoc]
  rw [e, integral_prod_symm _ hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold fourier euclideanVolume
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [F, K, map_mul]
  ring

/-- The position marginal gives the normalized semiclassical Fourier multiplier. -/
theorem momentum : Expected.momentum := by
  intro d b ha h u v
  have hi := ((pairing ha h).1 u v).2
  obtain ⟨M, _, hm⟩ := symBound ha
  obtain ⟨g,hg⟩ := (FourierScale.schwartz u).1
  have hu : Integrable (semiFourier h u) := by
    unfold semiFourier
    rw [← hg]
    exact (g.integrable.comp_smul (inv_ne_zero h.property.1.ne')).const_mul _
  have hb' : Continuous (b h) := (ha.1 h).continuous.comp
    (show Continuous (fun ξ : E d => ((0 : E d),ξ)) by fun_prop)
  have hf : Integrable (fun ξ => b h ξ * semiFourier h u ξ) :=
    hu.bdd_mul hb'.aestronglyMeasurable (Eventually.of_forall fun ξ => hm h (0,ξ))
  unfold semiMultiplier weylPairing euclideanVolume
  rw [dual h hf v, integral_prod_symm _ hi, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [integral_const_mul, freqMarginal]
  have e : (((2 * Real.pi * h.val)^d : ℝ) : ℂ)⁻¹ = (c d h : ℂ)^2 := by
    rw [csq, mul_pow]
    push_cast
    ring
  rw [e]
  change _ = (c d h : ℂ) * (b h ξ * ((c d h : ℂ) * fourier u (h.val⁻¹ • ξ)) *
    conj (fourier v (h.val⁻¹ • ξ)))
  ring

end JointExpansions.AN19.SemiPairing
