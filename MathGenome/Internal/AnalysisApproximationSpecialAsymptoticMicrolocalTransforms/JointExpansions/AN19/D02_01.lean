import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Module

noncomputable section
open MeasureTheory Complex Filter
open Specs.AN06.Fourier (L2)
open private slice slice_eq wt phnorm wtmeas W wi r rn hb H from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
namespace JointExpansions.AN19.D02_01
open SemiPairing
variable {d : ℕ}

private lemma shifted (h : SemiParam) (v : E d) (f g : SchwartzMap (E d) ℂ) (x : E d) :
    (((2 * Real.pi * h.val)^d : ℝ) : ℂ)⁻¹ *
      (∫ ξ, exp (I * ↑(dot v ξ)) * weylTest h f g (x,ξ)) =
      slice f g x (-h.val • v) := by
  let F := fun η => exp (I * ↑(dot (-h.val • v) η)) * fourier (slice f g x) η
  have e : ((2 * (Real.pi : ℂ))^d)⁻¹ * (∫ η, F η) = _ :=
    congrFun (FourierScale.schwartz (slice f g x)).2.2.1 (-h.val • v)
  have q := Measure.integral_comp_smul volume F (-h.val⁻¹)
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos h.property.1,
    inv_pow, inv_inv, Complex.real_smul] at q
  have he (ξ : E d) : exp (I * ↑(dot v ξ)) * weylTest h f g (x,ξ) = F (-h.val⁻¹ • ξ) := by
    unfold F dot
    rw [wt, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, neg_mul_neg,
      mul_inv_cancel₀ h.property.1.ne', one_mul]
  simp_rw [he]
  rw [q, ← mul_assoc]
  push_cast
  rw [mul_pow, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (ofReal_ne_zero.mpr h.property.1.ne')), e]

private def action (h : SemiParam) (l : Phase d) (f : E d → ℂ) (x : E d) :=
  exp (I * ↑(dot l.1 (x + (h.val / 2) • l.2))) * f (x + h.val • l.2)

private lemma formula (h : SemiParam) (l : Phase d) (f g : SchwartzMap (E d) ℂ) :
    weylPairing h (fun z => exp (I * ↑(dot l.1 z.1 + dot l.2 z.2))) f g =
      l2Pairing (action h l f) g := by
  have hi : Integrable (fun z : Phase d =>
      exp (I * ↑(dot l.1 z.1 + dot l.2 z.2)) * weylTest h f g z) (volume.prod volume) := by
    refine (((wi d).mul_prod ((wi d).comp_smul (rn h))).const_mul (H (f,g))).mono' ?_ ?_
    · exact ((show Continuous (fun z : Phase d =>
        exp (I * ↑(dot l.1 z.1 + dot l.2 z.2))) by unfold dot; fun_prop).stronglyMeasurable.mul
        (wtmeas h f g)).aestronglyMeasurable
    · filter_upwards [] with z
      rw [norm_mul, phnorm, one_mul]
      exact hb h (f,g) z
  unfold weylPairing l2Pairing euclideanVolume
  rw [integral_prod _ hi, ← integral_const_mul,
    ← integral_add_right_eq_self (fun x => hermitian (action h l f x) (g x)) (-(h.val / 2) • l.2)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [ofReal_add, mul_add, exp_add, mul_assoc]
  rw [integral_const_mul, mul_left_comm, ← mul_assoc (2 : ℝ) Real.pi, shifted, slice_eq]
  unfold action
  rw [show x + -(h.val / 2) • l.2 + (h.val / 2) • l.2 = x by module,
    show x + -(h.val / 2) • l.2 + h.val • l.2 = x - (2:ℝ)⁻¹ • (-h.val • l.2) by module,
    show x + (2:ℝ)⁻¹ • (-h.val • l.2) = x + -(h.val / 2) • l.2 by module,
    hermitian, hermitian, RCLike.inner_apply, RCLike.inner_apply, mul_assoc]

private lemma mem (h : SemiParam) (l : Phase d) (f : L2 d) :
    MemLp (action h l f) 2 volume := by
  have hf := (Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume (h.val • l.2))
  refine hf.of_le ?_ ?_
  · exact (show Continuous (fun x : E d =>
      exp (I * ↑(dot l.1 (x + (h.val / 2) • l.2)))) by unfold dot; fun_prop).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
  · filter_upwards [] with x
    simp [action]

private def op (h : SemiParam) (l : Phase d) (f : L2 d) : L2 d :=
  (mem h l f).toLp _

private lemma rep (h : SemiParam) (l : Phase d) (f : L2 d) :
    ⇑(op h l f) =ᵐ[volume] action h l f := (mem h l f).coeFn_toLp

private lemma isom (h : SemiParam) (l : Phase d) (f : L2 d) :
    ‖op h l f‖ = ‖f‖ := by
  have mp := measurePreserving_add_right volume (h.val • l.2)
  rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_comp_measurePreserving (Lp.memLp f).aestronglyMeasurable mp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable
    ((Lp.memLp f).comp_measurePreserving mp).aestronglyMeasurable
  filter_upwards [rep h l f] with x hx
  simp [hx, action]

private lemma compose (h : SemiParam) (l m : Phase d) (f : L2 d) :
    op h l (op h m f) =
      exp (I * ↑(h.val * (dot l.2 m.1 - dot l.1 m.2) / 2)) • op h (l + m) f := by
  apply Lp.ext
  refine (rep h l _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [(measurePreserving_add_right volume (h.val • l.2)).quasiMeasurePreserving.ae
    (rep h m f), rep h (l+m) f] with x hx hy
  change op h m f (x + h.val • l.2) = _ at hx
  simp only [Pi.smul_apply, smul_eq_mul, hy, action, hx, Prod.fst_add, Prod.snd_add,
    smul_add, add_assoc, ← mul_assoc, ← exp_add]
  congr 2
  simp only [dot, inner_add_left, inner_add_right, real_inner_smul_right]
  rw [real_inner_comm l.2 m.1]
  push_cast
  ring

private lemma cancel (h : SemiParam) (l : Phase d) (f : L2 d) : op h l (op h (-l) f) = f := by
  have hz : op h (0 : Phase d) f = f := by
    apply Lp.ext
    refine (rep h 0 f).trans ?_
    filter_upwards [] with x
    simp [action, dot]
  rw [compose, add_neg_cancel, hz]
  simp [dot, real_inner_comm l.2 l.1]

private def unit (h : SemiParam) (l : Phase d) : L2 d ≃ₗᵢ[ℂ] L2 d where
  toFun := op h l
  invFun := op h (-l)
  left_inv f := by simpa only [neg_neg] using cancel h (-l) f
  right_inv := cancel h l
  norm_map' := isom h l
  map_add' f g := by
    apply Lp.ext
    refine (rep h l _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [(measurePreserving_add_right volume (h.val • l.2)).quasiMeasurePreserving.ae
      (Lp.coeFn_add f g), rep h l f, rep h l g] with x hx hf hg
    change (f + g) (x + h.val • l.2) = _ at hx
    simp only [Pi.add_apply, hf, hg, action, hx, mul_add]
  map_smul' a f := by
    apply Lp.ext
    refine (rep h l _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [(measurePreserving_add_right volume (h.val • l.2)).quasiMeasurePreserving.ae
      (Lp.coeFn_smul a f), rep h l f] with x hx hf
    change (a • f) (x + h.val • l.2) = _ at hx
    simp only [RingHom.id_apply, Pi.smul_apply, hf, action, hx, smul_eq_mul, mul_left_comm]

theorem waves : Expected.waves := by
  intro d h
  refine ⟨formula h, unit h, ?_, compose h, ?_⟩
  · intro l f hf
    refine (rep h l hf.toLp).trans ?_
    filter_upwards [(measurePreserving_add_right volume (h.val • l.2)).quasiMeasurePreserving.ae
      hf.coeFn_toLp] with x hx
    change (MemLp.toLp f hf) (x + h.val • l.2) = _ at hx
    exact congrArg (exp (I * ↑(dot l.1 (x + (h.val / 2) • l.2))) * ·) hx
  · intro l
    ext f
    rfl

end JointExpansions.AN19.D02_01
