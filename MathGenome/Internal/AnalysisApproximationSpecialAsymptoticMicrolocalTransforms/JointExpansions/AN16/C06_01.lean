import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C06_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FilteredExtension

noncomputable section
open MeasureTheory JointExpansions.AN19 JointExpansions.AN19.SobolevCore
open scoped ENNReal
namespace JointExpansions.AN16.C06_01
set_option maxHeartbeats 600000
variable {n : ℕ} {s : ℝ}

private def ray (p : Direction n × ℝ) : E n := p.2 • p.1.val

private lemma invariant (p : Direction n × ℝ) : ray (signedReflection p) = ray p := by
  simp [ray, signedReflection, antipodal]

private def liftData (b : Direction n × ℝ → ℂ) (x : E n) : ℂ :=
  if h : x ≠ 0 then
    (‖x‖ ^ (((n-1 : ℕ) : ℝ)/2) : ℝ)⁻¹ •
      b (⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩, ‖x‖)
  else 0

private lemma measurable_lift {b : Direction n × ℝ → ℂ} (hb : Measurable b) :
    Measurable (liftData b) := by
  apply measurable_of_measurable_on_compl_singleton 0
  have hn (x : {x : E n // x ≠ 0}) : x.val ≠ 0 := x.property
  have eq : {x : E n | x ≠ 0}.domRestrict (liftData b) = fun x =>
      (‖x.val‖ ^ (((n-1 : ℕ) : ℝ)/2) : ℝ)⁻¹ •
        b (⟨‖x.val‖⁻¹ • x.val, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn x))]⟩, ‖x.val‖) := by
    funext x
    exact dite_eq_left (hn x)
  rw [eq]
  fun_prop

private abbrev filt (f : E n → ℂ) :=
  OffsetFilter.Expected.weighted (((n-1 : ℕ) : ℝ)/2) f

private lemma positive (b : Direction n × ℝ → ℂ) (p : Direction n × ℝ) (hp : 0 < p.2) :
    filt (liftData b) (ray p) = b p := by
  have hr : ‖ray p‖ = p.2 := by simp [ray, norm_smul, abs_of_pos hp]
  have hn := norm_pos_iff.mp (hr.symm ▸ hp : 0 < ‖ray p‖)
  have hv : ‖ray p‖⁻¹ • ray p = p.1.val := by
    rw [hr, ray, inv_smul_smul₀ hp.ne']
  unfold filt OffsetFilter.Expected.weighted liftData
  rw [dite_eq_left hn]
  have he : ∀ h, (⟨‖ray p‖⁻¹ • ray p, h⟩ : Direction n) = p.1 :=
    fun _ => Subtype.ext hv
  rw [he, hr, Prod.mk.eta]
  exact smul_inv_smul₀ (show (p.2 ^ (((n-1 : ℕ) : ℝ)/2) : ℝ) ≠ 0 by positivity) (b p)

private lemma recover [NeZero n] (g : RadonSobolev n s) (hg : g ∈ evenRadon n s) :
    ⇑g =ᵐ[radonSobolevMeasure n s] filt (liftData g) ∘ ray := by
  have he : radonReflection n s g = g := sub_eq_zero.mp hg
  have hs := FiberHilbert.reflection.1 n s g
  rw [he] at hs
  have hz : ∀ᵐ p ∂radonSobolevMeasure n s, p.2 ≠ 0 := by
    refine Filter.Eventually.filter_mono (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _)) ?_
    let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
    exact Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ t ∂offsetVolume, t ≠ 0 by
      simp [ae_iff, offsetVolume])
  filter_upwards [hs,hz] with p h hp
  rcases hp.lt_or_gt with hneg|hpos
  · change g p = filt _ (ray p)
    rw [← invariant p, positive _ _ (neg_pos.mpr hneg)]
    exact h
  · exact (positive _ _ hpos).symm

private lemma density_bound (hn : 2 ≤ n) (s : ℝ) (f : E n → ℂ) (x : E n) (hx : x ≠ 0) :
    offsetDensity n s ‖x‖ * ‖f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (FiberPolar.weight 1 n x) *
        (offsetDensity 1 s ‖x‖ * ‖filt f x‖ₑ ^ 2) := by
  have hd : offsetDensity n s ‖x‖ ≤ offsetDensity 1 s ‖x‖ := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega))
  have hk : (‖x‖ ^ (((n-1 : ℕ) : ℝ)/2))^2 = ‖x‖ ^ (n-1) := by
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
  change _ ≤ ENNReal.ofReal (‖x‖ ^ (n-1))⁻¹ *
    (_ * ‖(‖x‖ ^ (((n-1 : ℕ) : ℝ)/2) : ℝ) • f x‖ₑ ^ 2)
  rw [enorm_smul, mul_pow, Real.enorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_pow (by positivity), hk, mul_left_comm (offsetDensity _ _ _),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

private lemma finite (hn : 2 ≤ n) (g : RadonSobolev n s) (f : E n → ℂ)
    (mf : Measurable f) (h : ⇑g =ᵐ[radonSobolevMeasure n s] filt f ∘ ray) :
    FiberHilbert.energy s f < ⊤ := by
  have : NeZero n := ⟨by omega⟩
  let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
  let q := fun x : E n => offsetDensity 1 s ‖x‖ * ‖filt f x‖ₑ ^ 2
  have mq : Measurable q := by unfold q filt OffsetFilter.Expected.weighted offsetDensity; fun_prop
  have mr : Measurable (ray (n := n)) := by unfold ray; fun_prop
  have mm : Measurable (filt f ∘ ray) := by
    apply Measurable.comp _ mr
    unfold filt OffsetFilter.Expected.weighted
    fun_prop
  have eq : ‖g‖ₑ ^ 2 = 2 * ∫⁻ x, ENNReal.ofReal (FiberPolar.weight 1 n x) * q x := by
    rw [Lp.enorm_def, eLpNorm_congr_ae h, FiberHilbert.square mm.aestronglyMeasurable,
      radonSobolevMeasure, lintegral_withDensity_eq_lintegral_mul _ (by unfold offsetDensity; fun_prop)
        (mm.enorm.pow_const 2)]
    have hr (p : Direction n × ℝ) : ‖ray p‖ = ‖p.2‖ := by simp [ray,norm_smul]
    simp only [Pi.mul_apply, Function.comp_apply, ← hr]
    change (∫⁻ p, q (ray p) ∂(surfaceMeasure n).prod offsetVolume) = _
    rw [lintegral_prod (fun p => q (ray p)) (mq.comp mr).aemeasurable]
    exact ((FiberPolar.lines hn).1 q mq).2
  refine lt_of_le_of_lt ?_ (show ‖g‖ₑ ^ 2 < ⊤ from ENNReal.pow_lt_top enorm_lt_top)
  rw [eq, two_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  apply lintegral_mono_ae
  filter_upwards [show ∀ᵐ x : E n ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  exact density_bound hn s f x hx

theorem range : Expected.range := by
  intro n hn s e T hT
  have : NeZero n := ⟨by omega⟩
  ext g
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨f,hf⟩ := (e v).property
    have ht := hT (e v) f hf
    rw [Equiv.symm_apply_apply] at ht
    change radonReflection n s (T v) - T v = 0
    apply sub_eq_zero.mpr
    apply Lp.ext
    refine (FiberHilbert.reflection.1 n s (T v)).trans ?_
    refine ((signedReflection_preserving n s).quasiMeasurePreserving.ae_eq_comp ht).trans ?_
    refine Filter.EventuallyEq.trans ?_ ht.symm
    exact Filter.Eventually.of_forall fun p => congrArg (filt f) (invariant p)
  · intro hg
    have h := recover g hg
    have mf := measurable_lift (Lp.stronglyMeasurable g).measurable
    obtain ⟨u,hu⟩ := (FiberHilbert.inversion s _ mf).1.mp (finite hn g _ mf h)
    exact ⟨e.symm u, Lp.ext ((hT u _ hu).trans h.symm)⟩

theorem result : Expected.result :=
  ⟨FilteredExtension.planes, FilteredExtension.lines, FilteredExtension.radon, range⟩

end JointExpansions.AN16.C06_01
