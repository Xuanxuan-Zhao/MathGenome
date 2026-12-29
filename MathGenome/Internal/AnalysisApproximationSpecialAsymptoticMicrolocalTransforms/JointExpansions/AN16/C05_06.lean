import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneSlices
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OffsetFilter
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Complex
open P102.Specs.U3.TemperedFourier (Induces regularLp_value)
namespace JointExpansions.AN16.C05_06
open FiberPolar PlaneSlices
open private liftData lift_regular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneSlices
open private transforms from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OffsetFilter
open private area_pos area_fin from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberPolar

set_option maxHeartbeats 900000
variable {d n : ℕ}
local notation "τ" => (2 * (Real.pi : ℂ))

private lemma fiber (hd : 1 ≤ d) (hn : d < n) (f : SchwartzMap (E n) ℂ)
    (V : Plane d n) (x : E n) :
    Td f V ((planeOffset V).orthogonalProjectionOnto x) =
      (τ ^ (n-d))⁻¹ * ∫ η : planeOffset V,
        exp (I * (dot x η.val : ℂ)) * fourier f η.val := by
  have hr : Module.finrank ℝ (planeOffset V) = n-d := by
    have h := V.space.finrank_add_finrank_orthogonal
    rw [V.rank, finrank_euclideanSpace_fin] at h
    change Module.finrank ℝ V.spaceᗮ = _
    omega
  let e : E (n-d) ≃ₗᵢ[ℝ] planeOffset V :=
    (stdOrthonormalBasis ℝ (E (n-d))).equiv (stdOrthonormalBasis ℝ (planeOffset V))
      (finCongr (by rw [hr]; simp [E]))
  have hc : Continuous (Td f V) := by
    have h := (lift_regular (PlaneSliceIdentity.uniform hd hn f)).1
    have h' := h.comp (show Continuous (fun y : planeOffset V => (V,y.val)) by fun_prop)
    simpa only [Function.comp_def, liftData,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using h'
  have hi : Integrable (Td f V) := by
    have ha := FiberVolume.addition V.space
    unfold euclideanVolume subspaceVolume at ha
    have h := (ha.integrable_comp_of_integrable f.integrable).integral_prod_right
    have he : Td f V = fun y => ∫ z : V.space, f (z.val + y.val) := by
      funext y
      unfold Td subspaceVolume
      simp only [add_comm y.val]
    rw [he]
    exact h
  have hs : OffsetFilter.Expected.fiberFourier (Td f V) =
      fun η => fourier f η.val := funext (PlaneSliceIdentity.slice hd hn f V)
  have ht := (transforms e (Td f V)).1
  rw [hs] at ht
  have hj : Integrable (fourier (Td f V ∘ e)) := by
    rw [ht]
    obtain ⟨g,hg⟩ := (FourierScale.schwartz f).1
    rw [← hg]
    let L := (planeOffset V).subtypeₗᵢ.comp e.toLinearIsometry
    exact (SchwartzMap.compCLMOfAntilipschitz ℂ
      L.toContinuousLinearMap.hasTemperateGrowth L.isometry.antilipschitzWith g).integrable
  let y := (planeOffset V).orthogonalProjectionOnto x
  have h := ((FourierScale.l1 (Td f V ∘ e)
    (e.measurePreserving.integrable_comp_of_integrable hi)).2.2.2 hj).2
    (e.symm y) (hc.comp e.continuous).continuousAt
  rw [ht, (transforms e (fun η => fourier f η.val)).2,
    Function.comp_apply, Function.comp_apply, e.apply_symm_apply] at h
  rw [h, OffsetFilter.Expected.fiberInverse, hr]
  unfold y dot
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

private lemma weightedHat (hd : 1 ≤ d) (hn : d < n) (f : SchwartzMap (E n) ℂ) :
    Integrable (fun ξ => weight (n-d) n ξ • fourier f ξ) := by
  obtain ⟨g,hg⟩ := (FourierScale.schwartz f).1
  rw [← hg]
  have h := weighted_integrable (d := n-d) (by omega) (by omega) g 0
  simpa only [Function.comp_def, weight, zero_sub, neg_neg, norm_neg] using
    ((volume.measurePreserving_sub_left (0 : E n)).integrable_comp_of_integrable h)

private lemma nonzero (hd : 1 ≤ d) (hn : d < n) : constant d n ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n-d) := ⟨by omega⟩
  have h := ENNReal.toReal_pos (ENNReal.div_pos (area_pos (n-d)) (area_fin n)).ne'
    (ENNReal.div_ne_top (area_fin (n-d)) (area_pos n))
  unfold constant
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast
    (show (2:ℝ) * Real.pi ≠ 0 by positivity))) (ofReal_ne_zero.mpr h.ne')

private lemma spectrum_eq (hn : d < n) (f : SchwartzMap (E n) ℂ) :
    spectrum d f = fun ξ => constant d n * (weight (n-d) n ξ • fourier f ξ) := by
  funext ξ
  rw [spectrum, weight, Nat.sub_sub_self hn.le, real_smul, mul_assoc]

private lemma pointwise (hd : 1 ≤ d) (hn : d < n) (W : Plane d n)
    (f : SchwartzMap (E n) ℂ) :
    backproject W (Td f) = inverseFourier (spectrum d f) := by
  funext x
  let p := fun ξ : E n => exp (I * (dot x ξ : ℂ))
  let q := fun ξ : E n => p ξ * fourier f ξ
  have hp : Continuous p := by unfold p dot; fun_prop
  have hq : Continuous q := hp.mul (FourierScale.l1 f f.integrable).1
  have he : (fun ξ => weight (n-d) n ξ • q ξ) =
      fun ξ => p ξ * (weight (n-d) n ξ • fourier f ξ) := by
    funext ξ
    rw [mul_smul_comm]
  have hi : Integrable (fun ξ => weight (n-d) n ξ • q ξ) := by
    rw [he]
    refine (weightedHat hd hn f).bdd_mul (c := 1) hp.aestronglyMeasurable ?_
    filter_upwards [] with ξ
    simp [p, norm_exp, mul_re]
  have h := ((offsets hd hn W).2 q hq.stronglyMeasurable hi).2
  have hV (V : Plane d n) : Td f V ((planeOffset V).orthogonalProjectionOnto x) =
      (τ ^ (n-d))⁻¹ * ∫ η : planeOffset V, q η.val ∂subspaceVolume (planeOffset V) :=
    fiber hd hn f V x
  unfold backproject
  simp_rw [hV]
  rw [integral_const_mul, h, he, real_smul, inverseFourier, spectrum_eq hn]
  change _ = (τ ^ n)⁻¹ * ∫ ξ, p ξ * (constant d n *
    (weight (n-d) n ξ • fourier f ξ)) ∂euclideanVolume n
  simp_rw [mul_left_comm (p _) (constant d n)]
  rw [integral_const_mul, constant, show τ ^ n = τ ^ (n-d) * τ ^ d by
    rw [← pow_add, Nat.sub_add_cancel hn.le]]
  have ht : τ ≠ 0 := by exact_mod_cast (show (2:ℝ) * Real.pi ≠ 0 by positivity)
  field_simp

theorem result : Expected.result := by
  refine ⟨PlaneSliceIdentity.uniform, PlaneSliceIdentity.slice, PlaneSliceIdentity.frequency,
    PlaneSliceIdentity.injective, PlaneSlices.adjoint, PlaneSlices.normal, ?_⟩
  intro d n hd hn W f
  have hc := nonzero hd hn
  have hi : Integrable (spectrum d f) := by
    rw [spectrum_eq hn]
    exact (weightedHat hd hn f).const_mul _
  have he := pointwise hd hn W f
  have : NeZero n := ⟨by omega⟩
  have ha : (fun ξ => ((‖ξ‖ ^ d : ℝ) : ℂ) / constant d n * spectrum d f ξ)
      =ᵐ[volume] fourier f := by
    filter_upwards [Measure.ae_ne volume (0 : E n)] with ξ hξ
    have hz : (‖ξ‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    unfold spectrum
    push_cast
    field_simp
  refine ⟨hc, hi, he, ha, ?_⟩
  let S := regularLp_value (memLp_one_iff_integrable.mpr hi).toLp
  let F := regularLp_value (memLp_one_iff_integrable.mpr f.integrable).toLp
  let U := inverseFourierDual S
  obtain ⟨hs,_,hu⟩ := TemperedTransform.l1 _ hi
  obtain ⟨hf,hF,_⟩ := TemperedTransform.l1 _ f.integrable
  have hU : fourierDual U = S := ((TemperedTransform.dual n).2.2 S).2
  rw [he]
  refine ⟨U,F,hu, hU.symm ▸ hs, hf, ?_⟩
  apply (OffsetFilter.symbol _ _ _).mpr
  let G := fun ξ => (constant d n)⁻¹ * spectrum d f ξ
  refine Or.inl (Or.inl ⟨Or.inr (by omega), G, ?_, ?_⟩)
  · intro φ
    simp only [G, mul_assoc]
    refine ⟨(hs φ).1.const_mul _, ?_⟩
    change (constant d n)⁻¹ * fourierDual U φ = _
    rw [hU, integral_const_mul, (hs φ).2]
  · intro φ
    have hφ : (fun ξ => OffsetFilter.Expected.weighted d G ξ * φ ξ) =ᵐ[volume]
        fun ξ => fourier f ξ * φ ξ := by
      filter_upwards [ha] with ξ hξ
      simp only [OffsetFilter.Expected.weighted, Real.rpow_natCast, G,
        ← mul_assoc, ← div_eq_mul_inv]
      rw [hξ]
    exact ⟨(hF φ).1.congr hφ.symm, (hF φ).2.trans (integral_congr_ae hφ.symm)⟩

end JointExpansions.AN16.C05_06
