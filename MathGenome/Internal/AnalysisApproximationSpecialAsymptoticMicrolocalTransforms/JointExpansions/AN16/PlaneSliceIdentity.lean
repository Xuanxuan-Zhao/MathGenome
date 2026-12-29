import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneSliceIdentity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneFrames
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale

open MeasureTheory JointExpansions.AN19
open scoped InnerProductSpace
namespace JointExpansions.AN16.PlaneSliceIdentity

theorem uniform : Expected.uniform := by
  intro d n hd hn f
  exact (PlaneFrames.regularity hd hn f).2.2.1

theorem slice : Expected.slice := by
  intro d n _ _ f V η
  let phase := fun x : E n => Complex.exp (-Complex.I * (dot x η.val : ℂ))
  let g := fun x : E n => phase x * f x
  have hc : Continuous phase := by
    unfold phase dot
    fun_prop
  have hg : Integrable g volume := by
    refine f.integrable.bdd_mul (c := 1) hc.aestronglyMeasurable ?_
    filter_upwards [] with x
    simp [phase, Complex.norm_exp, Complex.mul_re]
  have ha := FiberVolume.addition V.space
  unfold euclideanVolume subspaceVolume at ha
  have hi := ha.integrable_comp_of_integrable hg
  change (∫ y : planeOffset V, phase y.val * Td f V y) = ∫ x, g x
  rw [FiberVolume.fubini V.space g hg]
  rw [integral_integral_swap (f := fun (z : V.space) (y : planeOffset V) =>
    g (z.val + y.val)) hi]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold Td subspaceVolume
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz := V.space.inner_right_of_mem_orthogonal z.property η.property
  simp only [g, phase, dot, inner_add_left, hz, add_zero, add_comm z.val y.val]

theorem frequency : Expected.frequency := by
  intro d n _ hn ξ
  let S := Submodule.span ℝ {ξ}
  have hs : Module.finrank ℝ S ≤ 1 := by
    by_cases h : ξ = 0
    · subst ξ
      have hS : S = ⊥ := Submodule.span_zero_singleton ℝ
      rw [hS, finrank_bot]
      decide
    · exact (finrank_span_singleton h (K := ℝ)).le
  have ht := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at ht
  have hdim : Module.finrank ℝ (E d) ≤ Module.finrank ℝ Sᗮ := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let A := Sᗮ.subtype.comp L
  have hr : Module.finrank ℝ A.range = d :=
    (LinearMap.finrank_range_of_inj (f := A)
      (Subtype.val_injective.comp hL)).trans (finrank_euclideanSpace_fin ..)
  refine ⟨⟨A.range, hr⟩, (A.range.mem_orthogonal ξ).mpr ?_⟩
  rintro _ ⟨x, rfl⟩
  exact S.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self ξ) (L x).property

theorem injective : Expected.injective := by
  intro d n hd hn f g h
  have he : fourier f = fourier g := by
    funext ξ
    obtain ⟨V, hV⟩ := frequency hd hn ξ
    let η : planeOffset V := ⟨ξ, hV⟩
    change fourier f η.val = fourier g η.val
    change Td (d := d) f = Td (d := d) g at h
    rw [← slice hd hn f V η, ← slice hd hn g V η, h]
  have he' : ⇑f = ⇑g :=
    (FourierScale.schwartz f).2.2.1.symm.trans
      ((congrArg inverseFourier he).trans (FourierScale.schwartz g).2.2.1)
  exact DFunLike.coe_injective he'

end JointExpansions.AN16.PlaneSliceIdentity
