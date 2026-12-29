import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D03_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SignProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory Filter Complex Set JointExpansions.AN19
open scoped ContDiff Topology
namespace JointExpansions.AN16.D03_05
open private polar from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_04
open private split2 mp mps double rx ry from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SignProduct

private lemma mm : Measurable mask :=
  Measurable.ite (by measurability) measurable_const measurable_const

private lemma mb (z : E 2) : ‖mask z‖ ≤ 1 := by unfold mask; split <;> simp

private lemma axes : ∀ᵐ p : ℝ × ℝ, p.1 * p.2 ≠ 0 := by
  have h : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards [h] with x hx
  filter_upwards [h] with y hy
  exact mul_ne_zero hx hy

private lemma off : ∀ᵐ z : E 2, z 0 * z 1 ≠ 0 :=
  mp.quasiMeasurePreserving.ae axes

theorem smooth : Expected.smooth := by
  refine ⟨fun z => by simp [mask], ?_⟩
  intro f x
  let g := fun z : E 2 => exp (I * ↑(dot x z)) * (mask z * AN19.fourier f z)
  have hi : Integrable g := by
    have hu : Integrable (fourierSchwartz 2 f) := (fourierSchwartz 2 f).integrable
    rw [TemperedTransform.forward_apply] at hu
    refine (hu.bdd_mul mm.aestronglyMeasurable (.of_forall mb)).bdd_mul
      (Continuous.aestronglyMeasurable (by unfold dot; fun_prop)) (c := 1) ?_
    filter_upwards with z
    simp [norm_exp]
  obtain ⟨ha,hb⟩ := polar g hi
  have he (w : Direction 2) (r : ℝ) :
      ↑(|r|^(2-1 : ℕ)) * g (r • w.val) =
      mask w.val * C05_04.kernel f (2-1) 0 w (dot x w.val) r := by
    by_cases hr : r = 0
    · simp [hr,g,C05_04.kernel]
    have hm : mask (r • w.val) = mask w.val := by
      simp only [mask,PiLp.smul_apply,smul_eq_mul]
      simp only [show r * w.val 0 * (r * w.val 1) = r^2 * (w.val 0 * w.val 1) by ring,
        mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hr)]
    simp only [g,hm,C05_04.kernel,dot,real_inner_smul_right,pow_zero,one_mul]
    rw [mul_comm r]; ring
  dsimp only at ha hb ⊢
  simp_rw [he,integral_const_mul] at ha hb
  have hf (w : Direction 2) :
      mask w.val * C05_04.filtered f w (dot x w.val) =
      (2 * (Real.pi : ℂ))⁻¹ * (mask w.val * ∫ r, C05_04.kernel f (2-1) 0 w (dot x w.val) r) := by
    have hw := ((C05_04.offset (n := 2) le_rfl f 0).2.1 w (dot x w.val)).2
    rw [iteratedDeriv_zero] at hw
    rw [hw]
    ring
  simp_rw [hf,integral_const_mul,hb]
  refine ⟨ha.const_mul _, ?_⟩
  change _ = ((2 * (Real.pi : ℂ))^2)⁻¹ * ∫ z, g z
  ring

private lemma signs (z : E 2) (hz : z 0 * z 1 ≠ 0) :
    mask z = (1 + SignProduct.symbol z) / 2 := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hz
  change (if 0 < z 0 * z 1 then (1:ℂ) else 0) =
    (1 + (if 0 < z 0 then 1 else if z 0 < 0 then -1 else 0) *
      (if 0 < z 1 then 1 else if z 1 < 0 then -1 else 0)) / 2
  rcases a.lt_or_gt with h|h <;> rcases b.lt_or_gt with k|k <;>
    simp [mul_pos_iff,h,k,h.not_gt,k.not_gt]

theorem point : Expected.point := by
  have hz (φ : SchwartzTests 2) : fourierSchwartz 2 φ 0 = ∫ z, φ z := by
    rw [TemperedTransform.forward_apply]
    simp [AN19.fourier,dot,euclideanVolume]
  refine ⟨hz, ?_⟩
  intro φ
  let ψ := inverseFourierSchwartz 2 φ
  have hi : (∫ z, ψ z) = φ 0 := by
    rw [← hz, TemperedTransform.forward_apply]
    unfold ψ
    rw [TemperedTransform.inverse_apply,(FourierScale.schwartz φ).2.2.2.1]
  have hj : Integrable (fun z => SignProduct.symbol z * ψ z) := by
    apply Integrable.congr ((ψ.integrable.bdd_mul mm.aestronglyMeasurable
      (.of_forall mb)).const_mul (2:ℂ) |>.sub ψ.integrable)
    filter_upwards [off] with z h
    simp only [Pi.sub_apply, signs z h]
    ring
  calc
    _ = (∫ z, ψ z + SignProduct.symbol z * ψ z) / 2 := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [off] with z h
      rw [signs z h]
      unfold ψ
      ring
    _ = _ := by
      rw [integral_add ψ.integrable hj, hi, (SignProduct.identity φ).2]
      ring

open P102.Specs.U3.TemperedFourier (Induces regularLp_value)

private lemma induce (b : E 2 → ℂ) (hm : Measurable b) (m : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ z, ‖b z‖ ≤ C * (1 + ‖z‖)^m) : ∃ T : Tempered 2, Induces T b := by
  let w := fun z : E 2 => (2 + ‖z‖^2)^m
  have ht : w.HasTemperateGrowth := by unfold w; fun_prop
  have hp (z) : 0 < w z := by unfold w; positivity
  let g := fun z => b z / (w z : ℂ)
  have bound (z) : ‖g z‖ ≤ C := by
    unfold g
    rw [norm_div, norm_real,Real.norm_eq_abs,abs_of_pos (hp z),
      div_le_iff₀ (hp z)]
    exact (hb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 1 + ‖z‖ ≤ 2 + ‖z‖^2 by nlinarith [sq_nonneg (‖z‖-1)]) m) hc)
  have hg : MemLp g ⊤ volume :=
    memLp_top_of_bound (Measurable.aestronglyMeasurable (by unfold g w; fun_prop)) C
      (.of_forall bound)
  let s : Tempered 2 := regularLp_value hg.toLp
  have ht' := Complex.ofRealCLM.hasTemperateGrowth.comp ht
  refine ⟨s.comp (SchwartzMap.smulLeftCLM ℂ (Complex.ofRealCLM ∘ w)), fun φ => ?_⟩
  let ψ := SchwartzMap.smulLeftCLM ℂ (Complex.ofRealCLM ∘ w) φ
  have he : (fun z => g z * ψ z) = (fun z => b z * φ z) := by
    funext z
    have hn : (w z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp z).ne'
    unfold ψ g
    rw [SchwartzMap.smulLeftCLM_apply_apply ht', smul_eq_mul]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    field_simp
  rw [← he]
  constructor
  · exact ψ.integrable.bdd_mul hg.aestronglyMeasurable (.of_forall bound)
  change (Lp.toTemperedDistribution hg.toLp) ψ = _
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with z hz
  rw [hz,smul_eq_mul,mul_comm]

theorem compact : Expected.compact := by
  intro u h
  obtain ⟨_,_,_,_,hs,m,hm⟩ := JointAnalysis.AN11.compactFourierRepresentation u h
  obtain ⟨C,hC,hb⟩ := hm []
  let F := compactFourier u h
  let b := fun z => mask z * F z
  have hf : Continuous F := hs.continuous.comp (frequencyScale 2).continuous
  have hme : Measurable b := mm.mul hf.measurable
  have le (z) : ‖b z‖ ≤ ‖F z‖ := by
    rw [show b z = mask z * F z from rfl,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mb z)
  have bound (z) : ‖b z‖ ≤ C * (1 + ‖z‖)^m := by
    refine (le z).trans ((hb (frequencyScale 2 z)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    gcongr
    change ‖(2 * Real.pi)⁻¹ • z‖ ≤ ‖z‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
  obtain ⟨T,hT⟩ := induce b hme m C hC bound
  refine ⟨hf.locallyIntegrable.mono hme.aestronglyMeasurable (.of_forall le),
    ⟨m,C,bound⟩, ⟨T,hT,fun φ => (hT _).2⟩, ?_⟩
  intro a ha
  have he : (fun z => a z * F z) =ᵐ[volume] b := by
    filter_upwards [off] with z hz
    rw [ha z hz]
  exact ⟨he,fun φ => integral_congr_ae (he.mul (EventuallyEq.rfl))⟩

open SignProduct (plane tensorPV quotient)
private def xy (z : E 2) : ℂ := (z 0 : ℂ) * z 1

private lemma cancel (φ ψ : SchwartzTests 2) (he : ∀ z, ψ z = xy z * φ z) :
    tensorPV ψ = ∫ z, φ z := by
  let f := fun p => φ (split2.symm p)
  have hf : Integrable f :=
    (mps.integrable_comp_emb split2.symm.measurableEmbedding).mpr φ.integrable
  rw [(SignProduct.tensor.2 ψ).2, ← mps.integral_comp', div_eq_iff (by norm_num : (4:ℂ) ≠ 0),
    mul_comm _ (4:ℂ), ← double f hf]
  apply integral_congr_ae
  filter_upwards [axes] with ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (show x*y ≠ 0 from h)
  have eq (u v : ℝ) : f (u,v) = φ (plane u v) := by
    have hh : split2.symm (u,v) = plane u v := by ext i; fin_cases i <;> rfl
    simp only [f, hh]
  have ep (u v : ℝ) : xy (plane u v) = (u : ℂ) * v := rfl
  change quotient ψ (x,y) = (f (x,y) + f (x,-y)) + (f (-x,y) + f (-x,-y))
  simp only [quotient,he,ep,eq,ofReal_neg]
  rw [div_eq_iff (mul_ne_zero (ofReal_ne_zero.mpr hx) (ofReal_ne_zero.mpr hy))]
  ring

theorem singular : Expected.singular := by
  rintro p _ hp ⟨U,f,ho,hu,hd,hr⟩
  let c : ℂ := 1 / (2 * (Real.pi : ℂ)^2)
  let H := fun z => f z * xy z + c
  have hx : ContDiff ℝ ∞ xy := by
    have coord (i : Fin 2) : ContDiff ℝ ∞ (fun z : E 2 => (z i : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (coord 0).mul (coord 1)
  have hc : ContinuousOn H U := (hd.continuousOn.mul hx.continuous.continuousOn).add continuousOn_const
  have aux : ∀ᵐ z ∂(volume : Measure (E 2)), z ∈ U → H z = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hc.locallyIntegrableOn ho.measurableSet)
    intro g hg hk hs
    let a := fun z => (g z : ℂ)
    have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hg
    have ka : HasCompactSupport a := hk.comp_left (g := Complex.ofReal) ofReal_zero
    let φ := ka.toSchwartzMap ha
    have kb : HasCompactSupport (fun z => xy z * a z) := ka.mul_left
    let ψ := kb.toSchwartzMap (hx.mul ha)
    have sub : tsupport ⇑ψ ⊆ U := by
      refine tsupport_mul_subset_right.trans (Subset.trans (closure_mono ?_) hs)
      intro z hz
      exact fun h => hz (by simp [a,show g z = 0 from h])
    have hi : Integrable (fun z => f z * ψ z) := by
      refine (integrableOn_iff_integrable_of_support_subset
        ((subset_tsupport _).trans tsupport_mul_subset_right)).mp ?_
      exact ((hd.continuousOn.mono sub).mul ψ.continuous.continuousOn).integrableOn_compact kb
    have he := hr ψ kb sub
    rw [point.2, cancel φ ψ (fun _ => rfl)] at he
    have h0 : ψ 0 = 0 := by change xy 0 * a 0 = 0; simp [xy]
    rw [h0,zero_div,zero_sub] at he
    calc
      _ = ∫ z, f z * ψ z + c * φ z := by
        apply integral_congr_ae
        filter_upwards with z
        rw [Complex.real_smul]
        change a z * (f z * xy z + c) = f z * (xy z * a z) + c * a z
        ring
      _ = 0 := by rw [integral_add hi (φ.integrable.const_mul c),integral_const_mul,← he]; exact neg_add_cancel _
  have h : H =ᵐ[volume.restrict U] (fun _ => 0) := (ae_restrict_iff' ho.measurableSet).mpr aux
  have he := Measure.eqOn_open_of_ae_eq h ho hc continuousOn_const hu
  have hz : xy p = 0 := by rw [xy,← ofReal_mul,hp,ofReal_zero]
  have hn : c ≠ 0 := by unfold c; exact one_div_ne_zero (by simp [Real.pi_ne_zero])
  exact hn (by simpa [H,hz] using he)

end JointExpansions.AN16.D03_05
