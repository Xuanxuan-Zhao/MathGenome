import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiLocality
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open Filter Topology Metric Set
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_04
open SemiLocality
variable {d : ℕ}

def wavefront := @semiWavefront

theorem closed : Expected.closed := by
  intro d u _
  apply isClosed_compl_iff.mpr
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨b,hb,he,hn⟩
  filter_upwards [eventually_eventually_nhds.mpr he] with w hw
  exact ⟨b,hb,hw,hn⟩

lemma negligible_apply {T : SemiParam → L2 d →L[ℂ] L2 d} {u : SemiParam → L2 d}
    (ht : IsSemiNegligible T) (hu : HasPolynomialL2Growth u) :
    IsSemiNegligible (fun h => T h (u h)) := by
  obtain ⟨M,hM⟩ := hu
  intro K hk
  obtain ⟨C,hC,hT⟩ := (ht (K + |M|) (by positivity)).exists_nonneg
  obtain ⟨D,hD,hU⟩ := hM.exists_nonneg
  apply Asymptotics.IsBigO.of_bound (C * D)
  filter_upwards [hT.bound,hU.bound] with h ht' hu'
  have hp := h.property.1
  refine ((T h).le_opNorm (u h)).trans ((mul_le_mul ht' hu' (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm, ← norm_mul, ← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hD)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _),
    abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact Real.rpow_le_rpow_of_exponent_ge hp h.property.2 (by linarith [le_abs_self M])

theorem localize : Expected.localize := by
  intro d u hu b c hb hc he hn
  obtain ⟨C,_,hC⟩ := D02_03.uniform_operator_bound (tests c hc)
  have main : IsSemiNegligible (fun h => testOp c h (testOp b h (u h))) := by
    intro K hk
    refine Asymptotics.IsBigO.trans ?_ (hn K hk)
    apply Asymptotics.IsBigO.of_bound C
    exact Eventually.of_forall fun h => ((testOp c h).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC h) (norm_nonneg _))
  have err := negligible_apply (absorb c b hc hb he) hu
  intro K hk
  simpa only [sub_apply, ContinuousLinearMap.comp_apply,
    sub_sub_cancel] using (main K hk).sub (err K hk)

lemma shrink {u : SemiParam → L2 d} (hu : HasPolynomialL2Growth u)
    {z : CompactPhase d} (hz : z ∉ semiWavefront u)
    {U : Set (CompactPhase d)} (hU : U ∈ 𝓝 z) :
    ∃ c, IsSemiTest c ∧ (∀ᶠ w in 𝓝 z, c w = 1) ∧ tsupport c ⊆ U ∧
      IsSemiNegligible (fun h => testOp c h (u h)) := by
  obtain ⟨b,hb,he,hn⟩ := not_not.mp hz
  obtain ⟨χ,ψ,hp,eq,hs⟩ := cutoffs z (U ∩ {y | ∀ᶠ w in 𝓝 y, b w = 1})
    (inter_mem hU (eventually_eventually_nhds.mpr he))
  have hc := (factors χ ψ hp).1
  exact ⟨_,hc,eq,hs.trans inter_subset_left,localize u hu b _ hb hc (fun _ h => (hs h).2) hn⟩

theorem finite : Expected.finite := by
  intro d u hu x ξ hz r hr
  exact shrink hu hz (continuous_snd.continuousAt.preimage_mem_nhds
    (mem_of_superset ((finiteOpen isOpen_ball).mem_nhds
      (mem_image_of_mem finiteFiber (mem_ball_self hr : ξ ∈ ball ξ r)))
        (image_mono ball_subset_closedBall)))

theorem infinity : Expected.infinity := by
  intro d u hu x θ hz R hr A ha hθ
  let V := {q : CompactFiber d | q ≠ finiteFiber 0 ∧ radialCoords q ∈ Iio R⁻¹ ×ˢ A}
  have hv : V ∈ 𝓝 (infiniteFiber θ) :=
    (radialOpen (isOpen_Iio.prod ha)).mem_nhds ⟨(by intro e; cases e),inv_pos.mpr hr,hθ⟩
  obtain ⟨c,hc,he,hs,hn⟩ := shrink hu hz (U := Prod.snd ⁻¹' V)
    (continuous_snd.continuousAt.preimage_mem_nhds hv)
  refine ⟨c,hc,he,?_,fun y η h => (hs h).2.2,hn⟩
  intro y ξ hm
  have h : finiteFiber ξ ∈ V := hs hm
  have ne : ξ ≠ 0 := fun e => h.1 (congrArg finiteFiber e)
  exact ⟨(inv_lt_inv₀ (norm_pos_iff.mpr ne) hr).mp h.2.1,h.2.2⟩

theorem derivativeBounds : Expected.derivativeBounds := by
  intro d ξ hx
  have hp := norm_pos_iff.mpr hx
  have hd : DifferentiableAt ℝ (fun y : E d => ‖y‖) ξ := differentiableAt_id.norm ℝ hx
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt ξ hd.hasFDerivAt
  have hr : ‖fderiv ℝ (fun y : E d => ‖y‖⁻¹) ξ‖ ≤ (‖ξ‖⁻¹)^2 := by
    rw [show (fun y : E d => ‖y‖⁻¹) = (fun x : ℝ => x⁻¹) ∘ (fun y : E d => ‖y‖) from rfl,
      hi.fderiv, norm_smul, norm_neg, norm_inv, norm_pow, Real.norm_of_nonneg hp.le, inv_pow]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa using norm_fderiv_le_of_lipschitz (x₀ := ξ) ℝ lipschitzWith_one_norm)
  refine ⟨hr,?_⟩
  have : Nontrivial (E d) := ⟨ξ,0,hx⟩
  rw [fderiv_fun_smul (show DifferentiableAt ℝ (fun y : E d => ‖y‖⁻¹) ξ from hi.differentiableAt) (differentiableAt_fun_id (𝕜 := ℝ))]
  apply (norm_add_le _ _).trans
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, fderiv_fun_id,
    ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (inv_pos.mpr hp).le]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hp.le)).trans
  exact le_of_eq (by field_simp; ring)

end JointExpansions.AN19.D02_04
