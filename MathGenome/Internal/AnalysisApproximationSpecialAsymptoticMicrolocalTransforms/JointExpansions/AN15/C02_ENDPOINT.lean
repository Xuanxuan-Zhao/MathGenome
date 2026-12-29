import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_ENDPOINT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.EndpointChange
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_WATSON
import Mathlib.Analysis.Calculus.Taylor
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Complex Filter Specs.JointExpansions.AN15
open scoped ContDiff
namespace JointExpansions.AN15
noncomputable section
open private threshold from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_WATSON

private def amp (α b η : ℝ) (B : ℝ → ℂ) : ℝ → ℂ :=
  (Ioc 0 η).indicator fun t => t ^ (α - 1) • B (t ^ b)

private def coeff (v : ℝ) (B : ℝ → ℂ) (j : ℕ) (_ : Unit) : ℂ :=
  (j.factorial : ℝ)⁻¹ • iteratedDerivWithin j B (Icc 0 v) 0

private lemma localExpansion {v : ℝ} {B : ℝ → ℂ} (hv : 0 < v)
    (hB : ContDiffOn ℝ ∞ B (Icc 0 v)) (m : ℕ) (hm : 0 < m) (α : ℝ) :
    ∀ N ≥ 1, WatsonLocal (fun _ : Unit => amp α (1 / m) (v ^ m) B)
      (coeff v B) α (1 / m) (v ^ m) N := by
  rintro (_ | n) hn
  · omega
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := n) hv.le
    (hB.of_le (by simp))
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro p t ht htv
  let b := 1 / (m : ℝ)
  let u := t ^ b
  have hu : 0 < u := by unfold u; positivity
  have huv : u ≤ v := by
    have h := Real.rpow_le_rpow ht.le htv (show 0 ≤ b by unfold b; positivity)
    unfold b at h
    rwa [← Real.rpow_natCast_mul hv.le, mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0),
      Real.rpow_one] at h
  have power (j : ℕ) : t ^ (α + j * b - 1) = t ^ (α - 1) * u ^ j := by
    unfold u
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    congr 1
    ring
  have pol : (∑ j ∈ Finset.range (n+1), coeff v B j p * ↑(t ^ (α + j * b - 1))) =
      t ^ (α - 1) • taylorWithinEval B n (Icc 0 v) 0 u := by
    rw [taylor_within_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [power, sub_zero]
    simp only [coeff, Complex.real_smul, ofReal_mul]
    ring
  dsimp only [amp]
  rw [indicator_of_mem (show t ∈ Ioc 0 (v ^ m) from ⟨ht,htv⟩), pol, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), power (n+1)]
  have h := hC u ⟨hu.le,huv⟩
  rw [sub_zero] at h
  rw [mul_left_comm |C|]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (by positivity))) (by positivity)

private def kernel (ψ : ℝ → ℝ) (a : ℝ → ℂ) (z : ℂ) (x : ℝ) :=
  exp (-(z * ψ x)) * a x

private lemma tailEstimate {s : Set ℝ} {ψ : ℝ → ℝ} {a : ℝ → ℂ} {σ d θ : ℝ}
    (hs : MeasurableSet s) (hp : AEMeasurable ψ (volume.restrict s))
    (ha : AEMeasurable a (volume.restrict s)) (hd : 0 < d)
    (gap : ∀ x ∈ s, a x ≠ 0 → d ≤ ψ x)
    (hi : IntegrableOn (fun x => Real.exp (-σ * ψ x) * ‖a x‖) s)
    (hθ : 0 < θ) (hπ : θ < Real.pi / 2) (β : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : ℂ, |z.arg| ≤ θ → R < ‖z‖ →
      IntegrableOn (kernel ψ a z) s ∧
      ‖∫ x in s, kernel ψ a z x‖ ≤ C * ‖z‖ ^ (-β) := by
  let w := fun x => Real.exp (-σ * ψ x) * ‖a x‖
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith,hπ⟩
  obtain ⟨C,R,hC,hR,h⟩ := threshold d β 0 σ (∫ x in s, w x) θ hd hc
  refine ⟨C,R,hC,hR,fun z hz hr => ?_⟩
  obtain ⟨hσ,hb⟩ := h _ hr
  rw [zero_mul, zero_add, mul_comm (∫ x in s, w x)] at hb
  have hz' : ‖z‖ * Real.cos θ ≤ z.re := by
    have h' := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hz
    rw [Real.cos_abs] at h'
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg z)).trans_eq (norm_mul_cos_arg z)
  let D := Real.exp (-d * ‖z‖ * Real.cos θ / 2)
  have hm : AEStronglyMeasurable (kernel ψ a z) (volume.restrict s) := by
    have hφ := Complex.continuous_ofReal.measurable.comp_aemeasurable hp
    exact (((aemeasurable_const.mul hφ).neg.cexp).mul ha).aestronglyMeasurable
  have hle : ∀ᵐ x ∂volume.restrict s, ‖kernel ψ a z x‖ ≤ D * w x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    by_cases hax : a x = 0
    · simp [kernel,w,hax]
    have hx' := gap x hx hax
    simp only [kernel,norm_mul,norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
      D,w]
    rw [← mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right
      (show σ - z.re ≤ -(‖z‖ * Real.cos θ) / 2 by linarith [le_max_left σ 0])
      (hd.le.trans hx')
    have h2 := mul_le_mul_of_nonpos_left hx'
      (show -(‖z‖ * Real.cos θ) / 2 ≤ 0 by have := mul_pos (hR.trans hr) hc; linarith)
    linarith
  have hmaj := hi.integrable.const_mul D
  have hk := hmaj.mono' hm hle
  refine ⟨hk,(norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hk.norm hmaj hle).trans ?_)⟩
  rw [integral_const_mul]
  exact hb

set_option maxHeartbeats 1000000 in
theorem endpoint : Specs.JointExpansions.AN15.endpoint := by
  intro m ν r q A hm hν hr hq cq ca
  obtain ⟨δ,hδ,hδr,changeVar⟩ := endpointChange m ν r q A hm hν hr hq cq ca
  refine ⟨δ,hδ,hδr,?_⟩
  intro ε hε s φ a d σ hs hsub hp ha he hd gap hi
  obtain ⟨_,_,_,hv,X,L,B,_,_,_,_,_,_,_,_,_,hB,_,hzero,hchange⟩ := changeVar ε hε
  let v := ε * q ε ^ (1 / (m : ℝ))
  let η := v ^ m
  let α := ν / m
  let b := 1 / (m : ℝ)
  let ψ := fun x => φ x - φ 0
  let F := amp α b η B
  change 0 < v at hv
  have hη : 0 < η := pow_pos hv _
  have hf : Integrable F := by
    have hg := (hchange (fun _ => 1) continuous_const).2.1
    simp only [mul_one] at hg
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      ((integrableOn_Icc_iff_integrableOn_Ioc).mp hg)
  have ht : WatsonTailBound (fun _ : Unit => F) η := by
    refine ⟨0,0,fun _ => ?_⟩
    have hz : EqOn (fun t => Real.exp (-0 * t) * ‖F t‖) (fun _ => (0 : ℝ)) (Ioi η) := by
      intro t ht'
      have hnot : t ∉ Ioc 0 η := fun h => not_lt_of_ge h.2 ht'
      simp [F,amp,indicator_of_notMem hnot]
    refine ⟨integrableOn_zero.congr_fun hz.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hz]
    simp
  have hw := JointExpansions.AN15.watson (fun _ : Unit => F) (coeff v B) α b η
    (by unfold α; positivity) (by unfold b; positivity) hη
    (fun _ => hf.integrableOn.locallyIntegrableOn)
    (fun j => ⟨‖coeff v B j ()‖,fun _ => le_rfl⟩)
    (localExpansion hv hB m hm α) ht
  have hloc (z : ℂ) :
      IntegrableOn (kernel ψ a z) (Ioc 0 ε) ∧
      (∫ x in Ioc 0 ε, kernel ψ a z x) =
        ∫ t : ℝ in Ioi 0, exp (-(z * t)) * F t := by
    let w := fun t : ℝ => exp (-(z * t))
    obtain ⟨hx,_,eq⟩ := hchange w (by unfold w; fun_prop)
    let f := fun x => x ^ (ν - 1) • (A x * w (x ^ m * q x))
    have e : EqOn f (kernel ψ a z) (Ioc 0 ε) := by
      intro x hx'
      obtain ⟨e₁,e₂⟩ := he x hx'
      simp only [f,w,kernel,ψ,e₁,e₂,add_sub_cancel_left,Complex.real_smul]
      ring
    refine ⟨((integrableOn_Icc_iff_integrableOn_Ioc).mp hx).congr_fun e measurableSet_Ioc,?_⟩
    let g := fun t : ℝ => t ^ (α - 1) • (B (t ^ b) * w t)
    have eg : (fun t : ℝ => exp (-(z * t)) * F t) = (Ioc 0 η).indicator g := by
      funext t
      by_cases h : t ∈ Ioc 0 η
      · simp only [F,amp,g,w,indicator_of_mem h,Complex.real_smul]
        ring
      · simp [F,amp,indicator_of_notMem h]
    change (∫ x in Icc 0 ε, f x) = ∫ t in Icc 0 η, g t at eq
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc] at eq
    rw [setIntegral_congr_fun measurableSet_Ioc e.symm, eg, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
    exact eq
  let c := fun j => coeff v B j () * ↑(Real.Gamma (α + j * b))
  refine ⟨c,?_,?_⟩
  · simp only [c,coeff,iteratedDerivWithin_zero,Nat.factorial_zero,Nat.cast_one,inv_one,
      ofReal_one,hzero,Nat.cast_zero,zero_mul,add_zero,α,Complex.real_smul]
    rw [neg_div,Real.rpow_neg hq.le,ofReal_div,ofReal_inv,ofReal_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  intro θ hθ hπ N hN
  obtain ⟨_,_,C,R,hC,hR,hbound⟩ := hw θ hθ hπ N hN
  obtain ⟨D,T,hD,hT,htail⟩ := tailEstimate (ψ := ψ) hs (hp.sub aemeasurable_const)
    ha hd gap hi hθ hπ (α + N * b)
  refine ⟨C+D,max R T,by positivity,by positivity,?_⟩
  intro z hz hlarge
  obtain ⟨hRz,hTz⟩ := max_lt_iff.mp hlarge
  obtain ⟨hl,el⟩ := hloc z
  obtain ⟨hu,eu⟩ := htail z hz hTz
  have hdis : Disjoint (Ioc 0 ε) s :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 (hsub hy)
  have shift : (fun x => exp (z * φ 0) * (exp (-(z * φ x)) * a x)) = kernel ψ a z := by
    funext x
    unfold kernel ψ
    rw [← mul_assoc,← exp_add,ofReal_sub]
    congr 2
    ring
  constructor
  · have hi' := (integrableOn_union.mpr ⟨hl,hu⟩).integrable.const_mul (exp (z * φ 0))⁻¹
    rw [← shift] at hi'
    simpa only [IntegrableOn,inv_mul_cancel_left₀ (exp_ne_zero _)] using hi'
  rw [← integral_const_mul,shift,setIntegral_union hdis hs hl hu,el]
  have ep (j : ℕ) : (ν + j) / m = α + j * b := by unfold α b; ring
  simp_rw [ep,c,mul_assoc]
  rw [add_sub_right_comm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ eu)
  have h := (le_iSup (fun p : Unit => ENNReal.ofReal ‖(∫ t : ℝ in Ioi 0,
    exp (-(z * t)) * F t) - ∑ j ∈ Finset.range N, coeff v B j p *
    (↑(Real.Gamma (α + j * b)) * SectorSpec.rightHalfPlanePower z (-↑(α + j * b : ℝ)))‖)
    ()).trans (hbound z hz hRz)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end
end JointExpansions.AN15
