import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D01_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTAnnulusModulus
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRadialTransport
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace A056.OT.Radial
variable {n : ℕ} {a b R : ℝ} {θ f : ℝ → ℝ}

private lemma radialPotential (ha : 0 < a) (hab : a < b)
    (hc : Continuous θ) (hs : StrictMonoOn θ (Icc a b))
    (hl : ∀ r ≤ a, θ r = 0) (hr : ∀ r ≥ b, θ r = R) :
    let φ : E n → ℝ := fun x => ∫ t in (0:ℝ)..‖x‖, θ t
    ConvexOn ℝ univ φ ∧ Continuous φ ∧
    (∀ x, ‖x‖ ∈ Icc a b → HasGradientAt φ (transport θ x) x) ∧
    ∀ x z, φ x + ⟪transport θ x, z - x⟫ ≤ φ z := by
  intro φ
  have clamp (r : ℝ) : θ (max a (min b r)) = θ r := by
    rcases le_total r a with h|h
    · rw [max_eq_left ((min_le_right _ _).trans h), hl a le_rfl, hl r h]
    rcases le_total b r with k|k
    · rw [min_eq_left k, max_eq_right hab.le, hr b le_rfl, hr r k]
    rw [min_eq_right k, max_eq_right h]
  have hm : Monotone θ := by
    intro x y h
    rw [← clamp x, ← clamp y]
    exact hs.monotoneOn ⟨le_max_left .., max_le hab.le (min_le_left ..)⟩
      ⟨le_max_left .., max_le hab.le (min_le_left ..)⟩
      (max_le_max le_rfl (min_le_min le_rfl h))
  have hn (r : ℝ) : 0 ≤ θ r := by
    rcases le_total r a with h|h
    · exact (hl r h).ge
    exact (hl a le_rfl).ge.trans (hm h)
  let F := fun r => ∫ t in (0:ℝ)..r, θ t
  have hd (r : ℝ) : HasDerivAt F (θ r) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hf : Differentiable ℝ F := fun r => (hd r).differentiableAt
  have he : deriv F = θ := funext fun r => (hd r).deriv
  have cv : ConvexOn ℝ univ F := Monotone.convexOn_univ_of_deriv hf (he.symm ▸ hm)
  have mono : Monotone F := monotone_of_deriv_nonneg hf (by rw [he]; exact hn)
  refine ⟨⟨convex_univ, ?_⟩, hf.continuous.comp continuous_norm, ?_, ?_⟩
  · intro x _ y _ u v hu hv huv
    exact (mono (convexOn_univ_norm.2 (mem_univ x) (mem_univ y) hu hv huv)).trans
      (cv.2 (mem_univ _) (mem_univ _) hu hv huv)
  · intro x hx
    have h : 0 < ‖x‖ := ha.trans_le hx.1
    have d := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by dsimp; positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at d
    rw [hasGradientAt_iff_hasFDerivAt]
    have dnorm : HasFDerivAt (fun y : E n => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
      convert d using 1
      all_goals try rfl
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
      congr 1
      field_simp
    rw [transport, map_smul, map_smul]
    exact (hd ‖x‖).comp_hasFDerivAt x dnorm
  · intro x z
    have tang (r s : ℝ) : F r + θ r * (s-r) ≤ F s := by
      rcases lt_trichotomy r s with h|h|h
      · have k := cv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h (hd r)
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at k
        linarith
      · simp [h]
      have k := cv.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h (hd r)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at k
      linarith
    refine le_trans (add_le_add le_rfl ?_) (tang ‖x‖ ‖z‖)
    rw [transport, real_inner_smul_left]
    apply mul_le_mul_of_nonneg_left _ (hn _)
    by_cases h : x = 0
    · simp [h]
    have hp := norm_pos_iff.mpr h
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
      inv_mul_le_iff₀ hp]
    have k := norm_inner_le_norm x z (𝕜 := ℝ)
    rw [Real.norm_eq_abs] at k
    linarith [(le_abs_self _).trans k]

private lemma law_sq (hf : Bounds f a b) [IsProbabilityMeasure (law n f a b)] :
    Integrable (fun x => ‖x‖ ^ 2) (law n f a b) := by
  refine (integrable_const (b^2)).mono' (by fun_prop) ?_
  apply (ae_withDensity_iff ((density_meas hf.1).comp measurable_norm)).2
  filter_upwards with x hx
  have h : ‖x‖ ∈ Ioo a b := by
    by_contra h
    exact hx (by simp [density, h])
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
  exact pow_le_pow_left₀ (norm_nonneg _) h.2.le _

private lemma certify {μ ν : ProbabilityMeasure (E n)} {T : E n → E n}
    (hμ : Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E n)))
    (hν : Integrable (fun x => ‖x‖ ^ 2) (ν : Measure (E n)))
    (hac : (μ : Measure (E n)) ≪ euclideanVolume n)
    (ht : IsTransportMap μ ν T) {φ : E n → ℝ} (cv : ConvexOn ℝ univ φ)
    (hc : Continuous φ) (hs : ∀ x z, φ x + ⟪T x, z - x⟫ ≤ φ z) :
    let c : E n × E n → EReal := fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)
    IsOptimalMap c μ ν T ∧
      ∀ S, IsOptimalMap c μ ν S → S =ᵐ[(μ : Measure (E n))] T := by
  intro c
  let ψ : E n → EReal := fun x => ↑(φ x)
  have fin (x) : x ∈ OTPotential.finiteDomain ψ := ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have pc : OTPotential.ProperConvex ψ := by
    refine ⟨fun x => (fin x).1, ⟨0, fin 0⟩, ?_⟩
    intro x hx y hy u v hu hv huv
    change (φ x.1 : EReal) ≤ ↑x.2 at hx
    change (φ y.1 : EReal) ≤ ↑y.2 at hy
    exact EReal.coe_le_coe_iff.mpr ((cv.2 (mem_univ x.1) (mem_univ y.1) hu hv huv).trans
      (add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hx) hu)
        (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hy) hv)))
  have hl : LowerSemicontinuous ψ := (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hp : IsOptimalPlan c μ ν (graphLaw μ T ht.1) := by
    apply optimal_of_contact hμ hν (graphLaw_mem_couplings ht) pc hl
    have he : ∀ᵐ z ∂(graphLaw μ T ht.1 : Measure (E n × E n)), z.2 = T z.1 := by
      rw [graphLaw, ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff (measurable_id.prodMk ht.1).aemeasurable
        (measurableSet_eq_fun measurable_snd (ht.1.comp measurable_fst))).2
          (Filter.Eventually.of_forall fun _ => rfl)
    filter_upwards [he] with z hz
    rw [hz]
    refine ⟨fin _, fun w => ?_⟩
    simpa only [ψ, EReal.coe_add] using EReal.coe_le_coe_iff.mpr (hs z.1 w)
  have fm : HasFiniteMoment 2 μ := ⟨0, by simpa only [dist_zero_left, Real.rpow_two] using hμ⟩
  have fn' : HasFiniteMoment 2 ν := ⟨0, by simpa only [dist_zero_left, Real.rpow_two] using hν⟩
  obtain ⟨_, hm, U, _, _, hu, _⟩ := brenier fm fn' hac
  have cost : IsCost c := by
    have cc : Continuous c := continuous_coe_real_ereal.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)
    exact ⟨cc.measurable, 0, fun z =>
      EReal.coe_le_coe_iff.mpr (div_nonneg (sq_nonneg _) (by norm_num))⟩
  have ho : IsOptimalMap c μ ν T :=
    ⟨ht, (planCost_graphLaw cost μ ht.1).symm.trans (hp.2.trans hm.symm)⟩
  exact ⟨ho, fun S hS => (hu S hS).trans (hu T ho).symm⟩

theorem annulus : annulusSpec := by
  intro n a b R f g hn ha hab hR hf hg pf pg μ ν cost
  obtain ⟨θ, hc, hs, hl, hr, hm, he, ht⟩ := exists_transport hn ha hab hR hf hg pf pg
  obtain ⟨cv, cont, grad, supp⟩ := radialPotential (n := n) ha hab hc hs hl hr
  have tr : IsTransportMap μ ν (transport θ) := by
    refine ⟨ht.measurable, ProbabilityMeasure.toMeasure_injective ?_⟩
    rw [ProbabilityMeasure.toMeasure_map]
    exact ht.map_eq
  obtain ⟨ho, hu⟩ := certify (μ := μ) (ν := ν) (law_sq (n := n) hf) (law_sq (n := n) hg)
    (withDensity_absolutelyContinuous _ _) tr cv cont supp
  exact ⟨θ, hc, hs, hl, hr, hm, fun _ h => hm.integral ha.le hf hg h, he, ho, hu,
    ⟨cv, grad⟩, (annulusModulus hn ha hab hR hf hg pf pg hm).2⟩

end A056.OT.Radial
