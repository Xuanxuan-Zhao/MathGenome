import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LineEquivalence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open Set Filter Function MeasureTheory
open scoped ENNReal

namespace YeChenExp

noncomputable section

open private ae_precomp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem norm_unit (u : T) : ‖(u : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private def directionSquare : LineDirection → ℂ :=
  Quotient.lift (fun u : T => (u : ℂ) ^ 2) (by
    intro u v huv
    change (u : ℂ) = (v : ℂ) ∨ (u : ℂ) = -(v : ℂ) at huv
    rcases huv with h | h
    · rw [h]
    · rw [h, neg_sq])

private theorem directionSquare_apply (u : T) :
    directionSquare (lineDirection u) = (u : ℂ) ^ 2 := rfl

private theorem measurable_directionSquare : Measurable directionSquare :=
  measurable_from_quotient.mpr (measurable_subtype_coe.pow_const 2)

private theorem norm_directionSquare (l : LineDirection) : ‖directionSquare l‖ = 1 := by
  induction l using Quotient.inductionOn with
  | h u =>
    change ‖(u : ℂ) ^ 2‖ = 1
    rw [norm_pow, norm_unit, one_pow]

private def unitValue (z : ℂ) : ℂ :=
  if ‖z‖ = 1 then z else 1

private theorem measurable_unitValue : Measurable unitValue :=
  measurable_id.piecewise (measurableSet_eq_fun measurable_norm measurable_const) measurable_const

private theorem norm_unitValue (z : ℂ) : ‖unitValue z‖ = 1 := by
  by_cases h : ‖z‖ = 1 <;> simp [unitValue, h]

private def halfLogExp (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

private theorem halfLogExp_sq {z : ℂ} (hz : z ≠ 0) : halfLogExp z ^ 2 = z := by
  rw [halfLogExp, pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private def unitRoot (z : ℂ) : T :=
  ⟨halfLogExp (unitValue z), by
    apply mem_sphere_zero_iff_norm.mpr
    have hn := norm_unitValue z
    have hz : unitValue z ≠ 0 := by
      intro hz
      simp [hz] at hn
    have hs := congrArg norm (halfLogExp_sq hz)
    rw [norm_pow, hn] at hs
    nlinarith [norm_nonneg (halfLogExp (unitValue z))]⟩

private theorem measurable_unitRoot : Measurable unitRoot :=
  (Complex.continuous_exp.measurable.comp
    ((Complex.measurable_log.comp measurable_unitValue).div_const 2)).subtype_mk

private theorem unitRoot_sq {z : ℂ} (hz : ‖z‖ = 1) : (unitRoot z : ℂ) ^ 2 = z := by
  have hn : z ≠ 0 := by
    intro h
    simp [h] at hz
  change halfLogExp (unitValue z) ^ 2 = z
  simpa only [unitValue, hz, ite_true] using halfLogExp_sq hn

private theorem fderiv_exp_apply (c z u : ℂ) :
    fderiv ℝ (f c) z u = f c z * u := by
  rw [((hasDerivAt_f c z).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

private theorem phase_eq_iff {d : ℂ} (hd : d ≠ 0) (u v : T) :
    (v : ℂ) ^ 2 * (starRingEnd ℂ d / d) = (u : ℂ) ^ 2 ↔
      ∃ r : ℝ, r ≠ 0 ∧ d * (u : ℂ) = r • (v : ℂ) := by
  have hsq :
      (v : ℂ) ^ 2 * (starRingEnd ℂ d / d) = (u : ℂ) ^ 2 ↔
      (d * (u : ℂ)) ^ 2 = ((‖d‖ : ℂ) * (v : ℂ)) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff hd]
    have hnorm : d * starRingEnd ℂ d = (‖d‖ : ℂ) ^ 2 := Complex.mul_conj' d
    rw [mul_pow ((‖d‖ : ℂ)), ← hnorm]
    constructor
    · intro h
      linear_combination -d * h
    · intro h
      apply mul_left_cancel₀ hd
      linear_combination -h
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro h
    have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd
    rcases h with h | h
    · exact ⟨‖d‖, ne_of_gt hp, by simpa [Complex.real_smul] using h⟩
    · exact ⟨-‖d‖, neg_ne_zero.mpr (ne_of_gt hp), by
        simpa [Complex.real_smul, neg_mul] using h⟩
  · rintro ⟨r, _, hr⟩
    have hn := congrArg norm hr
    rw [norm_mul, norm_unit, mul_one, norm_smul, norm_unit, mul_one, Real.norm_eq_abs] at hn
    rcases le_total 0 r with hp | hp
    · rw [abs_of_nonneg hp] at hn
      exact Or.inl (by simpa [Complex.real_smul, hn] using hr)
    · rw [abs_of_nonpos hp] at hn
      exact Or.inr (by simpa [Complex.real_smul, hn, neg_mul] using hr)

private theorem exp_holomorphic (c : ℂ) : D12Complex.HolomorphicOn univ (f c) :=
  ⟨isOpen_univ, fun z _ => (hasDerivAt_f c z).differentiableAt⟩

private theorem exp_nonconstant {c : ℂ} (hc : c ≠ 0) :
    ∀ x ∈ (univ : Set ℂ), ∃ y ∈ connectedComponentIn univ x, f c y ≠ f c x := by
  intro x _
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  by_contra! h
  have hfun : f c = fun _ => f c x := funext (fun y => h y trivial)
  have hd := (hasDerivAt_f c x).deriv
  nth_rw 1 [hfun] at hd
  simp only [deriv_const] at hd
  exact f_ne_zero hc x hd.symm

private theorem ae_exp_precomp {c : ℂ} (hc : c ≠ 0) {p : ℂ → Prop}
    (hp : ∀ᵐ z ∂planeArea, p z) : ∀ᵐ z ∂planeArea, p (f c z) := by
  simpa only [Measure.restrict_univ] using
    ae_precomp (exp_holomorphic c) (exp_nonconstant hc) MeasurableSet.univ.nullMeasurableSet
      (mapsTo_univ (f c) univ) (by simpa only [Measure.restrict_univ] using hp)

theorem coefficient_of_geometric : Specs.YeChenExp.LineEquivalence.coefficient_of_geometric_type := by
  classical
  intro c hc E L hL
  obtain ⟨⟨hsub, hE, hpos, hmeas⟩, hset, htransport⟩ := hL
  let μ := E.indicator (directionSquare ∘ L)
  have hm : AEMeasurable μ planeArea :=
    (aemeasurable_indicator_iff₀ hE).mpr (measurable_directionSquare.comp_aemeasurable hmeas)
  have hn (z : ℂ) : ‖μ z‖ = E.indicator (fun _ => (1 : ℝ)) z := by
    by_cases hz : z ∈ E <;> simp [μ, hz, norm_directionSquare]
  have hu (z : ℂ) (hz : z ∈ E) (u : T) (h : lineDirection u = L z) :
      μ z = (u : ℂ) ^ 2 := by
    simp only [μ, indicator_of_mem hz, comp_apply, ← h, directionSquare_apply]
  refine ⟨μ, ⟨⟨hm, E, hsub, hE, hpos, Eventually.of_forall hn⟩, ?_⟩, hn, ?_⟩
  · change ∀ᵐ z ∂planeArea, pullback (f c) μ z = μ z
    filter_upwards [hset, (ae_restrict_iff'₀ hE).mp htransport] with z hz htz
    by_cases h : z ∈ E
    · obtain ⟨hfz, u, v, hul, hvl, r, hr, hrEq⟩ := htz h
      unfold pullback Specs.YeChenExp.Field.pullback
      rw [(hasDerivAt_f c z).deriv, hu z h u hul,
        hu (f c z) hfz v hvl]
      change fderiv ℝ (f c) z (u : ℂ) = r • (v : ℂ) at hrEq
      rw [fderiv_exp_apply] at hrEq
      exact (phase_eq_iff (f_ne_zero hc z) u v).2 ⟨r, hr, hrEq⟩
    · have hfz : f c z ∉ E := fun hfz => h (hz.mp hfz)
      simp [Specs.YeChenExp.Field.pullback, μ, h, hfz]
  · intro z hz
    obtain ⟨u, huL⟩ := Quotient.exists_rep (L z)
    exact ⟨u, huL, hu z hz u huL⟩

theorem geometric_of_coefficient : Specs.YeChenExp.LineEquivalence.geometric_of_coefficient_type := by
  classical
  intro c hc E μ hsub hE hpos hm hn hi
  let ν := E.indicator (unitValue ∘ μ)
  have hν : AEMeasurable ν planeArea :=
    (measurable_unitValue.comp_aemeasurable hm).indicator₀ hE
  have heq : ν =ᵐ[planeArea] μ := by
    filter_upwards [hn] with z hz
    by_cases h : z ∈ E
    · have hh : ‖μ z‖ = 1 := by simpa [h] using hz
      simp [ν, h, unitValue, hh]
    · have hh : μ z = 0 := by simpa [h] using hz
      simp [ν, h, hh]
  have hνn (z : ℂ) : ‖ν z‖ = E.indicator (fun _ => (1 : ℝ)) z := by
    by_cases hz : z ∈ E <;> simp [ν, hz, norm_unitValue]
  have hνi : InvariantCoefficient (f c) ν := by
    have hcomp := ae_exp_precomp hc heq
    change ∀ᵐ z ∂planeArea, pullback (f c) ν z = ν z
    change InvariantCoefficient (f c) μ at hi
    filter_upwards [hi, heq, hcomp] with z hz h1 h2
    change Specs.YeChenExp.Field.pullback (f c) ν z = ν z
    unfold Specs.YeChenExp.Field.pullback at hz ⊢
    rw [h1, h2, hz]
  have hs : ∀ᵐ z ∂planeArea, f c z ∈ E ↔ z ∈ E := by
    filter_upwards [hνi] with z hz
    have hnorm := (norm_pullback (f c) ν z
      ((hasDerivAt_f c z).deriv ▸ f_ne_zero hc z)).symm.trans (congrArg norm hz)
    rw [hνn, hνn] at hnorm
    by_cases h : z ∈ E <;> by_cases hfz : f c z ∈ E <;> simp_all
  let L := lineDirection ∘ unitRoot ∘ ν
  have hLm : AEMeasurable L (planeArea.restrict E) :=
    (measurable_quotient_mk''.comp measurable_unitRoot).comp_aemeasurable hν.restrict
  have hsq (z : ℂ) (hz : z ∈ E) : (unitRoot (ν z) : ℂ) ^ 2 = ν z :=
    unitRoot_sq (by simp [hνn, hz])
  refine ⟨ν, L, heq, hν, hνi, hνn, ⟨⟨hsub, hE, hpos, hLm⟩, hs, ?_⟩, ?_⟩
  · apply (ae_restrict_iff'₀ hE).mpr
    filter_upwards [hs, hνi] with z hz hi' hzE
    have hzf := hz.mpr hzE
    refine ⟨hzf, unitRoot (ν z), unitRoot (ν (f c z)), rfl, rfl, ?_⟩
    change ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ (f c) z (unitRoot (ν z) : ℂ) =
      r • (unitRoot (ν (f c z)) : ℂ)
    rw [fderiv_exp_apply]
    apply (phase_eq_iff (f_ne_zero hc z) _ _).mp
    simpa only [hsq z hzE, hsq (f c z) hzf, pullback, Specs.YeChenExp.Field.pullback,
      (hasDerivAt_f c z).deriv] using hi'
  · exact fun z hz => ⟨unitRoot (ν z), rfl, (hsq z hz).symm⟩

theorem invariant_line_field_iff : Specs.YeChenExp.LineEquivalence.invariant_line_field_iff_type := by
  intro c hc
  constructor
  · rintro ⟨E, L, hL⟩
    obtain ⟨μ, hμ, _⟩ := coefficient_of_geometric c hc E L hL
    exact ⟨μ, hμ⟩
  · rintro ⟨μ, ⟨hm, E, hsub, hE, hpos, hn⟩, hi⟩
    obtain ⟨ν, L, _, _, _, _, hL, _⟩ := geometric_of_coefficient c hc E μ hsub hE hpos hm hn hi
    exact ⟨E, L, hL⟩

end

end YeChenExp
