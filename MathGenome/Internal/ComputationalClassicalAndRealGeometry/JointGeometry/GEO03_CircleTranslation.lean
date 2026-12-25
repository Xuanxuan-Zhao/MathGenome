import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Frame
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CircleTranslation
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

open Set Filter Function MeasureTheory Real
open scoped Topology ContDiff

namespace JointGeometry.Projective

open CircleTranslationSpec (Line Density Preserves chart angle angularDensity arclength)

private noncomputable def denominator : Bool → ℝ → ℝ
  | false => cos
  | true => sin

private noncomputable def ratio : Bool → ℝ → ℝ
  | false => fun t => sin t / cos t
  | true => fun t => cos t / sin t

private noncomputable def chartAngle : Bool → ℝ → ℝ
  | false => arctan
  | true => fun x => π / 2 - arctan x

private theorem angle_eq_chart (i : Bool) (t : ℝ) (ht : denominator i t ≠ 0) :
    angle t = chart i (ratio i t) := by
  cases i
  · change cos t ≠ 0 at ht
    change angle t = linePoint (some (sin t / cos t))
    symm
    rw [linePoint_some, angle, Projectivization.mk_eq_mk_iff']
    refine ⟨(cos t)⁻¹, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · simp [ht]
    · simp [div_eq_inv_mul]
  · change sin t ≠ 0 at ht
    symm
    rw [ratio, chart, angle, Projectivization.mk_eq_mk_iff']
    refine ⟨(sin t)⁻¹, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · simp [div_eq_inv_mul]
    · simp [ht]

private theorem denominator_chartAngle_ne (i : Bool) (x : ℝ) :
    denominator i (chartAngle i x) ≠ 0 := by
  cases i <;> simpa [denominator, chartAngle, sin_pi_div_two_sub] using
    (cos_arctan_pos x).ne'

private theorem ratio_chartAngle (i : Bool) (x : ℝ) :
    ratio i (chartAngle i x) = x := by
  cases i <;> simp [ratio, chartAngle, cos_pi_div_two_sub, sin_pi_div_two_sub, ← tan_eq_sin_div_cos]

private theorem angle_chartAngle (i : Bool) (x : ℝ) : angle (chartAngle i x) = chart i x := by
  rw [angle_eq_chart i _ (denominator_chartAngle_ne i x), ratio_chartAngle]

private theorem angle_surjective : Surjective angle := by
  intro p
  obtain ⟨t, rfl⟩ := linePoint_bijective.surjective p
  cases t with
  | none =>
    refine ⟨chartAngle true 0, ?_⟩
    rw [angle_chartAngle]
    rfl
  | some x => exact ⟨chartAngle false x, angle_chartAngle false x⟩

private theorem coe_circle_eq_iff {P x y : ℝ} :
    (x : AddCircle P) = (y : AddCircle P) ↔ ∃ n : ℤ, x = y + n • P := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by abel⟩

private theorem angle_eq_iff {x y : ℝ} :
    angle x = angle y ↔ (x : AddCircle π) = (y : AddCircle π) := by
  rw [coe_circle_eq_iff]
  constructor
  · intro h
    rw [angle, angle, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨a, ha⟩ := h
    have h₀ : a * cos y = cos x := congrFun ha (0 : Fin 2)
    have h₁ : a * sin y = sin x := congrFun ha (1 : Fin 2)
    have hs : sin (x - y) = 0 := by rw [sin_sub, ← h₀, ← h₁]; ring
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hs
    exact ⟨n, by rw [zsmul_eq_mul]; linarith⟩
  · rintro ⟨n, rfl⟩
    rw [angle, angle, Projectivization.mk_eq_mk_iff']
    refine ⟨(-1 : ℝ) ^ n, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · simpa [zsmul_eq_mul] using (cos_add_int_mul_pi y n).symm
    · simpa [zsmul_eq_mul] using (sin_add_int_mul_pi y n).symm

private noncomputable def angleEquiv : AddCircle π ≃ Line :=
  Equiv.ofBijective
    (Quotient.lift angle (fun x y h => angle_eq_iff.mpr (Quotient.sound h))) <| by
      constructor
      · intro x y h
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact angle_eq_iff.mp h
      · intro p
        obtain ⟨t, rfl⟩ := angle_surjective p
        exact ⟨(t : AddCircle π), rfl⟩

private theorem angleEquiv_coe (t : ℝ) : angleEquiv (t : AddCircle π) = angle t := rfl

private theorem angularDensity_eq (d : Density) (i : Bool) (t : ℝ)
    (ht : denominator i t ≠ 0) :
    angularDensity d t = d.coeff i (ratio i t) / denominator i t ^ 2 := by
  cases i
  · exact ite_eq_left ht
  · change sin t ≠ 0 at ht
    by_cases hc : cos t ≠ 0
    · rw [angularDensity, ite_eq_left hc, d.overlap _ (div_ne_zero ht hc)]
      simp only [ratio, denominator, inv_div, div_pow]
      field_simp
    · exact ite_eq_right hc

private theorem sin_or_cos_ne (t : ℝ) : cos t ≠ 0 ∨ sin t ≠ 0 := by
  by_contra! h
  simpa [h.1, h.2] using sin_sq_add_cos_sq t

private theorem exists_denominator (t : ℝ) : ∃ i, denominator i t ≠ 0 :=
  (sin_or_cos_ne t).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

private theorem continuous_denominator (i : Bool) : Continuous (denominator i) := by
  cases i
  · exact continuous_cos
  · exact continuous_sin

private theorem ratio_hasDerivAt (i : Bool) (t : ℝ) (ht : denominator i t ≠ 0) :
    HasDerivAt (ratio i)
      ((if i then -1 else 1) / denominator i t ^ 2) t := by
  cases i
  · have h := (hasDerivAt_sin t).div (hasDerivAt_cos t) ht
    convert h using 1
    · rfl
    · change 1 / cos t ^ 2 = (cos t * cos t - sin t * -sin t) / cos t ^ 2
      congr 1
      nlinarith [sin_sq_add_cos_sq t]
  · have h := (hasDerivAt_cos t).div (hasDerivAt_sin t) ht
    convert h using 1
    · rfl
    · change -1 / sin t ^ 2 = (-sin t * sin t - cos t * cos t) / sin t ^ 2
      congr 1
      nlinarith [sin_sq_add_cos_sq t]

private theorem angularDensity_continuous (d : Density) : Continuous (angularDensity d) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨i, hi⟩ := exists_denominator t
  have hd := (continuous_denominator i).continuousAt (x := t)
  refine (((d.smooth i).continuous.continuousAt.comp
    (ratio_hasDerivAt i t hi).continuousAt).div (hd.pow 2) (pow_ne_zero _ hi)).congr ?_
  exact (hd.eventually_ne hi).mono fun u hu => (angularDensity_eq d i u hu).symm

private theorem angularDensity_positive (d : Density) (t : ℝ) : 0 < angularDensity d t := by
  obtain ⟨i, hi⟩ := exists_denominator t
  rw [angularDensity_eq d i t hi]
  exact div_pos (d.positive _ _) (sq_pos_of_ne_zero hi)

private theorem angularDensity_periodic (d : Density) : Periodic (angularDensity d) π := by
  intro t
  simp only [angularDensity, cos_add_pi, sin_add_pi, neg_ne_zero, neg_div_neg_eq, neg_sq]

private theorem arclength_hasDerivAt (d : Density) (t : ℝ) :
    HasDerivAt (arclength d) (angularDensity d t) t := by
  have hc := angularDensity_continuous d
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem arclength_strictMono (d : Density) : StrictMono (arclength d) :=
  strictMono_of_deriv_pos fun t => (arclength_hasDerivAt d t).deriv.symm ▸ angularDensity_positive d t

private theorem arclength_zero (d : Density) : arclength d 0 = 0 := by
  simp [arclength]

private theorem arclength_add_zsmul (d : Density) (t : ℝ) (n : ℤ) :
    arclength d (t + n • π) = arclength d t + n • arclength d π := by
  have hi (x y : ℝ) : IntervalIntegrable (angularDensity d) volume x y :=
    (angularDensity_continuous d).intervalIntegrable x y
  rw [arclength, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t _),
    (angularDensity_periodic d).intervalIntegral_add_zsmul_eq n t hi,
    (angularDensity_periodic d).intervalIntegral_add_eq t 0, zero_add]
  rfl

private theorem arclength_period_positive (d : Density) : 0 < arclength d π := by
  rw [← arclength_zero d]
  exact arclength_strictMono d pi_pos

private theorem arclength_coe_eq_iff (d : Density) {x y : ℝ} :
    (arclength d x : AddCircle (arclength d π)) = arclength d y ↔
      (x : AddCircle π) = y := by
  rw [coe_circle_eq_iff, coe_circle_eq_iff]
  simp_rw [← arclength_add_zsmul]
  exact exists_congr fun n => (arclength_strictMono d).injective.eq_iff

private noncomputable def lengthEquiv (d : Density) : AddCircle π ≃ AddCircle (arclength d π) :=
  Equiv.ofBijective
    (Quotient.lift (fun t : ℝ => (arclength d t : AddCircle (arclength d π)))
      (fun x y h => (arclength_coe_eq_iff d).mpr (Quotient.sound h))) <| by
    constructor
    · intro x y h
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (arclength_coe_eq_iff d).mp h
    · let _ : Fact (0 < arclength d π) := ⟨arclength_period_positive d⟩
      intro q
      let z := AddCircle.equivIco (arclength d π) 0 q
      have hz : (z : ℝ) ∈ Icc (arclength d 0) (arclength d π) := by
        simpa [arclength_zero] using Ico_subset_Icc_self z.property
      have hcont : Continuous (arclength d) :=
        continuous_iff_continuousAt.mpr fun t => (arclength_hasDerivAt d t).continuousAt
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc pi_pos.le hcont.continuousOn hz
      exact ⟨(t : AddCircle π), by
        change (arclength d t : AddCircle (arclength d π)) = q
        rw [ht]
        exact (AddCircle.equivIco (arclength d π) 0).symm_apply_apply q⟩

private theorem chartAngle_hasDerivAt (i : Bool) (x : ℝ) :
    HasDerivAt (chartAngle i) ((if i then -1 else 1) / (1 + x ^ 2)) x := by
  cases i
  · exact hasDerivAt_arctan x
  · simpa [chartAngle, neg_div] using (hasDerivAt_arctan x).const_sub (π / 2)

private theorem abs_signed_div (i : Bool) {z : ℝ} (hz : 0 < z) :
    |(if i then (-1 : ℝ) else 1) / z| = 1 / z := by
  cases i <;> simp [abs_div, abs_of_pos hz]

private theorem angularDensity_chartAngle (d : Density) (i : Bool) (x : ℝ) :
    angularDensity d (chartAngle i x) = d.coeff i x * (1 + x ^ 2) := by
  rw [angularDensity_eq d i _ (denominator_chartAngle_ne i x), ratio_chartAngle]
  let t := chartAngle i x
  have ht : denominator i t ≠ 0 := denominator_chartAngle_ne i x
  have hr : ratio i t = x := ratio_chartAngle i x
  have hs : (1 + x ^ 2) * denominator i t ^ 2 = 1 := by
    rw [← hr]
    cases i
    · change (1 + (sin t / cos t) ^ 2) * cos t ^ 2 = 1
      have hc : cos t ≠ 0 := ht
      rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ (sq_pos_of_ne_zero hc).ne']
      linarith only [sin_sq_add_cos_sq t]
    · change (1 + (cos t / sin t) ^ 2) * sin t ^ 2 = 1
      have hs : sin t ≠ 0 := ht
      rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ (sq_pos_of_ne_zero hs).ne']
      exact sin_sq_add_cos_sq t
  apply (div_eq_iff (sq_pos_of_ne_zero (denominator_chartAngle_ne i x)).ne').mpr
  rw [mul_assoc, hs, mul_one]

private theorem local_angular_lift (d : Density) (T : Line → Line) (hT : Preserves d T)
    (t : ℝ) :
    ∃ (f : ℝ → ℝ) (v : ℝ), HasDerivAt f v t ∧
      (∀ᶠ u in 𝓝 t, T (angle u) = angle (f u)) ∧
      angularDensity d (f t) * |v| = angularDensity d t := by
  obtain ⟨i, hi⟩ := exists_denominator t
  obtain ⟨j, g, hg, hchart, hcoeff⟩ := hT i (ratio i t)
  let a : ℝ := (if i then -1 else 1) / denominator i t ^ 2
  let b : ℝ := (if j then -1 else 1) / (1 + g (ratio i t) ^ 2)
  have hr : HasDerivAt (ratio i) a t := ratio_hasDerivAt i t hi
  have hd := ((hg.differentiableAt (by simp)).hasDerivAt.comp t hr)
  refine ⟨fun u => chartAngle j (g (ratio i u)), b * (deriv g (ratio i t) * a),
    (chartAngle_hasDerivAt j _).comp t hd, ?_, ?_⟩
  · filter_upwards [(continuous_denominator i).continuousAt.eventually_ne hi,
      hr.continuousAt.eventually hchart] with u hu hgu
    rw [angle_eq_chart i u hu, angle_chartAngle, hgu]
  · rw [angularDensity_chartAngle, abs_mul, abs_mul, angularDensity_eq d i t hi]
    dsimp only [a, b]
    rw [abs_signed_div i (sq_pos_of_ne_zero hi),
      abs_signed_div j (by positivity)]
    calc
      _ = (d.coeff j (g (ratio i t)) * |deriv g (ratio i t)|) /
            denominator i t ^ 2 := by
              field_simp [(sq_pos_of_ne_zero hi).ne']
      _ = _ := by rw [hcoeff]

private theorem exists_continuous_angular_lift (d : Density) (T : Line → Line)
    (hT : Preserves d T) :
    ∃ F : C(ℝ, ℝ), ∀ t : ℝ, angle (F t) = T (angle t) := by
  let A : ℝ → AddCircle π := fun t => angleEquiv.symm (T (angle t))
  have hc : Continuous A := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨f, v, hf, he, -⟩ := local_angular_lift d T hT t
    refine ((AddCircle.continuous_mk' π).continuousAt.comp hf.continuousAt).congr ?_
    filter_upwards [he] with u hu
    exact angleEquiv.injective ((angleEquiv_coe _).trans
      (hu.symm.trans (angleEquiv.apply_symm_apply _).symm))
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (A 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe π).existsUnique_continuousMap_lifts
      (⟨A, hc⟩ : C(ℝ, AddCircle π)) 0 e he
  refine ⟨F, fun t => ?_⟩
  have h := congrFun hF t
  change (F t : AddCircle π) = A t at h
  exact (angleEquiv_coe _).symm.trans ((congrArg angleEquiv h).trans
    (angleEquiv.apply_symm_apply _))

private theorem angular_lift_hasDerivAt (d : Density) (T : Line → Line) (hT : Preserves d T)
    (F : C(ℝ, ℝ)) (hF : ∀ t : ℝ, angle (F t) = T (angle t)) (t : ℝ) :
    ∃ v : ℝ, HasDerivAt F v t ∧ angularDensity d (F t) * |v| = angularDensity d t := by
  obtain ⟨f, v, hf, hlocal, hd⟩ := local_angular_lift d T hT t
  have hco : (fun u => (F u : AddCircle π)) =ᶠ[𝓝 t] (fun u => (f u : AddCircle π)) :=
    hlocal.mono fun u hu => angle_eq_iff.mp ((hF u).trans hu)
  let k : ℝ := F t - f t
  have hk : (k : AddCircle π) = 0 := by
    rw [show k = F t - f t from rfl, AddCircle.coe_sub, hco.eq_of_nhds, sub_self]
  let g : ℝ → ℝ := fun u => f u + k
  have hgd : HasDerivAt g v t := hf.add_const k
  have hgt : g t = F t := by dsimp [g, k]; ring
  let _ : Fact (0 < π) := ⟨pi_pos⟩
  let left : ℝ := F t - π / 2
  have hmem : F t ∈ Ioo left (left + π) :=
    ⟨by dsimp [left]; linarith [pi_pos], by dsimp [left]; linarith [pi_pos]⟩
  have hgerm : (F : ℝ → ℝ) =ᶠ[𝓝 t] g := by
    filter_upwards [hco,
      F.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hmem),
      hgd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hgt.symm ▸ hmem))] with u hu hFu hgu
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hFu)
      (Ioo_subset_Ico_self hgu)).mp
    change (F u : AddCircle π) = ((f u + k : ℝ) : AddCircle π)
    rw [AddCircle.coe_add, hk, add_zero, hu]
  refine ⟨v, hgd.congr_of_eventuallyEq hgerm, ?_⟩
  have hper := (coe_circle_eq_iff.mp hco.eq_of_nhds)
  obtain ⟨n, hn⟩ := hper
  rwa [hn, (angularDensity_periodic d).zsmul n (f t)]

/-- Integration of a positive smooth invariant density conjugates a fixed-point-free
smooth bijection of the real projective line to a translation. -/
theorem circleTranslation : CircleTranslationSpec.circleTranslation := by
  intro d T _ hT hfixed
  let L := arclength d π
  let r : Line ≃ AddCircle L := angleEquiv.symm.trans (lengthEquiv d)
  have hr (t : ℝ) : r (angle t) = (arclength d t : AddCircle L) :=
    show lengthEquiv d (angleEquiv.symm (angle t)) = _ by
      rw [← angleEquiv_coe t, angleEquiv.symm_apply_apply]
      rfl
  refine ⟨arclength_period_positive d, ?_⟩
  obtain ⟨F, hF⟩ := exists_continuous_angular_lift d T hT
  let B : ℝ → ℝ := arclength d ∘ F
  have hB (t : ℝ) : ∃ v : ℝ, HasDerivAt B v t ∧ |v| = angularDensity d t := by
    obtain ⟨v, hv, he⟩ := angular_lift_hasDerivAt d T hT F hF t
    exact ⟨_, (arclength_hasDerivAt d (F t)).comp t hv,
      by rwa [abs_mul, abs_of_pos (angularDensity_positive d (F t))]⟩
  have hBdiff : Differentiable ℝ B := fun t => (hB t).choose_spec.1.differentiableAt
  have habs (t : ℝ) : |deriv B t| = angularDensity d t := by
    obtain ⟨v, hv, he⟩ := hB t
    rwa [hv.deriv]
  have hne (t : ℝ) : deriv B t ≠ 0 := by
    intro hz
    have hp := angularDensity_positive d t
    rw [← habs t, hz, abs_zero] at hp
    exact (lt_irrefl _ hp)
  have hs := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne
    (s := (univ : Set ℝ)) (f := B) (f' := deriv B) (m := 0) convex_univ
    (fun t _ => (hBdiff t).hasDerivAt.hasDerivWithinAt) (fun t _ => hne t)
  have haction (t : ℝ) : r (T (angle t)) = (B t : AddCircle L) := by
    rw [← hF t, hr]
    rfl
  rcases hs with hneg | hpos
  · have hder (t : ℝ) : HasDerivAt B (-angularDensity d t) t := by
      have h := habs t
      rw [abs_of_neg (hneg t (mem_univ _))] at h
      rw [← h, neg_neg]
      exact (hBdiff t).hasDerivAt
    have hsum (t : ℝ) : HasDerivAt (fun u => B u + arclength d u) 0 t := by
      simpa using (hder t).fun_add (arclength_hasDerivAt d t)
    have hform (t : ℝ) : B t = B 0 - arclength d t := by
      have h := is_const_of_deriv_eq_zero (fun t => (hsum t).differentiableAt)
        (fun t => (hsum t).deriv) t 0
      rw [arclength_zero, add_zero] at h
      linarith
    let q : AddCircle L := ((B 0 / 2 : ℝ) : AddCircle L)
    obtain ⟨t, ht⟩ := angle_surjective (r.symm q)
    have hq : r (angle t) = q := by rw [ht, r.apply_symm_apply]
    have hdouble : (B 0 : AddCircle L) = q + q := by
      rw [← AddCircle.coe_add]
      congr 1
      ring
    exfalso
    apply hfixed (angle t)
    apply r.injective
    rw [haction, hform, AddCircle.coe_sub, ← hr, hq, hdouble, add_sub_cancel_right]
  · have hder (t : ℝ) : HasDerivAt B (angularDensity d t) t := by
      rw [← habs t, abs_of_pos (hpos t (mem_univ _))]
      exact (hBdiff t).hasDerivAt
    have hdiff (t : ℝ) : HasDerivAt (fun u => B u - arclength d u) 0 t := by
      simpa using (hder t).fun_sub (arclength_hasDerivAt d t)
    have hform (t : ℝ) : B t = arclength d t + B 0 := by
      have h := is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
        (fun t => (hdiff t).deriv) t 0
      rw [arclength_zero, sub_zero] at h
      linarith
    refine ⟨r, (B 0 : AddCircle L), hr, ?_⟩
    intro p
    obtain ⟨t, rfl⟩ := angle_surjective p
    rw [haction, hform, AddCircle.coe_add, hr]

end JointGeometry.Projective
