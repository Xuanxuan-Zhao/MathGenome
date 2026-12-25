import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_NestedChords
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_StandardConic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TangentBiquadratic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.LinearCombination

namespace JointGeometry.GEO03.Poncelet.Biquadratic

open Specs.GEO03.Poncelet.Biquadratic
open scoped RealInnerProductSpace

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> assumption

private theorem hom_ext {x y : Homogeneous}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i
  fin_cases i <;> assumption

@[simp] private theorem vec_zero (a b : ℝ) : vector a b 0 = a := rfl
@[simp] private theorem vec_one (a b : ℝ) : vector a b 1 = b := rfl
@[simp] private theorem vec_coords (p : Plane) : vector (p 0) (p 1) = p :=
  plane_ext rfl rfl

private theorem inner_coords (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

private theorem norm_coords (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem mem_unit (p : Plane) :
    p ∈ Metric.sphere (0 : Plane) 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← norm_coords]
  constructor <;> intro h <;> nlinarith [norm_nonneg p]

private theorem affine_apply (f : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    f p = f.linear p + f 0 := by
  simpa using f.map_vadd (0 : Plane) p

private noncomputable def extensionLinear (f : Plane ≃ᵃ[ℝ] Plane) :
    Homogeneous →ₗ[ℝ] Homogeneous where
  toFun := extend f
  map_add' x y := by
    have hv : vector (x 0 + y 0) (x 1 + y 1) =
        vector (x 0) (x 1) + vector (y 0) (y 1) := plane_ext rfl rfl
    apply hom_ext
    · simp [extend, hv, Pi.add_apply, add_smul]
      ring
    · simp [extend, hv, Pi.add_apply, add_smul]
      ring
    · rfl
  map_smul' a x := by
    have hv : vector (a * x 0) (a * x 1) = a • vector (x 0) (x 1) :=
      plane_ext rfl rfl
    apply hom_ext
    · simp [extend, hv, Pi.smul_apply]; ring
    · simp [extend, hv, Pi.smul_apply]; ring
    · rfl

private theorem extension_inj (f : Plane ≃ᵃ[ℝ] Plane) : Function.Injective (extend f) := by
  intro x y h
  have hz : x 2 = y 2 := congrFun h 2
  have he : f.linear (vector (x 0) (x 1)) + x 2 • f 0 =
      f.linear (vector (y 0) (y 1)) + y 2 • f 0 :=
    plane_ext (congrFun h 0) (congrFun h 1)
  rw [hz] at he
  have hv := f.linear.injective (add_right_cancel he)
  exact hom_ext (congrArg (fun p : Plane => p 0) hv) (congrArg (fun p : Plane => p 1) hv) hz

private theorem extend_lift (f : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    extend f (affineLift p) = affineLift (f p) := by
  have h : f.linear (vector (p 0) (p 1)) + (1 : ℝ) • f 0 = f p := by
    rw [vec_coords, one_smul, affine_apply f p]
  exact hom_ext (congrArg (fun p : Plane => p 0) h) (congrArg (fun p : Plane => p 1) h) rfl

private theorem decomp (x : Homogeneous) :
    x = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by
  apply hom_ext <;> simp [Pi.add_apply]

private theorem pullback_pair (f : Plane ≃ᵃ[ℝ] Plane) (l x : Homogeneous) :
    pairing (pullback f l) x = pairing l (extend f x) := by
  have h : extend f x =
      x 0 • extend f ![1, 0, 0] + x 1 • extend f ![0, 1, 0] +
        x 2 • extend f ![0, 0, 1] := by
    conv_lhs => rw [decomp x]
    change extensionLinear f (_ + _ + _) = _
    simp only [map_add, map_smul]
    rfl
  rw [h]
  simp [pullback, pairing, Pi.add_apply, Pi.smul_apply]
  ring

theorem affine_extension : AffineExtension := by
  intro f
  exact ⟨⟨LinearEquiv.ofInjectiveEndo (extensionLinear f) (extension_inj f), fun _ => rfl⟩,
    extend_lift f, pullback_pair f⟩

theorem ellipse_completion : EllipseCompletion := by
  intro V P _ _ _ K f
  constructor
  · intro p
    rw [ellipseEval, extend_lift]
    change _ ↔ f.symm p ∈ Metric.sphere (0 : Plane) 1
    rw [mem_unit]
    have h : (K.trans f.symm) (K.symm p) = f.symm p := by simp
    rw [h]
    simp [circleEval, affineLift, sub_eq_zero]
  · intro x hx he hz
    let g := K.trans f.symm
    have hc : (extend g x 0)^2 + (extend g x 1)^2 = 0 := by
      change circleEval (extend g x) = 0 at he
      have h2 : extend g x 2 = 0 := hz
      simpa [circleEval, h2] using he
    have h0 : extend g x 0 = 0 := by nlinarith [sq_nonneg (extend g x 1)]
    have h1 : extend g x 1 = 0 := by nlinarith [sq_nonneg (extend g x 0)]
    have h : extend g x = extensionLinear g 0 := by
      rw [map_zero]
      exact hom_ext h0 h1 hz
    exact hx (extension_inj g h)

private theorem ellipse_eval_scale (K f : Plane ≃ᵃ[ℝ] P) (z : ℝ) (x : Homogeneous) :
    ellipseEval K f (z • x) = z ^ 2 * ellipseEval K f x := by
  have he : extend (K.trans f.symm) (z • x) = z • extend (K.trans f.symm) x :=
    map_smul (extensionLinear (K.trans f.symm)) z x
  simp [ellipseEval, he, circleEval, Pi.smul_apply]
  ring

theorem homogeneous_ellipse : HomogeneousEllipse := by
  intro V P _ _ _ K f x hx
  constructor
  · intro h
    have hz := (ellipse_completion K f).2 x hx h
    let p := K (vector (x 0 / x 2) (x 1 / x 2))
    have he : x = x 2 • affineLift (K.symm p) := by
      have hp : K.symm p = vector (x 0 / x 2) (x 1 / x 2) := K.symm_apply_apply _
      rw [hp]
      exact hom_ext (mul_div_cancel₀ _ hz).symm (mul_div_cancel₀ _ hz).symm (mul_one _).symm
    refine ⟨p, (ellipse_completion K f).1 p |>.1 ?_, x 2, hz, he⟩
    rw [he, ellipse_eval_scale] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
  · rintro ⟨p, hp, z, _, rfl⟩
    rw [ellipse_eval_scale, (ellipse_completion K f).1 p |>.2 hp, mul_zero]

private theorem denom_pos (s : Parameter) (hs : s ≠ 0) : 0 < s 0 ^ 2 + s 1 ^ 2 := by
  by_contra! h
  apply hs
  funext i
  fin_cases i
  · change s 0 = 0
    nlinarith [sq_nonneg (s 1)]
  · change s 1 = 0
    nlinarith [sq_nonneg (s 0)]

private theorem circle_mem_unit (s : Parameter) (hs : s ≠ 0) :
    circlePoint s ∈ Metric.sphere (0 : Plane) 1 := by
  rw [mem_unit]
  simp only [circlePoint, vec_zero, vec_one]
  field_simp [(denom_pos s hs).ne']
  ring

private theorem lift_ne_zero (p : Plane) : affineLift p ≠ 0 :=
  fun h => one_ne_zero (congrFun h 2 : (1 : ℝ) = 0)

private noncomputable def circleLinear : Homogeneous →ₗ[ℝ] Homogeneous where
  toFun := circleTransform
  map_add' x y := by
    apply hom_ext <;> simp [circleTransform, Pi.add_apply] <;> ring
  map_smul' a x := by
    apply hom_ext <;> simp [circleTransform, Pi.smul_apply] <;> ring

private theorem circleLinear_inj : Function.Injective circleLinear := by
  intro x y h
  have h0 : x 0 - x 2 = y 0 - y 2 := congrFun h 0
  have h1 : 2 * x 1 = 2 * y 1 := congrFun h 1
  have h2 : x 0 + x 2 = y 0 + y 2 := congrFun h 2
  exact hom_ext (by linarith) (by linarith) (by linarith)

private noncomputable def circleEquiv : Homogeneous ≃ₗ[ℝ] Homogeneous :=
  LinearEquiv.ofInjectiveEndo circleLinear circleLinear_inj

private theorem circle_transform_eval (x : Homogeneous) :
    circleEval (circleEquiv x) = -4 * StandardConicSpec.standardEval x := by
  change circleEval (circleTransform x) = _
  simp [circleEval, circleTransform, StandardConicSpec.standardEval]
  ring

private theorem circle_rescale (a : ℝ) (ha : a ≠ 0) (s : Parameter) (hs : s ≠ 0) :
    circlePoint (a • s) = circlePoint s := by
  have hd := (denom_pos s hs).ne'
  have he : (a * s 0)^2 + (a * s 1)^2 = a^2 * (s 0^2 + s 1^2) := by ring
  apply plane_ext <;>
    simp only [circlePoint, vec_zero, vec_one, Pi.smul_apply, smul_eq_mul, he] <;>
    field_simp [ha, hd]

private noncomputable def projectiveCircle :
    ParameterLine → Metric.sphere (0 : Plane) 1 :=
  Projectivization.lift (fun s => ⟨circlePoint s.1, circle_mem_unit s.1 s.2⟩)
    (by
      rintro ⟨s, hs⟩ ⟨t, ht⟩ a h
      change s = a • t at h
      have ha : a ≠ 0 := by
        rintro rfl
        exact hs (by simpa using h)
      apply Subtype.ext
      change circlePoint s = circlePoint t
      rw [h, circle_rescale a ha t ht])

private theorem circle_projectivity (p : ParameterLine) :
    ProjectiveSpec.projectivity circleEquiv (StandardConicSpec.parametrization p) =
      Projectivization.mk ℝ (affineLift (projectiveCircle p).val) (lift_ne_zero _) := by
  induction p using Projectivization.ind with
  | h s hs =>
    rw [StandardConic.parametrization_mk]
    change Projectivization.mk ℝ (circleEquiv (StandardConicSpec.quadraticCoordinates s)) _ =
      Projectivization.mk ℝ (affineLift (circlePoint s)) _
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
    refine ⟨s 0 ^ 2 + s 1 ^ 2, ?_⟩
    have hd := (denom_pos s hs).ne'
    apply hom_ext
    · change (s 0 ^ 2 + s 1 ^ 2) * ((s 0 ^ 2 - s 1 ^ 2) / (s 0 ^ 2 + s 1 ^ 2)) = _
      rw [mul_div_cancel₀ _ hd]
      rfl
    · change (s 0 ^ 2 + s 1 ^ 2) * (2 * s 0 * s 1 / (s 0 ^ 2 + s 1 ^ 2)) = _
      rw [mul_div_cancel₀ _ hd]
      change 2 * s 0 * s 1 = 2 * (s 0 * s 1)
      ring
    · change (s 0 ^ 2 + s 1 ^ 2) * 1 = s 0 ^ 2 + s 1 ^ 2
      ring

private theorem lift_inj {p q : Plane}
    (h : Projectivization.mk ℝ (affineLift p) (lift_ne_zero _) =
      Projectivization.mk ℝ (affineLift q) (lift_ne_zero _)) : p = q := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have h2 : a * 1 = 1 := congrFun ha 2
  have h0 : a * q 0 = p 0 := congrFun ha 0
  have h1 : a * q 1 = p 1 := congrFun ha 1
  have ha1 : a = 1 := by linarith
  exact plane_ext (by simpa [ha1] using h0.symm) (by simpa [ha1] using h1.symm)

theorem parametrization : Parametrization := by
  have hb := StandardConic.parametrization_bijective (K := ℝ)
  have he : Function.Injective (ProjectiveSpec.projectivity circleEquiv) :=
    Projectivization.map_injective circleEquiv.toLinearMap circleEquiv.injective
  have hF : Function.Bijective projectiveCircle := by
    constructor
    · intro p q h
      apply hb.1
      apply he
      rw [circle_projectivity, circle_projectivity, h]
    · intro u
      let x := circleEquiv.symm (affineLift u.val)
      have hx : x ≠ 0 := fun h => lift_ne_zero u.val (by
        have heq := congrArg circleEquiv h
        simpa [x] using heq)
      have hz : StandardConicSpec.standardEval x = 0 := by
        have h := circle_transform_eval x
        have hq : circleEval (affineLift u.val) = 0 := by
          change u.val 0 ^ 2 + u.val 1 ^ 2 - 1 ^ 2 = 0
          have hu := (mem_unit u.val).1 u.property
          linarith
        rw [show circleEquiv x = affineLift u.val from circleEquiv.apply_symm_apply _, hq] at h
        linarith
      have hr : Projectivization.mk ℝ x hx ∈ Set.range (@StandardConicSpec.parametrization ℝ _) := by
        rw [hb.2, StandardConic.mem_standardLocus_mk]
        exact hz
      obtain ⟨p, hp⟩ := hr
      refine ⟨p, Subtype.ext (lift_inj ?_)⟩
      rw [← circle_projectivity, hp]
      change Projectivization.mk ℝ (circleEquiv x) _ = _
      congr 1
      exact circleEquiv.apply_symm_apply _
  exact ⟨circleEquiv, Equiv.ofBijective projectiveCircle hF, fun _ => rfl,
    fun _ _ => rfl, circle_projectivity⟩

theorem smooth_charts : SmoothCharts := by
  have hn : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r => by nlinarith [sq_nonneg r]
  have hd : ContDiff ℝ ⊤ (fun r : ℝ => 1 + r ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hd' : ContDiff ℝ ⊤ (fun r : ℝ => r ^ 2 + 1) :=
    (contDiff_id.pow 2).add contDiff_const
  have hn' : ∀ r : ℝ, r ^ 2 + 1 ≠ 0 := fun r => by nlinarith [sq_nonneg r]
  constructor
  · apply (contDiff_piLp 2).2
    intro i
    fin_cases i
    · change ContDiff ℝ ⊤ (fun r : ℝ => (1^2 - r^2) / (1^2 + r^2))
      simp only [one_pow]
      exact (contDiff_const.sub (contDiff_id.pow 2)).div hd hn
    · change ContDiff ℝ ⊤ (fun r : ℝ => (2 * 1 * r) / (1^2 + r^2))
      simp only [mul_one, one_pow]
      exact (contDiff_const.mul contDiff_id).div hd hn
  · apply (contDiff_piLp 2).2
    intro i
    fin_cases i
    · change ContDiff ℝ ⊤ (fun r : ℝ => (r^2 - 1^2) / (r^2 + 1^2))
      simp only [one_pow]
      exact ((contDiff_id.pow 2).sub contDiff_const).div hd' hn'
    · change ContDiff ℝ ⊤ (fun r : ℝ => (2 * r * 1) / (r^2 + 1^2))
      simp only [mul_one, one_pow]
      exact (contDiff_const.mul contDiff_id).div hd' hn'


private theorem chord_symm (s t : Parameter) : chord s t = chord t s := by
  apply hom_ext <;> simp [chord] <;> ring

private theorem chord_scale (a b : ℝ) (s t : Parameter) :
    chord (a • s) (b • t) = (a * b) • chord s t := by
  apply hom_ext <;> simp [chord, Pi.smul_apply] <;> ring

private theorem chord_ne {s t : Parameter} (hs : s ≠ 0) (ht : t ≠ 0) : chord s t ≠ 0 := by
  intro h
  have h0 : s 0 * t 0 - s 1 * t 1 = 0 := congrFun h 0
  have h1 : s 0 * t 1 + s 1 * t 0 = 0 := congrFun h 1
  have h2 : -(s 0 * t 0 + s 1 * t 1) = 0 := congrFun h 2
  have h00 : s 0 * t 0 = 0 := by linarith
  have h11 : s 1 * t 1 = 0 := by linarith
  apply ht
  have ht0t1 : t 0 = 0 ∧ t 1 = 0 := by
    by_cases hs0 : s 0 = 0
    · have hs1 : s 1 ≠ 0 := by
        intro hz
        apply hs
        funext i
        fin_cases i <;> assumption
      exact ⟨(mul_eq_zero.mp (by simpa [hs0] using h1)).resolve_left hs1,
        (mul_eq_zero.mp h11).resolve_left hs1⟩
    · have ht0 := (mul_eq_zero.mp h00).resolve_left hs0
      exact ⟨ht0, (mul_eq_zero.mp (by simpa [ht0] using h1)).resolve_left hs0⟩
  funext i
  fin_cases i
  · exact ht0t1.1
  · exact ht0t1.2

private theorem chord_incident (s t : Parameter) (hs : s ≠ 0) :
    pairing (chord s t) (affineLift (circlePoint s)) = 0 := by
  simp [pairing, chord, affineLift, circlePoint]
  field_simp [(denom_pos s hs).ne']
  ring

theorem chord_formula : ChordFormula := by
  constructor
  · intro s t x
    simp [pairing, chord, circleTransform, standardChord]
    ring
  · intro s t hs ht
    exact ⟨chord_ne hs ht, chord_incident s t hs, chord_symm t s ▸ chord_incident t s ht⟩

private theorem chord_diagonal (s : Parameter) (hs : s ≠ 0) (z : Plane) :
    pairing (chord s s) (affineLift z) =
      (s 0 ^ 2 + s 1 ^ 2) * (⟪circlePoint s, z⟫ - 1) := by
  simp [pairing, chord, affineLift, circlePoint, inner_coords]
  field_simp [(denom_pos s hs).ne']
  ring

theorem diagonal_tangent : DiagonalTangent := by
  intro V P _ _ _ K s hs
  ext p
  change pairing (chord s s) (affineLift (K.symm p)) = 0 ↔ ⟪circlePoint s, K.symm p⟫ = 1
  rw [chord_diagonal s hs, mul_eq_zero, or_iff_right (denom_pos s hs).ne', sub_eq_zero]

private theorem innerChord_eval (K C : Plane ≃ᵃ[ℝ] P) (s t : Parameter) (p : P) :
    pairing (innerChord K C s t) (affineLift (C.symm p)) =
      pairing (chord s t) (affineLift (K.symm p)) := by
  rw [innerChord, pullback_pair, extend_lift]
  simp

private theorem pullback_ne (f : Plane ≃ᵃ[ℝ] Plane) {l : Homogeneous} (hl : l ≠ 0) :
    pullback f l ≠ 0 := by
  intro h
  obtain ⟨E, hE⟩ := (affine_extension f).1
  have hz (x : Homogeneous) : pairing l x = 0 := by
    have he := pullback_pair f l (E.symm x)
    rw [h, ← hE, E.apply_symm_apply] at he
    simpa [pairing] using he.symm
  apply hl
  apply hom_ext
  · simpa [pairing] using hz ![1, 0, 0]
  · simpa [pairing] using hz ![0, 1, 0]
  · simpa [pairing] using hz ![0, 0, 1]

private theorem point_mem (K : Plane ≃ᵃ[ℝ] P) (s : Parameter) (hs : s ≠ 0) :
    point K s ∈ boundary K := by
  change K.symm (K (circlePoint s)) ∈ Metric.sphere (0 : Plane) 1
  simpa using circle_mem_unit s hs

private theorem mk_eq_of_point_eq (K : Plane ≃ᵃ[ℝ] P) {s t : Parameter}
    (hs : s ≠ 0) (ht : t ≠ 0) (h : point K s = point K t) :
    Projectivization.mk ℝ s hs = Projectivization.mk ℝ t ht := by
  obtain ⟨_, F, _, hF, _⟩ := parametrization
  apply F.injective
  apply Subtype.ext
  rw [hF, hF]
  exact K.injective h

private theorem dual_zero_iff (l : Homogeneous) (hl : l ≠ 0) :
    circleEval l = 0 ↔ ∃ u ∈ Metric.sphere (0 : Plane) 1,
      ∀ z : Plane, pairing l (affineLift z) = 0 ↔ ⟪u, z⟫ = 1 := by
  constructor
  · intro h
    change l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2 = 0 at h
    have hc : l 2 ≠ 0 := by
      intro hc
      apply hl
      have h0 : l 0 ^ 2 = 0 := by nlinarith [sq_nonneg (l 0), sq_nonneg (l 1)]
      have h1 : l 1 ^ 2 = 0 := by nlinarith [sq_nonneg (l 0), sq_nonneg (l 1)]
      exact hom_ext (eq_zero_of_pow_eq_zero h0) (eq_zero_of_pow_eq_zero h1) hc
    let u := vector (-l 0 / l 2) (-l 1 / l 2)
    refine ⟨u, (mem_unit u).2 ?_, ?_⟩
    · change (-l 0 / l 2)^2 + (-l 1 / l 2)^2 = 1
      field_simp [hc]
      linear_combination h
    · intro z
      have he : pairing l (affineLift z) = -l 2 * (⟪u, z⟫ - 1) := by
        simp [pairing, affineLift, inner_coords, u]
        field_simp [hc]
        ring
      rw [he, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hc), sub_eq_zero]
  · rintro ⟨u, hu, h⟩
    have hu' := (mem_unit u).1 hu
    have h1 := (h u).2 (by rw [inner_coords]; nlinarith)
    have h2 := (h (vector (u 0 - u 1) (u 1 + u 0))).2 (by
      simp [inner_coords]
      linear_combination hu')
    change l 0 * u 0 + l 1 * u 1 + l 2 * 1 = 0 at h1
    change l 0 * (u 0 - u 1) + l 1 * (u 1 + u 0) + l 2 * 1 = 0 at h2
    have ha : l 0 = - l 2 * u 0 := by
      linear_combination u 0 * h1 - u 1 * (h2 - h1) - l 0 * hu'
    have hb : l 1 = - l 2 * u 1 := by
      linear_combination u 1 * h1 + u 0 * (h2 - h1) - l 1 * hu'
    simp only [circleEval, ha, hb]
    linear_combination l 2 ^ 2 * hu'

theorem dual_tangency : DualTangency := dual_zero_iff

private theorem dual_zero_of_two_points (l : Homogeneous) {z w u : Plane}
    (hn : z ≠ w) (hu : u ∈ Metric.sphere (0 : Plane) 1)
    (hz : pairing l (affineLift z) = 0) (hw : pairing l (affineLift w) = 0)
    (huz : ⟪u, z⟫ = 1) (huw : ⟪u, w⟫ = 1) : circleEval l = 0 := by
  simp only [inner_coords] at huz huw
  change l 0 * z 0 + l 1 * z 1 + l 2 * 1 = 0 at hz
  change l 0 * w 0 + l 1 * w 1 + l 2 * 1 = 0 at hw
  have hc : l 0 * u 1 - l 1 * u 0 = 0 := by
    by_cases h0 : z 0 = w 0
    · have h1 : z 1 - w 1 ≠ 0 := sub_ne_zero.mpr (fun h => hn (plane_ext h0 h))
      refine (mul_eq_zero.mp (show (z 1 - w 1) * (l 0 * u 1 - l 1 * u 0) = 0 by
        linear_combination l 0 * (huz - huw) - u 0 * (hz - hw) -
          (l 0 * u 0 - u 0 * l 0) * h0)).resolve_left h1
    · refine (mul_eq_zero.mp (show (z 0 - w 0) * (l 0 * u 1 - l 1 * u 0) = 0 by
        linear_combination u 1 * (hz - hw) - l 1 * (huz - huw))).resolve_left (sub_ne_zero.mpr h0)
  have hu' := (mem_unit u).1 hu
  let a := l 0 * u 0 + l 1 * u 1
  have h0 : l 0 = a * u 0 := by
    dsimp [a]
    linear_combination u 1 * hc - l 0 * hu'
  have h1 : l 1 = a * u 1 := by
    dsimp [a]
    linear_combination -u 0 * hc - l 1 * hu'
  have h2 : l 2 = -a := by
    rw [h0, h1] at hz
    linear_combination hz - a * huz
  rw [circleEval, h0, h1, h2]
  linear_combination a ^ 2 * hu'

theorem tangency_criterion : TangencyCriterion := by
  intro V P _ _ _ K C hn s t hs ht
  let l := innerChord K C s t
  have hl : l ≠ 0 := pullback_ne _ (chord_ne hs ht)
  have hp : pairing l (affineLift (C.symm (point K s))) = 0 := by
    rw [show l = innerChord K C s t from rfl, innerChord_eval]
    simpa [point] using chord_incident s t hs
  have hq : pairing l (affineLift (C.symm (point K t))) = 0 := by
    rw [show l = innerChord K C s t from rfl, innerChord_eval, chord_symm]
    simpa [point] using chord_incident t s ht
  change circleEval l = 0 ↔ _
  constructor
  · intro h
    obtain ⟨u, hu, hline⟩ := (dual_zero_iff l hl).1 h
    refine ⟨?_, u, hu, (hline _).1 hp, (hline _).1 hq⟩
    intro he
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1
      (mk_eq_of_point_eq K ht hs he.symm)
    have ha0 : a ≠ 0 := by
      intro hzero
      exact ht (by simpa [hzero] using ha.symm)
    have hcontact : pairing l (affineLift (C.symm (C u))) = 0 := by
      apply (hline _).2
      rw [C.symm_apply_apply, inner_coords]
      nlinarith [(mem_unit u).1 hu]
    rw [show l = innerChord K C s t from rfl, innerChord_eval, ← ha, show chord s (a • s) = a • chord s s from by
      simpa using chord_scale 1 a s s] at hcontact
    have hlineK : C u ∈ tangentLine K (circlePoint s) := by
      have hzero : pairing (chord s s) (affineLift (K.symm (C u))) = 0 := by
        simp only [pairing, Pi.smul_apply, smul_eq_mul] at hcontact
        apply (mul_eq_zero.mp ?_).resolve_left ha0
        dsimp [pairing]
        linear_combination hcontact
      exact Set.mem_of_mem_of_subset hzero (diagonal_tangent K s hs).le
    have hfilled : C u ∈ filled C := by
      change dist (C.symm (C u)) 0 ≤ 1
      rw [C.symm_apply_apply]
      exact (Metric.mem_sphere.mp hu).le
    exact Set.disjoint_left.mp (outer_tangent_disjoint K C hn _ (circle_mem_unit s hs)) hlineK hfilled
  · rintro ⟨hne, u, hu, huz, huw⟩
    exact dual_zero_of_two_points l (C.symm.injective.ne hne) hu hp hq huz huw


private theorem q_symm (K C : Plane ≃ᵃ[ℝ] P) (s t : Parameter) : Q K C s t = Q K C t s := by
  unfold Q innerChord
  rw [chord_symm]

private theorem q_scale (K C : Plane ≃ᵃ[ℝ] P) (a b : ℝ) (s t : Parameter) :
    Q K C (a • s) (b • t) = a ^ 2 * b ^ 2 * Q K C s t := by
  simp [Q, innerChord, chord_scale, circleEval, pullback, pairing, Pi.smul_apply]
  ring

private theorem q_expand (K C : Plane ≃ᵃ[ℝ] P) (s t : Parameter) :
    Q K C s t = A K C s * t 1 ^ 2 + B K C s * t 0 * t 1 + D K C s * t 0 ^ 2 := by
  simp [A, B, D, Q, innerChord, circleEval, pullback, pairing, chord]
  ring

theorem polynomial_data : PolynomialData := by
  intro V P _ _ _ K C
  refine ⟨q_symm K C, q_expand K C, q_scale K C, ?_, ?_⟩
  · let f0 : Parameter := ![1, 0]
    let f1 : Parameter := ![0, 1]
    let fm : Parameter := ![1, 1]
    let a0 := D K C f1
    let a1 := B K C f1
    let a2 := A K C f1
    let d0 := D K C f0
    let d1 := B K C f0
    let d2 := A K C f0
    let b0 := D K C fm - a0 - d0
    let b1 := B K C fm - a1 - d1
    let b2 := A K C fm - a2 - d2
    have ha (s : Parameter) : A K C s = a0 * s 0 ^ 2 + a1 * s 0 * s 1 + a2 * s 1 ^ 2 := by
      change Q K C s f1 = _
      rw [q_symm K C s f1, q_expand]
      dsimp [a0, a1, a2]
      ring
    have hd (s : Parameter) : D K C s = d0 * s 0 ^ 2 + d1 * s 0 * s 1 + d2 * s 1 ^ 2 := by
      change Q K C s f0 = _
      rw [q_symm K C s f0, q_expand]
      dsimp [d0, d1, d2]
      ring
    have hb (s : Parameter) : B K C s = b0 * s 0 ^ 2 + b1 * s 0 * s 1 + b2 * s 1 ^ 2 := by
      change Q K C s fm - A K C s - D K C s = _
      rw [q_symm K C s fm, q_expand, ha s, hd s]
      dsimp only [b0, b1, b2]
      ring
    refine ⟨b0^2 - 4*a0*d0, 2*b0*b1 - 4*(a0*d1+a1*d0),
      b1^2 + 2*b0*b2 - 4*(a0*d2+a1*d1+a2*d0),
      2*b1*b2 - 4*(a1*d2+a2*d1), b2^2 - 4*a2*d2, ?_⟩
    intro s
    rw [discriminant, ha, hb, hd]
    ring
  · intro r s
    have ht (t : Parameter) : Q K C (r • s) t = r ^ 2 * Q K C s t := by
      simpa using q_scale K C r 1 s t
    simp only [discriminant, B, A, D, ht]
    ring

theorem two_projective_roots : TwoProjectiveRoots := by
  intro V P _ _ _ K C hn s hs
  obtain ⟨_, F, _, hF, _⟩ := parametrization
  let G : ParameterLine → P := fun p => K (F p).val
  have hG (t : Parameter) (ht : t ≠ 0) : G (Projectivization.mk ℝ t ht) = point K t := by
    exact congrArg K (hF t ht)
  have hGi : Function.Injective G := fun _ _ h => F.injective (Subtype.ext (K.injective h))
  have hGs {p : P} (hp : p ∈ boundary K) : ∃ t, G t = p := by
    let y : Metric.sphere (0 : Plane) 1 := ⟨K.symm p, hp⟩
    refine ⟨F.symm y, ?_⟩
    simp [G, y]
  obtain ⟨q, r, hne, he⟩ := two_tangent_endpoints K C hn (point K s) (point_mem K s hs)
  have hq : q ∈ boundary K := by
    have h : q ∈ {x | x ∈ boundary K ∧ TangentChord C (point K s) x} := by
      rw [he]
      simp
    exact h.1
  have hr : r ∈ boundary K := by
    have h : r ∈ {x | x ∈ boundary K ∧ TangentChord C (point K s) x} := by
      rw [he]
      simp
    exact h.1
  obtain ⟨p, hp⟩ := hGs hq
  obtain ⟨q', hq'⟩ := hGs hr
  refine ⟨p, q', fun h => hne (hp.symm.trans (h ▸ hq')), ?_⟩
  intro t ht
  rw [tangency_criterion K C hn s t hs ht]
  have ht' := point_mem K t ht
  change TangentChord C (point K s) (point K t) ↔ _
  have hmem : point K t ∈ {x | x ∈ boundary K ∧ TangentChord C (point K s) x} ↔
      TangentChord C (point K s) (point K t) := and_iff_right ht'
  rw [← hmem, he, Set.mem_insert_iff, Set.mem_singleton_iff, ← hp, ← hq', ← hG t ht,
    hGi.eq_iff, hGi.eq_iff]

private theorem determinant_ne {u v : Parameter} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro hd
  apply h
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i <;> assumption
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by simpa [hv0] using hd)).resolve_right hv1
    refine ⟨u 1 / v 1, ?_⟩
    funext i
    fin_cases i
    · change u 1 / v 1 * v 0 = u 0
      simp [hv0, hu0]
    · exact div_mul_cancel₀ _ hv1
  · refine ⟨u 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · exact div_mul_cancel₀ _ hv0
    · change u 0 / v 0 * v 1 = u 1
      field_simp [hv0]
      linarith

/-- Two different zero directions of a nonzero binary form give a positive discriminant. -/
private theorem binary_discriminant_pos (a b d : ℝ) (u v w : Parameter)
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (hu : a * u 1 ^ 2 + b * u 0 * u 1 + d * u 0 ^ 2 = 0)
    (hv : a * v 1 ^ 2 + b * v 0 * v 1 + d * v 0 ^ 2 = 0)
    (hw : a * w 1 ^ 2 + b * w 0 * w 1 + d * w 0 ^ 2 ≠ 0) :
    0 < b ^ 2 - 4 * a * d := by
  let det := u 0 * v 1 - u 1 * v 0
  let m := 2*a*u 1*v 1 + b*(u 0*v 1 + u 1*v 0) + 2*d*u 0*v 0
  have hm : m ≠ 0 := by
    intro hm
    let j := w 0*v 1 - w 1*v 0
    let k := u 0*w 1 - u 1*w 0
    have he : det ^ 2 * (a*w 1^2 + b*w 0*w 1 + d*w 0^2) =
        j^2 * (a*u 1^2 + b*u 0*u 1 + d*u 0^2) + j*k*m +
          k^2 * (a*v 1^2 + b*v 0*v 1 + d*v 0^2) := by
      dsimp [det, j, k, m]
      ring
    rw [hu, hv, hm] at he
    have he' : det ^ 2 * (a*w 1^2 + b*w 0*w 1 + d*w 0^2) = 0 := by
      simpa only [mul_zero, zero_add, add_zero] using he
    exact hw ((mul_eq_zero.mp he').resolve_left (pow_ne_zero 2 hdet))
  have hd : det^2 * (b^2 - 4*a*d) = m^2 := by
    dsimp [det, m]
    linear_combination -4 * (a*v 1^2 + b*v 0*v 1 + d*v 0^2) * hu
  apply pos_of_mul_pos_right _ (sq_nonneg det)
  rw [hd]
  exact sq_pos_of_ne_zero hm

theorem positive_discriminant : PositiveDiscriminant := by
  intro V P _ _ _ K C hn s hs
  obtain ⟨p, q, hne, hroot⟩ := two_projective_roots K C hn s hs
  induction p using Projectivization.ind with
  | h u hu =>
    induction q using Projectivization.ind with
    | h v hv =>
      have hqu := (hroot u hu).2 (Or.inl rfl)
      have hqv := (hroot v hv).2 (Or.inr rfl)
      have hqs : Q K C s s ≠ 0 :=
        fun h => ((tangency_criterion K C hn s s hs hs).1 h).1 rfl
      rw [q_expand] at hqu hqv hqs
      exact binary_discriminant_pos _ _ _ u v s (determinant_ne hu hv hne) hqu hqv hqs

-- The coordinate models live in Specs so downstream statements can refer to them directly.
noncomputable abbrev circlePoint := Specs.GEO03.Poncelet.Biquadratic.circlePoint
noncomputable abbrev point := @Specs.GEO03.Poncelet.Biquadratic.point
noncomputable abbrev standardChord := Specs.GEO03.Poncelet.Biquadratic.standardChord
noncomputable abbrev chord := Specs.GEO03.Poncelet.Biquadratic.chord
noncomputable abbrev innerChord := @Specs.GEO03.Poncelet.Biquadratic.innerChord
noncomputable abbrev ellipseEval := @Specs.GEO03.Poncelet.Biquadratic.ellipseEval
noncomputable abbrev Q := @Specs.GEO03.Poncelet.Biquadratic.Q
noncomputable abbrev A := @Specs.GEO03.Poncelet.Biquadratic.A
noncomputable abbrev B := @Specs.GEO03.Poncelet.Biquadratic.B
noncomputable abbrev D := @Specs.GEO03.Poncelet.Biquadratic.D
noncomputable abbrev discriminant := @Specs.GEO03.Poncelet.Biquadratic.discriminant

end JointGeometry.GEO03.Poncelet.Biquadratic
