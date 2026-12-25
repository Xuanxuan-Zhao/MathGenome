import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Klein
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false

noncomputable section

namespace JointGeometry.Klein

open KleinSpecs SpaceFormSpecs Set
open P202.HyperboloidData (Spatial Ambient spatialDot graphPoint unitCurve)
open P202.Geometry.HyperboloidModel (lorentz_add_left lorentz_add_right lorentz_smul_left
  lorentz_smul_right lorentz_comm graphPoint_projection spatialDot_cauchy)

local notation "B" => P202.Geometry.HyperboloidModel.lorentz

abbrev project := @KleinSpecs.project
abbrev lift := @KleinSpecs.lift

private abbrev timeOne {n : ℕ} (x : E n) : Ambient n := ((spatialCoordinates n).symm x, 1)

private theorem norm_sq_coordinates {n : ℕ} (x : Spatial n) :
    ‖spatialCoordinates n x‖ ^ 2 = spatialDot x x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [spatialCoordinates, spatialDot, pow_two]

private theorem lorentz_timeOne_self {n : ℕ} (x : E n) :
    lorentz (timeOne x) (timeOne x) = ‖x‖ ^ 2 - 1 := by
  have h := norm_sq_coordinates ((spatialCoordinates n).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  change spatialDot ((spatialCoordinates n).symm x) ((spatialCoordinates n).symm x) -
    1 * 1 = ‖x‖ ^ 2 - 1
  rw [← h, mul_one]

private def central {n : ℕ} (p : Ambient n) : E n :=
  p.2⁻¹ • spatialCoordinates n p.1

private theorem central_timeOne {n : ℕ} (p : Ambient n) (hp : p.2 ≠ 0) :
    timeOne (central p) = p.2⁻¹ • p := by
  apply Prod.ext
  · change (spatialCoordinates n).symm (p.2⁻¹ • spatialCoordinates n p.1) = _
    rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  · change (1 : ℝ) = p.2⁻¹ * p.2
    rw [inv_mul_cancel₀ hp]

private theorem scale_timeOne {n : ℕ} (p : Hyperboloid n) :
    timeOne (project p) = p.val.2⁻¹ • p.val :=
  central_timeOne p.val p.property.2.ne'

open private lorentz_self from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance
open private future_basis from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance

private theorem project_mem {n : ℕ} (p : Hyperboloid n) :
    project p ∈ Metric.ball (0 : E n) 1 := by
  have h := lorentz_timeOne_self (project p)
  rw [scale_timeOne] at h
  change B _ _ = _ at h
  rw [lorentz_smul_left, lorentz_smul_right,
    show B p.val p.val = -1 from lorentz_self p] at h
  have hp : 0 < p.val.2⁻¹ := inv_pos.mpr p.property.2
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (project p)]

private theorem radicand_pos {n : ℕ} {x : E n} (hx : x ∈ Metric.ball 0 1) :
    0 < 1 - ‖x‖ ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  nlinarith [norm_nonneg x]

private theorem lift_mem {n : ℕ} {x : E n} (hx : x ∈ Metric.ball 0 1) :
    lift x ∈ P202.HyperboloidData.upperSheet n 1 := by
  have h := radicand_pos hx
  have hs := Real.sqrt_pos.mpr h
  refine ⟨?_, ?_⟩
  · change B
      ((Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ • timeOne x)
      ((Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ • timeOne x) = -(1 ^ 2)
    rw [lorentz_smul_left, lorentz_smul_right,
      show B (timeOne x) (timeOne x) = ‖x‖ ^ 2 - 1
        from lorentz_timeOne_self x, one_pow]
    field_simp
    nlinarith [Real.sq_sqrt h.le]
  · change 0 < (Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ * 1
    rw [mul_one]
    exact inv_pos.mpr hs

private theorem project_lift {n : ℕ} {x : E n} (hx : x ∈ Metric.ball 0 1) :
    project (⟨lift x, lift_mem hx⟩ : Hyperboloid n) = x := by
  let r := Real.sqrt (1 - ‖x‖ ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (radicand_pos hx)).ne'
  change (r⁻¹ * 1)⁻¹ • (spatialCoordinates n) (r⁻¹ • (spatialCoordinates n).symm x) = x
  rw [mul_one, inv_inv, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ hr, one_smul]

private theorem lift_project {n : ℕ} (p : Hyperboloid n) :
    lift (project p) = p.val := by
  have hp := p.property.2
  have h := lorentz_timeOne_self (project p)
  rw [scale_timeOne] at h
  change B _ _ = _ at h
  rw [lorentz_smul_left, lorentz_smul_right,
    show B p.val p.val = -1 from lorentz_self p] at h
  have he : 1 - ‖project p‖ ^ 2 = (p.val.2⁻¹) ^ 2 := by linarith
  change (Real.sqrt (1 - ‖project p‖ ^ 2))⁻¹ • timeOne (project p) = p.val
  rw [he, Real.sqrt_sq (inv_nonneg.mpr hp.le), inv_inv, scale_timeOne, smul_smul,
    mul_inv_cancel₀ hp.ne', one_smul]

theorem diffeomorphism : diffeomorphismType := by
  intro n
  let f : Hyperboloid n ≃ Ball n :=
    { toFun := fun p => ⟨project p, project_mem p⟩
      invFun := fun k => ⟨lift k.val, lift_mem k.property⟩
      left_inv := fun p => Subtype.ext (lift_project p)
      right_inv := fun k => Subtype.ext (project_lift k.property) }
  refine ⟨f, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro p
    have h := congrArg Prod.snd (graphPoint_projection p)
    change Real.sqrt (1 ^ 2 + spatialDot p.val.1 p.val.1) = p.val.2 at h
    rw [one_pow, ← norm_sq_coordinates] at h
    change p.val.2⁻¹ • spatialCoordinates n p.val.1 = _
    rw [h]
  · have hd : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Spatial n => (1 : ℝ) + ‖spatialCoordinates n x‖ ^ 2) :=
      contDiff_const.add ((contDiff_norm_sq ℝ).comp (spatialCoordinates n).contDiff)
    have hs (x : Spatial n) : 0 < 1 + ‖spatialCoordinates n x‖ ^ 2 := by positivity
    exact ((hd.sqrt (fun x => (hs x).ne')).inv
      (fun x => (Real.sqrt_pos.mpr (hs x)).ne')).smul (spatialCoordinates n).contDiff
  · change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun k : E n => (Real.sqrt (1 - ‖k‖ ^ 2))⁻¹ • (spatialCoordinates n).symm k)
      (Metric.ball 0 1)
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun k : E n => 1 - ‖k‖ ^ 2) (Metric.ball 0 1) :=
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
    exact ((hd.sqrt (fun _ hk => (radicand_pos hk).ne')).inv
      (fun _ hk => (Real.sqrt_pos.mpr (radicand_pos hk)).ne')).smul
      (spatialCoordinates n).symm.contDiff.contDiffOn

private theorem image_section {n : ℕ} (W : Submodule ℝ (Ambient n)) :
    project '' {p : Hyperboloid n | p.val ∈ W} =
      {x : E n | x ∈ Metric.ball 0 1 ∧ timeOne x ∈ W} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨project_mem p, scale_timeOne p ▸ W.smul_mem _ hp⟩
  · rintro ⟨hx, hW⟩
    exact ⟨⟨lift x, lift_mem hx⟩, W.smul_mem _ hW, project_lift hx⟩


private theorem lorentz_combination {n : ℕ} (p q : Ambient n) (a b : ℝ) :
    B (a • p + b • q) (a • p + b • q) =
      a ^ 2 * B p p + 2 * a * b * B p q + b ^ 2 * B q q := by
  simp only [lorentz_add_left, lorentz_add_right, lorentz_smul_left, lorentz_smul_right,
    lorentz_comm q p]
  ring

private theorem lorentz_combination_pair {n : ℕ} (p q : Ambient n) (a b c d : ℝ) :
    B (a • p + b • q) (c • p + d • q) =
      a * c * B p p + (a * d + b * c) * B p q + b * d * B q q := by
  simp only [lorentz_add_left, lorentz_add_right, lorentz_smul_left, lorentz_smul_right,
    lorentz_comm q p]
  ring

private theorem lorentz_sub {n : ℕ} (p q : Ambient n) :
    B (p - q) (p - q) = B p p - 2 * B p q + B q q := by
  convert lorentz_combination p q 1 (-1) using 1 <;> simp [sub_eq_add_neg]

private theorem time_dominates {n : ℕ} (p : Hyperboloid n) (e : Ambient n)
    (he : B p.val e = 0) (he₁ : B e e = 1) : |e.2| < p.val.2 := by
  have hp := p.property.2
  have hp' := lorentz_self p
  change spatialDot p.val.1 p.val.1 - p.val.2 * p.val.2 = -1 at hp'
  change spatialDot p.val.1 e.1 - p.val.2 * e.2 = 0 at he
  change spatialDot e.1 e.1 - e.2 * e.2 = 1 at he₁
  have h := spatialDot_cauchy p.val.1 e.1
  rw [show spatialDot p.val.1 e.1 = p.val.2 * e.2 by linarith,
    show spatialDot p.val.1 p.val.1 = p.val.2 ^ 2 - 1 by linarith,
    show spatialDot e.1 e.1 = e.2 ^ 2 + 1 by linarith] at h
  by_contra! hh
  have := (sq_le_sq₀ hp.le (abs_nonneg e.2)).2 hh
  rw [sq_abs] at this
  nlinarith

private theorem null_coordinates {n : ℕ} (l m : Ambient n)
    (hl : 0 < l.2) (hm : 0 < m.2) (hll : B l l = 0) (hmm : B m m = 0)
    (hlm : B l m < 0) :
    ‖central l‖ = 1 ∧ ‖central m‖ = 1 ∧ B (timeOne (central l)) (timeOne (central m)) < 0 := by
  have aux (v : Ambient n) (hv : 0 < v.2) (hvv : B v v = 0) : ‖central v‖ = 1 := by
    have hs := lorentz_timeOne_self (central v)
    change B _ _ = _ at hs
    rw [central_timeOne v hv.ne', lorentz_smul_left, lorentz_smul_right, hvv,
      mul_zero, mul_zero] at hs
    nlinarith [norm_nonneg (central v)]
  refine ⟨aux l hl hll, aux m hm hmm, ?_⟩
  rw [central_timeOne l hl.ne', central_timeOne m hm.ne', lorentz_smul_left, lorentz_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hl) (mul_neg_of_pos_of_neg (inv_pos.mpr hm) hlm)

private theorem null_basis {n : ℕ} (p : Hyperboloid n) (e : Ambient n)
    (he : B p.val e = 0) (he₁ : B e e = 1) :
    let l := p.val - e
    let m := p.val + e
    0 < l.2 ∧ 0 < m.2 ∧ B l l = 0 ∧ B m m = 0 ∧ B l m = -2 ∧
      Submodule.span ℝ ({l, m} : Set (Ambient n)) = Submodule.span ℝ {p.val, e} := by
  have h := abs_lt.mp (time_dominates p e he he₁)
  have hp : B p.val p.val = -1 := lorentz_self p
  refine ⟨sub_pos.mpr h.2, by change 0 < p.val.2 + e.2; linarith [h.1], ?_, ?_, ?_, ?_⟩
  · rw [lorentz_sub, hp, he, he₁]
    norm_num
  · have H := lorentz_combination p.val e 1 1
    rw [hp, he, he₁] at H
    norm_num at H
    exact H
  · have H := lorentz_combination_pair p.val e 1 (-1) 1 1
    rw [hp, he, he₁] at H
    norm_num at H
    simpa [sub_eq_add_neg] using H
  · apply le_antisymm <;> rw [Submodule.span_le] <;>
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    · exact ⟨Submodule.mem_span_pair.mpr ⟨1, -1, by simp [sub_eq_add_neg]⟩,
        Submodule.mem_span_pair.mpr ⟨1, 1, by simp⟩⟩
    · exact ⟨Submodule.mem_span_pair.mpr ⟨1/2, 1/2, by module⟩,
        Submodule.mem_span_pair.mpr ⟨-(1/2), 1/2, by module⟩⟩

private theorem normalized_span {n : ℕ} (l m : Ambient n) (hl : l.2 ≠ 0) (hm : m.2 ≠ 0) :
    Submodule.span ℝ ({timeOne (central l), timeOne (central m)} : Set (Ambient n)) =
      Submodule.span ℝ {l, m} := by
  rw [central_timeOne l hl, central_timeOne m hm]
  apply le_antisymm <;> rw [Submodule.span_le] <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  · exact ⟨Submodule.mem_span_pair.mpr ⟨l.2⁻¹, 0, by simp⟩,
      Submodule.mem_span_pair.mpr ⟨0, m.2⁻¹, by simp⟩⟩
  · exact ⟨Submodule.mem_span_pair.mpr ⟨l.2, 0, by simp [smul_smul, mul_inv_cancel₀ hl]⟩,
      Submodule.mem_span_pair.mpr ⟨0, m.2, by simp [smul_smul, mul_inv_cancel₀ hm]⟩⟩

private theorem section_null_basis {n : ℕ} (W : Submodule ℝ (Ambient n))
    (hW : LorentzDistanceSpecs.IsLorentzPlane W) :
    ∃ u v : E n, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ B (timeOne u) (timeOne v) < 0 ∧
      W = Submodule.span ℝ {timeOne u, timeOne v} := by
  obtain ⟨p, e, he, he₁, rfl⟩ := future_basis W hW
  let l := p.val - e
  let m := p.val + e
  obtain ⟨hl, hm, hll, hmm, hlm, hspan⟩ := null_basis p e he he₁
  obtain ⟨hu, hv, huv⟩ := null_coordinates l m hl hm hll hmm (by linarith)
  exact ⟨central l, central m, hu, hv, huv, (normalized_span l m hl.ne' hm.ne').trans hspan |>.symm⟩

private theorem timeOne_combination {n : ℕ} {x u v : E n} {a b : ℝ} :
    a • timeOne u + b • timeOne v = timeOne x ↔ a + b = 1 ∧ a • u + b • v = x := by
  rw [Prod.ext_iff]
  change (a • (spatialCoordinates n).symm u + b • (spatialCoordinates n).symm v =
    (spatialCoordinates n).symm x) ∧ a * 1 + b * 1 = 1 ↔ _
  rw [mul_one, mul_one, and_comm]
  simp only [← map_smul, ← map_add, (spatialCoordinates n).symm.injective.eq_iff]

private theorem norm_one_null {n : ℕ} {x : E n} (hx : ‖x‖ = 1) :
    B (timeOne x) (timeOne x) = 0 := by
  have h := lorentz_timeOne_self x
  change B (timeOne x) (timeOne x) = _ at h
  rw [hx] at h
  simpa only [one_pow, sub_self] using h

private theorem chord_of_null_pair {n : ℕ} (u v : E n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : B (timeOne u) (timeOne v) < 0) :
    project '' {p : Hyperboloid n | p.val ∈ Submodule.span ℝ {timeOne u, timeOne v}} =
      openSegment ℝ u v := by
  rw [image_section]
  ext x
  change (x ∈ Metric.ball 0 1 ∧ timeOne x ∈ Submodule.span ℝ {timeOne u, timeOne v}) ↔
    x ∈ openSegment ℝ u v
  rw [Submodule.mem_span_pair]
  have factored (a b : ℝ) (h : a • timeOne u + b • timeOne v = timeOne x) :
      ‖x‖ ^ 2 - 1 = (2 * B (timeOne u) (timeOne v)) * (a * b) := by
    rw [← lorentz_timeOne_self, ← h]
    change B _ _ = _
    rw [lorentz_combination, norm_one_null hu, norm_one_null hv]
    ring
  have hc' : 2 * B (timeOne u) (timeOne v) < 0 := by linarith
  rw [Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨hx, a, b, h⟩
    obtain ⟨hab, hx'⟩ := timeOne_combination.mp h
    have hm : ‖x‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg x]
    rw [factored a b h] at hm
    rcases mul_neg_iff.mp hm with hcontra | hgood
    · linarith [hcontra.1]
    · rcases mul_pos_iff.mp hgood.2 with hpos | hneg
      · exact ⟨a, b, hpos.1, hpos.2, hab, hx'⟩
      · linarith [hneg.1, hneg.2]
  · rintro ⟨a, b, ha, hb, hab, hx⟩
    have h := timeOne_combination.mpr ⟨hab, hx⟩
    refine ⟨?_, a, b, h⟩
    have hneg := mul_neg_of_neg_of_pos hc' (mul_pos ha hb)
    nlinarith [factored a b h, norm_nonneg x]


private theorem null_pair_neg {n : ℕ} (u v : E n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) : B (timeOne u) (timeOne v) < 0 := by
  have h := lorentz_sub (timeOne u) (timeOne v)
  rw [norm_one_null hu, norm_one_null hv] at h
  let z := (spatialCoordinates n).symm u - (spatialCoordinates n).symm v
  have hz : z ≠ 0 := sub_ne_zero.mpr (fun he => huv ((spatialCoordinates n).symm.injective he))
  have hpos : 0 < spatialDot z z :=
    lt_of_le_of_ne (P202.Geometry.HyperboloidModel.spatialDot_self_nonneg z)
      (fun hzero => hz (P202.Geometry.HyperboloidModel.spatialDot_self_eq_zero z |>.mp hzero.symm))
  change spatialDot z z - (1 - 1) * (1 - 1) = _ at h
  linarith

private theorem lorentz_plane_of_null_pair {n : ℕ} {l m : Ambient n}
    (hl : B l l = 0) (hm : B m m = 0) (hc : B l m < 0) :
    LorentzDistanceSpecs.IsLorentzPlane (Submodule.span ℝ {l, m}) := by
  let r := (Real.sqrt (-2 * B l m))⁻¹
  have hpos : 0 < -2 * B l m := by linarith
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  have hr' : r * r * (-2 * B l m) = 1 := by
    calc
      _ = (r * Real.sqrt (-2 * B l m)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hpos.le]
        ring
      _ = 1 := by
        dsimp [r]
        rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_pow]
  let p : Ambient n := r • l + r • m
  let e : Ambient n := (-r) • l + r • m
  refine ⟨p, e, ?_, ?_, ?_, ?_⟩
  · change B (r • l + r • m) (r • l + r • m) = -1
    rw [lorentz_combination, hl, hm]
    nlinarith only [hr']
  · change B (r • l + r • m) ((-r) • l + r • m) = 0
    rw [lorentz_combination_pair, hl, hm]
    ring
  · change B ((-r) • l + r • m) ((-r) • l + r • m) = 1
    rw [lorentz_combination, hl, hm]
    nlinarith only [hr']
  · apply le_antisymm <;> rw [Submodule.span_le] <;>
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    · let W := Submodule.span ℝ ({p, e} : Set (Ambient n))
      have hpW : p ∈ W := Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩
      have heW : e ∈ W := Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩
      have hleft : p - e = (2 * r) • l := by dsimp only [p, e]; module
      have hright : p + e = (2 * r) • m := by dsimp only [p, e]; module
      have hcancel (x : Ambient n) (hx : (2 * r) • x ∈ W) : x ∈ W := by
        have H := W.smul_mem (2 * r)⁻¹ hx
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hr), one_smul] at H
      exact ⟨hcancel l (hleft ▸ W.sub_mem hpW heW), hcancel m (hright ▸ W.add_mem hpW heW)⟩
    · exact ⟨Submodule.mem_span_pair.mpr ⟨r, r, rfl⟩,
        Submodule.mem_span_pair.mpr ⟨-r, r, rfl⟩⟩

theorem idealEndpoints : idealEndpointsType := by
  intro n W hW
  obtain ⟨u, v, hu, hv, hc, rfl⟩ := section_null_basis W hW
  rw [chord_of_null_pair u v hu hv hc, closure_openSegment]
  ext x
  have hnull : x ∈ Metric.sphere (0 : E n) 1 ↔ B (timeOne x) (timeOne x) = 0 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖x‖ = 1 ↔ lorentz (timeOne x) (timeOne x) = 0
    rw [lorentz_timeOne_self]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  change (x ∈ segment ℝ u v ∧ x ∈ Metric.sphere 0 1) ↔
    (timeOne x ∈ Submodule.span ℝ {timeOne u, timeOne v} ∧ B (timeOne x) (timeOne x) = 0)
  rw [hnull, Submodule.mem_span_pair]
  constructor
  · rintro ⟨⟨a,b,_,_,hab,hx⟩, h⟩
    exact ⟨⟨a,b,timeOne_combination.mpr ⟨hab,hx⟩⟩, h⟩
  · rintro ⟨⟨a,b,h⟩, hn⟩
    have hs := timeOne_combination.mp h
    have hfactor := hn
    rw [← h, lorentz_combination, norm_one_null hu, norm_one_null hv] at hfactor
    simp only [mul_zero, zero_add, add_zero] at hfactor
    have hprod : a * b = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hc.ne
      linear_combination hfactor / 2
    have hab : 0 ≤ a ∧ 0 ≤ b := by
      rcases mul_eq_zero.mp hprod with ha | hb <;> constructor <;> linarith [hs.1]
    exact ⟨⟨a,b,hab.1,hab.2,hs.1,hs.2⟩, ‹B (timeOne x) (timeOne x) = 0›⟩

private theorem project_injective {n : ℕ} : Function.Injective (@project n) := by
  intro p q hpq
  apply Subtype.ext
  rw [← lift_project p, ← lift_project q, hpq]

theorem geodesicLine_iff : KleinSpecs.geodesicLine_iffType := by
  intro n S g C hS hg hC L
  rw [LorentzDistance.geodesicLine_iff hS hg hC L]
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨u,v,hu,hv,hc,rfl⟩ := section_null_basis W hW
    refine ⟨u,v,hu,hv,?_,chord_of_null_pair u v hu hv hc⟩
    rintro rfl
    rw [norm_one_null hu] at hc
    exact (lt_irrefl _ hc)
  · rintro ⟨u,v,hu,hv,huv,hL⟩
    have hc := null_pair_neg u v hu hv huv
    let W := Submodule.span ℝ ({timeOne u, timeOne v} : Set (Ambient n))
    refine ⟨W, lorentz_plane_of_null_pair (norm_one_null hu) (norm_one_null hv) hc, ?_⟩
    apply project_injective.image_injective
    exact hL.trans (chord_of_null_pair u v hu hv hc).symm


open SmoothManifolds.AtlasData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData
open P202.ModelPolarData
open P202.HyperboloidData (ambientDifferential)

private theorem project_as_lineMap {n : ℕ} (p : Hyperboloid n) (e : Ambient n)
    (he : B p.val e = 0) (he₁ : B e e = 1)
    (γ : ℝ → Hyperboloid n)
    (hγ : ∀ t, (γ t).val = Real.cosh t • p.val + Real.sinh t • e) :
    ∃ (u v : E n) (s : ℝ → ℝ), Continuous s ∧ StrictMono s ∧
      ∀ t, project (γ t) = AffineMap.lineMap u v (s t) := by
  let l := p.val - e
  let m := p.val + e
  obtain ⟨hl, hm, _, _, _, _⟩ := null_basis p e he he₁
  let s := fun t : ℝ => (1 + (l.2 / m.2) * Real.exp (-2 * t))⁻¹
  have hpos (t : ℝ) : 0 < 1 + (l.2 / m.2) * Real.exp (-2 * t) :=
    add_pos zero_lt_one (mul_pos (div_pos hl hm) (Real.exp_pos _))
  refine ⟨central l, central m, s, ?_, ?_, ?_⟩
  · apply Continuous.inv₀ (by fun_prop)
    intro t
    exact (hpos t).ne'
  · intro t t' ht
    apply (inv_lt_inv₀ (hpos t) (hpos t')).2
    have H : -2 * t' < -2 * t := by linarith
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr H) (div_pos hl hm)) _
  · intro t
    let A := Real.exp (-t) / 2
    let D := Real.exp t / 2
    have hA : 0 < A := div_pos (Real.exp_pos _) (by norm_num)
    have hD : 0 < D := div_pos (Real.exp_pos _) (by norm_num)
    have H : (γ t).val = A • l + D • m := by
      rw [hγ]
      rw [Real.cosh_eq, Real.sinh_eq]
      dsimp only [A, D, l, m]
      module
    let T := A * l.2 + D * m.2
    have hT : 0 < T := add_pos (mul_pos hA hl) (mul_pos hD hm)
    have ht : (γ t).val.2 = T := congrArg Prod.snd H
    have hs : s t = (D * m.2) / T := by
      have hexp : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
        rw [← Real.exp_add, show -2 * t + t = -t by ring]
      have hden := (hpos t).ne'
      change (1 + l.2 / m.2 * Real.exp (-2 * t))⁻¹ = _
      rw [inv_eq_one_div, div_eq_div_iff hden hT.ne']
      dsimp only [T]
      have hDA : D * Real.exp (-2 * t) = A := by
        dsimp only [D, A]
        linear_combination hexp / 2
      calc
        1 * (A * l.2 + D * m.2) = D * m.2 + l.2 * A := by ring
        _ = D * m.2 + l.2 * (D * Real.exp (-2 * t)) := by rw [hDA]
        _ = D * m.2 * (1 + l.2 / m.2 * Real.exp (-2 * t)) := by
          rw [mul_add, mul_one]
          have hcancel : l.2 / m.2 * m.2 = l.2 := div_mul_cancel₀ _ hm.ne'
          calc
            _ = D * m.2 + (l.2 / m.2 * m.2) * (D * Real.exp (-2 * t)) := by rw [hcancel]
            _ = _ := by ring
    have hs' : 1 - s t = (A * l.2) / T := by
      rw [hs]
      field_simp [hT.ne']
      dsimp [T]
      ring
    rw [AffineMap.lineMap_apply_module, hs', hs]
    change central (γ t).val = _
    simp only [central, ht, show (γ t).val.1 = A • l.1 + D • m.1 from congrArg Prod.fst H,
      map_add, map_smul, smul_add, smul_smul]
    have cancel (x y : ℝ) (hy : y ≠ 0) : T⁻¹ * x = (x * y / T) * y⁻¹ := by
      field_simp [hy, hT.ne']
    rw [cancel A l.2 hl.ne', cancel D m.2 hm.ne']

theorem finiteSegment : finiteSegmentType := by
  intro n S g C hS hg hC γ hγ a b hab
  obtain ⟨c, hc, hs, _, hproj⟩ := hS
  let p := (γ 0).1
  let u := (γ 0).2
  let e := ambientDifferential S p u
  have he : B p.val e = 0 := by
    change e ∈ P202.HyperboloidData.tangentPlane p.val
    rw [← (P202.Geometry.HyperboloidModel.tangent_identification n 1 zero_lt_one S c hc hs hproj p).2]
    exact ⟨u, rfl⟩
  have hu : pairing g p u u = 1 := hγ.2.2 0 (mem_univ 0)
  have he₁ : B e e = 1 := (hg p u u).symm.trans hu
  have hcoord := P202.Geometry.HyperboloidModel.hyperboloid_coordinateAcceleration
    zero_lt_one S c hc hs hproj g hg C hC
  obtain ⟨q, _, _, huniq, hq⟩ :=
    P202.Geometry.HyperboloidModel.unit_global_geodesic zero_lt_one S c hc hs hproj g hg C hcoord p u hu
  have hgq : γ = q := huniq γ rfl hγ.2.1
  have hformula (t : ℝ) : (γ t).1.val = Real.cosh t • p.val + Real.sinh t • e := by
    simpa only [hgq, unitCurve, div_one, one_mul, e] using (hq t).1
  obtain ⟨x, y, s, hcont, hmono, hf⟩ :=
    project_as_lineMap p e he he₁ (fun t => (γ t).1) hformula
  simp_rw [hf]
  change (((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E n) : ℝ → E n) ∘ s) '' Icc a b = _
  rw [image_comp, hcont.continuousOn.image_Icc_of_monotoneOn hab (hmono.monotone.monotoneOn _),
    ← segment_eq_Icc (hmono.monotone hab), image_segment]

end JointGeometry.Klein
