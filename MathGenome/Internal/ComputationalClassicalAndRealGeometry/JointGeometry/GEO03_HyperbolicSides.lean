import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_HyperbolicSides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance

/-! Hyperbolic triangle identities from the radial decomposition and Lorentz Gram determinant. -/
set_option autoImplicit false
noncomputable section

namespace JointGeometry.HyperbolicSides

open P202.HyperboloidData (Ambient)
open P202.Geometry.HyperboloidModel (lorentz_add_left lorentz_add_right
  lorentz_smul_left lorentz_smul_right lorentz_comm lorentzBilinear tangent_positive
  graphPoint_mem)
open SpaceFormSpecs (lorentz)
open HyperbolicSideSpecs (Point)
open Real

abbrev side := HyperbolicSideSpecs.side
abbrev direction := HyperbolicSideSpecs.direction
abbrev angle := HyperbolicSideSpecs.angle
abbrev vertexDet := HyperbolicSideSpecs.vertexDet
abbrev Noncollinear := HyperbolicSideSpecs.Noncollinear

theorem side_eq_distance : HyperbolicSideSpecs.side_eq_distanceType :=
  fun hS hg hC p q => (LorentzDistance.distance_eq hS hg hC p q).symm

theorem noncollinear_iff_no_geodesic : HyperbolicSideSpecs.noncollinear_iff_no_geodesicType := by
  intro S g C hS hg hC p q r
  apply not_congr
  constructor
  · rintro ⟨W, hW, hp, hq, hr⟩
    exact ⟨_, (LorentzDistance.geodesicLine_iff hS hg hC _).mpr ⟨W, hW, rfl⟩, hp, hq, hr⟩
  · rintro ⟨L, hL, hp, hq, hr⟩
    obtain ⟨W, hW, rfl⟩ := (LorentzDistance.geodesicLine_iff hS hg hC L).mp hL
    exact ⟨W, hW, hp, hq, hr⟩

private theorem self_pairing (p : Point) : lorentz p.val p.val = -1 := by
  simpa only [lorentz, one_pow] using p.property.1

theorem side_comm (p q : Point) : side p q = side q p := by
  change arcosh (-lorentz p.val q.val) = arcosh (-lorentz q.val p.val)
  rw [show lorentz p.val q.val = lorentz q.val p.val from lorentz_comm ..]

theorem side_pos {p q : Point} (hpq : p ≠ q) : 0 < side p q :=
  (LorentzDistance.radial_direction p q hpq.symm).1

theorem direction_spec : HyperbolicSideSpecs.direction_specType := by
  intro p q hpq
  obtain ⟨h, e, ⟨he, he₁, hq⟩, _⟩ := LorentzDistance.radial_direction p q hpq.symm
  change 0 < side p q at h
  change q.val = cosh (side p q) • p.val + sinh (side p q) • e at hq
  have hdir : direction p q = e := by
    change (sinh (side p q))⁻¹ • (q.val - cosh (side p q) • p.val) = e
    rw [hq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (sinh_pos_iff.mpr h).ne', one_smul]
  change lorentz p.val (direction p q) = 0 ∧ lorentz (direction p q) (direction p q) = 1 ∧
    q.val = cosh (side p q) • p.val + sinh (side p q) • direction p q
  rw [hdir]
  exact ⟨he, he₁, hq⟩

theorem angle_eq_tangent_angle : HyperbolicSideSpecs.angle_eq_tangent_angleType := by
  intro p q r hpq hpr
  obtain ⟨he, he₁, _⟩ := direction_spec p q hpq
  obtain ⟨hf, hf₁, _⟩ := direction_spec p r hpr
  have nonzero : ∀ u : Ambient 2, lorentz u u = 1 → u ≠ 0 := by
    rintro u hu rfl
    norm_num [lorentz, P202.HyperboloidData.lorentz, P202.HyperboloidData.spatialDot] at hu
  refine ⟨⟨_, he⟩, ⟨_, hf⟩, nonzero _ he₁, nonzero _ hf₁, rfl, rfl, ?_⟩
  change arccos (lorentz (direction p q) (direction p r)) =
    arccos (lorentz (direction p q) (direction p r) /
      (sqrt (lorentz (direction p q) (direction p q)) *
        sqrt (lorentz (direction p r) (direction p r))))
  simp [he₁, hf₁]

private theorem vertexDet_coords (p q r : Ambient 2) :
    vertexDet p q r =
      p.2 * q.1 0 * r.1 1 - p.2 * r.1 0 * q.1 1 -
      q.2 * p.1 0 * r.1 1 + q.2 * r.1 0 * p.1 1 +
      r.2 * p.1 0 * q.1 1 - r.2 * q.1 0 * p.1 1 := by
  exact Matrix.det_fin_three (![![p.2, q.2, r.2], ![p.1 0, q.1 0, r.1 0],
    ![p.1 1, q.1 1, r.1 1]] : Matrix (Fin 3) (Fin 3) ℝ)

private theorem vertexDet_cycle (x y z : Ambient 2) : vertexDet x y z = vertexDet y z x := by
  simp only [vertexDet_coords]
  ring

private theorem vertexDet_repeat (x y : Ambient 2) : vertexDet x x y = 0 := by
  simp only [vertexDet_coords]
  ring

private theorem vertexDet_radial (p e f : Ambient 2) (a b c d : ℝ) :
    vertexDet p (a • p + b • e) (c • p + d • f) = b * d * vertexDet p e f := by
  simp [vertexDet_coords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vertexDet_span (p e : Ambient 2) (a b c d u v : ℝ) :
    vertexDet (a • p + b • e) (c • p + d • e) (u • p + v • e) = 0 := by
  simp [vertexDet_coords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vertexDet_sq (p e f : Ambient 2) :
    vertexDet p e f ^ 2 =
      -(lorentz p p * (lorentz e e * lorentz f f - lorentz e f ^ 2)
        - lorentz p e * (lorentz p e * lorentz f f - lorentz e f * lorentz p f)
        + lorentz p f * (lorentz p e * lorentz e f - lorentz e e * lorentz p f)) := by
  simp [vertexDet_coords, lorentz,
    P202.HyperboloidData.lorentz, P202.HyperboloidData.spatialDot, Fin.sum_univ_two]
  ring

private theorem vertexDet_unit_sq (p : Point) {e f : Ambient 2}
    (he : lorentz p.val e = 0) (hf : lorentz p.val f = 0)
    (he₁ : lorentz e e = 1) (hf₁ : lorentz f f = 1) :
    vertexDet p.val e f ^ 2 = 1 - lorentz e f ^ 2 := by
  rw [vertexDet_sq, self_pairing, he, hf, he₁, hf₁]
  ring

private theorem span_isLorentzPlane (p : Point) {e : Ambient 2}
    (he : lorentz p.val e = 0) (he₁ : lorentz e e = 1) :
    LorentzDistanceSpecs.IsLorentzPlane (Submodule.span ℝ {p.val, e}) :=
  ⟨p.val, e, self_pairing p, he, he₁, rfl⟩

private theorem plane_contains_pair (p q : Point) :
    ∃ W : Submodule ℝ (Ambient 2), LorentzDistanceSpecs.IsLorentzPlane W ∧ p.val ∈ W ∧ q.val ∈ W := by
  have of_ne (x y : Point) (hxy : x ≠ y) :
      ∃ W : Submodule ℝ (Ambient 2), LorentzDistanceSpecs.IsLorentzPlane W ∧ x.val ∈ W ∧ y.val ∈ W := by
    obtain ⟨he, he₁, hy⟩ := direction_spec x y hxy
    exact ⟨_, span_isLorentzPlane x he he₁, Submodule.subset_span (by simp),
      Submodule.mem_span_pair.mpr ⟨_, _, hy.symm⟩⟩
  by_cases h : p = q
  · subst q
    let o : Point := ⟨_, graphPoint_mem zero_lt_one (0 : Fin 2 → ℝ)⟩
    let i : Point := ⟨_, graphPoint_mem zero_lt_one (1 : Fin 2 → ℝ)⟩
    have hoi : o ≠ i := by
      intro hi
      have hz := congrArg (fun x : Point => x.val.1 0) hi
      change (0 : ℝ) = 1 at hz
      norm_num at hz
    have hex : ∃ x : Point, p ≠ x := by
      by_cases ho : p = o
      · exact ⟨i, ho.trans_ne hoi⟩
      · exact ⟨o, ho⟩
    obtain ⟨x, hx⟩ := hex
    obtain ⟨W, hW, hp, _⟩ := of_ne p x hx
    exact ⟨W, hW, hp, hp⟩
  · exact of_ne p q h

private theorem det_zero_of_plane {p q r : Point}
    (h : ∃ W : Submodule ℝ (Ambient 2), LorentzDistanceSpecs.IsLorentzPlane W ∧
      p.val ∈ W ∧ q.val ∈ W ∧ r.val ∈ W) : vertexDet p.val q.val r.val = 0 := by
  rcases h with ⟨W, ⟨x, e, _, _, _, rfl⟩, hp, hq, hr⟩
  obtain ⟨a, b, hp⟩ := Submodule.mem_span_pair.mp hp
  obtain ⟨c, d, hq⟩ := Submodule.mem_span_pair.mp hq
  obtain ⟨u, v, hr⟩ := Submodule.mem_span_pair.mp hr
  rw [← hp, ← hq, ← hr, vertexDet_span]

private theorem plane_of_det_zero (p q r : Point)
    (hd : vertexDet p.val q.val r.val = 0) :
    ∃ W : Submodule ℝ (Ambient 2), LorentzDistanceSpecs.IsLorentzPlane W ∧
      p.val ∈ W ∧ q.val ∈ W ∧ r.val ∈ W := by
  by_cases hpq : p = q
  · subst q
    obtain ⟨W, hW, hp, hr⟩ := plane_contains_pair p r
    exact ⟨W, hW, hp, hp, hr⟩
  by_cases hpr : p = r
  · subst r
    obtain ⟨W, hW, hp, hq⟩ := plane_contains_pair p q
    exact ⟨W, hW, hp, hq, hp⟩
  let e := direction p q
  let f := direction p r
  obtain ⟨he, he₁, hq⟩ := direction_spec p q hpq
  obtain ⟨hf, hf₁, hr⟩ := direction_spec p r hpr
  change lorentz p.val e = 0 at he
  change lorentz e e = 1 at he₁
  change lorentz p.val f = 0 at hf
  change lorentz f f = 1 at hf₁
  have hd' : vertexDet p.val e f = 0 := by
    change vertexDet p.val q.val r.val = 0 at hd
    rw [hq, hr, vertexDet_radial] at hd
    exact (mul_eq_zero.mp hd).resolve_left
      (mul_ne_zero (sinh_pos_iff.mpr (side_pos hpq)).ne' (sinh_pos_iff.mpr (side_pos hpr)).ne')
  have hs := vertexDet_unit_sq p he hf he₁ hf₁
  rw [hd', zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  let k := lorentz e f
  let w := f - k • e
  have hwt : lorentz p.val w = 0 := by
    change lorentzBilinear p.val (f - k • e) = 0
    simp only [map_sub, map_smul, smul_eq_mul]
    change lorentz p.val f - k * lorentz p.val e = 0
    simp [he, hf]
  have hw₀ : lorentz w w = 0 := by
    change lorentzBilinear (f - k • e) (f - k • e) = 0
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    change (lorentz f f - k * lorentz e f) - k * (lorentz f e - k * lorentz e e) = 0
    rw [show lorentz f e = lorentz e f from lorentz_comm .., hf₁, he₁]
    change (1 - k * k) - k * (k - k * 1) = 0
    change 0 = 1 - k ^ 2 at hs
    nlinarith
  have hw : w = 0 := by
    by_contra hn
    exact (tangent_positive (a := 1) zero_lt_one p.val p.property w hwt hn).ne' hw₀
  have hfe : f = k • e := sub_eq_zero.mp hw
  refine ⟨_, span_isLorentzPlane p he he₁, Submodule.subset_span (by simp), ?_, ?_⟩
  · exact Submodule.mem_span_pair.mpr ⟨_, _, hq.symm⟩
  · refine Submodule.mem_span_pair.mpr ⟨cosh (side p r), sinh (side p r) * k, ?_⟩
    change cosh (side p r) • p.val + (sinh (side p r) * k) • e =
      r.val
    rw [← smul_smul, ← hfe]
    exact hr.symm

theorem noncollinear_iff_det_ne_zero : HyperbolicSideSpecs.noncollinear_iff_det_ne_zeroType := by
  intro p q r
  exact ⟨fun h hd => h (plane_of_det_zero p q r hd), fun h hw => h (det_zero_of_plane hw)⟩

theorem noncollinear_cycle {p q r : Point} (h : Noncollinear p q r) :
    Noncollinear q r p := by
  apply (noncollinear_iff_det_ne_zero q r p).mpr
  change vertexDet q.val r.val p.val ≠ 0
  rw [← vertexDet_cycle]
  exact (noncollinear_iff_det_ne_zero p q r).mp h

private theorem ne_of_noncollinear {p q r : Point} (h : Noncollinear p q r) : p ≠ q := by
  intro hpq
  subst q
  exact (noncollinear_iff_det_ne_zero p p r).mp h (vertexDet_repeat p.val r.val)

theorem cosh_side (p q : Point) : cosh (side p q) = -lorentz p.val q.val := by
  by_cases hpq : p = q
  · subst q
    change cosh (arcosh (-lorentz p.val p.val)) = _
    rw [self_pairing, neg_neg, cosh_arcosh le_rfl]
  · obtain ⟨he, _, hq⟩ := direction_spec p q hpq
    conv_rhs => rw [hq]
    simp only [lorentz, lorentz_add_right, lorentz_smul_right]
    change cosh (side p q) = -(cosh (side p q) * lorentz p.val p.val +
      sinh (side p q) * lorentz p.val (direction p q))
    rw [self_pairing, he]
    ring

theorem at_vertex : HyperbolicSideSpecs.at_vertexType := by
  intro p q r hn
  have hpq := ne_of_noncollinear hn
  have hqr := ne_of_noncollinear (noncollinear_cycle hn)
  have hpr := (ne_of_noncollinear (noncollinear_cycle (noncollinear_cycle hn))).symm
  have hs₁ := sinh_pos_iff.mpr (side_pos hpq)
  have hs₂ := sinh_pos_iff.mpr (side_pos hpr)
  let e := direction p q
  let f := direction p r
  obtain ⟨he, he₁, hq⟩ := direction_spec p q hpq
  obtain ⟨hf, hf₁, hr⟩ := direction_spec p r hpr
  have hU := vertexDet_unit_sq p he hf he₁ hf₁
  change vertexDet p.val e f ^ 2 = 1 - lorentz e f ^ 2 at hU
  have hD : vertexDet p.val q.val r.val =
      sinh (side p q) * sinh (side p r) * vertexDet p.val e f := by
    conv_lhs => rw [hq, hr, vertexDet_radial]
  have hD' : vertexDet p.val e f ≠ 0 := by
    intro hz
    exact (noncollinear_iff_det_ne_zero p q r).mp hn (hD.trans (by rw [hz, mul_zero]))
  have hx : -1 < lorentz e f ∧ lorentz e f < 1 := by
    have hk := sq_pos_of_ne_zero hD'
    exact ⟨by nlinarith, by nlinarith⟩
  have ha : angle p q r = arccos (lorentz e f) := rfl
  have hcos : cos (angle p q r) = lorentz e f := by
    rw [ha, cos_arccos hx.1.le hx.2.le]
  have hsin : sin (angle p q r) = |vertexDet p.val e f| := by
    rw [ha, sin_arccos, ← hU, sqrt_sq_eq_abs]
  have hl : cosh (side q r) = cosh (side p r) * cosh (side p q) -
      sinh (side p r) * sinh (side p q) * cos (angle p q r) := by
    rw [cosh_side, hcos]
    conv_lhs => rw [hq, hr]
    simp only [lorentz, lorentz_add_left, lorentz_add_right, lorentz_smul_left,
      lorentz_smul_right]
    change -(cosh (side p r) * (cosh (side p q) * lorentz p.val p.val +
      sinh (side p q) * lorentz e p.val) + sinh (side p r) *
      (cosh (side p q) * lorentz p.val f + sinh (side p q) * lorentz e f)) =
      cosh (side p r) * cosh (side p q) - sinh (side p r) * sinh (side p q) * lorentz e f
    rw [self_pairing, show lorentz e p.val = lorentz p.val e from lorentz_comm ..]
    change lorentz p.val e = 0 at he
    change lorentz p.val f = 0 at hf
    rw [he, hf]
    ring
  have hm : |vertexDet p.val q.val r.val| =
      sinh (side p r) * sinh (side p q) * sin (angle p q r) := by
    rw [hD, hsin, abs_mul, abs_of_pos (mul_pos hs₁ hs₂), mul_comm (sinh (side p q))]
  change 0 < side q r ∧ 0 < angle p q r ∧ angle p q r < π ∧
    cosh (side q r) = cosh (side r p) * cosh (side p q) -
      sinh (side r p) * sinh (side p q) * cos (angle p q r) ∧
    |vertexDet p.val q.val r.val| = sinh (side r p) * sinh (side p q) * sin (angle p q r)
  rw [side_comm r p]
  exact ⟨side_pos hqr, ha ▸ arccos_pos.mpr hx.2, ha ▸ arccos_lt_pi.mpr hx.1, hl, hm⟩

private theorem sine_ratio_cycle (p q r : Point) (h : Noncollinear p q r) :
    sin (angle p q r) / sinh (side q r) = sin (angle q r p) / sinh (side r p) := by
  obtain ⟨ha, _, _, _, hA⟩ := at_vertex p q r h
  obtain ⟨hb, _, _, _, hB⟩ := at_vertex q r p (noncollinear_cycle h)
  obtain ⟨hc, _, _, _, _⟩ := at_vertex r p q (noncollinear_cycle (noncollinear_cycle h))
  change 0 < side q r at ha
  change 0 < side r p at hb
  change 0 < side p q at hc
  change |vertexDet p.val q.val r.val| = sinh (side r p) * sinh (side p q) * sin (angle p q r) at hA
  change |vertexDet q.val r.val p.val| = sinh (side p q) * sinh (side q r) * sin (angle q r p) at hB
  rw [← vertexDet_cycle] at hB
  apply (div_eq_div_iff (sinh_pos_iff.mpr ha).ne' (sinh_pos_iff.mpr hb).ne').mpr
  apply mul_left_cancel₀ (sinh_pos_iff.mpr hc).ne'
  calc
    sinh (side p q) * (sin (angle p q r) * sinh (side r p)) =
        sinh (side r p) * sinh (side p q) * sin (angle p q r) := by ring
    _ = sinh (side p q) * sinh (side q r) * sin (angle q r p) := hA.symm.trans hB
    _ = sinh (side p q) * (sin (angle q r p) * sinh (side q r)) := by ring

theorem sine_law : HyperbolicSideSpecs.sine_lawType := by
  intro p q r h
  exact ⟨sine_ratio_cycle p q r h, sine_ratio_cycle q r p (noncollinear_cycle h)⟩

end JointGeometry.HyperbolicSides
