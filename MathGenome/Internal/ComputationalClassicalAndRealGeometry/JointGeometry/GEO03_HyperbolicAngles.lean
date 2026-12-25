import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_HyperbolicAngles
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

noncomputable section

namespace JointGeometry.HyperbolicAngles

open P202.HyperboloidData (Ambient)
open P202.Geometry.HyperboloidModel
open SpaceFormSpecs HyperbolicAngleSpecs

local notation "L" => SpaceFormSpecs.lorentz

private theorem self_pair (p : Hyperboloid 2) : L p.val p.val = -1 := by
  simpa only [SpaceFormSpecs.lorentz, one_pow] using p.property.1

private theorem pair_coordinates (x y : Ambient 2) :
    L x y = x.1 0 * y.1 0 + x.1 1 * y.1 1 - x.2 * y.2 := by
  simp [SpaceFormSpecs.lorentz, P202.HyperboloidData.lorentz,
    P202.HyperboloidData.spatialDot, Fin.sum_univ_two]

private def lorentzCross (x y : Ambient 2) : Ambient 2 :=
  (![x.1 1 * y.2 - x.2 * y.1 1, x.2 * y.1 0 - x.1 0 * y.2],
    -(x.1 0 * y.1 1 - x.1 1 * y.1 0))

private theorem cross_pair (x y z w : Ambient 2) :
    L (lorentzCross x y) (lorentzCross z w) = L x w * L y z - L x z * L y w := by
  simp [pair_coordinates, lorentzCross]
  ring

private theorem cross_left (x y : Ambient 2) : L (lorentzCross x y) x = 0 := by
  simp [pair_coordinates, lorentzCross]
  ring

private theorem cross_right (x y : Ambient 2) : L (lorentzCross x y) y = 0 := by
  simp [pair_coordinates, lorentzCross]
  ring

private theorem cross_vertex (p q r : Hyperboloid 2) :
    L (lorentzCross q.val r.val) p.val = vertexDet p q r := by
  simp [pair_coordinates, lorentzCross, vertexDet, Matrix.det_fin_three]
  ring

private theorem det_cyclic (p q r : Hyperboloid 2) :
    vertexDet q r p = vertexDet p q r := by
  simp [vertexDet, Matrix.det_fin_three]
  ring

private theorem distinct_vertices {p q r : Hyperboloid 2} (h : vertexDet p q r ≠ 0) :
    p ≠ q ∧ q ≠ r ∧ r ≠ p := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact h ((cross_vertex p p r).symm.trans (cross_left _ _))
  · rintro rfl
    exact h ((det_cyclic p q q).symm.trans
      ((cross_vertex q q p).symm.trans (cross_left _ _)))
  · rintro rfl
    exact h ((cross_vertex r q r).symm.trans (cross_right _ _))

private def edgeCos (p q : Hyperboloid 2) : ℝ := -L p.val q.val

private def edgeSinh (p q : Hyperboloid 2) : ℝ := Real.sqrt (edgeCos p q ^ 2 - 1)

private theorem edgeCos_comm (p q : Hyperboloid 2) : edgeCos p q = edgeCos q p :=
  congrArg Neg.neg (lorentz_comm _ _)

private theorem edgeCos_gt_one {p q : Hyperboloid 2} (h : p ≠ q) : 1 < edgeCos p q := by
  obtain ⟨hr, e, ⟨he, _, hq⟩, _⟩ := LorentzDistance.radial_direction p q h.symm
  let t := Real.arcosh (edgeCos p q)
  have ht : edgeCos p q = Real.cosh t := by
    unfold edgeCos
    rw [hq]
    change -(P202.Geometry.HyperboloidModel.lorentz p.val
      (Real.cosh t • p.val + Real.sinh t • e)) = _
    rw [lorentz_add_right, lorentz_smul_right, lorentz_smul_right,
      show P202.Geometry.HyperboloidModel.lorentz p.val p.val = -1 from self_pair p,
      show P202.Geometry.HyperboloidModel.lorentz p.val e = 0 from he]
    ring
  rw [ht]
  exact Real.one_lt_cosh.mpr (ne_of_gt hr)

private theorem edgeSinh_sq {p q : Hyperboloid 2} (h : p ≠ q) :
    edgeSinh p q ^ 2 = edgeCos p q ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith [edgeCos_gt_one h])

private theorem edgeSinh_pos {p q : Hyperboloid 2} (h : p ≠ q) : 0 < edgeSinh p q :=
  Real.sqrt_pos.2 (by nlinarith [edgeCos_gt_one h])

private theorem tangent_pair (p q r : Hyperboloid 2) :
    L (sideTangent p q) (sideTangent p r) =
      edgeCos p q * edgeCos p r - edgeCos q r := by
  simp only [sideTangent, edgeCos, SpaceFormSpecs.lorentz, lorentz_add_left,
    lorentz_add_right, lorentz_smul_left, lorentz_smul_right,
    show P202.Geometry.HyperboloidModel.lorentz p.val p.val = -1 from self_pair p,
    lorentz_comm q.val p.val]
  ring

private theorem angle_arg (p q r : Hyperboloid 2) :
    vertexAngle p q r = Real.arccos
      ((edgeCos p q * edgeCos r p - edgeCos q r) / (edgeSinh p q * edgeSinh r p)) := by
  dsimp only [vertexAngle]
  rw [tangent_pair, tangent_pair p q q, tangent_pair p r r,
    show edgeCos q q = 1 by simp [edgeCos, self_pair],
    show edgeCos r r = 1 by simp [edgeCos, self_pair],
    edgeCos_comm p r]
  simp only [edgeSinh, pow_two]

private theorem determinant_square (p q r : Hyperboloid 2) :
    vertexDet p q r ^ 2 =
      1 + 2 * edgeCos q r * edgeCos r p * edgeCos p q -
      edgeCos q r ^ 2 - edgeCos r p ^ 2 - edgeCos p q ^ 2 := by
  have hgram : vertexDet p q r ^ 2 =
      -(L p.val p.val * L q.val q.val * L r.val r.val) -
      2 * L q.val r.val * L r.val p.val * L p.val q.val +
      L p.val p.val * L q.val r.val ^ 2 +
      L q.val q.val * L r.val p.val ^ 2 +
      L r.val r.val * L p.val q.val ^ 2 := by
    simp [pair_coordinates, vertexDet, Matrix.det_fin_three]
    ring
  rw [hgram, self_pair, self_pair, self_pair]
  simp only [edgeCos]
  ring

/-- The complementary square of the normalized tangent pairing is the
square of the vertex determinant divided by the product of the tangent norms. -/
private theorem trigonometry_of_complement {x t d : ℝ} (ht : 0 < t) (hd : d ≠ 0)
    (h : t ^ 2 - x ^ 2 = d ^ 2) :
    Real.cos (Real.arccos (x / t)) = x / t ∧
      Real.sin (Real.arccos (x / t)) = |d| / t := by
  have hdpos : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hlt : x ^ 2 < t ^ 2 := by linarith
  have habs : |x| < t := by
    by_contra! hle
    have hs := pow_le_pow_left₀ ht.le hle 2
    rw [sq_abs] at hs
    exact (not_le_of_gt hlt) hs
  have hroot : 1 - (x / t) ^ 2 = (|d| / t) ^ 2 := by
    field_simp
    rw [sq_abs]
    exact h
  refine ⟨Real.cos_arccos ?_ ?_, ?_⟩
  · exact (le_div_iff₀ ht).2 (by linarith [(abs_lt.mp habs).1])
  · exact (div_le_iff₀ ht).2 (by linarith [(abs_lt.mp habs).2])
  · rw [Real.sin_arccos, hroot, Real.sqrt_sq (div_nonneg (abs_nonneg _) ht.le)]

private theorem angle_trig {p q r : Hyperboloid 2} (h : vertexDet p q r ≠ 0) :
    Real.cos (vertexAngle p q r) =
      (edgeCos p q * edgeCos r p - edgeCos q r) / (edgeSinh p q * edgeSinh r p) ∧
    Real.sin (vertexAngle p q r) = |vertexDet p q r| / (edgeSinh p q * edgeSinh r p) := by
  obtain ⟨hpq, _, hrp⟩ := distinct_vertices h
  rw [angle_arg]
  apply trigonometry_of_complement (mul_pos (edgeSinh_pos hpq) (edgeSinh_pos hrp)) h
  rw [mul_pow, edgeSinh_sq hpq, edgeSinh_sq hrp, determinant_square]
  ring

private theorem angle_cosine_algebra {a b c sa sb sc d : ℝ}
    (ha : sa ^ 2 = a ^ 2 - 1)
    (hsa : sa ≠ 0) (hsb : sb ≠ 0) (hsc : sc ≠ 0)
    (hd : d ^ 2 = 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) :
    (c * b - a) / (sc * sb) =
      -((a * c - b) / (sa * sc)) * ((b * a - c) / (sb * sa)) +
      (|d| / (sa * sc)) * (|d| / (sb * sa)) * a := by
  have hpoly : (c * b - a) * sa ^ 2 =
      -((a * c - b) * (b * a - c)) + d ^ 2 * a := by
    linear_combination (c * b - a) * ha - a * hd
  field_simp
  rw [← sq_abs d] at hpoly
  linear_combination hpoly

private theorem angle_cosine_at {p q r : Hyperboloid 2} (h : vertexDet p q r ≠ 0) :
    Real.cos (vertexAngle p q r) =
      -Real.cos (vertexAngle q r p) * Real.cos (vertexAngle r p q) +
      Real.sin (vertexAngle q r p) * Real.sin (vertexAngle r p q) * edgeCos q r := by
  have hq : vertexDet q r p ≠ 0 := by rwa [det_cyclic]
  have hr : vertexDet r p q ≠ 0 := by rwa [det_cyclic, det_cyclic]
  obtain ⟨cp, _⟩ := angle_trig h
  obtain ⟨cq, sq⟩ := angle_trig hq
  obtain ⟨cr, sr⟩ := angle_trig hr
  obtain ⟨hpq, hqr, hrp⟩ := distinct_vertices h
  rw [cp, cq, cr, sq, sr, det_cyclic q r p, det_cyclic p q r]
  exact angle_cosine_algebra (edgeSinh_sq hqr) (ne_of_gt (edgeSinh_pos hqr))
    (ne_of_gt (edgeSinh_pos hrp)) (ne_of_gt (edgeSinh_pos hpq)) (determinant_square p q r)

theorem angle_cosine_laws : angle_cosine_lawsType := by
  intro S g C hS hg hC p q r h
  dsimp only
  obtain ⟨hpq, hqr, hrp⟩ := distinct_vertices h
  have side {x y : Hyperboloid 2} (hne : x ≠ y) :
      Real.cosh (lengthDistance g x y) = edgeCos x y := by
    rw [LorentzDistance.distance_eq hS hg hC x y]
    exact Real.cosh_arcosh (edgeCos_gt_one hne).le
  rw [side hqr, side hrp, side hpq]
  have hq : vertexDet q r p ≠ 0 := by rwa [det_cyclic]
  have hr : vertexDet r p q ≠ 0 := by rwa [det_cyclic, det_cyclic]
  exact ⟨angle_cosine_at h, angle_cosine_at hq, angle_cosine_at hr⟩

private def orientation (p q r : Hyperboloid 2) : ℝ :=
  |vertexDet p q r| / vertexDet p q r

private theorem orientation_cyclic (p q r : Hyperboloid 2) :
    orientation q r p = orientation p q r := by
  simp only [orientation, det_cyclic p q r]

private theorem orientation_sq {p q r : Hyperboloid 2} (h : vertexDet p q r ≠ 0) :
    orientation p q r ^ 2 = 1 := by
  rw [orientation, div_pow, sq_abs, div_self (pow_ne_zero 2 h)]

/-- The normalized Lorentz cross product of the other two vertices, oriented
so that the pairing with the opposite vertex is positive. -/
private def sideNormal (p q r : Hyperboloid 2) : Ambient 2 :=
  (orientation p q r / edgeSinh q r) • lorentzCross q.val r.val

private theorem normal_left (p q r : Hyperboloid 2) :
    L (sideNormal p q r) q.val = 0 := by
  change P202.Geometry.HyperboloidModel.lorentz (sideNormal p q r) q.val = 0
  rw [sideNormal, lorentz_smul_left]
  change _ * L (lorentzCross q.val r.val) q.val = _
  rw [cross_left, mul_zero]

private theorem normal_right (p q r : Hyperboloid 2) :
    L (sideNormal p q r) r.val = 0 := by
  change P202.Geometry.HyperboloidModel.lorentz (sideNormal p q r) r.val = 0
  rw [sideNormal, lorentz_smul_left]
  change _ * L (lorentzCross q.val r.val) r.val = _
  rw [cross_right, mul_zero]

private theorem normal_positive {p q r : Hyperboloid 2} (h : vertexDet p q r ≠ 0) :
    0 < L (sideNormal p q r) p.val := by
  have hs := edgeSinh_pos (distinct_vertices h).2.1
  have hp : L (sideNormal p q r) p.val = |vertexDet p q r| / edgeSinh q r := by
    simp only [sideNormal, SpaceFormSpecs.lorentz, lorentz_smul_left,
      show P202.HyperboloidData.lorentz (lorentzCross q.val r.val) p.val =
        vertexDet p q r from cross_vertex p q r, orientation]
    field_simp
  rw [hp]
  exact div_pos (abs_pos.mpr h) hs

private theorem normal_unit {p q r : Hyperboloid 2} (h : vertexDet p q r ≠ 0) :
    L (sideNormal p q r) (sideNormal p q r) = 1 := by
  have hqr := (distinct_vertices h).2.1
  have hcross : L (lorentzCross q.val r.val) (lorentzCross q.val r.val) =
      edgeSinh q r ^ 2 := by
    rw [cross_pair, self_pair, self_pair, (show L r.val q.val = L q.val r.val from lorentz_comm _ _), edgeSinh_sq hqr]
    unfold edgeCos
    ring
  calc
    _ = (orientation p q r / edgeSinh q r) ^ 2 * edgeSinh q r ^ 2 := by
      simp only [sideNormal, SpaceFormSpecs.lorentz, lorentz_smul_left, lorentz_smul_right,
        show P202.HyperboloidData.lorentz (lorentzCross q.val r.val) (lorentzCross q.val r.val) =
          edgeSinh q r ^ 2 from hcross]
      ring
    _ = 1 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (edgeSinh_pos hqr))), orientation_sq h]

private theorem normal_adjacent {p q r : Hyperboloid 2} (h : vertexDet p q r ≠ 0) :
    L (sideNormal q r p) (sideNormal r p q) = -Real.cos (vertexAngle p q r) := by
  have hcross : L (lorentzCross r.val p.val) (lorentzCross p.val q.val) =
      -(edgeCos p q * edgeCos r p - edgeCos q r) := by
    rw [cross_pair, self_pair, (show L r.val q.val = L q.val r.val from lorentz_comm _ _)]
    unfold edgeCos
    ring
  rw [(angle_trig h).1]
  simp only [sideNormal, SpaceFormSpecs.lorentz, lorentz_smul_left, lorentz_smul_right,
    show P202.HyperboloidData.lorentz (lorentzCross r.val p.val) (lorentzCross p.val q.val) =
      -(edgeCos p q * edgeCos r p - edgeCos q r) from hcross,
    orientation_cyclic q r p, orientation_cyclic p q r]
  have hpair :
      orientation p q r / edgeSinh p q * (orientation p q r / edgeSinh r p) =
        1 / (edgeSinh p q * edgeSinh r p) := by
    rw [div_mul_div_comm, ← pow_two, orientation_sq h]
  rw [← mul_assoc, hpair]
  ring

private theorem independent_of_diagonal_pairing {v m : Fin 3 → Ambient 2}
    (hpair : ∀ i j, L (m i) (v j) = if i = j then L (m i) (v i) else 0)
    (hpos : ∀ i, 0 < L (m i) (v i)) : LinearIndependent ℝ m := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let f : Ambient 2 →ₗ[ℝ] ℝ := (lorentzBilinear (v j))
  have hf (x : Ambient 2) : f x = L x (v j) := lorentz_comm _ _
  have hs : ∑ i, c i * L (m i) (v j) = 0 := by
    have heq := congrArg f hc
    rw [map_sum, map_zero] at heq
    rw [← heq]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, hf]
  rw [Finset.sum_eq_single j] at hs
  · exact (mul_eq_zero.mp hs).resolve_right (ne_of_gt (hpos j))
  · intro i _ hij
    rw [hpair i j, ite_eq_right hij, mul_zero]
  · simp

theorem inward_normals : inward_normalsType := by
  intro p q r h
  have hq : vertexDet q r p ≠ 0 := by rwa [det_cyclic]
  have hr : vertexDet r p q ≠ 0 := by rwa [det_cyclic, det_cyclic]
  let v : Fin 3 → Ambient 2 := ![p.val, q.val, r.val]
  let m : Fin 3 → Ambient 2 := ![sideNormal p q r, sideNormal q r p, sideNormal r p q]
  have hpair : ∀ i j, L (m i) (v j) = if i = j then L (m i) (v i) else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m, v, normal_left, normal_right]
  have hpos : ∀ i, 0 < L (m i) (v i) := by
    intro i
    fin_cases i
    · exact normal_positive h
    · exact normal_positive hq
    · exact normal_positive hr
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (Ambient 2) := by
    change Fintype.card (Fin 3) = Module.finrank ℝ ((Fin 2 → ℝ) × ℝ)
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
    simp
  let b := basisOfLinearIndependentOfCardEqFinrank (independent_of_diagonal_pairing hpair hpos) hcard
  have hb : (b : Fin 3 → Ambient 2) = m := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, ?_⟩
  rw [hb]
  refine ⟨hpair, hpos, ?_, normal_adjacent h, normal_adjacent hq, normal_adjacent hr⟩
  intro i
  fin_cases i
  · exact normal_unit h
  · exact normal_unit hq
  · exact normal_unit hr

private theorem sideTangent_of_radial {p q : Hyperboloid 2} {e : Ambient 2} {t : ℝ}
    (he : L p.val e = 0)
    (hq : q.val = Real.cosh t • p.val + Real.sinh t • e) :
    sideTangent p q = Real.sinh t • e := by
  have hpq : L p.val q.val = -Real.cosh t := by
    rw [hq]
    change P202.Geometry.HyperboloidModel.lorentz p.val
      (Real.cosh t • p.val + Real.sinh t • e) = _
    rw [lorentz_add_right, lorentz_smul_right, lorentz_smul_right,
      show P202.Geometry.HyperboloidModel.lorentz p.val p.val = -1 from self_pair p,
      show P202.Geometry.HyperboloidModel.lorentz p.val e = 0 from he]
    ring
  rw [sideTangent, hpq, hq, neg_smul]
  abel

/-- For positive radial parameters the projected endpoint formula gives the
shared tangent-plane angle of the two outgoing unit geodesic velocities. -/
theorem vertexAngle_eq_of_radial {p q r : Hyperboloid 2}
    (e f : ↥(hyperboloidTangentPlane p)) (he : L e.val e.val = 1) (hf : L f.val f.val = 1)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hq : q.val = Real.cosh t • p.val + Real.sinh t • e.val)
    (hr : r.val = Real.cosh u • p.val + Real.sinh u • f.val)
    (hne : e.val ≠ 0) (hfn : f.val ≠ 0) :
    vertexAngle p q r = hyperboloidAngle p e f hne hfn := by
  have hst := Real.sinh_pos_iff.mpr ht
  have hsu := Real.sinh_pos_iff.mpr hu
  dsimp only [vertexAngle, hyperboloidAngle]
  rw [sideTangent_of_radial e.property hq, sideTangent_of_radial f.property hr]
  simp only [SpaceFormSpecs.lorentz, lorentz_smul_left, lorentz_smul_right]
  rw [show P202.Geometry.HyperboloidModel.lorentz e.val e.val = 1 from he,
    show P202.Geometry.HyperboloidModel.lorentz f.val f.val = 1 from hf,
    show P202.HyperboloidData.lorentz e.val e.val = 1 from he,
    show P202.HyperboloidData.lorentz f.val f.val = 1 from hf]
  simp only [Real.sqrt_one, mul_one, div_one]
  rw [← pow_two (Real.sinh t), ← pow_two (Real.sinh u),
    Real.sqrt_sq hst.le, Real.sqrt_sq hsu.le]
  congr 1
  change Real.sinh u * (Real.sinh t * L e.val f.val) /
    (Real.sinh t * Real.sinh u) = L e.val f.val
  field_simp

/-- Noncollinearity of the ambient vertex vectors is exactly the nonzero
affine area determinant in the Klein chart (spatial coordinates divided by time). -/
theorem vertexDet_ne_zero_iff_klein (p q r : Hyperboloid 2) :
    vertexDet p q r ≠ 0 ↔
      (q.val.1 0 / q.val.2 - p.val.1 0 / p.val.2) *
        (r.val.1 1 / r.val.2 - p.val.1 1 / p.val.2) -
      (q.val.1 1 / q.val.2 - p.val.1 1 / p.val.2) *
        (r.val.1 0 / r.val.2 - p.val.1 0 / p.val.2) ≠ 0 := by
  have hp := ne_of_gt p.property.2
  have hq := ne_of_gt q.property.2
  have hr := ne_of_gt r.property.2
  have hd : vertexDet p q r / (p.val.2 * q.val.2 * r.val.2) =
      (q.val.1 0 / q.val.2 - p.val.1 0 / p.val.2) *
        (r.val.1 1 / r.val.2 - p.val.1 1 / p.val.2) -
      (q.val.1 1 / q.val.2 - p.val.1 1 / p.val.2) *
        (r.val.1 0 / r.val.2 - p.val.1 0 / p.val.2) := by
    simp [vertexDet, Matrix.det_fin_three]
    field_simp
    ring
  rw [← hd]
  exact ⟨fun h => div_ne_zero h (mul_ne_zero (mul_ne_zero hp hq) hr), fun h hd => h (by rw [hd, zero_div])⟩

end JointGeometry.HyperbolicAngles
