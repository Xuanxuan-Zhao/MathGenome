import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C01_03_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RealConics
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_01
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO03

open scoped InnerProductSpace
open EuclideanGeometry
open private plane_norm_sq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RealConics

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The metric locus for a focus, directrix and eccentricity. -/
def focusDirectrixLocus (F : P) (L : AffineSubspace ℝ P) (e : ℝ) : Set P :=
  {X | dist X F = e * Metric.infDist X (L : Set P)}

private noncomputable def coords (x y : ℝ) : E₂ := WithLp.toLp 2 ![x, y]

@[simp] private theorem coords_zero (x y : ℝ) : coords x y 0 = x := rfl
@[simp] private theorem coords_one (x y : ℝ) : coords x y 1 = y := rfl

private theorem plane_dist_sq (u v : E₂) :
    dist u v ^ 2 = (u 0 - v 0)^2 + (u 1 - v 1)^2 := by
  rw [dist_eq_norm, plane_norm_sq]
  rfl

private theorem infDist_vertical (chart : P ≃ᵃⁱ[ℝ] E₂) (L : AffineSubspace ℝ P)
    (c : ℝ) (hL : ∀ X, X ∈ L ↔ chart X 0 = c) (X : P) :
    Metric.infDist X (L : Set P) = |chart X 0 - c| := by
  let Y := chart.symm (coords c (chart X 1))
  have hY : Y ∈ L := (hL Y).mpr (by simp [Y])
  have hd (Z : P) : dist X Z ^ 2 =
      (chart X 0 - chart Z 0)^2 + (chart X 1 - chart Z 1)^2 := by
    rw [← chart.dist_map, plane_dist_sq]
  have hYdist : dist X Y = |chart X 0 - c| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [hd, sq_abs]
    simp [Y]
  apply le_antisymm
  · exact hYdist ▸ Metric.infDist_le_dist_of_mem hY
  · apply (Metric.le_infDist ⟨Y, hY⟩).mpr
    intro Z hZ
    apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs, hd, (hL Z).mp hZ]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem focusDirectrix_equation (chart : P ≃ᵃⁱ[ℝ] E₂)
    (F : P) (L : AffineSubspace ℝ P) (e : ℝ) (he : 0 ≤ e) (f c : ℝ)
    (hf : chart F = coords f 0) (hL : ∀ X, X ∈ L ↔ chart X 0 = c) (X : P) :
    X ∈ focusDirectrixLocus F L e ↔
      (chart X 0 - f)^2 + (chart X 1)^2 = e^2 * (chart X 0 - c)^2 := by
  change dist X F = e * Metric.infDist X (L : Set P) ↔ _
  rw [infDist_vertical chart L c hL, ← sq_eq_sq₀ dist_nonneg (mul_nonneg he (abs_nonneg _)),
    ← chart.dist_map X F, plane_dist_sq, hf, mul_pow, sq_abs, coords_zero, coords_one, sub_zero]

private theorem vertical_line_exists (chart : P ≃ᵃⁱ[ℝ] E₂) (c : ℝ) :
    ∃ L : AffineSubspace ℝ P, (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 ∧
      ∀ X, X ∈ L ↔ chart X 0 = c := by
  let w := coords 0 1
  have hw : w ≠ 0 := by
    intro h
    have := congrArg (fun z : E₂ => z 1) h
    simp [w] at this
  let S := translatedFlat ℝ (coords c 0) (ℝ ∙ w)
  let f := chart.symm.toAffineEquiv
  let L := S.map f.toAffineMap
  have hc : coords c 0 ∈ S := AffineSubspace.self_mem_mk' _ _
  refine ⟨L, ⟨chart.symm (coords c 0), AffineSubspace.mem_map_of_mem f.toAffineMap hc⟩, ?_, ?_⟩
  · change Module.finrank ℝ (S.map f.toAffineMap).direction = 1
    rw [AffineSubspace.map_direction]
    change Module.finrank ℝ (S.direction.map f.linear.toLinearMap) = 1
    rw [LinearEquiv.finrank_map_eq, direction_translatedFlat, finrank_span_singleton hw]
  · intro X
    have hm : X ∈ L ↔ chart X ∈ S := by
      have h := AffineSubspace.mem_map_iff_mem_of_injective (s := S) (f := f.toAffineMap) f.injective
        (x := chart X)
      change chart.symm (chart X) ∈ L ↔ chart X ∈ S at h
      rwa [chart.symm_apply_apply] at h
    rw [hm]
    change chart X ∈ translatedFlat ℝ (coords c 0) (ℝ ∙ w) ↔ _
    rw [mem_translatedFlat, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      have h0 : t * 0 = chart X 0 - c :=
        congrArg (fun z : E₂ => z 0) ht
      linarith
    · intro h
      refine ⟨chart X 1, ?_⟩
      ext i
      fin_cases i
      · change chart X 1 * 0 = chart X 0 - c
        rw [h, mul_zero, sub_self]
      · change chart X 1 * 1 = chart X 1 - 0
        rw [mul_one, sub_zero]

private theorem norm_inv_smul (v : V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem directrix_chart (hV : Module.finrank ℝ V = 2)
    (F : P) (L : AffineSubspace ℝ P) (hne : (L : Set P).Nonempty)
    (hL : Module.finrank ℝ L.direction = 1) (hF : F ∉ L) :
    ∃ (chart : P ≃ᵃⁱ[ℝ] E₂) (d : ℝ), 0 < d ∧
      chart F = coords d 0 ∧ ∀ X, X ∈ L ↔ chart X 0 = 0 := by
  let : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by rw [hV]; decide)
  let : Nonempty L := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let Q : P := (orthogonalProjection L F : P)
  have hQ : Q ∈ L := orthogonalProjection_mem F
  let v := F -ᵥ Q
  have hv : v ≠ 0 := vsub_ne_zero.mpr (fun h => hF (h ▸ hQ))
  have hperp : v ∈ L.directionᗮ := vsub_orthogonalProjection_mem_direction_orthogonal L F
  obtain ⟨w, hwL, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show L.direction ≠ ⊥ by intro h; rw [h, finrank_bot] at hL; omega)
  let n : V := ‖v‖⁻¹ • v
  let t : V := ‖w‖⁻¹ • w
  have hn : ‖n‖ = 1 := norm_inv_smul v hv
  have ht : ‖t‖ = 1 := norm_inv_smul w hw
  have htL : t ∈ L.direction := L.direction.smul_mem _ hwL
  have hnt : ⟪n, t⟫_ℝ = 0 := by
    exact Submodule.inner_left_of_mem_orthogonal htL (L.directionᗮ.smul_mem _ hperp)
  have htn : ⟪t, n⟫_ℝ = 0 := inner_eq_zero_symm.mp hnt
  let family : Fin 2 → V := ![n, t]
  have ho : Orthonormal ℝ family := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪n, n⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    · exact hnt
    · exact htn
    · change ⟪t, t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, ht, one_pow]
  let B := basisOfOrthonormalOfCardEqFinrank ho (by simp [hV])
  have hB : (B : Fin 2 → V) = family := coe_basisOfOrthonormalOfCardEqFinrank _ _
  let b := B.toOrthonormalBasis (by rw [hB]; exact ho)
  have hb : (b : Fin 2 → V) = family := by simpa [b] using hB
  let chart := (AffineIsometryEquiv.vaddConst ℝ Q).symm.trans b.repr.toAffineIsometryEquiv
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvn : v = ‖v‖ • n := by
    rw [show n = ‖v‖⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  refine ⟨chart, ‖v‖, hnorm, ?_, ?_⟩
  · have hb0 : b 0 = n := congrFun hb 0
    change b.repr v = coords ‖v‖ 0
    calc
      b.repr v = b.repr (‖v‖ • n) := congrArg b.repr hvn
      _ = coords ‖v‖ 0 := by
        rw [← hb0, map_smul, b.repr_self]
        ext i
        fin_cases i <;> simp
  · intro X
    have hcoord : chart X 0 = ⟪n, X -ᵥ Q⟫_ℝ := by
      change b.repr (X -ᵥ Q) 0 = _
      rw [b.repr_apply_apply, congrFun hb 0]
      rfl
    rw [hcoord, ← AffineSubspace.vsub_right_mem_direction_iff_mem hQ X]
    have hnperp : n ∈ L.directionᗮ := L.directionᗮ.smul_mem _ hperp
    have heq : L.direction = (ℝ ∙ n)ᗮ := by
      let : Fact (Module.finrank ℝ V = 1 + 1) := ⟨hV⟩
      have hn0 : n ≠ 0 := by
        intro h
        rw [h, norm_zero] at hn
        exact zero_ne_one hn
      apply Submodule.eq_of_le_of_finrank_eq
      · intro u hu
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (Submodule.inner_left_of_mem_orthogonal hu hnperp)
      · rw [hL, Submodule.finrank_orthogonal_span_singleton (n := 1) hn0]
    rw [heq, Submodule.mem_orthogonal_singleton_iff_inner_right]

private noncomputable def shiftChart (chart : P ≃ᵃⁱ[ℝ] E₂) (s : ℝ) : P ≃ᵃⁱ[ℝ] E₂ :=
  chart.trans (AffineIsometryEquiv.vaddConst ℝ (coords s 0)).symm

private theorem shift_zero (chart : P ≃ᵃⁱ[ℝ] E₂) (s : ℝ) (X : P) :
    shiftChart chart s X 0 = chart X 0 - s := rfl

private theorem shift_focus (chart : P ≃ᵃⁱ[ℝ] E₂) (s f : ℝ) (F : P)
    (hf : chart F = coords f 0) : shiftChart chart s F = coords (f - s) 0 := by
  change chart F - coords s 0 = _
  rw [hf]
  ext i
  fin_cases i
  · rfl
  · change (0 : ℝ) - 0 = 0
    exact sub_zero _

private theorem centered_equation (x y e c : ℝ) :
    (x - e^2 * c)^2 + y^2 = e^2 * (x - c)^2 ↔
      (1 - e^2) * x^2 + y^2 = (1 - e^2) * (e * c)^2 := by
  constructor <;> intro h <;> linear_combination h

private theorem parabola_equation (x y p : ℝ) :
    (x - p)^2 + y^2 = (1 : ℝ)^2 * (x - (-p))^2 ↔ y^2 = 4 * p * x := by
  constructor <;> intro h <;> linear_combination h

private theorem ellipse_equation (x y h a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : b^2 = h * a^2) :
    h * x^2 + y^2 = h * a^2 ↔ x^2 / a^2 + y^2 / b^2 = 1 := by
  have hx : x^2 / a^2 = (h * x^2) / b^2 := by
    apply (div_eq_div_iff (pow_ne_zero _ ha) (pow_ne_zero _ hb)).mpr
    rw [hr]
    ring
  rw [hx, ← add_div, div_eq_iff (pow_ne_zero _ hb), one_mul, hr]

private theorem hyperbola_equation (x y k a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : b^2 = k * a^2) :
    (-k) * x^2 + y^2 = (-k) * a^2 ↔ x^2 / a^2 - y^2 / b^2 = 1 := by
  have hx : x^2 / a^2 = (k * x^2) / b^2 := by
    apply (div_eq_div_iff (pow_ne_zero _ ha) (pow_ne_zero _ hb)).mpr
    rw [hr]
    ring
  rw [hx, ← sub_div, div_eq_iff (pow_ne_zero _ hb), one_mul, hr]
  constructor <;> intro H <;> linear_combination -H

private theorem focusDirectrix_centered (chart : P ≃ᵃⁱ[ℝ] E₂)
    (F : P) (L : AffineSubspace ℝ P) (e : ℝ) (he : 0 ≤ e) (c : ℝ)
    (hf : chart F = coords (e^2 * c) 0) (hL : ∀ X, X ∈ L ↔ chart X 0 = c)
    (X : P) :
    X ∈ focusDirectrixLocus F L e ↔
      (1 - e^2) * (chart X 0)^2 + (chart X 1)^2 = (1 - e^2) * (e * c)^2 :=
  (focusDirectrix_equation chart F L e he _ _ hf hL X).trans (centered_equation _ _ _ _)

theorem focusDirectrix_classification (hV : Module.finrank ℝ V = 2)
    (F : P) (L : AffineSubspace ℝ P) (e : ℝ)
    (hne : (L : Set P).Nonempty) (hL : Module.finrank ℝ L.direction = 1)
    (hF : F ∉ L) (he : 0 < e) :
    (e < 1 → IsEllipse (focusDirectrixLocus F L e)) ∧
    (e = 1 → IsParabola (focusDirectrixLocus F L e)) ∧
    (1 < e → IsHyperbola (focusDirectrixLocus F L e)) := by
  obtain ⟨chart, d, hd, hf, hline⟩ := directrix_chart hV F L hne hL hF
  have hshift (s : ℝ) (X : P) : X ∈ L ↔ shiftChart chart s X 0 = -s := by
    rw [hline, shift_zero]
    constructor <;> intro H <;> linarith
  have hcenter (h : 1 - e^2 ≠ 0) :
      let s := d / (1 - e^2)
      shiftChart chart s F = coords (e^2 * (-s)) 0 := by
    dsimp only
    rw [shift_focus chart _ d F hf]
    congr 1
    field_simp
    ring
  have ha (h : 1 - e^2 ≠ 0) : 0 < |e * (-(d / (1 - e^2)))| := by
    exact abs_pos.mpr (mul_ne_zero he.ne' (neg_ne_zero.mpr (div_ne_zero hd.ne' h)))
  refine ⟨?_, ?_, ?_⟩
  · intro he1
    have hh : 0 < 1 - e^2 := by nlinarith [mul_pos he (sub_pos.mpr he1)]
    let s := d / (1 - e^2)
    let a := |e * (-s)|
    let b := a * Real.sqrt (1 - e^2)
    have ha0 : 0 < a := ha hh.ne'
    have hb0 : 0 < b := mul_pos ha0 (Real.sqrt_pos.2 hh)
    have hb2 : b^2 = (1 - e^2) * a^2 := by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt hh.le, mul_comm]
    have hsqrt : Real.sqrt (1 - e^2) < 1 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      rw [Real.sq_sqrt hh.le, one_pow]
      nlinarith [sq_pos_of_pos he]
    refine ⟨shiftChart chart s, a, b, hb0, ?_, ?_⟩
    · simpa only [b, mul_one] using (mul_le_mul_of_nonneg_left hsqrt.le ha0.le)
    · ext X
      rw [focusDirectrix_centered _ F L e he.le (-s) (hcenter hh.ne') (hshift s) X]
      change _ ↔ (shiftChart chart s X 0)^2 / a^2 + (shiftChart chart s X 1)^2 / b^2 = 1
      rw [← ellipse_equation _ _ _ _ _ ha0.ne' hb0.ne' hb2]
      rw [show a^2 = (e * (-s))^2 from sq_abs _]
  · rintro rfl
    let p := d / 2
    have hp : 0 < p := half_pos hd
    have hfp : shiftChart chart p F = coords p 0 := by
      rw [shift_focus chart p d F hf, show d - p = p by dsimp [p]; ring]
    refine ⟨shiftChart chart p, p, hp, ?_⟩
    ext X
    rw [focusDirectrix_equation _ F L 1 zero_le_one p (-p) hfp (hshift p) X]
    exact parabola_equation _ _ _
  · intro he1
    have hk : 0 < e^2 - 1 := by nlinarith [mul_pos he (sub_pos.mpr he1)]
    have hh : 1 - e^2 ≠ 0 := by linarith
    let s := d / (1 - e^2)
    let a := |e * (-s)|
    let b := a * Real.sqrt (e^2 - 1)
    have ha0 : 0 < a := ha hh
    have hb0 : 0 < b := mul_pos ha0 (Real.sqrt_pos.2 hk)
    have hb2 : b^2 = (e^2 - 1) * a^2 := by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt hk.le, mul_comm]
    refine ⟨shiftChart chart s, a, b, ha0, hb0, ?_⟩
    ext X
    rw [focusDirectrix_centered _ F L e he.le (-s) (hcenter hh) (hshift s) X]
    change _ ↔ (shiftChart chart s X 0)^2 / a^2 - (shiftChart chart s X 1)^2 / b^2 = 1
    rw [← hyperbola_equation _ _ _ _ _ ha0.ne' hb0.ne' hb2,
      show -(e^2 - 1) = 1 - e^2 by ring, show a^2 = (e * (-s))^2 from sq_abs _]

private theorem centered_focus_off_line (chart : P ≃ᵃⁱ[ℝ] E₂) {c e : ℝ}
    (hc : c ≠ 0) (he : e^2 ≠ 1) (L : AffineSubspace ℝ P)
    (hL : ∀ X, X ∈ L ↔ chart X 0 = c) :
    chart.symm (coords (e^2 * c) 0) ∉ L := by
  intro H
  have hf := (hL _).mp H
  simp only [chart.apply_symm_apply, coords_zero] at hf
  exact he (mul_right_cancel₀ hc (hf.trans (one_mul c).symm))

theorem ellipse_focusDirectrix (chart : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ)
    (hb : 0 < b) (hab : b < a) :
    ∃ (F : P) (L : AffineSubspace ℝ P) (e : ℝ),
      (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 ∧ F ∉ L ∧
      0 < e ∧ e < 1 ∧ ellipseBoundary chart a b = focusDirectrixLocus F L e := by
  have ha := hb.trans hab
  have hratio : 0 < b^2 / a^2 := div_pos (pow_pos hb _) (pow_pos ha _)
  have hratio1 : b^2 / a^2 < 1 := by
    apply (div_lt_iff₀ (pow_pos ha _)).mpr
    simpa only [one_mul] using (sq_lt_sq₀ hb.le ha.le).mpr hab
  let e := Real.sqrt (1 - b^2 / a^2)
  have he : 0 < e := Real.sqrt_pos.mpr (sub_pos.mpr hratio1)
  have he2 : e^2 = 1 - b^2 / a^2 := Real.sq_sqrt (sub_nonneg.mpr hratio1.le)
  have he21 : e^2 < 1 := by linarith
  have he1 : e < 1 := (sq_lt_sq₀ he.le zero_le_one).mp (by simpa only [one_pow] using he21)
  let c := a / e
  let F := chart.symm (coords (e^2 * c) 0)
  obtain ⟨L, hne, hdim, hL⟩ := vertical_line_exists chart c
  have hc : c ≠ 0 := div_ne_zero ha.ne' he.ne'
  have hec : e * c = a := by dsimp [c]; field_simp
  have hb2 : b^2 = (1 - e^2) * a^2 := by
    rw [he2, sub_sub_cancel, div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  refine ⟨F, L, e, hne, hdim, centered_focus_off_line chart hc he21.ne L hL, he, he1, ?_⟩
  ext X
  rw [focusDirectrix_centered chart F L e he.le c (chart.apply_symm_apply _) hL X, hec]
  exact (ellipse_equation _ _ _ _ _ ha.ne' hb.ne' hb2).symm

theorem hyperbola_focusDirectrix (chart : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ (F : P) (L : AffineSubspace ℝ P) (e : ℝ),
      (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 ∧ F ∉ L ∧
      1 < e ∧ hyperbolaLocus chart a b = focusDirectrixLocus F L e := by
  have hratio : 0 < b^2 / a^2 := div_pos (pow_pos hb _) (pow_pos ha _)
  let e := Real.sqrt (1 + b^2 / a^2)
  have he : 0 < e := Real.sqrt_pos.mpr (by linarith)
  have he2 : e^2 = 1 + b^2 / a^2 := Real.sq_sqrt (by linarith)
  have he21 : 1 < e^2 := by linarith
  have he1 : 1 < e := (sq_lt_sq₀ zero_le_one he.le).mp (by simpa only [one_pow] using he21)
  let c := a / e
  let F := chart.symm (coords (e^2 * c) 0)
  obtain ⟨L, hne, hdim, hL⟩ := vertical_line_exists chart c
  have hc : c ≠ 0 := div_ne_zero ha.ne' he.ne'
  have hec : e * c = a := by dsimp [c]; field_simp
  have hb2 : b^2 = (e^2 - 1) * a^2 := by
    rw [he2, add_sub_cancel_left, div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  refine ⟨F, L, e, hne, hdim, centered_focus_off_line chart hc he21.ne' L hL, he1, ?_⟩
  ext X
  rw [focusDirectrix_centered chart F L e he.le c (chart.apply_symm_apply _) hL X, hec,
    show 1 - e^2 = -(e^2 - 1) by ring]
  exact (hyperbola_equation _ _ _ _ _ ha.ne' hb.ne' hb2).symm

theorem parabola_focusDirectrix (chart : P ≃ᵃⁱ[ℝ] E₂) (p : ℝ) (hp : 0 < p) :
    ∃ (F : P) (L : AffineSubspace ℝ P),
      (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 ∧ F ∉ L ∧
      parabolaLocus chart p = focusDirectrixLocus F L 1 := by
  let F := chart.symm (coords p 0)
  obtain ⟨L, hne, hdim, hL⟩ := vertical_line_exists chart (-p)
  have hf : chart F = coords p 0 := chart.apply_symm_apply _
  have ho : F ∉ L := by
    rw [hL, hf, coords_zero]
    linarith
  refine ⟨F, L, hne, hdim, ho, ?_⟩
  ext X
  rw [focusDirectrix_equation chart F L 1 zero_le_one p (-p) hf hL X]
  exact (parabola_equation _ _ _).symm

theorem circle_and_zeroEccentricity (chart : P ≃ᵃⁱ[ℝ] E₂) (c F : P)
    (L : AffineSubspace ℝ P) (r : ℝ) (hr : 0 < r) :
    ellipseBoundary chart r r = Metric.sphere (chart.symm 0) r ∧
    Metric.sphere c r = {X | dist X c = r} ∧
    focusDirectrixLocus F L 0 = {F} := by
  refine ⟨(ellipse_equal_axes chart r hr).1, rfl, ?_⟩
  ext X
  simp [focusDirectrixLocus]

/-- A positive-radius circle cannot be realized with a finite affine directrix. -/
theorem circle_ne_focusDirectrix (hV : Module.finrank ℝ V = 2)
    (c F : P) (L : AffineSubspace ℝ P) (r e : ℝ)
    (hne : (L : Set P).Nonempty) (hdim : Module.finrank ℝ L.direction = 1)
    (hF : F ∉ L) (hr : 0 < r) (he : 0 < e) :
    Metric.sphere c r ≠ focusDirectrixLocus F L e := by
  intro H
  obtain ⟨chart, d, _, hf, hL⟩ := directrix_chart hV F L hne hdim hF
  let u := chart c 0
  let v := chart c 1
  have point_equation (x y : ℝ) (h : (x - u)^2 + (y - v)^2 = r^2) :
      (x - d)^2 + y^2 = e^2 * (x - 0)^2 := by
    let X := chart.symm (coords x y)
    have hx : chart X = coords x y := chart.apply_symm_apply _
    have hX : X ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr.le, ← chart.dist_map X c,
        plane_dist_sq, hx, coords_zero, coords_one]
      exact h
    rw [H] at hX
    simpa only [hx, coords_zero, coords_one] using
      (focusDirectrix_equation chart F L e he.le d 0 hf hL X).mp hX
  have hx₁ := point_equation (u + r) v (by ring)
  have hx₂ := point_equation (u - r) v (by ring)
  have hy₁ := point_equation u (v + r) (by ring)
  have hy₂ := point_equation u (v - r) (by ring)
  have hz : 2 * (e^2 * r^2) = 0 := by
    linear_combination hy₁ + hy₂ - hx₁ - hx₂
  exact (ne_of_gt (mul_pos (by norm_num) (mul_pos (sq_pos_of_pos he) (sq_pos_of_pos hr)))) hz

end JointGeometry.GEO03
