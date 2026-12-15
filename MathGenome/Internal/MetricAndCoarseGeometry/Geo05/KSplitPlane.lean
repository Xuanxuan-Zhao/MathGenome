import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSplitPlane
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

namespace Geo05.KSplitPlane

theorem outer_iff_edgeParameters (a b : ℝ) :
    Outer a b ↔ b ∈ Set.Icc (0 : ℝ) 1 ∧ (a = 1 - b ∨ a = 0) := by
  constructor
  · rintro ⟨ha, hb, hab, hprod⟩
    refine ⟨⟨hb, by linarith⟩, ?_⟩
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro ⟨⟨hb, hb'⟩, h | h⟩ <;> subst a
    · exact ⟨by linarith, hb, by linarith, by ring⟩
    · exact ⟨le_rfl, hb, by linarith, zero_mul _⟩

theorem point_on_PX (P X Z : Plane) (t : ℝ) :
    point P X Z (1 - t) t = AffineMap.lineMap P X t := by
  rw [AffineMap.lineMap_apply_module]
  unfold point
  module

theorem point_on_ZX (P X Z : Plane) (t : ℝ) :
    point P X Z 0 t = AffineMap.lineMap Z X t := by
  rw [AffineMap.lineMap_apply_module]
  unfold point
  module

theorem point_on_ZP (P X Z : Plane) (t : ℝ) :
    point P X Z t 0 = AffineMap.lineMap Z P t := by
  rw [AffineMap.lineMap_apply_module]
  unfold point
  module

theorem balance_at_fraction (X Y : Plane) (u v : ℝ) (h : u + v ≠ 0) :
    let Z := AffineMap.lineMap X Y (u / (u + v))
    v • (X - Z) + u • (Y - Z) = 0 := by
  dsimp only
  rw [AffineMap.lineMap_apply_module]
  let t := u / (u + v)
  change v • (X - ((1 - t) • X + t • Y)) + u • (Y - ((1 - t) • X + t • Y)) = 0
  have ht : (u + v) * t = u := by
    dsimp only [t]
    field_simp [h]
  calc
    _ = ((u + v) * t - u) • X + (u - (u + v) * t) • Y := by module
    _ = 0 := by simp [ht]

private lemma norm_combination_sq (p x : Plane) (a b : ℝ) :
    ‖a • p + b • x‖ ^ 2 =
      a * (a + b) * ‖p‖ ^ 2 + b * (a + b) * ‖x‖ ^ 2 -
        a * b * ‖p - x‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma point_dist_sq (P X Z : Plane) (a b d e : ℝ) :
    dist (point P X Z a b) (point P X Z d e) ^ 2 =
      (a - d) * (a - d + (b - e)) * dist P Z ^ 2 +
        (b - e) * (a - d + (b - e)) * dist X Z ^ 2 -
          (a - d) * (b - e) * dist P X ^ 2 := by
  have hdiff :
      point P X Z a b - point P X Z d e =
        (a - d) • (P - Z) + (b - e) • (X - Z) := by
    unfold point
    module
  have hbase : P - Z - (X - Z) = P - X := by abel
  simp only [dist_eq_norm, hdiff, norm_combination_sq, hbase]

private lemma point_dist_sq_change (P X Z P' X' Z' : Plane)
    (hPX : dist P' X' = dist P X) (hXZ : dist X' Z' = dist X Z)
    (a b d e : ℝ) :
    dist (point P' X' Z' a b) (point P' X' Z' d e) ^ 2 =
      dist (point P X Z a b) (point P X Z d e) ^ 2 +
        (dist P Z ^ 2 - dist P' Z' ^ 2) * ((a - d) * ((1 - a - b) - (1 - d - e))) := by
  rw [point_dist_sq, point_dist_sq, hPX, hXZ]
  ring

private lemma outer_difference_nonpos {a b d e : ℝ} (ha : Outer a b) (hd : Outer d e) :
    (a - d) * ((1 - a - b) - (1 - d - e)) ≤ 0 := by
  have haf : 0 ≤ a * (1 - d - e) := mul_nonneg ha.1 (by linarith [hd.2.2.1])
  have hdc : 0 ≤ d * (1 - a - b) := mul_nonneg hd.1 (by linarith [ha.2.2.1])
  nlinarith only [ha.2.2.2, hd.2.2.2, haf, hdc]

theorem sameSide : SameSideSpec := by
  intro P X Z P' X' Z' hPX hXZ hPZ a b d e ha hd
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [point_dist_sq_change P X Z P' X' Z' hPX hXZ]
  have hΔ : 0 ≤ dist P Z ^ 2 - dist P' Z' ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hPZ)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hΔ (outer_difference_nonpos ha hd))

private lemma dist_to_interpolated (A B R : Plane) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hR : R = (1 - t) • A + t • B) :
    dist A R = t * dist A B ∧ dist B R = (1 - t) * dist A B := by
  have hA : A - R = t • (A - B) := by rw [hR]; module
  have hB : B - R = (1 - t) • (B - A) := by rw [hR]; module
  constructor
  · simp only [dist_eq_norm, hA, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  · rw [dist_comm A B]
    simp only [dist_eq_norm, hB, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]

private lemma weighted_distance_bound (a b d e t L N D Δ : ℝ)
    (ha : Outer a b) (hd : Outer d e) (ht : 0 < t) (ht' : t < 1)
    (hL₀ : 0 ≤ L) (hN₀ : 0 ≤ N) (hD₀ : 0 ≤ D) (hΔ : 0 ≤ Δ)
    (hL : L ^ 2 = t ^ 2 * D ^ 2 +
      Δ * ((a - ((1 - t) * a + t * d)) * ((1 - a - b) - (1 - ((1 - t) * a + t * d)))))
    (hN : N ^ 2 = (1 - t) ^ 2 * D ^ 2 +
      Δ * ((d - ((1 - t) * a + t * d)) * ((1 - d - e) - (1 - ((1 - t) * a + t * d))))) :
    L + N ≤ D := by
  have htprod : 0 < t * (1 - t) := mul_pos ht (sub_pos.mpr ht')
  apply (sq_le_sq₀ (add_nonneg hL₀ hN₀) hD₀).mp
  apply (mul_le_mul_iff_right₀ htprod).mp
  calc
    t * (1 - t) * (L + N) ^ 2 ≤ (1 - t) * L ^ 2 + t * N ^ 2 := by
      nlinarith only [sq_nonneg ((1 - t) * L - t * N)]
    _ = t * (1 - t) * D ^ 2 +
        (t * (1 - t) * Δ) * ((a - d) * ((1 - a - b) - (1 - d - e))) := by
      rw [hL, hN]
      ring
    _ ≤ t * (1 - t) * D ^ 2 :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg htprod.le hΔ) (outer_difference_nonpos ha hd))

theorem oppositeSides : OppositeSidesSpec := by
  intro P X Y Z P₁ X₁ Z₁ P₂ Y₂ Z₂ u v m hu hv hXZ hYZ hZ
    hPX₁ hX₁Z₁ hPY₂ hY₂Z₂ hm₁ hm₂ hm a b d e ha hd
  have hleft := sameSide P X Z P₁ X₁ Z₁ hPX₁ (hX₁Z₁.trans hXZ.symm) (hm₁.trans_le hm)
  have hright := sameSide P Y Z P₂ Y₂ Z₂ hPY₂ (hY₂Z₂.trans hYZ.symm) (hm₂.trans_le hm)
  by_cases hb₀ : b = 0
  · subst b
    refine ⟨a, ⟨ha.1, by linarith [ha.2.2.1]⟩, ?_⟩
    rw [dist_self, zero_add]
    simpa only [point, zero_smul, add_zero] using hright a 0 d e ha hd
  by_cases he₀ : e = 0
  · subst e
    refine ⟨d, ⟨hd.1, by linarith [hd.2.2.1]⟩, ?_⟩
    rw [dist_self, add_zero]
    simpa only [point, zero_smul, add_zero] using hleft a b d 0 ha hd
  have hbu : 0 < b * u := mul_pos (lt_of_le_of_ne ha.2.1 (Ne.symm hb₀)) hu
  have hev : 0 < e * v := mul_pos (lt_of_le_of_ne hd.2.1 (Ne.symm he₀)) hv
  have hden : 0 < b * u + e * v := add_pos hbu hev
  let t := b * u / (b * u + e * v)
  have ht : 0 < t := div_pos hbu hden
  have ht' : t < 1 := (div_lt_one hden).mpr (lt_add_of_pos_right _ hev)
  let r := (1 - t) * a + t * d
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) ha.1) (mul_nonneg ht.le hd.1)
    · have hal : a ≤ 1 := by linarith [ha.2.1, ha.2.2.1]
      have hdl : d ≤ 1 := by linarith [hd.2.1, hd.2.2.1]
      change (1 - t) * a + t * d ≤ 1
      nlinarith only [mul_le_mul_of_nonneg_left hal (sub_nonneg.mpr ht'.le),
        mul_le_mul_of_nonneg_left hdl ht.le]
  let A := point P X Z a b
  let B := point P Y Z d e
  let R := point P X Z r 0
  have hR' : point P Y Z r 0 = R := by simp [R, point]
  have hcancel : ((1 - t) * b) • (X - Z) + (t * e) • (Y - Z) = 0 := by
    let k := b * e / (b * u + e * v)
    have hvk : (1 - t) * b = k * v := by
      dsimp only [t, k]
      field_simp [hden.ne']
      ring
    have huk : t * e = k * u := by
      dsimp only [t, k]
      field_simp [hden.ne']
    rw [hvk, huk, ← smul_smul, ← smul_smul, ← smul_add, hZ, smul_zero]
  have hR : R = (1 - t) • A + t • B := by
    calc
      R = R + (((1 - t) * b) • (X - Z) + (t * e) • (Y - Z)) := by rw [hcancel, add_zero]
      _ = (1 - t) • A + t • B := by
        dsimp only [R, A, B, point, r]
        module
  obtain ⟨hAR, hBR⟩ := dist_to_interpolated A B R t ⟨ht.le, ht'.le⟩ hR
  let L := dist (point P₁ X₁ Z₁ a b) (point P₁ X₁ Z₁ r 0)
  let N := dist (point P₂ Y₂ Z₂ d e) (point P₂ Y₂ Z₂ r 0)
  let D := dist A B
  let Δ := dist P Z ^ 2 - m ^ 2
  have hΔ : 0 ≤ Δ :=
    sub_nonneg.mpr ((sq_le_sq₀ (by rw [← hm₁]; exact dist_nonneg) dist_nonneg).mpr hm)
  have hL : L ^ 2 = t ^ 2 * D ^ 2 +
      Δ * ((a - r) * ((1 - a - b) - (1 - r))) := by
    dsimp only [L, Δ]
    rw [point_dist_sq_change P X Z P₁ X₁ Z₁ hPX₁ (hX₁Z₁.trans hXZ.symm), hm₁]
    change dist A R ^ 2 + _ = _
    rw [hAR, mul_pow, sub_zero]
  have hN : N ^ 2 = (1 - t) ^ 2 * D ^ 2 +
      Δ * ((d - r) * ((1 - d - e) - (1 - r))) := by
    dsimp only [N, Δ]
    rw [point_dist_sq_change P Y Z P₂ Y₂ Z₂ hPY₂ (hY₂Z₂.trans hYZ.symm), hm₂, hR']
    change dist B R ^ 2 + _ = _
    rw [hBR, mul_pow, sub_zero]
  refine ⟨r, hr, ?_⟩
  rw [dist_comm (point P₂ Y₂ Z₂ r 0)]
  exact weighted_distance_bound a b d e t L N D Δ ha hd ht ht'
    dist_nonneg dist_nonneg dist_nonneg hΔ hL hN

end Geo05.KSplitPlane
