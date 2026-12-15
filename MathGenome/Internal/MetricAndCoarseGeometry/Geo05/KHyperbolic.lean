import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLorentz
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KHyperbolic

open scoped RealInnerProductSpace

noncomputable section

namespace Geo05.KHyperbolic

open KPlanes (Direction Hyperbolic)
open KPlanes.Spec (hyperbolicDist hyperbolicPolar hyperbolicPole lorentz)
open Spec (scaledDist)

private theorem scale_pos {κ : ℝ} (hκ : κ < 0) : 0 < Real.sqrt (-κ) :=
  Real.sqrt_pos.mpr (neg_pos.mpr hκ)

private theorem scaledDist_eq {κ : ℝ} (hκ : κ < 0) (x y : Hyperbolic κ) :
    scaledDist κ x y = Real.arcosh (lorentz κ x y) := by
  unfold scaledDist hyperbolicDist
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (scale_pos hκ).ne']

private theorem scaledDist_nonneg {κ : ℝ} (hκ : κ < 0) (x y : Hyperbolic κ) :
    0 ≤ scaledDist κ x y := by
  rw [scaledDist_eq hκ]
  exact Real.arcosh_nonneg (KLorentz.oneLeLorentz κ x y)

private theorem cosh_scaledDist {κ : ℝ} (hκ : κ < 0) (x y : Hyperbolic κ) :
    Real.cosh (scaledDist κ x y) = lorentz κ x y := by
  rw [scaledDist_eq hκ, Real.cosh_arcosh (KLorentz.oneLeLorentz κ x y)]

theorem preserves_dist {κ : ℝ} {e : Hyperbolic κ ≃ Hyperbolic κ}
    (he : KLorentz.Spec.PreservesLorentz e) (x y : Hyperbolic κ) :
    hyperbolicDist κ (e x) (e y) = hyperbolicDist κ x y := by
  unfold hyperbolicDist
  rw [he x y]

theorem lorentzIsometry : Spec.lorentzIsometry := by
  intro κ m hm e he
  let := m
  apply Isometry.of_dist_eq
  intro x y
  rw [hm]
  exact preserves_dist he x y

private theorem lorentz_polar {κ r s : ℝ} (u v : Direction) :
    lorentz κ (hyperbolicPolar κ r u) (hyperbolicPolar κ s v) =
      Real.cosh r * Real.cosh s - Real.sinh r * Real.sinh s * ⟪u.val, v.val⟫ := by
  simp only [lorentz, hyperbolicPolar, real_inner_smul_left,
    real_inner_smul_right]
  ring

private theorem dist_to_polar {κ : ℝ} {p x : Hyperbolic κ}
    {e : Hyperbolic κ ≃ Hyperbolic κ} (he : KLorentz.Spec.PreservesLorentz e)
    (hp : e p = hyperbolicPole κ) {r : ℝ} (hr : 0 ≤ r) {u : Direction}
    (hx : e x = hyperbolicPolar κ r u) :
    hyperbolicDist κ p x = r / Real.sqrt (-κ) := by
  rw [← preserves_dist he p x, hp, hx]
  exact KPlanes.hyperbolicPoleDist κ r u hr

private theorem scaledDist_to_polar {κ : ℝ} (hκ : κ < 0) {p x : Hyperbolic κ}
    {e : Hyperbolic κ ≃ Hyperbolic κ} (he : KLorentz.Spec.PreservesLorentz e)
    (hp : e p = hyperbolicPole κ) {r : ℝ} (hr : 0 ≤ r) {u : Direction}
    (hx : e x = hyperbolicPolar κ r u) : scaledDist κ p x = r := by
  unfold scaledDist
  rw [dist_to_polar he hp hr hx, ← mul_div_assoc, mul_div_cancel_left₀ _ (scale_pos hκ).ne']

theorem cosineLaw : Spec.cosineLaw := by
  intro κ hκ p x y e he hp r s u v hr hs hx hy
  rw [scaledDist_to_polar hκ he hp hr hx, scaledDist_to_polar hκ he hp hs hy,
    cosh_scaledDist hκ, ← he x y, hx, hy, lorentz_polar,
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one u.property v.property]

theorem triangleInequality : Spec.triangleInequality := by
  intro κ hκ p x y
  obtain ⟨e, he, hp⟩ := KLorentz.transitive κ p (hyperbolicPole κ)
  obtain ⟨u, hr, hx⟩ := KLorentz.polarRepresentation κ (e x)
  obtain ⟨v, hs, hy⟩ := KLorentz.polarRepresentation κ (e y)
  have ha := scaledDist_nonneg hκ p x
  have hb := scaledDist_nonneg hκ p y
  have hc := scaledDist_nonneg hκ x y
  have hcos : Real.cosh (scaledDist κ x y) ≤
      Real.cosh (scaledDist κ p x + scaledDist κ p y) := by
    rw [cosineLaw hκ he hp hr hs hx.symm hy.symm, Real.cosh_add]
    have hprod : 0 ≤ Real.sinh (scaledDist κ p x) * Real.sinh (scaledDist κ p y) :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr ha) (Real.sinh_nonneg_iff.mpr hb)
    have hbound := mul_le_mul_of_nonneg_left
      (Real.neg_one_le_cos (InnerProductGeometry.angle u.val v.val)) hprod
    linarith only [hbound]
  have h := Real.cosh_le_cosh.mp hcos
  rw [abs_of_nonneg hc, abs_of_nonneg (add_nonneg ha hb)] at h
  unfold scaledDist at h
  rw [← mul_add] at h
  exact le_of_mul_le_mul_left h (scale_pos hκ)

theorem radialDistance : Spec.radialDistance := by
  intro κ _ r s u
  change Real.arcosh (lorentz κ (hyperbolicPolar κ r u) (hyperbolicPolar κ s u)) /
    Real.sqrt (-κ) = _
  rw [lorentz_polar, real_inner_self_eq_norm_sq, u.property, one_pow, mul_one,
    ← Real.cosh_sub, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

/-- Equality in the radial lower bound forces the same positive-radius direction. -/
private theorem direction_eq_of_radial_dist {κ r s : ℝ} (hκ : κ < 0)
    (hr : 0 < r) (hs : r ≤ s) (u v : Direction)
    (h : hyperbolicDist κ (hyperbolicPolar κ r v) (hyperbolicPolar κ s u) =
      (s - r) / Real.sqrt (-κ)) : v = u := by
  have hd : scaledDist κ (hyperbolicPolar κ r v) (hyperbolicPolar κ s u) = s - r := by
    unfold scaledDist
    rw [h, ← mul_div_assoc, mul_div_cancel_left₀ _ (scale_pos hκ).ne']
  have hl := cosh_scaledDist hκ (hyperbolicPolar κ r v) (hyperbolicPolar κ s u)
  rw [hd, Real.cosh_sub, lorentz_polar] at hl
  have hprod : 0 < Real.sinh r * Real.sinh s :=
    mul_pos (Real.sinh_pos_iff.mpr hr) (Real.sinh_pos_iff.mpr (hr.trans_le hs))
  have heq : Real.sinh r * Real.sinh s * (1 - ⟪v.val, u.val⟫) = 0 := by
    linear_combination -hl
  have hi : ⟪v.val, u.val⟫ = 1 := by
    have hz := (mul_eq_zero.mp heq).resolve_left hprod.ne'
    linarith only [hz]
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, v.property, u.property, hi]
  norm_num

theorem polarSegment : Spec.polarSegment := by
  intro κ hκ m hm x y e he hx r u hr hy
  let := m
  have hd (a b : Hyperbolic κ) : dist a b = hyperbolicDist κ a b := congrFun (congrFun hm a) b
  have hs := scale_pos hκ
  have hxy : dist x y = r / Real.sqrt (-κ) := (hd x y).trans (dist_to_polar he hx hr hy)
  have hend : dist x y * Real.sqrt (-κ) = r := by
    rw [hxy, div_mul_cancel₀ _ hs.ne']
  let f (t : SegmentSpec.ArcInterval x y) : Hyperbolic κ :=
    e.symm (hyperbolicPolar κ ((t : ℝ) * Real.sqrt (-κ)) u)
  have hf (t : SegmentSpec.ArcInterval x y) :
      e (f t) = hyperbolicPolar κ ((t : ℝ) * Real.sqrt (-κ)) u := e.apply_symm_apply _
  let p : SegmentSpec.UnitSegment x y := by
    refine ⟨f, ?_, ?_, ?_⟩
    · apply Isometry.of_dist_eq
      intro a b
      change dist (f a) (f b) = |(a : ℝ) - (b : ℝ)|
      rw [hd, ← preserves_dist he, hf, hf, radialDistance hκ,
        ← sub_mul, abs_mul, abs_of_nonneg hs.le, mul_div_cancel_right₀ _ hs.ne']
    · apply e.injective
      rw [hf, hx]
      change hyperbolicPolar κ (0 * Real.sqrt (-κ)) u = hyperbolicPole κ
      rw [zero_mul, KLorentz.polarZero]
    · apply e.injective
      rw [hf, hy]
      change hyperbolicPolar κ (dist x y * Real.sqrt (-κ)) u = hyperbolicPolar κ r u
      rw [hend]
  refine ⟨p, hf, ?_⟩
  intro q
  apply Subtype.ext
  funext t
  apply e.injective
  change e (q.val t) = e (f t)
  rw [hf]
  have hstart : dist x (q.val t) = (t : ℝ) := by
    calc
      dist x (q.val t) = dist (q.val (SegmentSpec.arcStart x y)) (q.val t) :=
        congrArg (fun z => dist z (q.val t)) q.property.2.1.symm
      _ = _ := by
        rw [q.property.1.dist_eq]
        change |0 - (t : ℝ)| = _
        rw [zero_sub, abs_neg, abs_of_nonneg t.property.1]
  have hfinish : dist (q.val t) y = dist x y - (t : ℝ) := by
    calc
      dist (q.val t) y = dist (q.val t) (q.val (SegmentSpec.arcEnd x y)) :=
        congrArg (dist (q.val t)) q.property.2.2.symm
      _ = _ := by
        rw [q.property.1.dist_eq]
        change |(t : ℝ) - dist x y| = _
        rw [abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub]
  obtain ⟨v, hv, hpolar⟩ := KLorentz.polarRepresentation κ (e (q.val t))
  let a := (t : ℝ) * Real.sqrt (-κ)
  have ha : 0 ≤ a := mul_nonneg t.property.1 hs.le
  have har : a ≤ r := hend ▸ mul_le_mul_of_nonneg_right t.property.2 hs.le
  have hrad : Real.arcosh (e (q.val t)).time = a := by
    have hrad' := scaledDist_to_polar hκ he hx hv hpolar.symm
    unfold scaledDist at hrad'
    rw [← hd, hstart, mul_comm] at hrad'
    exact hrad'.symm
  rw [hrad] at hpolar
  change e (q.val t) = hyperbolicPolar κ a u
  rw [← hpolar]
  rcases ha.eq_or_lt with ha₀ | ha_pos
  · rw [← ha₀, KLorentz.polarZero, KLorentz.polarZero]
  · have hab : hyperbolicDist κ (hyperbolicPolar κ a v) (hyperbolicPolar κ r u) =
        (r - a) / Real.sqrt (-κ) := by
      rw [hpolar, ← hy, preserves_dist he, ← hd, hfinish, sub_div, ← hxy]
      dsimp [a]
      rw [mul_div_cancel_right₀ _ hs.ne']
    rw [direction_eq_of_radial_dist hκ ha_pos har u v hab]

theorem uniqueSegments : Spec.uniqueSegments := by
  intro κ hκ m hm x y
  obtain ⟨e, he, hx⟩ := KLorentz.transitive κ x (hyperbolicPole κ)
  obtain ⟨u, hr, hy⟩ := KLorentz.polarRepresentation κ (e y)
  obtain ⟨p, _, hp⟩ := polarSegment hκ m hm he hx hr hy.symm
  exact ⟨⟨⟨p⟩, hp⟩⟩

end Geo05.KHyperbolic
