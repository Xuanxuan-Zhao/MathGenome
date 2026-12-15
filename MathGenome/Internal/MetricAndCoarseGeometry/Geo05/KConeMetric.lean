import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KDirections
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChord
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KConeMetric

set_option autoImplicit false

noncomputable section

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] {k : ℝ} {p : X}

/-- The tangent cone at the point indexing the space of directions. -/
abbrev TangentCone (hCBB : LocallyCBB k X) (h : Directions.AngleMetricExists k p) :=
  ConeSpec.TangentCone hCBB h

namespace TangentCone

open Directions KChord

variable {hCBB : LocallyCBB k X} {h : AngleMetricExists k p}

abbrev vertex : TangentCone hCBB h := ConeSpec.TangentCone.vertex

abbrev radial (r : Set.Ioi (0 : ℝ)) (ξ : SpaceOfDirections h) : TangentCone hCBB h :=
  ConeSpec.TangentCone.radial r ξ

abbrev radius (x : TangentCone hCBB h) : ℝ := ConeSpec.radius x

abbrev fromPair (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (r : Set.Ici (0 : ℝ)) (ξ : SpaceOfDirections h) : TangentCone hCBB h :=
  ConeSpec.fromPair hCBB h r ξ

abbrev coneDist (x y : TangentCone hCBB h) : ℝ := ConeSpec.coneDist x y

@[simp] theorem fromPair_eq_vertex (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (r : Set.Ici (0 : ℝ)) (ξ : SpaceOfDirections h) :
    fromPair hCBB h r ξ = vertex ↔ r.val = 0 := by
  rcases (show 0 ≤ r.val from r.property).eq_or_lt with hr | hr
  · simp [fromPair, ConeSpec.fromPair, hr.symm]
  · simp [fromPair, ConeSpec.fromPair, hr, hr.ne']

@[simp] theorem radius_fromPair (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (r : Set.Ici (0 : ℝ)) (ξ : SpaceOfDirections h) :
    radius (fromPair hCBB h r ξ) = r.val := by
  rcases (show 0 ≤ r.val from r.property).eq_or_lt with hr | hr
  · simp [fromPair, ConeSpec.fromPair, ConeSpec.radius, hr.symm]
  · simp [fromPair, ConeSpec.fromPair, ConeSpec.radius, hr]

theorem fromPair_eq_iff (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (r s : Set.Ici (0 : ℝ)) (ξ η : SpaceOfDirections h) :
    fromPair hCBB h r ξ = fromPair hCBB h s η ↔
      (r.val = 0 ∧ s.val = 0) ∨ (r = s ∧ ξ = η) := by
  constructor
  · intro heq
    have hrs : r = s := Subtype.ext (by simpa using congrArg radius heq)
    subst s
    rcases (show 0 ≤ r.val from r.property).eq_or_lt with hr | hr
    · exact Or.inl ⟨hr.symm, hr.symm⟩
    · exact Or.inr ⟨rfl, by
        simpa [fromPair, ConeSpec.fromPair, hr] using heq⟩
  · rintro (⟨hr, hs⟩ | ⟨rfl, rfl⟩)
    · rw [(fromPair_eq_vertex hCBB h r ξ).2 hr, (fromPair_eq_vertex hCBB h s η).2 hs]
    · rfl

theorem eq_vertex_of_isEmpty (hempty : IsEmpty (SpaceOfDirections h))
    (x : TangentCone hCBB h) : x = vertex := by
  cases x with
  | vertex => rfl
  | radial _ ξ => exact (hempty.false ξ).elim

private theorem chord_nonneg (r s θ : ℝ) : 0 ≤ chord r s θ := by
  rw [chord_eq_sqrt]
  exact Real.sqrt_nonneg _

private theorem chord_comm (r s θ : ℝ) : chord r s θ = chord s r θ := by
  rw [chord_eq_sqrt, chord_eq_sqrt]
  congr 1
  ring

private theorem abs_sub_le_chord {r s : ℝ} (θ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r - s| ≤ chord r s θ := by
  apply (sq_le_sq₀ (abs_nonneg _) (chord_nonneg _ _ _)).mp
  rw [sq_abs, chord_sq _ _ _ hr hs]
  have h := mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr (Real.cos_le_one θ))
  nlinarith only [h]

private theorem chord_le_add {r s : ℝ} (θ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    chord r s θ ≤ r + s := by
  apply (sq_le_sq₀ (chord_nonneg _ _ _) (add_nonneg hr hs)).mp
  rw [chord_sq _ _ _ hr hs]
  have hcos : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have h := mul_nonneg (mul_nonneg hr hs) hcos
  nlinarith only [h]

private theorem chord_self_zero (r : ℝ) : chord r r 0 = 0 := by
  have hradicand : r ^ 2 + r ^ 2 - 2 * r * r * 1 = 0 := by ring
  rw [chord_eq_sqrt, Real.cos_zero, hradicand, Real.sqrt_zero]

private theorem continuous_chord_angle (r s : ℝ) : Continuous (chord r s) := by
  change Continuous (fun θ => chord r s θ)
  simp only [chord_eq_sqrt]
  exact Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul Real.continuous_cos))

private theorem directions_chord_triangle (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ξ η ζ : SpaceOfDirections h) :
    chord r t (dist ξ ζ) ≤ chord r s (dist ξ η) + chord s t (dist η ζ) := by
  refine isClosed_property3
    (p := fun x y z => chord r t (dist x z) ≤ chord r s (dist x y) + chord s t (dist y z))
    (denseRange_toDirection h) ?_ ?_ ξ η ζ
  · have fst : Continuous (fun q : SpaceOfDirections h × SpaceOfDirections h ×
        SpaceOfDirections h => q.1) := continuous_fst
    have snd : Continuous (fun q : SpaceOfDirections h × SpaceOfDirections h ×
        SpaceOfDirections h => q.2.1) := continuous_fst.comp continuous_snd
    have thd : Continuous (fun q : SpaceOfDirections h × SpaceOfDirections h ×
        SpaceOfDirections h => q.2.2) := continuous_snd.comp continuous_snd
    exact isClosed_le ((continuous_chord_angle r t).comp (fst.dist thd))
      (((continuous_chord_angle r s).comp (fst.dist snd)).add
        ((continuous_chord_angle s t).comp (snd.dist thd)))
  · intro a b c
    simp only [toDirection_dist]
    exact KRescaling.chordTriangle _ _ _
      (LowerAngles.jointLimitOfLocallyCBB hCBB p a b).1
      (LowerAngles.jointLimitOfLocallyCBB hCBB p b c).1
      (LowerAngles.jointLimitOfLocallyCBB hCBB p a c).1 hr hs ht

theorem radius_nonneg (x : TangentCone hCBB h) : 0 ≤ radius x := by
  cases x with
  | vertex => exact le_rfl
  | radial r _ => exact r.property.le

private theorem coneDist_vertex_right (x : TangentCone hCBB h) : coneDist x vertex = radius x := by
  cases x <;> rfl

private theorem coneDist_comm (x y : TangentCone hCBB h) : coneDist x y = coneDist y x := by
  cases x with
  | vertex => exact (coneDist_vertex_right y).symm
  | radial r ξ =>
    cases y with
    | vertex => rfl
    | radial s η =>
      change chord r s (dist ξ η) = chord s r (dist η ξ)
      rw [dist_comm η ξ, chord_comm r s]

private theorem radius_diff_le_coneDist (x y : TangentCone hCBB h) :
    |radius x - radius y| ≤ coneDist x y := by
  cases x with
  | vertex =>
    change |0 - radius y| ≤ radius y
    rw [zero_sub, abs_neg, abs_of_nonneg (radius_nonneg y)]
  | radial r ξ =>
    cases y with
    | vertex =>
      change |r.val - 0| ≤ r.val
      rw [sub_zero, abs_of_nonneg r.property.le]
    | radial s η => exact abs_sub_le_chord (dist ξ η) r.property.le s.property.le

private theorem coneDist_le_radius_add (x y : TangentCone hCBB h) :
    coneDist x y ≤ radius x + radius y := by
  cases x with
  | vertex =>
    change radius y ≤ 0 + radius y
    rw [zero_add]
  | radial r ξ =>
    cases y with
    | vertex =>
      change r.val ≤ r.val + 0
      rw [add_zero]
    | radial s η => exact chord_le_add (dist ξ η) r.property.le s.property.le

private theorem coneDist_triangle (x y z : TangentCone hCBB h) :
    coneDist x z ≤ coneDist x y + coneDist y z := by
  cases x with
  | vertex =>
    change radius z ≤ radius y + coneDist y z
    linarith [(neg_le_neg (radius_diff_le_coneDist y z)).trans
      (neg_abs_le (radius y - radius z))]
  | radial r ξ =>
    cases y with
    | vertex =>
      exact coneDist_le_radius_add (radial r ξ) z
    | radial s η =>
      cases z with
      | vertex =>
        change r.val ≤ coneDist (radial r ξ) (radial s η) + s.val
        linarith [(le_abs_self (r.val - s.val)).trans
          (radius_diff_le_coneDist (radial (hCBB := hCBB) r ξ) (radial s η))]
      | radial t ζ =>
        exact directions_chord_triangle hCBB h r.property.le s.property.le t.property.le ξ η ζ

private theorem coneDist_self (x : TangentCone hCBB h) : coneDist x x = 0 := by
  cases x with
  | vertex => rfl
  | radial r ξ =>
    change chord r r (dist ξ ξ) = 0
    rw [dist_self, chord_self_zero]

private theorem eq_of_coneDist_eq_zero {x y : TangentCone hCBB h}
    (hzero : coneDist x y = 0) : x = y := by
  have hradius : radius x = radius y := by
    have hdiff := radius_diff_le_coneDist x y
    rw [hzero, abs_le] at hdiff
    linarith [hdiff.1, hdiff.2]
  cases x with
  | vertex =>
    cases y with
    | vertex => rfl
    | radial s η =>
      change 0 = s.val at hradius
      exact (s.property.ne' hradius.symm).elim
  | radial r ξ =>
    cases y with
    | vertex =>
      change r.val = 0 at hradius
      exact (r.property.ne' hradius).elim
    | radial s η =>
      have hrs : r = s := Subtype.ext hradius
      subst s
      change chord r r (dist ξ η) = 0 at hzero
      have hsq := chord_sq r r (dist ξ η) r.property.le r.property.le
      rw [hzero] at hsq
      have hξη : ξ = η := by
        by_contra hne
        have hpos := dist_pos.mpr hne
        have hcos : Real.cos (dist ξ η) < 1 := by
          rw [← Real.cos_zero]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (directions_dist_mem h ξ η).2 hpos
        have hproduct := mul_pos (mul_pos r.property r.property) (sub_pos.mpr hcos)
        nlinarith only [hsq, hproduct]
      subst η
      rfl

instance metricSpace : MetricSpace (TangentCone hCBB h) where
  dist := coneDist
  dist_self := coneDist_self
  dist_comm := coneDist_comm
  dist_triangle := coneDist_triangle
  eq_of_dist_eq_zero := eq_of_coneDist_eq_zero

theorem metric_exists (hCBB : LocallyCBB k X) (h : AngleMetricExists k p) :
    ∃ m : MetricSpace (TangentCone hCBB h), ∀ x y,
      @dist _ m.toDist x y = coneDist x y :=
  ⟨inferInstance, fun _ _ => rfl⟩

@[simp] theorem dist_vertex_left (x : TangentCone hCBB h) : dist vertex x = radius x := rfl

@[simp] theorem dist_vertex_right (x : TangentCone hCBB h) : dist x vertex = radius x :=
  coneDist_vertex_right x

theorem dist_radial (r s : Set.Ioi (0 : ℝ)) (ξ η : SpaceOfDirections h) :
    dist (radial (hCBB := hCBB) r ξ) (radial s η) = chord r s (dist ξ η) := rfl

theorem radius_diff_le_dist (x y : TangentCone hCBB h) :
    |radius x - radius y| ≤ dist x y :=
  radius_diff_le_coneDist x y

theorem dist_le_radius_add (x y : TangentCone hCBB h) :
    dist x y ≤ radius x + radius y :=
  coneDist_le_radius_add x y

theorem dist_fromPair (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (r s : Set.Ici (0 : ℝ)) (ξ η : SpaceOfDirections h) :
    dist (fromPair hCBB h r ξ) (fromPair hCBB h s η) = chord r s (dist ξ η) := by
  rcases (show 0 ≤ r.val from r.property).eq_or_lt with hr | hr
  · rw [(fromPair_eq_vertex hCBB h r ξ).2 hr.symm, dist_vertex_left,
      radius_fromPair, hr.symm, chord_zero_left _ _ s.property]
  rcases (show 0 ≤ s.val from s.property).eq_or_lt with hs | hs
  · rw [(fromPair_eq_vertex hCBB h s η).2 hs.symm, dist_vertex_right,
      radius_fromPair, hs.symm, chord_zero_right _ _ hr.le]
  · simp only [fromPair, ConeSpec.fromPair, dite_eq_left hr, dite_eq_left hs]
    rfl

end TangentCone
end Geo05
