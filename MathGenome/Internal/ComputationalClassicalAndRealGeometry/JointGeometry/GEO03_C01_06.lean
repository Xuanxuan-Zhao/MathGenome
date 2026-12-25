import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C01_06_Extension
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Congruence
import Mathlib.Geometry.Euclidean.Similarity

namespace JointGeometry.GEO03

open scoped EuclideanGeometry Similar
open AffineMap EuclideanGeometry

variable {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]

/-- Labelled simplices in equal ambient dimension are congruent exactly when their
corresponding edge lengths agree. -/
theorem simplex_congruence_iff {n : ℕ} (p : Affine.Simplex ℝ P n) (q : Affine.Simplex ℝ Q n)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) :
    (∃ e : P ≃ᵃⁱ[ℝ] Q, ∀ i, e (p.points i) = q.points i) ↔
      ∀ i j, dist (p.points i) (p.points j) = dist (q.points i) (q.points j) := by
  constructor
  · rintro ⟨e, he⟩ i j
    rw [← he i, ← he j, e.dist_map]
  · exact exists_affineIsometryEquiv_of_simplex_dist_eq p q hdim

/-- The dilation factor in the ambient map can be chosen to be the given edge ratio. -/
private theorem simplex_homothety_iff {n : ℕ}
    (p : Affine.Simplex ℝ P n) (q : Affine.Simplex ℝ Q n)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) {s : ℝ} (hs : 0 < s) :
    (∃ (o : Q) (e : P ≃ᵃⁱ[ℝ] Q),
      ∀ i, homothety o s (e (p.points i)) = q.points i) ↔
      ∀ i j, dist (q.points i) (q.points j) = s * dist (p.points i) (p.points j) := by
  constructor
  · rintro ⟨o, e, he⟩ i j
    rw [← he i, ← he j, dist_homothety, e.dist_map, Real.norm_of_nonneg hs.le]
  · intro hd
    let o := q.points 0
    let q' := q.map (homothety o s⁻¹) (homothety_injective o (inv_ne_zero hs.ne'))
    have hd' : ∀ i j, dist (p.points i) (p.points j) = dist (q'.points i) (q'.points j) := by
      intro i j
      change _ = dist (homothety o s⁻¹ (q.points i)) (homothety o s⁻¹ (q.points j))
      rw [dist_homothety, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hd i j,
        ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    obtain ⟨e, he⟩ := exists_affineIsometryEquiv_of_simplex_dist_eq p q' hdim hd'
    refine ⟨o, e, fun i => ?_⟩
    exact (homothety_eq_iff_of_mul_eq_one (mul_inv_cancel₀ hs.ne')).mpr (he i).symm

/-- An ambient isometry followed by a positive dilation matches the vertices exactly
when the target edge lengths are a common positive multiple of the source lengths. -/
theorem simplex_similarity_iff {n : ℕ} (p : Affine.Simplex ℝ P n) (q : Affine.Simplex ℝ Q n)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) :
    (∃ s : ℝ, 0 < s ∧ ∃ (o : Q) (e : P ≃ᵃⁱ[ℝ] Q),
      ∀ i, homothety o s (e (p.points i)) = q.points i) ↔
      ∃ s : ℝ, 0 < s ∧
        ∀ i j, dist (q.points i) (q.points j) = s * dist (p.points i) (p.points j) :=
  exists_congr fun _ => and_congr_right fun hs => simplex_homothety_iff p q hdim hs

section Triangles

variable {a b c : P} {a' b' c' : Q}

private theorem triangle_isometry_of_congruent
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W)
    (hp : ¬ Collinear ℝ ({a, b, c} : Set P)) (hq : ¬ Collinear ℝ ({a', b', c'} : Set Q))
    (h : Congruent ![a, b, c] ![a', b', c']) :
    ∃ e : P ≃ᵃⁱ[ℝ] Q, e a = a' ∧ e b = b' ∧ e c = c' := by
  let p : Affine.Triangle ℝ P := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr hp⟩
  let q : Affine.Triangle ℝ Q := ⟨![a', b', c'], affineIndependent_iff_not_collinear_set.mpr hq⟩
  obtain ⟨e, he⟩ := (simplex_congruence_iff p q hdim).mpr h.dist_eq
  exact ⟨e, he 0, he 1, he 2⟩

/-- The side–side–side criterion with an ambient isometry matching the labels. -/
theorem triangle_sss (hdimP : Module.finrank ℝ V = 2) (hdimQ : Module.finrank ℝ W = 2)
    (hp : ¬ Collinear ℝ ({a, b, c} : Set P)) (hq : ¬ Collinear ℝ ({a', b', c'} : Set Q)) :
    (∃ e : P ≃ᵃⁱ[ℝ] Q, e a = a' ∧ e b = b' ∧ e c = c') ↔
      dist a b = dist a' b' ∧ dist b c = dist b' c' ∧ dist c a = dist c' a' := by
  constructor
  · rintro ⟨e, rfl, rfl, rfl⟩
    simp only [e.dist_map, and_self]
  · rintro ⟨hab, hbc, hca⟩
    exact triangle_isometry_of_congruent (hdimP.trans hdimQ.symm) hp hq
      (side_side_side hab hbc hca)

/-- Two equal adjacent sides and an equal included angle give an ambient isometry. -/
theorem triangle_sas (hdimP : Module.finrank ℝ V = 2) (hdimQ : Module.finrank ℝ W = 2)
    (hp : ¬ Collinear ℝ ({a, b, c} : Set P)) (hq : ¬ Collinear ℝ ({a', b', c'} : Set Q))
    (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c')
    (hangle : ∠ a b c = ∠ a' b' c') :
    ∃ e : P ≃ᵃⁱ[ℝ] Q, e a = a' ∧ e b = b' ∧ e c = c' :=
  triangle_isometry_of_congruent (hdimP.trans hdimQ.symm) hp hq (side_angle_side hangle hab hbc)

/-- Any two matching angles give an ambient similarity matching the labels. -/
theorem triangle_aa (hdimP : Module.finrank ℝ V = 2) (hdimQ : Module.finrank ℝ W = 2)
    (hp : ¬ Collinear ℝ ({a, b, c} : Set P)) (hq : ¬ Collinear ℝ ({a', b', c'} : Set Q))
    (hangles : (∠ a b c = ∠ a' b' c' ∧ ∠ b c a = ∠ b' c' a') ∨
      (∠ b c a = ∠ b' c' a' ∧ ∠ c a b = ∠ c' a' b') ∨
      (∠ c a b = ∠ c' a' b' ∧ ∠ a b c = ∠ a' b' c')) :
    ∃ (s : ℝ), 0 < s ∧ ∃ (o : Q) (e : P ≃ᵃⁱ[ℝ] Q),
      homothety o s (e a) = a' ∧ homothety o s (e b) = b' ∧ homothety o s (e c) = c' := by
  have h : ![a, b, c] ∼ ![a', b', c'] := by
    rcases hangles with ⟨hb, hc⟩ | ⟨hc, ha⟩ | ⟨ha, hb⟩
    · exact similar_of_angle_angle hp hb hc
    · have hp' : ¬ Collinear ℝ ({b, c, a} : Set P) := by
        rwa [Set.insert_comm a b, Set.pair_comm a c] at hp
      exact (similar_of_angle_angle hp' hc ha).comm_right.comm_left
    · have hp' : ¬ Collinear ℝ ({c, a, b} : Set P) := by
        rwa [Set.pair_comm b c, Set.insert_comm a c] at hp
      exact (similar_of_angle_angle hp' ha hb).comm_left.comm_right
  let p : Affine.Triangle ℝ P := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr hp⟩
  let q : Affine.Triangle ℝ Q := ⟨![a', b', c'], affineIndependent_iff_not_collinear_set.mpr hq⟩
  obtain ⟨s, hs, hd⟩ := h.symm.exists_pos_dist_eq
  obtain ⟨o, e, he⟩ := (simplex_homothety_iff p q (hdimP.trans hdimQ.symm) hs).mpr hd
  exact ⟨s, hs, o, e, he 0, he 1, he 2⟩

end Triangles
end JointGeometry.GEO03
