import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFlatBridge
import Mathlib.Tactic.Module

/-! Equivalence of numerical CAT(0) comparison and comparison in the Euclidean plane. -/

set_option autoImplicit false

open unitInterval
open scoped ENNReal
open LinearAlgebraicGroups.Geometry (CAT0 EuclideanPlane IsComparisonTriangle
  exists_comparisonTriangle)

namespace Geo05.KFlatBridge

universe u

variable {X : Type u} [MetricSpace X]

/-- Polarization expresses the squared distance using only the three vertex distances. -/
private theorem hinge_norm_sq (p q r : EuclideanPlane) (u v : ℝ) :
    ‖u • (p - q) - v • (r - q)‖ ^ 2 =
      (u ^ 2 - u * v) * dist p q ^ 2 + (v ^ 2 - u * v) * dist r q ^ 2 +
        u * v * dist p r ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right]
  simp only [dist_eq_norm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem hinge_norm (p q r : EuclideanPlane) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    KModels.sidePointDistance 0 (dist p q) (dist q r) (dist p r) u v =
      ‖u • (p - q) - v • (r - q)‖ := by
  rw [dist_comm q r]
  unfold KModels.sidePointDistance Specs.Geo05.KModels.sidePointDistanceValue
  by_cases hp : dist p q = 0
  · rw [ite_eq_left hp]
    have h : p - q = 0 := sub_eq_zero.mpr (dist_eq_zero.mp hp)
    simp [h, norm_smul, abs_of_nonneg hv, dist_eq_norm]
  rw [ite_eq_right hp]
  by_cases hr : dist r q = 0
  · rw [ite_eq_left hr]
    have h : r - q = 0 := sub_eq_zero.mpr (dist_eq_zero.mp hr)
    simp [h, norm_smul, abs_of_nonneg hu, dist_eq_norm]
  rw [ite_eq_right hr, ite_eq_left rfl, ← hinge_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private abbrev affinePoint (w : Fin 3 → EuclideanPlane) (i : Fin 3) (s : I) :
    EuclideanPlane := (1 - (s : ℝ)) • w i + (s : ℝ) • w (i + 1)

private theorem modelSideDistance_next_eq_dist {v : Fin 3 → X} {w : Fin 3 → EuclideanPlane}
    (hw : IsComparisonTriangle v w) (i : Fin 3) (s t : I) :
    modelSideDistance 0 v i (i + 1) s t =
      dist (affinePoint w i s) (affinePoint w (i + 1) t) := by
  rw [modelSideDistance_next, ← hw (i + 1) i, ← hw (i + 1) (i + 1 + 1),
    ← hw i (i + 1 + 1), dist_comm (w (i + 1)) (w i),
    hinge_norm _ _ _ _ _ (sub_nonneg.mpr s.property.2) t.property.1, dist_eq_norm]
  congr 1
  dsimp only [affinePoint]
  module

private theorem modelSideDistance_eq_dist {v : Fin 3 → X} {w : Fin 3 → EuclideanPlane}
    (hw : IsComparisonTriangle v w) (i j : Fin 3) (s t : I) :
    modelSideDistance 0 v i j s t = dist (affinePoint w i s) (affinePoint w j t) := by
  have h : i = j ∨ i + 1 = j ∨ j + 1 = i :=
    (by decide : ∀ (i j : Fin 3), i = j ∨ i + 1 = j ∨ j + 1 = i) i j
  rcases h with h | h | h
  · subst j
    have hdiff : affinePoint w i s - affinePoint w i t =
        ((s : ℝ) - (t : ℝ)) • (w (i + 1) - w i) := by
      dsimp only [affinePoint]
      module
    simp only [modelSideDistance, ComparisonSpec.modelSideDistance, ite_true,
      Specs.Geo05.KModels.sameSideDistanceValue]
    rw [dist_eq_norm (affinePoint w i s), hdiff, norm_smul, Real.norm_eq_abs,
      ← dist_eq_norm (w (i + 1)) (w i), hw, dist_comm (v (i + 1)) (v i)]
  · subst j
    exact modelSideDistance_next_eq_dist hw i s t
  · subst i
    rw [modelSideDistance_comm, dist_comm (affinePoint w (j + 1) s)]
    exact modelSideDistance_next_eq_dist hw j t s

/-- A triangle satisfies the flat upper comparison exactly when it satisfies the
side-point inequalities for every planar comparison triangle. -/
theorem upperComparison_zero_iff (T : GeodesicTriangle X) :
    UpperComparison 0 T ↔
      ∀ (w : Fin 3 → EuclideanPlane), IsComparisonTriangle T.v w →
        ∀ (i j : Fin 3) (s t : I),
          dist ((T.side i).val s) ((T.side j).val t) ≤
            dist ((1 - (s : ℝ)) • w i + (s : ℝ) • w (i + 1))
                 ((1 - (t : ℝ)) • w j + (t : ℝ) • w (j + 1)) := by
  constructor
  · intro h w hw i j s t
    rw [← modelSideDistance_eq_dist hw i j s t]
    exact h i j s t
  · intro h i j s t
    obtain ⟨w, hw⟩ := exists_comparisonTriangle T.v
    change _ ≤ modelSideDistance 0 T.v i j s t
    rw [modelSideDistance_eq_dist hw]
    exact h w hw i j s t

/-- MathGenome's CAT(0) condition adds nonemptiness to the numerical CAT condition at zero. -/
theorem cat0_iff (X : Type u) [MetricSpace X] : CAT0 X ↔ Nonempty X ∧ CAT 0 X := by
  have hD : Specs.Geo05.KModels.DValue 0 = ⊤ := ite_eq_right (lt_irrefl (0 : ℝ))
  have hdist (x y : X) : ENNReal.ofReal (dist x y) < Specs.Geo05.KModels.DValue 0 := by
    simp [hD]
  have hperim (T : GeodesicTriangle X) :
      ENNReal.ofReal T.perimeter < 2 * Specs.Geo05.KModels.DValue 0 := by
    simp [hD]
  constructor
  · rintro ⟨⟨hne, hseg⟩, htri⟩
    refine ⟨hne, (fun x y _ => hseg x y), ?_⟩
    intro T _
    exact (upperComparison_zero_iff T).mpr (htri T.v T.side)
  · rintro ⟨hne, hseg, htri⟩
    refine ⟨⟨hne, fun x y => hseg x y (hdist x y)⟩, ?_⟩
    intro v side
    let T : GeodesicTriangle X := ⟨v, side⟩
    exact (upperComparison_zero_iff T).mp (htri T (hperim T))

end Geo05.KFlatBridge
