import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPeriodic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodicSmooth
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open scoped BigOperators NNReal
open Set

namespace Geo05

private theorem periodicFDeriv_apply_eq_sum (φ : T → ℝ) (x v : E) :
    fderiv ℝ (φ ∘ proj) x v = ∑ i, periodicPartial φ i (proj x) * v i := by
  calc
    fderiv ℝ (φ ∘ proj) x v =
        fderiv ℝ (φ ∘ proj) x (∑ i : Fin 2, Pi.single i (v i)) :=
      congrArg (fderiv ℝ (φ ∘ proj) x) (LinearMap.sum_single_apply (fun _ : Fin 2 => ℝ) v).symm
    _ = ∑ i : Fin 2, fderiv ℝ (φ ∘ proj) x (Pi.single i (v i)) := map_sum _ _ _
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [periodicPartial_proj]
  rw [show Pi.single i (v i) = v i • (Pi.single i 1 : E) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]]
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The two descended coordinate partials give the differential at any lift. -/
theorem periodicFDeriv_apply (φ : T → ℝ) (_hφ : IsSmoothPeriodic φ) (x v : E) :
    fderiv ℝ (φ ∘ proj) x v = ∑ i, periodicPartial φ i (proj x) * v i :=
  periodicFDeriv_apply_eq_sum φ x v

/-- The full derivative is constant on each lattice fiber of the projection. -/
theorem periodicFDeriv_eq_of_proj_eq (φ : T → ℝ) (x y : E) (hxy : proj x = proj y) :
    fderiv ℝ (φ ∘ proj) x = fderiv ℝ (φ ∘ proj) y := by
  ext v
  rw [periodicFDeriv_apply_eq_sum, periodicFDeriv_apply_eq_sum, hxy]

/-- The descended derivative is continuous by the quotient topology. -/
theorem continuous_periodicFDeriv (φ : T → ℝ) (hφ : IsSmoothPeriodic φ) :
    Continuous (fun p : T => fderiv ℝ (φ ∘ proj) (torusRepresentative p)) := by
  apply proj_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr
  have hcomp :
      (fun p : T => fderiv ℝ (φ ∘ proj) (torusRepresentative p)) ∘ proj =
        fderiv ℝ (φ ∘ proj) := by
    funext x
    exact periodicFDeriv_eq_of_proj_eq φ _ _ (proj_torusRepresentative (proj x))
  rw [hcomp]
  exact hφ.continuous_fderiv (by simp)

theorem bounded_periodicFDeriv (φ : T → ℝ) (hφ : IsSmoothPeriodic φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ (φ ∘ proj) x‖ ≤ C := by
  let g : T → ℝ := fun p => ‖fderiv ℝ (φ ∘ proj) (torusRepresentative p)‖
  have hg : Continuous g := (continuous_periodicFDeriv φ hφ).norm
  obtain ⟨C, hC⟩ := (isCompact_range hg).bddAbove
  refine ⟨C, (norm_nonneg _).trans (hC (mem_range_self (0 : T))), fun x => ?_⟩
  rw [periodicFDeriv_eq_of_proj_eq φ x (torusRepresentative (proj x))
    (proj_torusRepresentative (proj x)).symm]
  exact hC (mem_range_self (proj x))

theorem continuous_periodicPartial (φ : T → ℝ) (hφ : IsSmoothPeriodic φ) (i : Fin 2) :
    Continuous (periodicPartial φ i) :=
  (continuous_periodicFDeriv φ hφ).clm_apply continuous_const

theorem bounded_periodicPartial (φ : T → ℝ) (hφ : IsSmoothPeriodic φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 2) (p : T), |periodicPartial φ i p| ≤ C := by
  obtain ⟨C, hC, hderiv⟩ := bounded_periodicFDeriv φ hφ
  refine ⟨C, hC, fun i p => ?_⟩
  change ‖fderiv ℝ (φ ∘ proj) (torusRepresentative p) (Pi.single i 1)‖ ≤ C
  calc
    _ ≤ ‖fderiv ℝ (φ ∘ proj) (torusRepresentative p)‖ * ‖(Pi.single i 1 : E)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (φ ∘ proj) (torusRepresentative p)‖ := by
      rw [Pi.norm_single, norm_one, mul_one]
    _ ≤ C := hderiv _

/-- Apply the mean value inequality to a pair of lifts realizing the quotient distance. -/
theorem smoothPeriodic_flatDist_bound (F : PlaneNorm) (φ : T → ℝ) (hφ : IsSmoothPeriodic φ) :
    ∃ C : ℝ≥0, ∀ p q : Flat F,
      dist (φ p.toTorus) (φ q.toTorus) ≤ (C : ℝ) * flatDist F p q := by
  obtain ⟨B, hB, hderiv⟩ := bounded_periodicFDeriv φ hφ
  obtain ⟨c, _, hc, _, hnorm⟩ := planeNorm_comparison_max F
  refine ⟨⟨B / c, div_nonneg hB hc.le⟩, fun p q => ?_⟩
  let x := torusRepresentative q.toTorus
  have hx : torusEquiv F (proj x) = q :=
    MTorusSpec.Flat.ext (proj_torusRepresentative q.toTorus)
  obtain ⟨y, hy, hd⟩ := exists_flatLift F x p
  rw [hx] at hd
  have hy' : proj y = p.toTorus := congrArg MTorusSpec.Flat.toTorus hy
  have hx' : proj x = q.toTorus := proj_torusRepresentative q.toTorus
  have hmean : ‖(φ ∘ proj) y - (φ ∘ proj) x‖ ≤ B * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ.differentiable (by simp) z) (fun z _ => hderiv z)
      (convex_univ : Convex ℝ (Set.univ : Set E)) (mem_univ x) (mem_univ y)
  rw [← hy', ← hx', dist_eq_norm]
  calc
    _ ≤ B * ‖y - x‖ := hmean
    _ = (B / c) * (c * ‖y - x‖) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ (B / c) * flatDist F p q :=
      mul_le_mul_of_nonneg_left ((hnorm (y - x)).1.trans_eq hd) (div_nonneg hB hc.le)

theorem smoothPeriodic_lipschitz (F : PlaneNorm) (φ : T → ℝ) (hφ : IsSmoothPeriodic φ) :
    ∃ C : ℝ≥0, LipschitzWith C (fun p : Flat F => φ p.toTorus) := by
  obtain ⟨C, hC⟩ := smoothPeriodic_flatDist_bound F φ hφ
  exact ⟨C, LipschitzWith.of_dist_le_mul hC⟩

end Geo05
