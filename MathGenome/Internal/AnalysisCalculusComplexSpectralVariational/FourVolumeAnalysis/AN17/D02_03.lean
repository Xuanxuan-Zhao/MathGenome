import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ProjectedIteration
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D02_03
import Mathlib.Analysis.Normed.Module.Normalize

universe u
namespace FourVolumeAnalysis.AN17

theorem projectionIterationErrors : Specs.FourVolumeAnalysis.AN17.projectionIterationErrors.{u} := by
  refine ⟨projectedIteration, ?_⟩
  intro H _ _ _ _ T x w j
  rw [Subsingleton.elim (T^[j] x) w, sub_self, norm_zero]

theorem solutionStability : Specs.FourVolumeAnalysis.AN17.solutionStability.{u} := by
  intro H _ _ _ K _ _ _ a c M α N β ha hα hco hc _ _ f g w z hw hz hvi hj D
  let S := {t : ℝ | ∃ x y : H, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ t = |a x y - c x y|}
  have unitBound (b : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (L : ℝ)
      (hb : ∀ x y, |b x y| ≤ L * ‖x‖ * ‖y‖)
      (x y : H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |b x y| ≤ |L| := by
    calc
      _ ≤ L * ‖x‖ * ‖y‖ := hb x y
      _ ≤ |L| * ‖x‖ * ‖y‖ := by gcongr; exact le_abs_self _
      _ ≤ |L| * 1 * 1 := by gcongr
      _ = _ := by ring
  have hS : BddAbove S := by
    refine ⟨|M| + |N|, ?_⟩
    rintro t ⟨x,y,hx,hy,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (unitBound a M ha x y hx hy)
      (unitBound c N hc x y hx hy))
  have hD : 0 ≤ D := by
    apply le_csSup hS
    exact ⟨0,0,by simp,by simp,by simp⟩
  have hn (x : H) : ‖NormedSpace.normalize x‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    exact (NormedSpace.norm_normalize hx).le
  have diff (x y : H) : c x y - a x y ≤ D * ‖x‖ * ‖y‖ := by
    let X := NormedSpace.normalize x
    let Y := NormedSpace.normalize y
    have h : |a X Y - c X Y| ≤ D :=
      le_csSup hS ⟨X,Y,hn x,hn y,rfl⟩
    rw [abs_sub_comm] at h
    calc
      _ = c (‖x‖ • X) (‖y‖ • Y) - a (‖x‖ • X) (‖y‖ • Y) := by simp [X,Y]
      _ = (c X Y - a X Y) * ‖x‖ * ‖y‖ := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      _ ≤ _ := by gcongr; exact (le_abs_self _).trans h
  have est : ‖w - z‖ ≤ α⁻¹ * (‖f - g‖ + D * ‖z‖) := by
    rw [le_inv_mul_iff₀ hα]
    by_cases he : w - z = 0
    · rw [he, norm_zero, mul_zero]
      exact add_nonneg (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
    have h₁ := hvi z hz
    rw [← neg_sub w z, map_neg, map_neg, neg_le_neg_iff] at h₁
    have h₂ := hj w hw
    have hf := (f - g).le_opNorm (w - z)
    rw [Real.norm_eq_abs, sub_apply] at hf
    have h₃ := (le_abs_self _).trans hf
    have h₄ := hco (w - z)
    rw [map_sub a, LinearMap.sub_apply] at h₄
    linarith only [h₁, h₂, h₃, h₄, diff z (w - z)]
  refine ⟨est, ?_⟩
  intro hac
  have hd : D = 0 := by
    refine le_antisymm (csSup_le (s := S) ⟨0,0,0,by simp,by simp,by simp⟩ ?_) hD
    rintro t ⟨x,y,_,_,rfl⟩
    simp [hac]
  simpa only [hd, zero_mul, add_zero] using est

end FourVolumeAnalysis.AN17
