import MathGenome.Internal.RiemannianGeometry01.Geo0701.SpaceCurveData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FrenetEvolution
import MathGenome.ODEDynamics.Topics.D13Unified.Ch07
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Matrix
open scoped ContDiff Matrix Matrix.Norms.Operator

namespace Geo0701.FrenetEvolution

open SpaceCurveData

noncomputable section

private def transposeMap : Mat3 →L[ℝ] Mat3 :=
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap

private theorem hasDerivWithinAt_transpose {F : ℝ → Mat3} {D : Mat3}
    {I : Set ℝ} {t : ℝ} (h : HasDerivWithinAt F D I t) :
    HasDerivWithinAt (fun s => (F s)ᵀ) Dᵀ I t :=
  transposeMap.hasFDerivAt.comp_hasDerivWithinAt t h

private theorem frenetMatrix_transpose (κ τ : ℝ) :
    (frenetMatrix κ τ)ᵀ = -frenetMatrix κ τ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Specs.Geo0701.SpaceCurveData.frenetMatrix]

private theorem contDiffOn_frenetMatrix {I : Set ℝ} {κ τ : ℝ → ℝ}
    (hκ : ContDiffOn ℝ ∞ κ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    ContDiffOn ℝ ∞ (fun t => frenetMatrix (κ t) (τ t)) I := by
  have hlinear (a b : ℝ) :
      frenetMatrix a b = a • frenetMatrix 1 0 + b • frenetMatrix 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Specs.Geo0701.SpaceCurveData.frenetMatrix]
  exact ((hκ.smul (contDiffOn_const (c := frenetMatrix 1 0))).add
    (hτ.smul (contDiffOn_const (c := frenetMatrix 0 1)))).congr
      (fun t _ => hlinear (κ t) (τ t))

private theorem smooth_of_evolution {I : Set ℝ} {A F : ℝ → Mat3}
    (hI : UniqueDiffOn ℝ I) (hA : ContDiffOn ℝ ∞ A I)
    (hF : ∀ t ∈ I, HasDerivWithinAt F (F t * A t) I t) :
    ContDiffOn ℝ ∞ F I := by
  have hd : DifferentiableOn ℝ F I := fun t ht => (hF t ht).differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hI]
    refine ⟨hd, by simp, ?_⟩
    exact (ih.mul (hA.of_le (by simp))).congr
      (fun t ht => (hF t ht).derivWithin (hI t ht))

private theorem frame_preserved {I : Set ℝ} {A F : ℝ → Mat3} {t₀ : ℝ}
    (hI : IsDifferentiationInterval I) (ht₀ : t₀ ∈ I)
    (hskew : ∀ t, (A t)ᵀ = -A t)
    (hF : ∀ t ∈ I, HasDerivWithinAt F (F t * A t) I t)
    (h₀ : IsPositiveOrthonormalFrame (F t₀)) :
    ∀ t ∈ I, IsPositiveOrthonormalFrame (F t) := by
  have hzero : ∀ t ∈ I, HasDerivWithinAt (fun s => (F s * (F s)ᵀ : Mat3)) (0 : Mat3) I t := by
    intro t ht
    have hprod := (hF t ht).fun_mul (hasDerivWithinAt_transpose (hF t ht))
    simpa only [Matrix.transpose_mul, hskew, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel] using! hprod
  have hright : ∀ t ∈ I, F t * (F t)ᵀ = 1 := by
    intro t ht
    have hbound := (convex_iff_ordConnected.mpr hI.1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (G := Mat3) (C := 0) hzero (fun _ _ => by simp) ht₀ ht
    have heq : F t * (F t)ᵀ = F t₀ * (F t₀)ᵀ := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound
    exact heq.trans (mul_eq_one_comm.mp h₀.1)
  have hdetSq (t : ℝ) (ht : t ∈ I) : (F t).det * (F t).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det (hright t ht)
  have hdetCont : ContinuousOn (fun t => (F t).det) I :=
    (continuous_id.matrix_det).comp_continuousOn
      (fun t ht => (hF t ht).continuousWithinAt)
  intro t ht
  refine ⟨mul_eq_one_comm.mp (hright t ht), ?_⟩
  have hsign : (F t).det = 1 ∨ (F t).det = -1 := by
    have hprod : ((F t).det - 1) * ((F t).det + 1) = 0 := by
      linear_combination hdetSq t ht
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hsign with h | h
  · exact h
  · have hmem : (0 : ℝ) ∈ (fun s => (F s).det) '' I :=
      hI.1.isPreconnected.intermediate_value ht ht₀ hdetCont
        (by rw [Set.mem_Icc, h, h₀.2]; norm_num)
    obtain ⟨s, hs, hsdet⟩ := hmem
    simpa [hsdet] using hdetSq s hs

/-- Solve the right-multiplication Frenet equation by transposing the global
left-multiplication IVP. -/
theorem evolution : Specs.Geo0701.FrenetEvolution.Evolution := by
  intro I κ τ t₀ F₀ hI hκ hτ _ ht₀ h₀
  let J : D13Unified.TimeInterval := ⟨I, ⟨t₀, ht₀⟩, hI.1⟩
  let A : ℝ → Mat3 := fun t => frenetMatrix (κ t) (τ t)
  have hA : ContDiffOn ℝ ∞ A I := contDiffOn_frenetMatrix hκ hτ
  obtain ⟨Y, _, hY₀, hY, _, huni⟩ :=
    D13Unified.Ch07.LinearSystemExistence.matrix_existence ℝ 3 3 J
      (fun t => (A t)ᵀ) t₀ F₀ᵀ ht₀
      (transposeMap.continuous.comp_continuousOn hA.continuousOn)
  let F : ℝ → Mat3 := fun t => (Y t)ᵀ
  have hF₀ : F t₀ = F₀ := by simp [F, hY₀]
  have hF : ∀ t ∈ I, HasDerivWithinAt F (F t * A t) I t := by
    intro t ht
    simpa [F, Matrix.transpose_mul] using hasDerivWithinAt_transpose (hY t ht)
  refine ⟨F, smooth_of_evolution (uniqueDiffOn hI) hA hF, hF₀, hF,
    frame_preserved hI ht₀ (fun t => frenetMatrix_transpose (κ t) (τ t)) hF
      (hF₀ ▸ h₀), ?_⟩
  intro G hG₀ hG t ht
  have hGt : ∀ s ∈ I, HasDerivWithinAt (fun r => (G r)ᵀ) ((A s)ᵀ * (G s)ᵀ) I s := by
    intro s hs
    simpa [A, Matrix.transpose_mul] using hasDerivWithinAt_transpose (hG s hs)
  have heq := huni (fun s => (G s)ᵀ) (fun s hs => (hGt s hs).continuousWithinAt)
    (by rw [hG₀]) hGt ht
  simpa [F] using congrArg Matrix.transpose heq

end

end Geo0701.FrenetEvolution
