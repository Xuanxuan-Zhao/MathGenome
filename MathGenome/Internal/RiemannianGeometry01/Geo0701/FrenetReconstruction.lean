import MathGenome.Internal.RiemannianGeometry01.Geo0701.FrenetEquations
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FrenetEvolution
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FrenetReconstruction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Batteries.Tactic.OpenPrivate

open Set Matrix MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace Geo0701.FrenetReconstruction

open SpaceCurveData
open private hasDerivWithinAt_frenetFrame matrix_derivWithin
  from MathGenome.Internal.RiemannianGeometry01.Geo0701.FrenetEquations

noncomputable section

/-- The fundamental theorem of calculus on an interval, with derivatives
taken within that interval even at its included endpoints. -/
private theorem hasDerivWithinAt_intervalPrimitive {f : ℝ → Vec3} {I : Set ℝ} {a t : ℝ}
    (hI : I.OrdConnected) (hf : ContinuousOn f I) (ha : a ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun x => ∫ s in a..x, f s) (f t) I t := by
  let : Filter.TendstoIxxClass Ioc (Filter.principal I) (Filter.principal I) :=
    Filter.tendstoIxxClass_principal.mpr fun _ hu _ hv => Ioc_subset_Icc_self.trans (hI.out hu hv)
  let : Filter.IsMeasurablyGenerated (Filter.principal I) :=
    hI.measurableSet.principal_isMeasurablyGenerated
  let : intervalIntegral.FTCFilter t (𝓝[I] t) (𝓝[I] t) :=
    { pure_le := pure_le_nhdsWithin ht
      le_nhds := nhdsWithin_le_nhds
      meas_gen := by rw [nhdsWithin]; infer_instance }
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (hI.uIcc_subset ha ht) |>.intervalIntegrable)
    (hf.stronglyMeasurableAtFilter_nhdsWithin hI.measurableSet t) (hf t ht)

private def columnMap (j : Fin 3) : Mat3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => F.col j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem column_dot (F : Mat3) (hF : IsPositiveOrthonormalFrame F) (i j : Fin 3) :
    F.col i ⬝ᵥ F.col j = (1 : Mat3) i j :=
  congrArg (fun M : Mat3 => M i j) hF.1

private theorem length_column (F : Mat3) (hF : IsPositiveOrthonormalFrame F) (j : Fin 3) :
    euclideanLength (F.col j) = 1 := by
  change Real.sqrt (F.col j ⬝ᵥ F.col j) = 1
  rw [column_dot F hF, Matrix.one_apply_eq, Real.sqrt_one]

private theorem first_column_derivative (F : Mat3) (κ τ : ℝ) :
    (F * frenetMatrix κ τ).col 0 = κ • F.col 1 := by
  ext i
  simp [Matrix.col, Matrix.mul_apply, Fin.sum_univ_three,
    Specs.Geo0701.SpaceCurveData.frenetMatrix, mul_comm]

private theorem second_column_derivative (F : Mat3) (κ τ : ℝ) :
    (F * frenetMatrix κ τ).col 1 = (-κ) • F.col 0 + τ • F.col 2 := by
  ext i
  simp [Matrix.col, Matrix.mul_apply, Fin.sum_univ_three,
    Specs.Geo0701.SpaceCurveData.frenetMatrix, mul_comm]

theorem reconstruct : Specs.Geo0701.FrenetReconstruction.Reconstruction := by
  intro I κ τ t₀ p F₀ hI hκ hτ hpos ht₀ h₀
  obtain ⟨F, hFsmooth, hF₀, hF', hForth, _⟩ := FrenetEvolution.evolution hI hκ hτ hpos ht₀ h₀
  let T : ℝ → Vec3 := fun t => (F t).col 0
  let γ : ℝ → Vec3 := fun t => p + ∫ s in t₀..t, T s
  have hTsmooth : SmoothOn I T :=
    (columnMap 0).contDiff.comp_contDiffOn hFsmooth
  have hγ' (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt γ (T t) I t := by
    exact (hasDerivWithinAt_intervalPrimitive hI.1 hTsmooth.continuousOn ht₀ ht).const_add p
  have hu := uniqueDiffOn hI
  have hT : EqOn (tangent I γ) T I :=
    fun t ht => (hγ' t ht).derivWithin (hu t ht)
  have hγsmooth : SmoothOn I γ := by
    apply (contDiffOn_infty_iff_derivWithin hu).mpr
    exact ⟨fun t ht => (hγ' t ht).differentiableWithinAt, hTsmooth.congr hT⟩
  have hT' (t : ℝ) (ht : t ∈ I) :
      derivWithin (tangent I γ) I t = κ t • (F t).col 1 := by
    have hd : HasDerivWithinAt T ((F t * frenetMatrix (κ t) (τ t)).col 0) I t :=
      (columnMap 0).hasFDerivAt.comp_hasDerivWithinAt t (hF' t ht)
    rw [derivWithin_congr hT (hT ht), hd.derivWithin (hu t ht), first_column_derivative]
  have hcurv : EqOn (curvature I γ) κ I := by
    intro t ht
    change euclideanLength (derivWithin (tangent I γ) I t) = κ t
    rw [hT' t ht]
    change Real.sqrt ((κ t • (F t).col 1) ⬝ᵥ (κ t • (F t).col 1)) = κ t
    rw [smul_dotProduct, dotProduct_smul, column_dot _ (hForth t ht), Matrix.one_apply_eq]
    simp [smul_eq_mul, ← sq, Real.sqrt_sq (hpos t ht).le]
  have hN : EqOn (normal I γ) (fun t => (F t).col 1) I := by
    intro t ht
    change (curvature I γ t)⁻¹ • derivWithin (tangent I γ) I t = _
    rw [hcurv ht, hT' t ht, smul_smul, inv_mul_cancel₀ (hpos t ht).ne', one_smul]
  have hB : EqOn (binormal I γ) (fun t => (F t).col 2) I := by
    intro t ht
    change crossProduct (tangent I γ t) (normal I γ t) = _
    rw [hT ht, hN ht]
    exact (FrenetEquations.thirdColumn_eq_crossProduct (hForth t ht)).symm
  have hframe : EqOn (frenetFrame I γ) F I := by
    intro t ht
    change frameOfColumns (tangent I γ t) (normal I γ t) (binormal I γ t) = _
    rw [hT ht, hN ht, hB ht]
    ext i j
    fin_cases j <;> rfl
  refine ⟨γ, hγsmooth, ?_, by simp [γ], (hframe ht₀).trans hF₀, hcurv, ?_⟩
  · intro t ht
    change euclideanLength (tangent I γ t) = 1
    rw [hT ht]
    exact length_column _ (hForth t ht) 0
  · intro t ht
    have hd : HasDerivWithinAt (fun x => (F x).col 1)
        ((F t * frenetMatrix (κ t) (τ t)).col 1) I t :=
      (columnMap 1).hasFDerivAt.comp_hasDerivWithinAt t (hF' t ht)
    change derivWithin (normal I γ) I t ⬝ᵥ binormal I γ t = _
    rw [derivWithin_congr hN (hN ht), hd.derivWithin (hu t ht),
      second_column_derivative, hB ht, add_dotProduct, smul_dotProduct, smul_dotProduct,
      column_dot _ (hForth t ht), column_dot _ (hForth t ht)]
    simp [smul_eq_mul]

private theorem hasDerivWithinAt_frameSystem {I : Set ℝ} {γ : ℝ → Vec3} {κ τ : ℝ → ℝ}
    (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ) (hs : IsUnitSpeedOn I γ)
    (hκ : EqOn (curvature I γ) κ I) (hτ : EqOn (torsion I γ) τ I)
    (hpos : ∀ t ∈ I, 0 < κ t) (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (frenetFrame I γ)
      (frenetFrame I γ t * frenetMatrix (κ t) (τ t)) I t := by
  have hpos' (x : ℝ) (hx : x ∈ I) : 0 < curvature I γ x := hκ hx ▸ hpos x hx
  have hD := hasDerivWithinAt_frenetFrame hI hγ hpos' ht
  have heq := FrenetEquations.frenetFrame_equation hI hγ hs hpos' t ht
  rw [matrix_derivWithin hD (uniqueDiffOn hI t ht), hκ ht, hτ ht] at heq
  exact hD.congr_deriv heq

theorem unique_up_to_direct_motion :
    Specs.Geo0701.FrenetReconstruction.UniquenessUpToDirectMotion := by
  intro I κ τ t₀ γ₁ γ₂ hI hκ hτ hpos ht₀ hγ₁ hs₁ hκ₁ hτ₁ hγ₂ hs₂ hκ₂ hτ₂
  let F₁ := frenetFrame I γ₁
  let F₂ := frenetFrame I γ₂
  let U := F₂ t₀ * (F₁ t₀)ᵀ
  let a := γ₂ t₀ - U *ᵥ γ₁ t₀
  change IsPositiveOrthonormalFrame U ∧ EqOn γ₂ (directMotion U a ∘ γ₁) I
  have h₁ : IsPositiveOrthonormalFrame (F₁ t₀) :=
    FrenetEquations.frenetFrame_positiveOrthonormal hI hγ₁ hs₁
      (fun t ht => by simpa only [← hκ₁ ht] using! hpos t ht) t₀ ht₀
  have h₂ : IsPositiveOrthonormalFrame (F₂ t₀) :=
    FrenetEquations.frenetFrame_positiveOrthonormal hI hγ₂ hs₂
      (fun t ht => by simpa only [← hκ₂ ht] using! hpos t ht) t₀ ht₀
  have h₁right : F₁ t₀ * (F₁ t₀)ᵀ = 1 := mul_eq_one_comm.mp h₁.1
  have hU : IsPositiveOrthonormalFrame U := by
    refine ⟨?_, by simp [U, Matrix.det_mul, Matrix.det_transpose, h₁.2, h₂.2]⟩
    calc
      Uᵀ * U = F₁ t₀ * (((F₂ t₀)ᵀ * F₂ t₀) * (F₁ t₀)ᵀ) := by
        simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [h₂.1, one_mul, h₁right]
  have hU₀ : U * F₁ t₀ = F₂ t₀ := by
    simp only [U, Matrix.mul_assoc, h₁.1, mul_one]
  obtain ⟨F, _, _, _, _, huniq⟩ := FrenetEvolution.evolution hI hκ hτ hpos ht₀ h₂
  have hrot : EqOn (fun t => U * F₁ t) F I := by
    apply huniq _ hU₀
    intro t ht
    simpa only [Matrix.mul_assoc] using!
      (hasDerivWithinAt_frameSystem hI hγ₁ hs₁ hκ₁ hτ₁ hpos t ht).const_mul U
  have htwo : EqOn F₂ F I :=
    huniq F₂ rfl (hasDerivWithinAt_frameSystem hI hγ₂ hs₂ hκ₂ hτ₂ hpos)
  have hvel (t : ℝ) (ht : t ∈ I) : tangent I γ₂ t = U *ᵥ tangent I γ₁ t :=
    congrArg (fun M : Mat3 => M.col 0) ((htwo ht).trans (hrot ht).symm)
  let motion : ℝ → Vec3 := directMotion U a ∘ γ₁
  have hmotion₀ : γ₂ t₀ = motion t₀ := by
    change γ₂ t₀ = U *ᵥ γ₁ t₀ + (γ₂ t₀ - U *ᵥ γ₁ t₀)
    abel
  have hγ₁' (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt γ₁ (tangent I γ₁ t) I t :=
    (hγ₁.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hzero (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => γ₂ s - motion s) 0 I t := by
    have hγ₂' : HasDerivWithinAt γ₂ (tangent I γ₂ t) I t :=
      (hγ₂.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hmotion : HasDerivWithinAt motion (U *ᵥ tangent I γ₁ t) I t :=
      (U.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        (hγ₁' t ht)).add_const a
    change HasDerivWithinAt (γ₂ - motion) 0 I t
    simpa only [hvel t ht, sub_self] using hγ₂'.sub hmotion
  refine ⟨hU, fun t ht => ?_⟩
  have hbound := (convex_iff_ordConnected.mpr hI.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (G := Vec3) (C := 0) hzero (fun _ _ => by simp) ht₀ ht
  change γ₂ t = motion t
  simpa only [zero_mul, norm_le_zero_iff, hmotion₀, sub_self, sub_zero, sub_eq_zero] using hbound

theorem unique_with_initial_data :
    Specs.Geo0701.FrenetReconstruction.UniquenessWithInitialData := by
  intro I κ τ t₀ γ₁ γ₂ hI hκ hτ hpos ht₀ hγ₁ hs₁ hκ₁ hτ₁ hγ₂ hs₂ hκ₂ hτ₂ hp hframe
  obtain ⟨_, hmotion⟩ := unique_up_to_direct_motion hI hκ hτ hpos ht₀
    hγ₁ hs₁ hκ₁ hτ₁ hγ₂ hs₂ hκ₂ hτ₂
  have horth := FrenetEquations.frenetFrame_positiveOrthonormal hI hγ₂ hs₂
    (fun t ht => by simpa only [← hκ₂ ht] using! hpos t ht) t₀ ht₀
  have hU : Specs.Geo0701.SpaceCurveData.frenetFrame I γ₂ t₀ *
      (Specs.Geo0701.SpaceCurveData.frenetFrame I γ₁ t₀)ᵀ = 1 := by
    rw [hframe]
    exact mul_eq_one_comm.mp horth.1
  intro t ht
  simpa [Function.comp_apply, Specs.Geo0701.SpaceCurveData.directMotion, hU, hp] using hmotion ht

end

end Geo0701.FrenetReconstruction
