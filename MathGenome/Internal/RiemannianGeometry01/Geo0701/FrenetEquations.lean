import MathGenome.Internal.RiemannianGeometry01.Geo0701.SpaceCurveData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FrenetEquations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The positive Frenet frame and its differential equations. -/

namespace Geo0701.FrenetEquations

open SpaceCurveData Matrix
open scoped ContDiff Matrix

variable {I : Set ℝ} {γ : ℝ → Vec3} {t : ℝ}

private theorem smooth_tangent (hI : IsDifferentiationInterval I)
    (hγ : SmoothOn I γ) : SmoothOn I (tangent I γ) :=
  (contDiffOn_infty_iff_derivWithin (uniqueDiffOn hI)).mp hγ |>.2

private theorem smooth_dot {u v : ℝ → Vec3}
    (hu : SmoothOn I u) (hv : SmoothOn I v) :
    ContDiffOn ℝ ∞ (fun x => u x ⬝ᵥ v x) I := by
  unfold dotProduct
  exact ContDiffOn.sum fun i _ => (contDiffOn_pi.mp hu i).mul (contDiffOn_pi.mp hv i)

private theorem smooth_cross {u v : ℝ → Vec3}
    (hu : SmoothOn I u) (hv : SmoothOn I v) :
    SmoothOn I (fun x => u x ⨯₃ v x) := by
  have h (a b c d : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => u x a * v x b - u x c * v x d) I :=
    ((contDiffOn_pi.mp hu a).mul (contDiffOn_pi.mp hv b)).sub
      ((contDiffOn_pi.mp hu c).mul (contDiffOn_pi.mp hv d))
  change ContDiffOn ℝ ∞ (fun x => u x ⨯₃ v x) I
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact h 1 2 2 1
  · exact h 2 0 0 2
  · exact h 0 1 1 0

theorem frenetData_smooth (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ)
    (hκ : ∀ t ∈ I, 0 < curvature I γ t) :
    ContDiffOn ℝ ∞ (curvature I γ) I ∧ SmoothOn I (normal I γ) ∧
      SmoothOn I (binormal I γ) ∧ ContDiffOn ℝ ∞ (torsion I γ) I := by
  have hT := smooth_tangent hI hγ
  have hD := smooth_tangent hI hT
  have hq := smooth_dot hD hD
  have hk : ContDiffOn ℝ ∞ (curvature I γ) I := by
    apply hq.sqrt
    intro x hx hzero
    have hh := hκ x hx
    change 0 < Real.sqrt (tangent I (tangent I γ) x ⬝ᵥ tangent I (tangent I γ) x) at hh
    rw [hzero, Real.sqrt_zero] at hh
    exact (lt_irrefl 0) hh
  have hN : SmoothOn I (normal I γ) :=
    (hk.inv fun x hx => (hκ x hx).ne').smul hD
  have hB : SmoothOn I (binormal I γ) := smooth_cross hT hN
  exact ⟨hk, hN, hB, smooth_dot (smooth_tangent hI hN) hB⟩

private theorem hasDerivWithinAt_dot {u v : ℝ → Vec3} {u' v' : Vec3}
    (hu : HasDerivWithinAt u u' I t) (hv : HasDerivWithinAt v v' I t) :
    HasDerivWithinAt (fun x => u x ⬝ᵥ v x) (u' ⬝ᵥ v t + u t ⬝ᵥ v') I t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact (hasDerivWithinAt_pi.mp hu i).mul (hasDerivWithinAt_pi.mp hv i)

private theorem dot_derivative_add_eq_zero {u v : ℝ → Vec3} {u' v' : Vec3} {c : ℝ}
    (ht : t ∈ I) (hd : UniqueDiffWithinAt ℝ I t)
    (hu : HasDerivWithinAt u u' I t) (hv : HasDerivWithinAt v v' I t)
    (hc : ∀ x ∈ I, u x ⬝ᵥ v x = c) :
    u' ⬝ᵥ v t + u t ⬝ᵥ v' = 0 := by
  exact ((hasDerivWithinAt_dot hu hv).derivWithin hd).symm.trans
    (((hasDerivWithinAt_const t I c).congr_of_mem hc ht).derivWithin hd)

private theorem length_sq (v : Vec3) : euclideanLength v ^ 2 = v ⬝ᵥ v := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem tangent_dot_self (hs : IsUnitSpeedOn I γ) (ht : t ∈ I) :
    tangent I γ t ⬝ᵥ tangent I γ t = 1 := by
  have h := length_sq (tangent I γ t)
  have hs_t : euclideanLength (tangent I γ t) = 1 := hs t ht
  rw [hs_t, one_pow] at h
  exact h.symm

private theorem normalized_tangent_derivative (hk : 0 < curvature I γ t) :
    derivWithin (tangent I γ) I t = curvature I γ t • normal I γ t := by
  change _ = curvature I γ t • ((curvature I γ t)⁻¹ • derivWithin (tangent I γ) I t)
  rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]

private theorem smooth_hasDerivWithinAt {v : ℝ → Vec3} (hv : SmoothOn I v) (ht : t ∈ I) :
    HasDerivWithinAt v (derivWithin v I t) I t :=
  (((hv : ContDiffOn ℝ ∞ v I).differentiableOn (by simp)) t ht).hasDerivWithinAt

private theorem tangent_dot_normal (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ)
    (hs : IsUnitSpeedOn I γ) (ht : t ∈ I) :
    tangent I γ t ⬝ᵥ normal I γ t = 0 := by
  have hT := smooth_hasDerivWithinAt (smooth_tangent hI hγ) ht
  have h := dot_derivative_add_eq_zero ht (uniqueDiffOn hI t ht) hT hT
    (fun x hx => tangent_dot_self hs hx)
  rw [dotProduct_comm (derivWithin (tangent I γ) I t) (tangent I γ t)] at h
  change tangent I γ t ⬝ᵥ ((curvature I γ t)⁻¹ • derivWithin (tangent I γ) I t) = 0
  rw [dotProduct_smul, show tangent I γ t ⬝ᵥ derivWithin (tangent I γ) I t = 0 by linarith,
    smul_zero]

private theorem normal_dot_self (hk : 0 < curvature I γ t) :
    normal I γ t ⬝ᵥ normal I γ t = 1 := by
  change ((curvature I γ t)⁻¹ • derivWithin (tangent I γ) I t) ⬝ᵥ
     ((curvature I γ t)⁻¹ • derivWithin (tangent I γ) I t) = 1
  rw [smul_dotProduct, dotProduct_smul, ← length_sq]
  change (curvature I γ t)⁻¹ * ((curvature I γ t)⁻¹ * curvature I γ t ^ 2) = 1
  field_simp

private theorem gram_entry (F G : Mat3) (i j : Fin 3) :
    (Fᵀ * G) i j = (fun k => F k i) ⬝ᵥ (fun k => G k j) := rfl

private theorem frame_column_zero (T N B : Vec3) : (fun i => frameOfColumns T N B i 0) = T := rfl
private theorem frame_column_one (T N B : Vec3) : (fun i => frameOfColumns T N B i 1) = N := rfl
private theorem frame_column_two (T N B : Vec3) : (fun i => frameOfColumns T N B i 2) = B := rfl

private theorem frameOfColumns_positive {T N : Vec3}
    (hT : T ⬝ᵥ T = 1) (hN : N ⬝ᵥ N = 1) (hTN : T ⬝ᵥ N = 0) :
    IsPositiveOrthonormalFrame (frameOfColumns T N (T ⨯₃ N)) := by
  have hNT : N ⬝ᵥ T = 0 := (dotProduct_comm _ _).trans hTN
  have hB : (T ⨯₃ N) ⬝ᵥ (T ⨯₃ N) = 1 := by
    rw [cross_dot_cross, hT, hN, hTN, hNT]
    norm_num
  have hBT : (T ⨯₃ N) ⬝ᵥ T = 0 := (dotProduct_comm _ _).trans (dot_self_cross T N)
  have hBN : (T ⨯₃ N) ⬝ᵥ N = 0 := (dotProduct_comm _ _).trans (dot_cross_self T N)
  constructor
  · ext i j
    rw [gram_entry]
    fin_cases i <;> fin_cases j <;>
      simp [frame_column_zero, frame_column_one, frame_column_two, one_apply,
        hT, hN, hTN, hNT, hB, hBT, hBN]
  · change (Matrix.of ![T, N, T ⨯₃ N])ᵀ.det = 1
    rw [det_transpose]
    change Matrix.det ![T, N, T ⨯₃ N] = 1
    rw [← triple_product_eq_det, triple_product_permutation T N (T ⨯₃ N),
      triple_product_permutation N (T ⨯₃ N) T]
    exact hB

theorem frenetFrame_positiveOrthonormal (hI : IsDifferentiationInterval I)
    (hγ : SmoothOn I γ) (hs : IsUnitSpeedOn I γ) (hκ : ∀ t ∈ I, 0 < curvature I γ t)
    (t : ℝ) (ht : t ∈ I) : IsPositiveOrthonormalFrame (frenetFrame I γ t) :=
  frameOfColumns_positive (tangent_dot_self hs ht) (normal_dot_self (hκ t ht))
    (tangent_dot_normal hI hγ hs ht)

/-- In a positively oriented orthonormal frame the third column is fixed
by the first two. -/
theorem thirdColumn_eq_crossProduct {F : Mat3} (hF : IsPositiveOrthonormalFrame F) :
    (fun i => F i 2) = (fun i => F i 0) ⨯₃ (fun i => F i 1) := by
  let T : Vec3 := fun i => F i 0
  let N : Vec3 := fun i => F i 1
  let B : Vec3 := fun i => F i 2
  have hcols : frameOfColumns T N B = F := by
    ext i j
    fin_cases j <;> rfl
  have htriple : B ⬝ᵥ (T ⨯₃ N) = 1 := by
    have hd := hF.2
    rw [← hcols] at hd
    change (Matrix.of ![T, N, B])ᵀ.det = 1 at hd
    rw [det_transpose] at hd
    change Matrix.det ![T, N, B] = 1 at hd
    rw [← triple_product_eq_det, triple_product_permutation T N B,
      triple_product_permutation N B T] at hd
    exact hd
  change B = T ⨯₃ N
  have hmul : Fᵀ *ᵥ B = Fᵀ *ᵥ (T ⨯₃ N) := by
    ext i
    have he := congrArg (fun M : Mat3 => M i 2) hF.1
    rw [gram_entry] at he
    change (fun k => F k i) ⬝ᵥ B = (1 : Mat3) i 2 at he
    change (fun k => F k i) ⬝ᵥ B = (fun k => F k i) ⬝ᵥ (T ⨯₃ N)
    rw [he]
    fin_cases i
    · exact (dot_self_cross T N).symm
    · exact (dot_cross_self T N).symm
    · exact htriple.symm
  have hleft : F * Fᵀ = 1 := mul_eq_one_comm.mp hF.1
  simpa only [mulVec_mulVec, hleft, one_mulVec] using congrArg (fun v => F *ᵥ v) hmul

private theorem hasDerivWithinAt_frame {U V W : ℝ → Vec3} {U' V' W' : Vec3}
    (hU : HasDerivWithinAt U U' I t) (hV : HasDerivWithinAt V V' I t)
    (hW : HasDerivWithinAt W W' I t) :
    HasDerivWithinAt (fun x => frameOfColumns (U x) (V x) (W x))
      (frameOfColumns U' V' W') I t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · exact hasDerivWithinAt_pi.mp hU i
  · exact hasDerivWithinAt_pi.mp hV i
  · exact hasDerivWithinAt_pi.mp hW i

private theorem matrix_derivWithin {F : ℝ → Mat3} {D : Mat3}
    (hD : HasDerivWithinAt F D I t) (ht : UniqueDiffWithinAt ℝ I t) :
    derivWithin F I t = D := by
  simp only [derivWithin, hD.hasFDerivWithinAt.fderivWithin ht,
    ContinuousLinearMap.toSpanSingleton_apply_one]

private theorem hasDerivWithinAt_frenetFrame (hI : IsDifferentiationInterval I)
    (hγ : SmoothOn I γ) (hκ : ∀ x ∈ I, 0 < curvature I γ x) (ht : t ∈ I) :
    HasDerivWithinAt (frenetFrame I γ)
      (frameOfColumns (derivWithin (tangent I γ) I t) (derivWithin (normal I γ) I t)
        (derivWithin (binormal I γ) I t)) I t := by
  obtain ⟨_, hN, hB, _⟩ := frenetData_smooth hI hγ hκ
  exact hasDerivWithinAt_frame (smooth_hasDerivWithinAt (smooth_tangent hI hγ) ht)
    (smooth_hasDerivWithinAt hN ht) (smooth_hasDerivWithinAt hB ht)

private theorem skew_of_frame_derivative {F : ℝ → Mat3} {D : Mat3}
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) (hD : HasDerivWithinAt F D I t)
    (hF : ∀ x ∈ I, (F x)ᵀ * F x = 1) (i j : Fin 3) :
    ((F t)ᵀ * D) i j = -((F t)ᵀ * D) j i := by
  have hcol (k : Fin 3) : HasDerivWithinAt (fun x a => F x a k) (fun a => D a k) I t :=
    hasDerivWithinAt_pi.mpr fun a => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hD a) k
  have h := dot_derivative_add_eq_zero ht hu (hcol i) (hcol j) (c := (1 : Mat3) i j) fun x hx =>
    (gram_entry (F x) (F x) i j).symm.trans (congrArg (fun M : Mat3 => M i j) (hF x hx))
  rw [dotProduct_comm (fun a => D a i), ← gram_entry (F t) D j i, ← gram_entry (F t) D i j] at h
  linarith

/-- The coefficient matrix in the moving frame is skew-symmetric.
Its first column comes from the normalization of the normal, and the
entry in the third row and second column is the torsion. -/
theorem frenetFrame_equation (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ)
    (hs : IsUnitSpeedOn I γ) (hκ : ∀ t ∈ I, 0 < curvature I γ t) (t : ℝ) (ht : t ∈ I) :
    derivWithin (frenetFrame I γ) I t =
      frenetFrame I γ t * frenetMatrix (curvature I γ t) (torsion I γ t) := by
  let F := frenetFrame I γ
  let D := frameOfColumns (derivWithin (tangent I γ) I t) (derivWithin (normal I γ) I t)
    (derivWithin (binormal I γ) I t)
  let A := (F t)ᵀ * D
  let κ := curvature I γ t
  let τ := torsion I γ t
  have hF x hx := (frenetFrame_positiveOrthonormal hI hγ hs hκ x hx).1
  have hD : HasDerivWithinAt F D I t := hasDerivWithinAt_frenetFrame hI hγ hκ ht
  have hu := uniqueDiffOn hI t ht
  have hskew : ∀ i j, A i j = -A j i := skew_of_frame_derivative ht hu hD hF
  have hdiag (i : Fin 3) : A i i = 0 := by linarith [hskew i i]
  have hfirst (i : Fin 3) : A i 0 = κ * (1 : Mat3) i 1 := by
    change ((F t)ᵀ * D) i 0 = _
    rw [gram_entry]
    change (fun a => F t a i) ⬝ᵥ derivWithin (tangent I γ) I t = _
    rw [normalized_tangent_derivative (hκ t ht), dotProduct_smul]
    change κ * ((fun a => F t a i) ⬝ᵥ (fun a => F t a 1)) = _
    rw [← gram_entry, hF t ht]
  have h10 : A 1 0 = κ := by simpa using hfirst 1
  have h20 : A 2 0 = 0 := by simpa [one_apply] using hfirst 2
  have h21 : A 2 1 = τ := by
    change binormal I γ t ⬝ᵥ derivWithin (normal I γ) I t =
      derivWithin (normal I γ) I t ⬝ᵥ binormal I γ t
    exact dotProduct_comm _ _
  have hA : A = frenetMatrix κ τ := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact (hskew 0 1).trans (congrArg Neg.neg h10)
    · change A 0 2 = 0
      rw [hskew 0 2, h20, neg_zero]
    · exact h10
    · exact hdiag 1
    · exact (hskew 1 2).trans (congrArg Neg.neg h21)
    · exact h20
    · exact h21
    · exact hdiag 2
  have hleft : F t * (F t)ᵀ = 1 := mul_eq_one_comm.mp (hF t ht)
  change derivWithin F I t = F t * frenetMatrix κ τ
  have hderiv : derivWithin F I t = D := matrix_derivWithin hD hu
  rw [hderiv, ← hA]
  change D = F t * ((F t)ᵀ * D)
  rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

private theorem frameOfColumns_mul_frenetMatrix (T N B : Vec3) (κ τ : ℝ) :
    frameOfColumns T N B * frenetMatrix κ τ =
      frameOfColumns (κ • N) ((-κ) • T + τ • B) ((-τ) • N) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j
  · change T i * 0 + N i * κ + B i * 0 = κ * N i
    ring
  · change T i * (-κ) + N i * 0 + B i * τ = (-κ) * T i + τ * B i
    ring
  · change T i * 0 + N i * (-τ) + B i * 0 = (-τ) * N i
    ring

theorem frenetEquationsOn (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ)
    (hs : IsUnitSpeedOn I γ) (hκ : ∀ t ∈ I, 0 < curvature I γ t) (t : ℝ) (ht : t ∈ I) :
    derivWithin (tangent I γ) I t = curvature I γ t • normal I γ t ∧
    derivWithin (normal I γ) I t =
      (-curvature I γ t) • tangent I γ t + torsion I γ t • binormal I γ t ∧
    derivWithin (binormal I γ) I t = (-torsion I γ t) • normal I γ t := by
  have he := frenetFrame_equation hI hγ hs hκ t ht
  have hderiv : derivWithin (frenetFrame I γ) I t =
      frameOfColumns (derivWithin (tangent I γ) I t) (derivWithin (normal I γ) I t)
        (derivWithin (binormal I γ) I t) :=
    matrix_derivWithin (hasDerivWithinAt_frenetFrame hI hγ hκ ht) (uniqueDiffOn hI t ht)
  rw [hderiv] at he
  change _ = frameOfColumns _ _ _ * _ at he
  rw [frameOfColumns_mul_frenetMatrix] at he
  exact ⟨congrArg (fun M : Mat3 => fun i => M i 0) he,
    congrArg (fun M : Mat3 => fun i => M i 1) he,
    congrArg (fun M : Mat3 => fun i => M i 2) he⟩

end Geo0701.FrenetEquations
