import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
import Mathlib.Topology.Algebra.MvPolynomial
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpectralProjector
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
/-!
# Local spectral projectors

The graph chart comes from the full-column-rank frame `[I; T]`.
For the ambient commuting graph, the vertical derivative is detected by
its four corners relative to the spectral projector and its complement.
The diagonal corners come from idempotence, the lower corner from
commutation, and the upper corner from symmetry. This gives a square
system of polynomial equations after denominators are cleared.
-/

open Matrix Set
open scoped Matrix.Norms.Elementwise

namespace JointGeometry.SpectralProjector

open Specs.JointGeometry.SpectralProjector

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

@[simp] private theorem graphFrame_inl {k l : ℕ} (T : Rect k l) (i j : Fin k) :
    graphFrame T (Sum.inl i) j = (1 : Mat k) i j := rfl

@[simp] private theorem graphFrame_inr {k l : ℕ} (T : Rect k l) (i : Fin l) (j : Fin k) :
    graphFrame T (Sum.inr i) j = T i j := rfl

private theorem graphFrame_injective {k l : ℕ} (T : Rect k l) :
    Function.Injective (graphFrame T).mulVec := by
  intro v w h
  funext i
  have hi := congrFun h (Sum.inl i)
  change ((1 : Mat k) *ᵥ v) i = ((1 : Mat k) *ᵥ w) i at hi
  simpa only [one_mulVec] using hi

private theorem gram_det_unit {k l : ℕ} (T : Rect k l) :
    IsUnit ( (graphFrame T)ᵀ * graphFrame T).det := by
  let E := graphFrame T
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Eᵀ * E).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change (Eᵀ * E) *ᵥ v = 0 at hv
  have h := congrArg (fun w => v ⬝ᵥ w) hv
  rw [dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    dotProduct_self_eq_zero] at h
  exact graphFrame_injective T (h.trans (mulVec_zero E).symm)

private theorem projection_fixes_frame {k l : ℕ} (T : Rect k l) :
    graphProjector T * graphFrame T = graphFrame T := by
  let E := graphFrame T
  change (E * (Eᵀ * E)⁻¹) * Eᵀ * E = E
  rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ (gram_det_unit T), Matrix.mul_one]

private theorem projection_transpose {k l : ℕ} (T : Rect k l) :
    (graphProjector T)ᵀ = graphProjector T := by
  unfold graphProjector
  dsimp
  rw [transpose_mul, transpose_transpose, transpose_mul, transpose_nonsing_inv,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

private theorem projection_blocks₁₁ {k l : ℕ} (T : Rect k l) :
    (graphProjector T).toBlocks₁₁ = ((graphFrame T)ᵀ * graphFrame T)⁻¹ := by
  let E := graphFrame T
  let W := (Eᵀ * E)⁻¹
  change (E * W * Eᵀ).toBlocks₁₁ = W
  have h : (E * W * Eᵀ).toBlocks₁₁ = (1 : Mat k) * W * 1 := by
    ext i j
    change (E * W * Eᵀ) (Sum.inl i) (Sum.inl j) = _
    simp only [Matrix.mul_apply, transpose_apply, E, graphFrame_inl]
    apply Finset.sum_congr rfl
    intro a _
    rw [show (1 : Mat k) j a = (1 : Mat k) a j by simp [Matrix.one_apply, eq_comm]]
  rw [h, Matrix.one_mul, Matrix.mul_one]

private theorem projection_blocks₂₁ {k l : ℕ} (T : Rect k l) :
    (graphProjector T).toBlocks₂₁ = T * ((graphFrame T)ᵀ * graphFrame T)⁻¹ := by
  let E := graphFrame T
  let W := (Eᵀ * E)⁻¹
  change (E * W * Eᵀ).toBlocks₂₁ = T * W
  have h : (E * W * Eᵀ).toBlocks₂₁ = T * W * (1 : Mat k) := by
    ext i j
    change (E * W * Eᵀ) (Sum.inr i) (Sum.inl j) = _
    simp only [Matrix.mul_apply, transpose_apply, E, graphFrame_inl, graphFrame_inr]
    apply Finset.sum_congr rfl
    intro a _
    rw [show (1 : Mat k) j a = (1 : Mat k) a j by simp [Matrix.one_apply, eq_comm]]
  rw [h, Matrix.mul_one]

private theorem projection_isProjector {k l : ℕ} (T : Rect k l) :
    IsProjector k (graphProjector T) := by
  refine ⟨projection_transpose T, ?_, ?_⟩
  · conv_rhs => unfold graphProjector
    conv_lhs => rhs; unfold graphProjector
    dsimp
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projection_fixes_frame]
  · unfold graphProjector
    dsimp
    rw [trace_mul_cycle, mul_nonsing_inv _ (gram_det_unit T), trace_one]
    simp

private theorem idempotent_eq_zero_of_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hs : A * A = A) (ht : A.trace = 0) : A = 0 := by
  let f := A.mulVecLin
  have hf : IsIdempotentElem f := by
    change f * f = f
    exact (mulVecLin_mul A A).symm.trans (congrArg Matrix.mulVecLin hs)
  have ht' : LinearMap.trace ℝ (n → ℝ) f = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ n)]
    change (LinearMap.toMatrix' (Matrix.toLin' A)).trace = 0
    rwa [LinearMap.toMatrix'_toLin']
  have hz : f = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hf ht'
  apply Matrix.mulVec_injective
  funext v
  simpa only [f, Matrix.mulVecLin_apply, Matrix.zero_mulVec, LinearMap.zero_apply] using LinearMap.congr_fun hz v

theorem rationalPlaneChart : RationalPlaneChart := by
  intro k l
  constructor
  · intro T
    have hu : IsUnit ((graphFrame T)ᵀ * graphFrame T) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (gram_det_unit T)
    refine ⟨?_, projection_isProjector T, ?_, ?_⟩
    · rw [projection_blocks₁₁, isUnit_nonsing_inv_iff]
      exact hu
    · rw [graphCoordinate, projection_blocks₂₁, projection_blocks₁₁,
        mul_nonsing_inv_cancel_right _ _ (isUnit_nonsing_inv_det _ (gram_det_unit T))]
    · ext v
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨((graphFrame T)ᵀ * graphFrame T)⁻¹ *ᵥ ((graphFrame T)ᵀ *ᵥ w), ?_⟩
        simp [graphProjector, mulVec_mulVec, Matrix.mul_assoc]
      · rintro ⟨w, rfl⟩
        exact ⟨graphFrame T *ᵥ w, by rw [mulVec_mulVec, projection_fixes_frame]⟩
  · intro P hP hU
    let T := graphCoordinate P
    let E := graphFrame T
    let G := graphProjector T
    change G = P
    let J := graphFrame (0 : Rect k l)
    have hE : E = P * J * P.toBlocks₁₁⁻¹ := by
      have hJ (i : Fin k ⊕ Fin l) (j : Fin k) : (P * J) i j = P i (Sum.inl j) := by
        simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      ext i j
      rcases i with i | i
      · change (1 : Mat k) i j = (P * J * P.toBlocks₁₁⁻¹) (Sum.inl i) j
        rw [Matrix.mul_apply]
        simp_rw [hJ]
        change (1 : Mat k) i j = (P.toBlocks₁₁ * P.toBlocks₁₁⁻¹) i j
        rw [mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]
      · change (P.toBlocks₂₁ * P.toBlocks₁₁⁻¹) i j = (P * J * P.toBlocks₁₁⁻¹) (Sum.inr i) j
        simp [Matrix.mul_apply, hJ, Matrix.toBlocks₂₁]
    have hPE : P * E = E := by
      rw [hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.2.1]
    have hPG : P * G = G := by
      change P * (E * (Eᵀ * E)⁻¹ * Eᵀ) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPE]
      rfl
    have hs := projection_isProjector T
    have hGP : G * P = G := by
      simpa only [transpose_mul, hP.1, show Gᵀ = G from hs.1] using congrArg Matrix.transpose hPG
    have hdiff : (P - G) * (P - G) = P - G := by
      rw [sub_mul, mul_sub, mul_sub, hPG, hGP, hs.2.1, hP.2.1, sub_self, sub_zero]
    have hd := idempotent_eq_zero_of_trace (P - G) hdiff (by
      rw [Matrix.trace_sub, hP.2.2, hs.2.2, sub_self])
    exact (sub_eq_zero.mp hd).symm

private theorem invariant_iff_riccati {k l : ℕ} (Q : BlockMat k l) (T : Rect k l) :
    (∃ R : Mat k, Q * graphFrame T = graphFrame T * R) ↔ riccati Q T = 0 := by
  have ht (i j : Fin k) :
      (Q * graphFrame T) (Sum.inl i) j = (Q.toBlocks₁₁ + Q.toBlocks₁₂ * T) i j := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
  have hb (i : Fin l) (j : Fin k) :
      (Q * graphFrame T) (Sum.inr i) j = (Q.toBlocks₂₁ + Q.toBlocks₂₂ * T) i j := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  constructor
  · rintro ⟨R, hR⟩
    have htop : Q.toBlocks₁₁ + Q.toBlocks₁₂ * T = R := by
      ext i j
      rw [← ht, hR]
      change ((1 : Mat k) * R) i j = R i j
      rw [one_mul]
    have hbot : Q.toBlocks₂₁ + Q.toBlocks₂₂ * T = T * R := by
      ext i j
      rw [← hb, hR]
      rfl
    rw [riccati, sub_sub, Matrix.mul_assoc T Q.toBlocks₁₂ T, ← Matrix.mul_add, htop, hbot, sub_self]
  · intro h
    let R : Mat k := Q.toBlocks₁₁ + Q.toBlocks₁₂ * T
    refine ⟨R, ?_⟩
    ext i j
    rcases i with i | i
    · rw [ht]
      change R i j = ((1 : Mat k) * R) i j
      rw [one_mul]
    · rw [hb]
      change (Q.toBlocks₂₁ + Q.toBlocks₂₂ * T) i j = (T * R) i j
      rw [riccati, sub_sub, Matrix.mul_assoc T Q.toBlocks₁₂ T, ← Matrix.mul_add] at h
      exact congrFun (congrFun (sub_eq_zero.mp h) i) j

theorem riccatiEquation : RiccatiEquation := by
  intro k l Q T hQ
  rw [← invariant_iff_riccati]
  let E := graphFrame T
  let G := graphProjector T
  let W := (Eᵀ * E)⁻¹ * Eᵀ
  have hG : G = E * W := by simp [G, W, E, graphProjector, Matrix.mul_assoc]
  change Commute Q G ↔ ∃ R : Mat k, Q * E = E * R
  constructor
  · intro hc
    refine ⟨W * (Q * E), ?_⟩
    rw [← Matrix.mul_assoc, ← hG, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc,
      projection_fixes_frame]
  · rintro ⟨R, hR⟩
    have hGE : G * E = E := projection_fixes_frame T
    have h : G * (Q * G) = Q * G := by
      have he : Q * G = E * (R * W) := by rw [hG, ← Matrix.mul_assoc, hR, Matrix.mul_assoc]
      rw [he, ← Matrix.mul_assoc, hGE]
    have h' : (G * Q) * G = G * Q := by
      simpa only [transpose_mul, show Gᵀ = G from projection_transpose T, hQ] using congrArg Matrix.transpose h
    change Q * G = G * Q
    rw [← h, ← h', Matrix.mul_assoc]

private noncomputable def sylvester {k l : ℕ} (A : Mat k) (B : Mat l) :
    Rect k l →ₗ[ℝ] Rect k l :=
  mulLeftLinearMap (Fin k) ℝ B - mulRightLinearMap (Fin l) ℝ A

private theorem sylvester_apply {k l : ℕ} (A : Mat k) (B : Mat l) (H : Rect k l) :
    sylvester A B H = B * H - H * A := rfl

private noncomputable def mulCLM {i j k : Type} [Fintype i] [Fintype j] [Fintype k] :
    Matrix i j ℝ →L[ℝ] Matrix j k ℝ →L[ℝ] Matrix i k ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulLinearMap ℝ))

private theorem mulCLM_apply {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
    (A : Matrix i j ℝ) (B : Matrix j k ℝ) : mulCLM A B = A * B := rfl

set_option backward.isDefEq.respectTransparency false in
theorem sylvesterDerivative : SylvesterDerivative := by
  intro k l Q
  let D := (sylvester Q.toBlocks₁₁ Q.toBlocks₂₂).toContinuousLinearMap
  refine ⟨D, fun _ => rfl, ?_⟩
  let E := Rect k l
  let L : E →L[ℝ] Mat l := (mulRightLinearMap (Fin l) ℝ Q.toBlocks₁₂).toContinuousLinearMap
  have h1 : HasFDerivAt (fun H : E => H * Q.toBlocks₁₂) L 0 :=
    L.hasFDerivAt
  have h2 : HasFDerivAt (fun H : E => H * Q.toBlocks₁₂ * H) (0 : E →L[ℝ] E) 0 := by
    have h := (mulCLM (i := Fin l) (j := Fin l) (k := Fin k)).hasFDerivAt_of_bilinear
      h1 (hasFDerivAt_id (0 : E))
    convert! h using 1
    exact ContinuousLinearMap.ext fun H => by
      change 0 = mulCLM ((0 : E) * Q.toBlocks₁₂) H + mulCLM (L H) (0 : E)
      simp only [mulCLM_apply, Matrix.mul_zero, add_zero]
      exact (show ((0 : E) * Q.toBlocks₁₂) * H = 0 from
        (congrArg (fun M : Mat l => M * H) (Matrix.zero_mul Q.toBlocks₁₂)).trans
          (Matrix.zero_mul H)).symm
  unfold riccati
  have h3 : HasFDerivAt (fun H : E => Q.toBlocks₂₁ + D H) D 0 :=
    D.hasFDerivAt.const_add _
  have hh := h3.sub h2
  convert! hh using 1
  · funext H
    change _ = Q.toBlocks₂₁ + (Q.toBlocks₂₂ * H - H * Q.toBlocks₁₁) -
      H * Q.toBlocks₁₂ * H
    rw [add_sub_assoc]
  · exact ContinuousLinearMap.ext fun H => (sub_zero (D H)).symm

theorem separatedSylvester : SeparatedSylvester := by
  intro k l A B hA hB hsep
  have hAh : A.IsHermitian := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hBh : B.IsHermitian := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let U := hAh.eigenvectorUnitary
  let V := hBh.eigenvectorUnitary
  let Da := diagonal hAh.eigenvalues
  let Db := diagonal hBh.eigenvalues
  have ha : A * (U : Mat k) = U * Da := by
    conv_lhs => rw [hAh.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U, Da, Matrix.mul_assoc]
  have hb : (star V : Matrix.unitaryGroup (Fin l) ℝ) * B = Db * ((star V : Matrix.unitaryGroup (Fin l) ℝ) : Mat l) := by
    conv_lhs => rw [hBh.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, ← Matrix.mul_assoc, V, Db]
  let F := sylvester A B
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro H hH
    have hBH : B * H = H * A := sub_eq_zero.mp hH
    let Vs : Mat l := ((star V : Matrix.unitaryGroup (Fin l) ℝ) : Mat l)
    let M : Rect k l := Vs * H * (U : Mat k)
    have hM : Db * M = M * Da := by
      calc
        Db * M = (Db * Vs) * H * (U : Mat k) := by simp [M, Matrix.mul_assoc]
        _ = (Vs * B) * H * (U : Mat k) := by rw [← hb]
        _ = Vs * (B * H) * (U : Mat k) := by rw [Matrix.mul_assoc Vs B H]
        _ = Vs * (H * A) * (U : Mat k) := by rw [hBH]
        _ = Vs * H * (A * (U : Mat k)) := by simp only [Matrix.mul_assoc]
        _ = M * Da := by rw [ha]; simp [M, Matrix.mul_assoc]
    have hz : M = 0 := by
      ext i j
      have hij := congrFun (congrFun hM i) j
      change (Db * M) i j = (M * Da) i j at hij
      simp only [Db, Da, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hne : hBh.eigenvalues i ≠ hAh.eigenvalues j := by
        intro he
        exact Set.disjoint_left.mp hsep (hAh.eigenvalues_mem_spectrum_real j)
          (he ▸ hBh.eigenvalues_mem_spectrum_real i)
      change M i j = 0
      exact (mul_eq_zero.mp (show (hBh.eigenvalues i - hAh.eigenvalues j) * M i j = 0 by
        rw [sub_mul, mul_comm (hAh.eigenvalues j), hij, sub_self])).resolve_left (sub_ne_zero.mpr hne)
    have hback := congrArg (fun X : Rect k l => (V : Mat l) * X * ((star U : Matrix.unitaryGroup (Fin k) ℝ) : Mat k)) hz
    rw [Matrix.mul_zero, Matrix.zero_mul] at hback
    calc
      H = ((V : Mat l) * Vs) * H * ((U : Mat k) * ((star U : Matrix.unitaryGroup (Fin k) ℝ) : Mat k)) := by
        rw [show (V : Mat l) * Vs = 1 from Unitary.coe_mul_star_self V,
          Unitary.coe_mul_star_self, Matrix.one_mul, Matrix.mul_one]
      _ = 0 := by simpa only [M, Matrix.mul_assoc] using hback
  exact ⟨(LinearEquiv.ofBijective F ⟨hF, LinearMap.injective_iff_surjective.mp hF⟩).toContinuousLinearEquiv,
    fun _ => rfl⟩


private noncomputable def upperProjector {n : ℕ} (Q : Mat n) : Mat n :=
  cfc (fun t : ℝ => if 1 / 2 < t then 1 else 0) Q

private theorem cfc_mulVec_eigenvector {n : ℕ} {Q : Mat n} (hQ : Q.IsHermitian)
    (f : ℝ → ℝ) (t : ℝ) (v : Fin n → ℝ) (hv : Q *ᵥ v = t • v) :
    cfc f Q *ᵥ v = f t • v := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := hQ.eigenvectorUnitary
  let V : Mat n := ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Mat n)
  have hUV : (U : Mat n) * V = 1 := Unitary.coe_mul_star_self U
  have hVU : V * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
  have hspec : Q = (U : Mat n) * diagonal hQ.eigenvalues * V := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      ← Unitary.coe_star] using hQ.spectral_theorem
  have hfun : cfc f Q = (U : Mat n) * diagonal (f ∘ hQ.eigenvalues) * V := by
    rw [hQ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  let w := V *ᵥ v
  have hw : diagonal hQ.eigenvalues *ᵥ w = t • w := by
    have hh := congrArg (fun z => V *ᵥ z) hv
    rw [mulVec_mulVec, mulVec_smul, hspec, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V,
      hVU, Matrix.one_mul, ← mulVec_mulVec] at hh
    exact hh
  have hw' : diagonal (f ∘ hQ.eigenvalues) *ᵥ w = f t • w := by
    funext i
    have hi := congrFun hw i
    rw [mulVec_diagonal] at hi ⊢
    change hQ.eigenvalues i * w i = t * w i at hi
    change f (hQ.eigenvalues i) * w i = f t * w i
    by_cases h : w i = 0
    · simp [h]
    · rw [mul_right_cancel₀ h hi]
  rw [hfun, ← mulVec_mulVec, ← mulVec_mulVec]
  change (U : Mat n) *ᵥ (diagonal (f ∘ hQ.eigenvalues) *ᵥ w) = _
  rw [hw', mulVec_smul]
  change f t • ((U : Mat n) *ᵥ (V *ᵥ v)) = _
  rw [mulVec_mulVec, hUV, one_mulVec]

private theorem upperProjector_spec {n : ℕ} {Q : Mat n} (hQ : Q.IsHermitian) :
    IsUpperProjector Q (upperProjector Q) := by
  intro t v hv
  rw [upperProjector, cfc_mulVec_eigenvector hQ _ _ _ hv]
  split <;> simp_all

private theorem eigenvector_columns_determine {n : ℕ} {Q X Y : Mat n}
    (hQ : Q.IsHermitian)
    (he : ∀ i, X *ᵥ ⇑(hQ.eigenvectorBasis i) = Y *ᵥ ⇑(hQ.eigenvectorBasis i)) :
    X = Y := by
  let U := hQ.eigenvectorUnitary
  have h : X * (U : Mat n) = Y * (U : Mat n) := by
    ext i j
    exact congrFun (he j) i
  have hc := congrArg (fun M : Mat n => M * ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Mat n)) h
  simpa only [Matrix.mul_assoc, Unitary.coe_mul_star_self, Matrix.mul_one] using hc

private theorem upperProjector_unique {n : ℕ} {Q P A : Mat n} (hQ : Q.IsHermitian)
    (hP : IsUpperProjector Q P) (hA : IsUpperProjector Q A) : P = A :=
  eigenvector_columns_determine hQ fun i =>
    (hP _ _ (hQ.mulVec_eigenvectorBasis i)).trans (hA _ _ (hQ.mulVec_eigenvectorBasis i)).symm

private theorem upperProjector_equations {n : ℕ} {Q : Mat n} (hQ : Q.IsHermitian) :
    (upperProjector Q)ᵀ = upperProjector Q ∧
      upperProjector Q * upperProjector Q = upperProjector Q ∧
      Commute Q (upperProjector Q) := by
  let U := hQ.eigenvectorUnitary
  let G := Unitary.conjStarAlgAut ℝ (Mat n) U
  let f : Fin n → ℝ := fun i => if 1 / 2 < hQ.eigenvalues i then 1 else 0
  have hQ' : Q = G (diagonal hQ.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hQ.spectral_theorem
  have hP : upperProjector Q = G (diagonal f) := by
    rw [upperProjector, hQ.cfc_eq, Matrix.IsHermitian.cfc]
    rfl
  rw [hP]
  constructor
  · rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, ← map_star]
    congr 1
    simp [star_eq_conjTranspose]
  constructor
  · rw [← map_mul, diagonal_mul_diagonal]
    have he : (fun i => f i * f i) = f := by
      funext i
      unfold f
      split <;> simp
    rw [he]
  · rw [hQ']
    exact (show Commute (diagonal hQ.eigenvalues) (diagonal f) from
      by simp [Commute, SemiconjBy, diagonal_mul_diagonal, mul_comm]).map G

private theorem projector_isUpper {n k : ℕ} {P : Mat n} (hP : IsProjector k P) :
    IsUpperProjector P P := by
  intro t v hv
  by_cases hz : v = 0
  · simp [hz]
  have hh : t • (t • v) = t • v := by
    calc
      t • (t • v) = P *ᵥ (P *ᵥ v) := by rw [hv, mulVec_smul, hv]
      _ = t • v := by rw [mulVec_mulVec, hP.2.1, hv]
  have ht : t = 0 ∨ t = 1 := by
    have hnv : ∃ i, v i ≠ 0 := by
      simpa [funext_iff] using hz
    obtain ⟨i, hi⟩ := hnv
    have he := congrFun hh i
    change t * (t * v i) = t * v i at he
    have ht' := mul_right_cancel₀ hi (show (t * t) * v i = t * v i by rwa [mul_assoc])
    exact mul_eq_zero.mp (show t * (t - 1) = 0 by rw [mul_sub, ht', mul_one, sub_self])
      |>.imp_right sub_eq_zero.mp
  rcases ht with rfl | rfl
  · norm_num at hv ⊢
    exact hv
  · norm_num at hv ⊢
    exact hv


open Filter
open scoped Topology

open scoped Matrix.Norms.L2Operator in
private theorem spectrum_near {n : ℕ} (Q : Mat n) {W : Set ℝ}
    (ho : IsOpen W) (hQ : spectrum ℝ Q ⊆ W) :
    ∀ᶠ Q' in 𝓝 Q, spectrum ℝ Q' ⊆ W := by
  have h := upperHemicontinuous_iff.mp (upperHemicontinuous_spectrum ℝ (Mat n)) Q
  exact (h W (ho.mem_nhdsSet.mpr hQ)).mono fun _ h' => subset_of_mem_nhdsSet h'

open scoped Matrix.Norms.L2Operator in
private theorem upperProjector_continuousWithinAt {n : ℕ} {Q : Mat n}
    (hQ : Q.IsHermitian) (hgap : (1 / 2 : ℝ) ∉ spectrum ℝ Q) :
    ContinuousWithinAt upperProjector {B : Mat n | B.IsHermitian} Q := by
  let W := ({1 / 2} : Set ℝ)ᶜ
  have ho : IsOpen W := isClosed_singleton.isOpen_compl
  have hs : spectrum ℝ Q ⊆ W := fun t ht he => hgap (he ▸ ht)
  obtain ⟨K, hK, hKi, hKW⟩ := exists_compact_between Q.finite_real_spectrum.isCompact ho hs
  have hstep : ContinuousOn (fun t : ℝ => if 1 / 2 < t then (1 : ℝ) else 0) K := by
    intro x hx
    have hx' : x ≠ 1 / 2 := hKW hx
    rcases lt_or_gt_of_ne hx' with h | h
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with t ht
      have ht' : t < 1 / 2 := ht
      simp only [ite_eq_right (not_lt_of_ge ht'.le)]
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with t ht
      have ht' : 1 / 2 < t := ht
      simp only [ite_eq_left ht']
  have hp := continuousOn_cfc (Mat n) (p := IsSelfAdjoint) hK _ hstep
  have ht : {B : Mat n | spectrum ℝ B ⊆ K} ∈ 𝓝 Q :=
    (spectrum_near Q isOpen_interior hKi).mono fun B hB => hB.trans interior_subset
  have hh := hp Q ⟨hQ.isSelfAdjoint, hKi.trans interior_subset⟩
  rw [← continuousWithinAt_inter ht]
  exact hh.mono fun x hx => ⟨hx.1.isSelfAdjoint, hx.2⟩

/-- A matrix commuting with the input cannot map the upper spectral subspace
into its orthogonal complement, or vice versa. -/
private theorem commuting_cross_eq_zero {n : ℕ} {Q P H : Mat n}
    (hQ : Q.IsHermitian) (hP : IsUpperProjector Q P) (hH : Commute Q H)
    (hPH : P * H = 0) (hHP : H * P = H) : H = 0 := by
  apply eigenvector_columns_determine hQ
  intro i
  let v : Fin n → ℝ := ⇑(hQ.eigenvectorBasis i)
  let t := hQ.eigenvalues i
  have ht : Q *ᵥ v = t • v := hQ.mulVec_eigenvectorBasis i
  have htw : Q *ᵥ (H *ᵥ v) = t • (H *ᵥ v) := by
    rw [mulVec_mulVec, hH.eq, ← mulVec_mulVec, ht, mulVec_smul]
  change H *ᵥ v = (0 : Mat n) *ᵥ v
  rw [zero_mulVec]
  by_cases h : 1 / 2 < t
  · have hh := hP t (H *ᵥ v) htw
    rw [show (if 1 / 2 < t then H *ᵥ v else 0) = H *ᵥ v by exact ite_eq_left h,
      mulVec_mulVec, hPH, zero_mulVec] at hh
    exact hh.symm
  · have hh := hP t v ht
    rw [show (if 1 / 2 < t then v else 0) = 0 by exact ite_eq_right h] at hh
    rw [← hHP, ← mulVec_mulVec, hh, mulVec_zero]


private noncomputable def transposeCLM (n : ℕ) : Mat n →L[ℝ] Mat n :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

@[simp] private theorem transposeCLM_apply {n : ℕ} (A : Mat n) :
    transposeCLM n A = Aᵀ := rfl

private def commutingResidual {n : ℕ} (P Q A : Mat n) : Mat n :=
  A * A - A + P * (A - Aᵀ) * (1 - P) + (1 - P) * (Q * A - A * Q) * P

private theorem commutingResidual_eq_zero {n k : ℕ} {P Q A : Mat n}
    (hA : IsProjector k A) (hc : Commute Q A) : commutingResidual P Q A = 0 := by
  simp only [commutingResidual, hA.1, hA.2.1, hc.eq, sub_self,
    Matrix.mul_zero, Matrix.zero_mul, add_zero]

private noncomputable def sandwich {n : ℕ} (A B : Mat n) : Mat n →L[ℝ] Mat n :=
  (mulRightLinearMap (Fin n) ℝ B).toContinuousLinearMap ∘L
    (mulLeftLinearMap (Fin n) ℝ A).toContinuousLinearMap

@[simp] private theorem sandwich_apply {n : ℕ} (A B H : Mat n) :
    sandwich A B H = A * H * B := rfl

private noncomputable def commutingDerivative {n : ℕ} (P Q : Mat n) : Mat n →L[ℝ] Mat n :=
  sandwich P 1 + sandwich 1 P - ContinuousLinearMap.id ℝ _ +
    sandwich P (1 - P) ∘L (ContinuousLinearMap.id ℝ _ - transposeCLM n) +
    sandwich (1 - P) P ∘L (sandwich Q 1 - sandwich 1 Q)

private theorem commutingDerivative_apply {n : ℕ} (P Q H : Mat n) :
    commutingDerivative P Q H =
      P * H + H * P - H + P * (H - Hᵀ) * (1 - P) + (1 - P) * (Q * H - H * Q) * P := by
  simp [commutingDerivative, Matrix.mul_sub, Matrix.sub_mul]
  abel

private theorem commutingDerivative_injective {n k : ℕ} {P Q : Mat n}
    (hP : IsProjector k P) (hQ : Q.IsHermitian) (hc : Commute Q P)
    (hu : IsUpperProjector Q P) : Function.Injective (commutingDerivative P Q) := by
  change Function.Injective (commutingDerivative P Q).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro H hH
  change commutingDerivative P Q H = 0 at hH
  rw [commutingDerivative_apply] at hH
  let R := 1 - P
  change P * H + H * P - H + P * (H - Hᵀ) * R + R * (Q * H - H * Q) * P = 0 at hH
  have hPP := hP.2.1
  have hPR : P * R = 0 := by simp [R, Matrix.mul_sub, hPP]
  have hRP : R * P = 0 := by simp [R, Matrix.sub_mul, hPP]
  have hRR : R * R = R := by simp [R, Matrix.sub_mul, Matrix.mul_sub, hPP]
  have hRt : Rᵀ = R := by simp [R, hP.1]
  have hQR : Q * R = R * Q := by simp [R, Matrix.mul_sub, Matrix.sub_mul, hc.eq]
  have hPP' (X : Mat n) : X * P * P = X * P := by rw [Matrix.mul_assoc, hPP]
  have hRR' (X : Mat n) : X * R * R = X * R := by rw [Matrix.mul_assoc, hRR]
  have hPR' (X : Mat n) : X * P * R = 0 := by rw [Matrix.mul_assoc, hPR, Matrix.mul_zero]
  have hRP' (X : Mat n) : X * R * P = 0 := by rw [Matrix.mul_assoc, hRP, Matrix.mul_zero]
  have h₁₁ := congrArg (fun M : Mat n => P * M * P) hH
  have h₂₂ := congrArg (fun M : Mat n => R * M * R) hH
  have h₁₂ := congrArg (fun M : Mat n => P * M * R) hH
  have h₂₁ := congrArg (fun M : Mat n => R * M * P) hH
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, hPP, hPR, hRP, hRR, hPP', hRR', hPR', hRP',
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_self,
    add_sub_cancel_right, zero_sub, neg_eq_zero] at h₁₁ h₂₂ h₁₂ h₂₁
  have hcomm : Commute Q (R * H * P) := by
    change Q * (R * H * P) = (R * H * P) * Q
    calc
      Q * (R * H * P) = R * Q * H * P := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQR]
      _ = R * H * Q * P := sub_eq_zero.mp h₂₁
      _ = R * H * P * Q := by
        rw [Matrix.mul_assoc (R * H) Q P, hc.eq, ← Matrix.mul_assoc]
  have hz : R * H * P = 0 :=
    commuting_cross_eq_zero hQ hu hcomm
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPR, Matrix.zero_mul, Matrix.zero_mul])
      (by rw [hPP'])
  have hzt : P * Hᵀ * R = 0 := by
    simpa only [transpose_mul, hP.1, hRt, transpose_zero, Matrix.mul_assoc] using
      congrArg Matrix.transpose hz
  have hz' : P * H * R = 0 := by
    exact (sub_eq_zero.mp h₁₂).trans hzt
  have hsum : P + R = 1 := by change P + (1 - P) = 1; abel
  calc
    H = (P + R) * H * (P + R) := by rw [hsum, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.add_mul, Matrix.mul_add, h₁₁, h₂₂, hz, hz', add_zero]


private noncomputable def commutingLinear {n : ℕ} (P Q : Mat n) : Mat n →L[ℝ] Mat n :=
  -ContinuousLinearMap.id ℝ _ +
    sandwich P (1 - P) ∘L (ContinuousLinearMap.id ℝ _ - transposeCLM n) +
    sandwich (1 - P) P ∘L (sandwich Q 1 - sandwich 1 Q)

private theorem commutingLinear_apply {n : ℕ} (P Q H : Mat n) :
    commutingLinear P Q H =
      -H + P * (H - Hᵀ) * (1 - P) + (1 - P) * (Q * H - H * Q) * P := by
  simp [commutingLinear, Matrix.mul_sub, Matrix.sub_mul]
  abel

set_option backward.isDefEq.respectTransparency false in
private theorem commutingResidual_hasFDerivAt {n : ℕ} (P Q : Mat n) :
    HasFDerivAt (commutingResidual P Q) (commutingDerivative P Q) P := by
  have hd := (mulCLM (i := Fin n) (j := Fin n) (k := Fin n)).hasFDerivAt_of_bilinear
    (hasFDerivAt_id P) (hasFDerivAt_id P)
  have hh := hd.add (commutingLinear P Q).hasFDerivAt (x := P)
  convert! hh using 1
  · funext H
    change commutingResidual P Q H = H * H + commutingLinear P Q H
    rw [commutingLinear_apply, commutingResidual]
    abel
  · apply ContinuousLinearMap.ext
    intro H
    change commutingDerivative P Q H = P * H + H * P + commutingLinear P Q H
    rw [commutingDerivative_apply, commutingLinear_apply]
    abel

open scoped ContDiff in
@[fun_prop] private theorem contDiff_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
    {a : E → Matrix i j ℝ} {b : E → Matrix j k ℝ} {r : ℕ∞ω}
    (ha : ContDiff ℝ r a) (hb : ContDiff ℝ r b) :
    ContDiff ℝ r (fun x => a x * b x) :=
  by
    have h := ((mulCLM (i := i) (j := j) (k := k)).contDiff.comp ha).clm_apply hb
    convert! h using 1

open scoped ContDiff in
@[fun_prop] private theorem contDiff_matTranspose {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {a : E → Mat n} {r : ℕ∞ω}
    (ha : ContDiff ℝ r a) : ContDiff ℝ r (fun x => (a x)ᵀ) :=
  (transposeCLM n).contDiff.comp ha

private noncomputable def sym {n : ℕ} (Q : Mat n) : Mat n :=
  (1 / 2 : ℝ) • (Q + Qᵀ)

private theorem sym_eq_self {n : ℕ} {Q : Mat n} (hQ : Qᵀ = Q) : sym Q = Q := by
  rw [sym, hQ, ← two_smul ℝ, smul_smul]
  norm_num

private theorem sym_transpose {n : ℕ} (Q : Mat n) : (sym Q)ᵀ = sym Q := by
  simp [sym, add_comm]

private theorem sym_isHermitian {n : ℕ} (Q : Mat n) : (sym Q).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, sym_transpose]

open scoped ContDiff in
@[fun_prop] private theorem sym_contDiff {n : ℕ} {r : ℕ∞ω} :
    ContDiff ℝ r (sym : Mat n → Mat n) := by
  unfold sym
  fun_prop

private noncomputable def spectralSelection {n : ℕ} (Q : Mat n) := upperProjector (sym Q)

private theorem spectralSelection_continuousAt {n : ℕ} {Q : Mat n}
    (hgap : (1 / 2 : ℝ) ∉ spectrum ℝ (sym Q)) :
    ContinuousAt spectralSelection Q := by
  have h : Tendsto sym (𝓝 Q) (𝓝[{B : Mat n | B.IsHermitian}] (sym Q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(sym_contDiff (r := 1)).continuous.continuousAt,
      Filter.Eventually.of_forall fun x => sym_isHermitian x⟩
  exact Filter.Tendsto.comp (upperProjector_continuousWithinAt (sym_isHermitian Q) hgap) h

private theorem trace_eq_nat_of_idempotent {n : ℕ} {A : Mat n} (hA : A * A = A) :
    ∃ k : ℕ, A.trace = k := by
  let f := A.mulVecLin
  have hf : IsIdempotentElem f := by
    change f * f = f
    exact (mulVecLin_mul A A).symm.trans (congrArg Matrix.mulVecLin hA)
  refine ⟨Module.finrank ℝ (LinearMap.range f), ?_⟩
  have ht := LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range f hf)
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))] at ht
  change (LinearMap.toMatrix' (Matrix.toLin' A)).trace = _ at ht
  simpa only [LinearMap.toMatrix'_toLin'] using ht

set_option backward.isDefEq.respectTransparency false in
private theorem spectralSelection_local {n : ℕ} (Q : Mat n)
    (hgap : (1 / 2 : ℝ) ∉ spectrum ℝ (sym Q)) :
    ContDiffAt ℝ ⊤ spectralSelection Q ∧
      ∀ᶠ y : Mat n × Mat n in 𝓝 (Q, spectralSelection Q),
        commutingResidual (spectralSelection Q) (sym y.1) y.2 = 0 ↔
          y.2 = spectralSelection y.1 := by
  let P := spectralSelection Q
  let F : Mat n × Mat n → Mat n := fun y => commutingResidual P (sym y.1) y.2
  have hF : ContDiffAt ℝ ⊤ F (Q, P) := by
    apply ContDiff.contDiffAt
    unfold F commutingResidual
    fun_prop
  have h0 := upperProjector_equations (sym_isHermitian Q)
  obtain ⟨k, hk⟩ := trace_eq_nat_of_idempotent h0.2.1
  have hP : IsProjector k P := ⟨h0.1, h0.2.1, hk⟩
  have hf0 : F (Q, P) = 0 := commutingResidual_eq_zero hP h0.2.2
  have hD : fderiv ℝ F (Q, P) ∘L ContinuousLinearMap.inr ℝ (Mat n) (Mat n) =
      commutingDerivative P (sym Q) := by
    have hD' := hF.differentiableAt (by simp) |>.hasFDerivAt.comp P
      (hasFDerivAt_prodMk_right Q P)
    exact hD'.unique (commutingResidual_hasFDerivAt P (sym Q))
  have hInv : (fderiv ℝ F (Q, P) ∘L ContinuousLinearMap.inr ℝ (Mat n) (Mat n)).IsInvertible := by
    rw [hD]
    let D := (commutingDerivative P (sym Q)).toLinearMap
    have hi : Function.Injective D := commutingDerivative_injective hP (sym_isHermitian Q)
      h0.2.2 (upperProjector_spec (sym_isHermitian Q))
    exact ⟨(LinearEquiv.ofBijective D ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hF.implicitFunction hn hInv
  have hψ := hF.eventually_apply_eq_iff_implicitFunction hn hInv
  have hcts := spectralSelection_continuousAt hgap
  have hgraph : Tendsto (fun x => (x, spectralSelection x)) (𝓝 Q) (𝓝 (Q, P)) :=
    continuousAt_id.tendsto.prodMk_nhds hcts.tendsto
  have he : spectralSelection =ᶠ[𝓝 Q] ψ := by
    filter_upwards [hgraph.eventually hψ] with x hx
    have hx' := upperProjector_equations (sym_isHermitian x)
    obtain ⟨r, hr⟩ := trace_eq_nat_of_idempotent hx'.2.1
    have hf : F (x, spectralSelection x) = 0 :=
      commutingResidual_eq_zero (⟨hx'.1, hx'.2.1, hr⟩ : IsProjector r (spectralSelection x)) hx'.2.2
    exact (hx.mp (hf.trans hf0.symm)).symm
  refine ⟨(hF.contDiffAt_implicitFunction hn hInv).congr_of_eventuallyEq he, ?_⟩
  filter_upwards [hψ, continuous_fst.continuousAt.tendsto.eventually he] with y hy hey
  change F y = 0 ↔ _
  rw [← hf0, hy, hey, eq_comm]


private def gapDomain (n : ℕ) : Set (Mat n) := {Q | (1 / 2 : ℝ) ∉ spectrum ℝ (sym Q)}

private theorem gapDomain_open (n : ℕ) : IsOpen (gapDomain n) := by
  rw [isOpen_iff_mem_nhds]
  intro Q hQ
  have hs : spectrum ℝ (sym Q) ⊆ ({1 / 2} : Set ℝ)ᶜ :=
    fun t ht he => hQ (he ▸ ht)
  have hh := spectrum_near (sym Q) isClosed_singleton.isOpen_compl hs
  filter_upwards [(sym_contDiff (r := 1)).continuous.continuousAt.tendsto.eventually hh] with A hA he
  exact hA he rfl

private theorem spectralSelection_contDiffOn (n : ℕ) :
    ContDiffOn ℝ ⊤ spectralSelection (gapDomain n) :=
  fun Q hQ => (spectralSelection_local Q hQ).1.contDiffWithinAt

private theorem projector_spectralSelection {n k : ℕ} {P : Mat n} (hP : IsProjector k P) :
    spectralSelection P = P := by
  unfold spectralSelection
  rw [sym_eq_self hP.1]
  have hPh : P.IsHermitian := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP.1
  exact upperProjector_unique hPh (upperProjector_spec hPh) (projector_isUpper hP)

private theorem projector_spectrum {n k : ℕ} {P : Mat n} (hP : IsProjector k P) :
    spectrum ℝ P ⊆ {0, 1} :=
  IsIdempotentElem.spectrum_subset ℝ (show IsIdempotentElem P from hP.2.1)

private theorem projector_mem_gapDomain {n k : ℕ} {P : Mat n} (hP : IsProjector k P) :
    P ∈ gapDomain n := by
  change (1 / 2 : ℝ) ∉ spectrum ℝ (sym P)
  rw [sym_eq_self hP.1]
  intro h
  have hh := projector_spectrum hP h
  norm_num at hh

private theorem spectralSelection_rank_near {n k : ℕ} {Q : Mat n}
    (hgap : Q ∈ gapDomain n) (hQ : (spectralSelection Q).trace = k) :
    ∀ᶠ Q' in 𝓝 Q, IsProjector k (spectralSelection Q') := by
  have ht : ContinuousAt (fun x : Mat n => trace (spectralSelection x)) Q :=
    continuous_id.matrix_trace.continuousAt.comp (spectralSelection_continuousAt hgap)
  filter_upwards [ht.tendsto.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 by norm_num))]
    with X hX
  have h := upperProjector_equations (sym_isHermitian X)
  obtain ⟨r, hr⟩ := trace_eq_nat_of_idempotent h.2.1
  change (spectralSelection X).trace = (r : ℝ) at hr
  have ha : dist ((spectralSelection X).trace) ((spectralSelection Q).trace) < 1 := hX
  rw [hr, hQ, Real.dist_eq, abs_lt] at ha
  have h₁ : (r : ℝ) < (k : ℝ) + 1 := by linarith [ha.2]
  have h₂ : (k : ℝ) < (r : ℝ) + 1 := by linarith [ha.1]
  have hrk : r = k := by
    have h₁' : r < k + 1 := by exact_mod_cast h₁
    have h₂' : k < r + 1 := by exact_mod_cast h₂
    omega
  exact ⟨h.1, h.2.1, hr.trans (by rw [hrk])⟩

theorem localSpectralBranch : LocalSpectralBranch := by
  intro n k P hP c hc hcs
  have hgap := projector_mem_gapDomain hP
  have hbase := projector_spectralSelection hP
  have ht : (spectralSelection P).trace = k := by rw [hbase, hP.2.2]
  have hh := (spectralSelection_local P hgap).2
  rw [hbase] at hh
  rcases mem_nhds_prod_iff'.mp hh with ⟨W, V, hWo, hPW, hVo, hPV, hWV⟩
  have hclusters : ∀ᶠ Q in 𝓝 P, spectrum ℝ Q ⊆ Metric.ball 0 c ∪ Metric.ball 1 c := by
    apply spectrum_near P (Metric.isOpen_ball.union Metric.isOpen_ball)
    exact (projector_spectrum hP).trans (by
      intro t ht
      rcases ht with h | h
      · have h' : t = 0 := h
        exact Or.inl (h' ▸ Metric.mem_ball_self hc)
      · have h' : t = 1 := h
        exact Or.inr (h' ▸ Metric.mem_ball_self hc))
  have hV : ∀ᶠ Q in 𝓝 P, spectralSelection Q ∈ V :=
    (spectralSelection_continuousAt hgap).tendsto.eventually (by
      rw [hbase]
      exact hVo.mem_nhds hPV)
  have hev := (show ∀ᶠ x in 𝓝 P, x ∈ W from hWo.mem_nhds hPW).and
    ((show ∀ᶠ x in 𝓝 P, x ∈ gapDomain n from (gapDomain_open n).mem_nhds hgap).and (hclusters.and (hV.and (spectralSelection_rank_near hgap ht))))
  rcases mem_nhds_iff.mp hev with ⟨U, hU, hUo, hPU⟩
  refine ⟨U, V, spectralSelection, hUo, hPU, hVo, hPV, hbase,
    (spectralSelection_contDiffOn n).mono (fun x hx => (hU hx).2.1), ?_⟩
  intro Q hQU hs
  obtain ⟨hQW, -, hcl, hQV, hQr⟩ := hU hQU
  have hsym : sym Q = Q := sym_eq_self hs
  have he := upperProjector_equations (sym_isHermitian Q)
  have hupper := upperProjector_spec (sym_isHermitian Q)
  change IsUpperProjector (sym Q) (spectralSelection Q) at hupper
  have hcomm : Commute (sym Q) (spectralSelection Q) := he.2.2
  rw [hsym] at hcomm hupper
  refine ⟨hcl, hQV, hQr, hcomm, hupper, ?_⟩
  intro A hAV hA hQA
  exact (hWV (show (Q, A) ∈ W ×ˢ V from ⟨hQW, hAV⟩)).mp
    (commutingResidual_eq_zero hA (hsym.symm ▸ hQA))


private theorem uniform_near_compact {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) (f : E → F) (hf : ∀ x ∈ K, ContinuousAt f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, ‖y - x‖ < δ → ‖f y - f x‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun x hx y hy => by
    have hh := h (a := x) (b := y) (by simpa [dist_comm x y, dist_eq_norm] using hy) hx
    change dist (f x) (f y) < ε at hh
    rw [dist_comm, dist_eq_norm] at hh
    exact hh⟩

private theorem exists_norm_bound {E F : Type*} [NormedAddCommGroup F] [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.norm
  exact ⟨max 1 M, le_max_left .., fun x hx => (hM ⟨x, hx, rfl⟩).trans (le_max_right ..)⟩

private theorem compact_composition_control {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W K : Set E} (hK : IsCompact K) (hWo : IsOpen W) (hKW : K ⊆ W)
    {B : E → F} (hB : ContDiffOn ℝ 1 B W)
    {U : Set F} (hU : IsOpen U) (hBU : B '' K ⊆ U)
    {S : F → F} (hS : ContDiffOn ℝ ⊤ S U)
    (hEq : ∀ x ∈ K, S ∘ B =ᶠ[𝓝 x] B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Q : E → F), ContDiffOn ℝ 1 Q W →
      ∀ x ∈ K, ‖Q x - B x‖ < δ → ‖fderiv ℝ Q x - fderiv ℝ B x‖ < δ →
      Q x ∈ U ∧ ‖S (Q x) - B x‖ < ε ∧
        ‖fderiv ℝ (S ∘ Q) x - fderiv ℝ B x‖ < ε := by
  let C := B '' K
  have hC : IsCompact C := hK.image_of_continuousOn (hB.continuousOn.mono hKW)
  let D := fderiv ℝ S
  have hcD : ContinuousOn D U := hS.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨M, hM, hMB⟩ := exists_norm_bound hK ((hB.continuousOn_fderiv_of_isOpen hWo (by simp)).mono hKW)
  obtain ⟨N, hN, hND⟩ := exists_norm_bound hC (hcD.mono hBU)
  let η := ε / (2 * (M + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨a, ha, haU⟩ := hC.exists_thickening_subset_open hU hBU
  obtain ⟨b, hb, hbS⟩ := uniform_near_compact hC S
    (fun y hy => (hS.continuousOn y (hBU hy)).continuousAt (hU.mem_nhds (hBU hy))) hε
  obtain ⟨c, hc, hcD'⟩ := uniform_near_compact hC D
    (fun y hy => (hcD y (hBU hy)).continuousAt (hU.mem_nhds (hBU hy))) hη
  let δ := min a (min b (min c (min 1 (ε / (2 * N)))))
  have hεN : 0 < ε / (2 * N) := div_pos hε (by linarith)
  refine ⟨δ, by positivity, ?_⟩
  intro Q hQ x hx hval hder
  have hxC : B x ∈ C := ⟨x, hx, rfl⟩
  have hd : dist (Q x) (B x) < a := by
    rw [dist_eq_norm]; exact hval.trans_le (min_le_left ..)
  have hqu : Q x ∈ U := haU (Metric.mem_thickening_iff.mpr ⟨B x, hxC, hd⟩)
  have hbu := hBU hxC
  have he := (hEq x hx).eq_of_nhds
  have hv := hbS (B x) hxC (Q x) (hval.trans_le (by dsimp [δ]; simp))
  have hD := hcD' (B x) hxC (Q x) (hval.trans_le (by dsimp [δ]; simp))
  refine ⟨hqu, ?_, ?_⟩
  · rw [show S (B x) = B x from he] at hv
    exact hv
  have hsQ := (hS.contDiffAt (hU.mem_nhds hqu)).differentiableAt (by simp)
  have hsB := (hS.contDiffAt (hU.mem_nhds hbu)).differentiableAt (by simp)
  have hb' := (hB.contDiffAt (hWo.mem_nhds (hKW hx))).differentiableAt (by simp)
  have hq' := (hQ.contDiffAt (hWo.mem_nhds (hKW hx))).differentiableAt (by simp)
  have hBD : D (B x) ∘L fderiv ℝ B x = fderiv ℝ B x := by
    rw [← fderiv_comp x hsB hb']
    exact Filter.EventuallyEq.fderiv_eq (hEq x hx)
  rw [fderiv_comp x hsQ hq']
  change ‖D (Q x) ∘L fderiv ℝ Q x - fderiv ℝ B x‖ < ε
  rw [← hBD, show D (Q x) ∘L fderiv ℝ Q x - D (B x) ∘L fderiv ℝ B x =
      (D (Q x) - D (B x)) ∘L fderiv ℝ Q x +
        D (B x) ∘L (fderiv ℝ Q x - fderiv ℝ B x) by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel]
  have hQbound : ‖fderiv ℝ Q x‖ ≤ M + 1 := by
    have h1 : ‖fderiv ℝ Q x - fderiv ℝ B x‖ < 1 := hder.trans_le (by dsimp [δ]; simp)
    calc
      ‖fderiv ℝ Q x‖ ≤ ‖fderiv ℝ Q x - fderiv ℝ B x‖ + ‖fderiv ℝ B x‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ M + 1 := by linarith [hMB x hx]
  have hder' : ‖fderiv ℝ Q x - fderiv ℝ B x‖ < ε / (2 * N) :=
    hder.trans_le (by dsimp [δ]; simp)
  calc
    _ ≤ ‖(D (Q x) - D (B x)) ∘L fderiv ℝ Q x‖ +
      ‖D (B x) ∘L (fderiv ℝ Q x - fderiv ℝ B x)‖ := norm_add_le _ _
    _ ≤ ‖D (Q x) - D (B x)‖ * ‖fderiv ℝ Q x‖ +
      ‖D (B x)‖ * ‖fderiv ℝ Q x - fderiv ℝ B x‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖D (Q x) - D (B x)‖ * (M + 1) +
      N * ‖fderiv ℝ Q x - fderiv ℝ B x‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hQbound (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hND _ hxC) (norm_nonneg _))
    _ < η * (M + 1) + N * (ε / (2 * N)) := by
      exact add_lt_add (mul_lt_mul_of_pos_right hD (by linarith))
        (mul_lt_mul_of_pos_left hder' (by linarith))
    _ = ε := by dsimp [η]; field_simp; ring

theorem compactC1Control : CompactC1Control := by
  intro d n k W K B hWo hKW hK hB hBproj ε hε
  let U : Set (Mat n) := {Q | Q ∈ gapDomain n ∧ (spectralSelection Q).trace = k}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro Q hQ
    have hh : Q ∈ gapDomain n ∧ (spectralSelection Q).trace = k := hQ
    filter_upwards [(gapDomain_open n).mem_nhds hh.1, spectralSelection_rank_near hh.1 hh.2]
      with x hx hxp
    exact ⟨hx, hxp.2.2⟩
  have hBU : B '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    have hp := hBproj x (hKW hx)
    exact ⟨projector_mem_gapDomain hp, by rw [projector_spectralSelection hp, hp.2.2]⟩
  have hS := (spectralSelection_contDiffOn n).mono (show U ⊆ gapDomain n from fun _ h => h.1)
  have hEq : ∀ x ∈ K, spectralSelection ∘ B =ᶠ[𝓝 x] B := by
    intro x hx
    filter_upwards [hWo.mem_nhds (hKW hx)] with y hy
    exact projector_spectralSelection (hBproj y hy)
  obtain ⟨δ, hδ, hb⟩ := compact_composition_control hK hWo hKW hB hU hBU hS hEq hε
  refine ⟨δ, U, spectralSelection, hδ, hU, hBU, hS, fun x hx => (hEq x hx).eq_of_nhds, ?_⟩
  intro Q hQ hdiff x hx
  obtain ⟨hs, hv, hd⟩ := hdiff x hx
  obtain ⟨hu, hclose, hder⟩ := hb Q hQ x hx hv hd
  have he := upperProjector_equations (sym_isHermitian (Q x))
  have hQa := upperProjector_spec (sym_isHermitian (Q x))
  have hcomm : Commute (sym (Q x)) (spectralSelection (Q x)) := he.2.2
  change IsUpperProjector (sym (Q x)) (spectralSelection (Q x)) at hQa
  rw [sym_eq_self hs] at hcomm hQa
  exact ⟨hu, ⟨he.1, he.2.1, hu.2⟩, hcomm, hQa, hclose, hder⟩


open RealAffine JointGeometry.Nash

private def baseCoordinate {d n : ℕ} (y : Point (d + n * n)) : Point d :=
  fun i => y (Fin.castAdd (n*n) i)

private def matrixCoordinate {d n : ℕ} (y : Point (d + n * n)) : Mat n :=
  fun i j => y (Fin.natAdd d (finProdFinEquiv (i, j)))

private noncomputable def polynomialMatrix {d n : ℕ} : Matrix (Fin n) (Fin n) (Poly (d + n*n)) :=
  fun i j => MvPolynomial.X (Fin.natAdd d (finProdFinEquiv (i,j)))

private noncomputable def liftPolynomialMatrix {d n : ℕ} (N : Matrix (Fin n) (Fin n) (Poly d)) :
    Matrix (Fin n) (Fin n) (Poly (d + n*n)) :=
  N.map (MvPolynomial.rename (Fin.castAdd (n*n)))

private noncomputable def regularMatrix {d n : ℕ}
    (N : Matrix (Fin n) (Fin n) (Poly d)) (q : Poly d) (x : Point d) : Mat n :=
  fun i j => MvPolynomial.eval x (N i j) / MvPolynomial.eval x q

private theorem regularMatrix_continuous {d n : ℕ} (N : Matrix (Fin n) (Fin n) (Poly d))
    (q : Poly d) (hq : ∀ x : Point d, MvPolynomial.eval x q ≠ 0) :
    Continuous (regularMatrix N q) := by
  apply continuous_matrix
  intro i j
  exact (MvPolynomial.continuous_eval (p := N i j)).div (MvPolynomial.continuous_eval (p := q)) hq

private theorem regularMatrix_transpose {d n : ℕ} (N : Matrix (Fin n) (Fin n) (Poly d))
    (q : Poly d) (hN : Nᵀ = N) (x : Point d) :
    (regularMatrix N q x)ᵀ = regularMatrix N q x := by
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (Poly d) => regularMatrix M q x) hN

private theorem eval_polynomialMatrix {d n : ℕ} (y : Point (d + n*n)) :
    (MvPolynomial.eval y).mapMatrix (polynomialMatrix (d := d) (n := n)) = matrixCoordinate y := by
  ext i j
  exact MvPolynomial.eval_X _

private theorem eval_liftPolynomialMatrix {d n : ℕ} (N : Matrix (Fin n) (Fin n) (Poly d))
    (q : Poly d) (y : Point (d + n*n)) (hq : MvPolynomial.eval (baseCoordinate y) q ≠ 0) :
    (MvPolynomial.eval y).mapMatrix (liftPolynomialMatrix N) =
      MvPolynomial.eval (baseCoordinate y) q • regularMatrix N q (baseCoordinate y) := by
  ext i j
  change MvPolynomial.eval y (MvPolynomial.rename (Fin.castAdd (n*n)) (N i j)) = _
  rw [MvPolynomial.eval_rename]
  change MvPolynomial.eval (baseCoordinate y) (N i j) =
    MvPolynomial.eval (baseCoordinate y) q *
      (MvPolynomial.eval (baseCoordinate y) (N i j) / MvPolynomial.eval (baseCoordinate y) q)
  field_simp

private theorem regularCommutingLocus_algebraic {d n k : ℕ}
    (N : Matrix (Fin n) (Fin n) (Poly d)) (q : Poly d)
    (hq : ∀ x : Point d, MvPolynomial.eval x q ≠ 0) :
    isAlgebraic (regularCommutingLocus k N q) := by
  let A := polynomialMatrix (d := d) (n := n)
  let M := liftPolynomialMatrix N
  let p₁ := Aᵀ - A
  let p₂ := A * A - A
  let p₃ := M * A - A * M
  let p₄ := A.trace - MvPolynomial.C (k : ℝ)
  let equations : Set (Poly (d+n*n)) :=
    (Set.range (fun p : Fin n × Fin n => p₁ p.1 p.2) ∪
     Set.range (fun p : Fin n × Fin n => p₂ p.1 p.2) ∪
     Set.range (fun p : Fin n × Fin n => p₃ p.1 p.2)) ∪ {p₄}
  refine ⟨equations, ?_⟩
  ext y
  let B := matrixCoordinate (d := d) (n := n) y
  let Q := regularMatrix N q (baseCoordinate y)
  let t := MvPolynomial.eval (baseCoordinate y) q
  let e : Matrix (Fin n) (Fin n) (Poly (d+n*n)) →+* Mat n := (MvPolynomial.eval y).mapMatrix
  have heA : e A = B := eval_polynomialMatrix y
  have heAt : e Aᵀ = Bᵀ := congrArg Matrix.transpose heA
  have heM : e M = t • Q := eval_liftPolynomialMatrix N q y (hq _)
  have he₁ : e p₁ = Bᵀ - B := by rw [show p₁ = Aᵀ - A from rfl, map_sub, heAt, heA]
  have he₂ : e p₂ = B * B - B := by rw [show p₂ = A * A - A from rfl, map_sub, map_mul, heA]
  have he₃ : e p₃ = t • (Q * B - B * Q) := by
    rw [show p₃ = M * A - A * M from rfl, map_sub, map_mul, map_mul, heA, heM,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have he₄ : MvPolynomial.eval y p₄ = B.trace - k := by
    rw [show p₄ = A.trace - MvPolynomial.C (k : ℝ) from rfl, map_sub,
      AddMonoidHom.map_trace, MvPolynomial.eval_C]
    exact congrArg (fun Z : Mat n => Z.trace - (k : ℝ)) heA
  have heq (p : Matrix (Fin n) (Fin n) (Poly (d+n*n))) :
      (∀ f ∈ Set.range (fun a : Fin n × Fin n => p a.1 a.2), MvPolynomial.eval y f = 0) ↔
        e p = 0 := by
    simp only [Set.forall_mem_range, Prod.forall]
    exact ⟨fun h => Matrix.ext fun i j => h i j, fun h i j => congrFun (congrFun h i) j⟩
  change (IsProjector k B ∧ Commute Q B) ↔ y ∈ zeroLocus equations
  change _ ↔ ∀ f ∈ equations, MvPolynomial.eval y f = 0
  simp only [equations, Set.forall_mem_union, heq, Set.forall_mem_singleton, he₁, he₂, he₃, he₄,
    sub_eq_zero, smul_eq_zero, show t ≠ 0 from hq _, false_or, IsProjector, Commute, SemiconjBy]
  tauto

private noncomputable def residualPolynomials {d n : ℕ} (N : Matrix (Fin n) (Fin n) (Poly d))
    (q : Poly d) (P : Mat n) : Fin (n*n) → Poly (d+n*n) := by
  let A := polynomialMatrix (d := d) (n := n)
  let M := liftPolynomialMatrix N
  let C : Matrix (Fin n) (Fin n) (Poly (d+n*n)) := P.map MvPolynomial.C
  let r := MvPolynomial.rename (Fin.castAdd (n*n)) q
  let R := (1 - C)
  let F := r • (A * A - A + C * (A - Aᵀ) * R) + R * (M * A - A * M) * C
  exact fun i => F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem eval_residualPolynomials {d n : ℕ} (N : Matrix (Fin n) (Fin n) (Poly d))
    (q : Poly d) (P : Mat n) (y : Point (d+n*n)) (hq : MvPolynomial.eval (baseCoordinate y) q ≠ 0)
    (i j : Fin n) :
    MvPolynomial.eval y (residualPolynomials N q P (finProdFinEquiv (i,j))) =
      (MvPolynomial.eval (baseCoordinate y) q •
        commutingResidual P (regularMatrix N q (baseCoordinate y)) (matrixCoordinate y)) i j := by
  let A := polynomialMatrix (d := d) (n := n)
  let M := liftPolynomialMatrix N
  let C : Matrix (Fin n) (Fin n) (Poly (d+n*n)) := P.map MvPolynomial.C
  let r := MvPolynomial.rename (Fin.castAdd (n*n)) q
  let R := (1 - C)
  let F := r • (A * A - A + C * (A - Aᵀ) * R) + R * (M * A - A * M) * C
  let e : Matrix (Fin n) (Fin n) (Poly (d+n*n)) →+* Mat n := (MvPolynomial.eval y).mapMatrix
  have heA : e A = matrixCoordinate y := eval_polynomialMatrix y
  have heAt : e Aᵀ = (matrixCoordinate y)ᵀ := congrArg Matrix.transpose heA
  have heC : e C = P := by ext a b; exact MvPolynomial.eval_C _
  have heR : e R = 1 - P := by rw [show R = 1 - C from rfl, map_sub, map_one, heC]
  have heM := eval_liftPolynomialMatrix N q y hq
  change e M = _ at heM
  have hscale (D : Matrix (Fin n) (Fin n) (Poly (d+n*n))) :
      e (r • D) = MvPolynomial.eval (baseCoordinate y) q • e D := by
    ext a b
    change MvPolynomial.eval y (r * D a b) = _
    rw [map_mul, show MvPolynomial.eval y r = MvPolynomial.eval (baseCoordinate y) q from
      MvPolynomial.eval_rename _ _ _]
    rfl
  have hF : e F = MvPolynomial.eval (baseCoordinate y) q •
      commutingResidual P (regularMatrix N q (baseCoordinate y)) (matrixCoordinate y) := by
    unfold F
    rw [map_add, hscale]
    simp only [map_add, map_mul, map_sub, heA, heAt, heC, heR, heM,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add, commutingResidual]
  simp only [residualPolynomials, Equiv.symm_apply_apply]
  exact congrFun (congrFun hF i) j


private noncomputable def matrixEuclidean (n : ℕ) : Euclidean (n*n) ≃L[ℝ] Mat n :=
  (coordinates (n*n)).trans ({
    toFun := fun v i j => v (finProdFinEquiv (i,j))
    invFun := fun A i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    left_inv := by
      intro v
      funext i
      change v (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)) = v i
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    right_inv := by intro A; ext i j; change A _ _ = _; simp only [Equiv.symm_apply_apply]
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  } : (Fin (n*n) → ℝ) ≃ₗ[ℝ] Mat n).toContinuousLinearEquiv

private theorem baseCoordinate_split {d n : ℕ} (z : Euclidean (d+n*n)) :
    baseCoordinate (d := d) (n := n) (coordinates (d+n*n) z) =
      coordinates d (EuclideanSpace.finAddEquivProd z).1 := rfl

private theorem matrixCoordinate_split {d n : ℕ} (z : Euclidean (d+n*n)) :
    matrixCoordinate (d := d) (n := n) (coordinates (d+n*n) z) =
      matrixEuclidean n (EuclideanSpace.finAddEquivProd z).2 := rfl

private theorem polynomialMap_residual {d n : ℕ} (N : Matrix (Fin n) (Fin n) (Poly d))
    (q : Poly d) (P : Mat n) (hq : ∀ x : Point d, MvPolynomial.eval x q ≠ 0)
    (z : Euclidean (d+n*n)) :
    matrixEuclidean n (polynomialMap (residualPolynomials N q P) z) =
      let y := coordinates (d+n*n) z
      MvPolynomial.eval (baseCoordinate y) q •
        commutingResidual P (regularMatrix N q (baseCoordinate y)) (matrixCoordinate y) := by
  ext i j
  change (coordinates (n*n) (polynomialMap (residualPolynomials N q P) z)) (finProdFinEquiv (i,j)) = _
  rw [polynomialMap, ContinuousLinearEquiv.apply_symm_apply]
  exact eval_residualPolynomials N q P _ (hq _) i j

set_option backward.isDefEq.respectTransparency false in
theorem regularCommutingGraph : RegularCommutingGraph := by
  intro d n k N q hq hN y
  let x := baseCoordinate (d := d) (n := n) y.val
  let P := matrixCoordinate (d := d) (n := n) y.val
  let Q := regularMatrix N q x
  change (1 / 2 : ℝ) ∉ spectrum ℝ Q → IsUpperProjector Q P → _
  intro hgap hu
  have hYP : IsProjector k P ∧ Commute Q P := y.property
  have hQt : Qᵀ = Q := regularMatrix_transpose N q hN x
  have hQh : Q.IsHermitian := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQt
  have hgap' : Q ∈ gapDomain n := by
    change (1 / 2 : ℝ) ∉ spectrum ℝ (sym Q)
    rwa [sym_eq_self hQt]
  have hSel : spectralSelection Q = P := by
    unfold spectralSelection
    rw [sym_eq_self hQt]
    exact upperProjector_unique hQh (upperProjector_spec hQh) hu
  let z := (coordinates (d+n*n)).symm y.val
  let s : Euclidean (d+n*n) ≃L[ℝ] Euclidean d × Euclidean (n*n) :=
    EuclideanSpace.finAddEquivProd
  let e := matrixEuclidean n
  let p := residualPolynomials N q P
  have hxz : coordinates d (s z).1 = x := by
    rw [← baseCoordinate_split, ContinuousLinearEquiv.apply_symm_apply]
  have hpz : e (s z).2 = P := by
    rw [← matrixCoordinate_split, ContinuousLinearEquiv.apply_symm_apply]
  let qp : Euclidean (d+n*n) → Mat n := fun w => regularMatrix N q (coordinates d (s w).1)
  have hqp : Continuous qp :=
    (regularMatrix_continuous N q hq).comp ((coordinates d).continuous.comp (s.continuous.fst))
  have hpt : Continuous (fun w : Euclidean (d+n*n) => e (s w).2) :=
    e.continuous.comp s.continuous.snd
  have hqpz : qp z = Q := by change regularMatrix N q (coordinates d (s z).1) = _; rw [hxz]
  have htend : Tendsto (fun w => (qp w, e (s w).2)) (𝓝 z) (𝓝 (Q, P)) := by
    rw [← hqpz, ← hpz]
    exact (hqp.prodMk hpt).continuousAt
  have hlocal := (spectralSelection_local Q hgap').2
  rw [hSel] at hlocal
  have hrank := spectralSelection_rank_near hgap' (show (spectralSelection Q).trace = k by
    rw [hSel, hYP.1.2.2])
  have hup : Tendsto qp (𝓝 z) (𝓝 (qp z)) := hqp.continuousAt
  rw [hqpz] at hup
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ (coordinates (d+n*n)) ⁻¹' regularCommutingLocus k N q ↔
      polynomialMap p w = 0 := by
    filter_upwards [htend.eventually hlocal, hup.eventually hrank] with w hw hr
    let A := e (s w).2
    let B := qp w
    have hwx : baseCoordinate (d := d) (n := n) (coordinates (d+n*n) w) = coordinates d (s w).1 :=
      baseCoordinate_split w
    have hwa : matrixCoordinate (d := d) (n := n) (coordinates (d+n*n) w) = A := matrixCoordinate_split w
    have hBs : Bᵀ = B := regularMatrix_transpose N q hN _
    change commutingResidual P (sym B) A = 0 ↔ A = spectralSelection B at hw
    rw [sym_eq_self hBs] at hw
    change (IsProjector k (matrixCoordinate (d := d) (n := n) (coordinates (d+n*n) w)) ∧
      Commute (regularMatrix N q (baseCoordinate (d := d) (n := n) (coordinates (d+n*n) w)))
        (matrixCoordinate (d := d) (n := n) (coordinates (d+n*n) w))) ↔ _
    rw [hwa, hwx]
    change (IsProjector k A ∧ Commute B A) ↔ _
    have heval := polynomialMap_residual N q P hq w
    change e (polynomialMap p w) = _ at heval
    dsimp only at heval
    rw [hwa, hwx] at heval
    change e (polynomialMap p w) =
      MvPolynomial.eval (coordinates d (s w).1) q • commutingResidual P B A at heval
    have heq : polynomialMap p w = 0 ↔ commutingResidual P B A = 0 := by
      rw [← e.map_eq_zero_iff, heval, smul_eq_zero]
      exact or_iff_right (hq _)
    rw [heq, hw]
    constructor
    · rintro ⟨hA, hAB⟩
      exact hw.mp (commutingResidual_eq_zero hA hAB)
    · intro he
      rw [he]
      have hc : Commute (sym B) (spectralSelection B) :=
        (upperProjector_equations (sym_isHermitian B)).2.2
      rw [sym_eq_self hBs] at hc
      exact ⟨hr, hc⟩
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.mp hnear
  let D := (commutingDerivative P Q).toLinearMap
  have hi : Function.Injective D := commutingDerivative_injective hYP.1 hQh hYP.2 hu
  let L := (LinearEquiv.ofBijective D ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  let R := (LinearEquiv.smulOfNeZero ℝ (Mat n) (MvPolynomial.eval x q) (hq x)).toContinuousLinearEquiv
  let T := ((e.trans L).trans R).trans e.symm
  refine JointGeometry.RealAffine.fullRankLocalEquations y s p 1 U T
    (regularCommutingLocus_algebraic N q hq) (by simp) ?_ hUo hzU hU ?_
  · intro i
    rw [one_mul]
    apply RealAffine.mem_vanishingIdeal.mpr
    intro w hw
    obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hpw : IsProjector k (matrixCoordinate w) ∧
        Commute (regularMatrix N q (baseCoordinate w)) (matrixCoordinate w) := hw
    rw [show p = residualPolynomials N q P from rfl, eval_residualPolynomials N q P w (hq _) a b,
      commutingResidual_eq_zero hpw.1 hpw.2, smul_zero]
    rfl
  · have h0 : HasFDerivAt (commutingResidual P Q) (commutingDerivative P Q) (e (s z).2) := by
      rw [hpz]
      exact commutingResidual_hasFDerivAt P Q
    have hD := h0.comp (s z).2 e.toContinuousLinearMap.hasFDerivAt
    have hR := hD.const_smul (MvPolynomial.eval x q)
    have hFinal := e.symm.toContinuousLinearMap.hasFDerivAt.comp (s z).2 hR
    convert! hFinal using 1
    · funext b
      apply e.injective
      have h := polynomialMap_residual N q P hq (s.symm ((s z).1, b))
      simp only [baseCoordinate_split, matrixCoordinate_split, s, ContinuousLinearEquiv.apply_symm_apply] at h
      change e (polynomialMap p (s.symm ((s z).1, b))) =
        MvPolynomial.eval (coordinates d (s z).1) q •
          commutingResidual P (regularMatrix N q (coordinates d (s z).1)) (e b) at h
      rw [hxz] at h
      exact h.trans (e.apply_symm_apply _).symm

end JointGeometry.SpectralProjector
