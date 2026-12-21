import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SpecialLinearCartan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.SpecialLinear
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SORotations
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.PositiveLogSmooth
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Order.Star.Real

open scoped Matrix.Norms.Operator InnerProductSpace
open Matrix NormedSpace

noncomputable section

namespace GeoEleven.D01.SpecialLinearCartan

open Specs.GeoEleven.D01.SpecialLinearCartan
open Specs.GeoEleven.D01.SpecialLinearKilling (SLAlgebra)
open Specs.GeoEleven.MatrixModels
open Specs.GeoEleven.SymmetricMatrixExponential
open Specs.GeoEleven.PositiveLogSmooth (positiveSqrtValue)

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem cartan : cartanType := by
  intro n hn
  constructor
  · obtain ⟨c, hc, hm, hg, _, he, e, h⟩ :=
      SpecialLinear.specialLinearGeometry n ℝ hn
    exact ⟨c, hc, hm, hg, he, e, h⟩
  · obtain ⟨d, hd, hk⟩ := SpecialLinearKilling.cartanData n hn
    refine ⟨d, hd, hk, fun X => ?_⟩
    rw [Specs.GeoEleven.D01.CartanData.pValue, Module.End.mem_eigenspace_iff]
    constructor
    · intro h
      change d.theta X = (-1 : ℝ) • X at h
      rw [neg_one_smul] at h
      have h' : (d.theta X).val = -(X.val) := congrArg Subtype.val h
      exact neg_injective ((hd X).symm.trans h')
    · intro h
      apply Subtype.ext
      change (d.theta X).val = (((-1 : ℝ) • X : SLAlgebra n)).val
      simp [hd, h]

private theorem det_sl (g : SL n) : (slMatrix g).det = 1 :=
  (MatrixModels.mem_SL g.val).mp g.property

private def unitOfDetOne (A : Mat n) (hA : A.det = 1) : (Mat n)ˣ :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (hA ▸ isUnit_one) |>.unit

@[simp]
private theorem unitOfDetOne_val (A : Mat n) (hA : A.det = 1) :
    (unitOfDetOne A hA : Mat n) = A :=
  IsUnit.unit_spec _

private def ofDetOne (A : Mat n) (hA : A.det = 1) : SL n :=
  ⟨unitOfDetOne A hA, (MatrixModels.mem_SL _).mpr (by
    change (↑(unitOfDetOne A hA) : Mat n).det = 1
    simpa only [unitOfDetOne_val] using hA)⟩

@[simp]
private theorem slMatrix_ofDetOne (A : Mat n) (hA : A.det = 1) :
    slMatrix (ofDetOne A hA) = A :=
  unitOfDetOne_val A hA

private theorem slMatrix_injective : Function.Injective (slMatrix (n := n)) :=
  (MatrixModels.subgroupMatrixVal_isEmbedding (SLValue n ℝ)).injective

private def matrixGroupEquiv (n : ℕ) : SL n ≃* Matrix.SpecialLinearGroup (Fin n) ℝ where
  toFun g := ⟨slMatrix g, det_sl g⟩
  invFun g := ofDetOne g.val g.prop
  left_inv _ := slMatrix_injective (slMatrix_ofDetOne _ _)
  right_inv _ := Subtype.ext (slMatrix_ofDetOne _ _)
  map_mul' a b := Subtype.ext (map_mul slMatrix a b)

theorem oneSubsingleton : oneSubsingletonType :=
  (matrixGroupEquiv 1).injective.subsingleton

theorem centerScalar : centerScalarType := by
  intro n _ g
  let e := matrixGroupEquiv n
  have hcenter : g ∈ Subgroup.center (SL n) ↔
      e g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro h a
      obtain ⟨b, rfl⟩ := e.surjective a
      simpa only [map_mul] using congrArg e (h b)
    · intro h b
      apply e.injective
      simpa only [map_mul] using h (e b)
  rw [hcenter, Matrix.SpecialLinearGroup.mem_center_iff]
  simp only [Fintype.card_fin, eq_comm (a := Matrix.scalar (Fin n) _)]
  rfl

theorem centerFinite : centerFiniteType := by
  intro n _
  let e := matrixGroupEquiv n
  have hm : ∀ g ∈ Subgroup.center (SL n),
      e g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
    intro g hg
    apply Subgroup.mem_center_iff.mpr
    intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    simpa only [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hg b)
  let : NeZero (max (Fintype.card (Fin n)) 1) := ⟨by simp⟩
  exact Finite.of_injective
    (fun g : Subgroup.center (SL n) =>
      Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity ⟨e g.val, hm g.val g.property⟩)
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val
      (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity.injective h))))

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def endMatrix (n : ℕ) : (E n →L[ℝ] E n) ≃ₐ[ℝ] Mat n :=
  (Module.End.toContinuousLinearMap (E n)).symm.trans
    (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

private theorem endMatrix_symm_toLinearMap (M : Mat n) :
    ((endMatrix n).symm M).toLinearMap = M.toEuclideanLin := rfl

private theorem endMatrix_symm_symmetric (M : Mat n) :
    ((endMatrix n).symm M).toLinearMap.IsSymmetric ↔ M.transpose = M := by
  rw [endMatrix_symm_toLinearMap, LinearMap.isSymmetric_iff_isSelfAdjoint]
  change star M.toEuclideanLin = M.toEuclideanLin ↔ _
  rw [LinearMap.star_eq_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin.injective.eq_iff]

private theorem endMatrix_symm_posDef (M : Mat n) :
    PositiveDefiniteValue ((endMatrix n).symm M) ↔ M.PosDef := by
  rw [PositiveDefiniteValue, Matrix.posDef_iff_dotProduct_mulVec,
    endMatrix_symm_symmetric, Matrix.isHermitian_iff_isSymm]
  have he (x : E n) :
      ⟪(endMatrix n).symm M x, x⟫_ℝ =
        star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change WithLp.ofLp x ⬝ᵥ star (WithLp.ofLp (M.toEuclideanLin x)) = _
    simp [Matrix.toLpLin_apply, star_trivial]
  refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · simpa only [he, WithLp.ofLp_toLp] using h (WithLp.toLp 2 x) (by simpa using hx)
  · rw [he]
    exact h (by simpa using hx)

private theorem endMatrix_exp (L : E n →L[ℝ] E n) :
    endMatrix n (exp L) = exp (endMatrix n L) := by
  let : NormedAlgebra ℚ (E n →L[ℝ] E n) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact map_exp (endMatrix n)
    (endMatrix n).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional L

private theorem det_exp_of_symmetric (M : Mat n) (hM : M.transpose = M) :
    (exp M).det = Real.exp M.trace := by
  let L := (endMatrix n).symm M
  have he : (endMatrix n).symm (exp M) = exp L := by
    apply (endMatrix n).injective
    rw [AlgEquiv.apply_symm_apply, endMatrix_exp]
    simp only [L, AlgEquiv.apply_symm_apply]
  have hL := SymmetricMatrixExponential.detExp L ((endMatrix_symm_symmetric M).mpr hM)
  rw [← he] at hL
  dsimp only [L] at hL
  simpa only [ContinuousLinearMap.det, endMatrix_symm_toLinearMap,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.trace_toLin_eq] using hL

private theorem positivePolarFactor (A : Mat n) (hA : A.det = 1) :
    ∃ (P H : Mat n),
      P.PosDef ∧ P.det = 1 ∧ P ^ 2 = A * A.transpose ∧
      (∀ Q : Mat n, Q.PosDef → Q ^ 2 = A * A.transpose → Q = P) ∧
      H.transpose = H ∧ H.trace = 0 ∧ exp H = P := by
  let U := A * A.transpose
  have hU : U.PosDef := by
    change (A * A.transpose).PosDef
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    apply Matrix.PosDef.mul_conjTranspose_self
    exact Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (hA ▸ isUnit_one))
  let L := (endMatrix n).symm U
  have hL : PositiveDefiniteValue L := (endMatrix_symm_posDef _).mpr hU
  let H := endMatrix n ((2 : ℝ)⁻¹ • positiveLogValue L hL)
  let P := endMatrix n (positiveSqrtValue L hL)
  obtain ⟨hp, hp2, huniq⟩ := PositiveLogSmooth.positiveSqrtUnique L hL
  have hp' : P.PosDef := (endMatrix_symm_posDef P).mp (by simpa [P] using hp)
  have hp2' : P ^ 2 = U := by
    have h := congrArg (endMatrix n) hp2
    change endMatrix n ((positiveSqrtValue L hL) ^ 2) =
      endMatrix n ((endMatrix n).symm U) at h
    simpa only [map_pow, AlgEquiv.apply_symm_apply] using h
  have hdet : P.det = 1 := by
    have h := congrArg Matrix.det hp2'
    simp only [U, Matrix.det_pow, Matrix.det_mul, Matrix.det_transpose, hA, mul_one] at h
    exact (pow_eq_one_iff_of_nonneg hp'.det_pos.le (by decide : (2 : ℕ) ≠ 0)).mp h
  have hsymm : H.transpose = H := by
    apply (endMatrix_symm_symmetric H).mp
    have hlog := (SymmetricMatrixExponential.positiveLogInverse
      (E := E n)).1 L hL
    simpa [H] using (hlog.1.smul (c := (2 : ℝ)⁻¹) (by simp))
  have hexp : exp H = P := (endMatrix_exp _).symm
  have htrace : H.trace = 0 := by
    apply Real.exp_injective
    rw [← det_exp_of_symmetric H hsymm, hexp, hdet, Real.exp_zero]
  refine ⟨P, H, hp', hdet, hp2', ?_, hsymm, htrace, hexp⟩
  intro Q hQ hQ2
  apply (endMatrix n).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  apply huniq _ ((endMatrix_symm_posDef Q).mpr hQ)
  simpa only [map_pow] using congrArg (endMatrix n).symm hQ2

theorem polar : polarType := by
  intro n _ g
  obtain ⟨P, H, hP, hdet, hP2, huniq, hH, htr, hexp⟩ :=
    positivePolarFactor (slMatrix g) (det_sl g)
  let p := ofDetOne P hdet
  let k := p⁻¹ * g
  have hk : k.val ∈ SOValue n := by
    apply (MatrixModels.mem_SO _).mpr
    refine ⟨mul_eq_one_comm.mp ?_, det_sl k⟩
    change slMatrix k * (slMatrix k).transpose = 1
    let B := slMatrix p⁻¹
    have hBP : B * P = 1 := by
      rw [← slMatrix_ofDetOne P hdet]
      change slMatrix p⁻¹ * slMatrix p = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    have hks : slMatrix k = B * slMatrix g := map_mul slMatrix _ _
    have hPt : P.transpose = P := (Matrix.isHermitian_iff_isSymm.mp hP.1).eq
    have hPB : P * B.transpose = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_one, hPt] using
        congrArg Matrix.transpose hBP
    calc
      slMatrix k * (slMatrix k).transpose = B * (slMatrix g * (slMatrix g).transpose) * B.transpose := by
        rw [hks, Matrix.transpose_mul]
        simp only [mul_assoc]
      _ = (B * P) * (P * B.transpose) := by rw [← hP2, pow_two]; simp only [mul_assoc]
      _ = 1 := by rw [hBP, hPB, mul_one]
  refine ⟨P, H, ⟨k.val, hk⟩, hP, hdet, hP2, huniq, hH, htr, hexp, ?_⟩
  change slMatrix g = P * slMatrix k
  rw [← slMatrix_ofDetOne P hdet]
  change slMatrix g = slMatrix p * slMatrix (p⁻¹ * g)
  rw [← map_mul, mul_inv_cancel_left]

private theorem slMatrix_continuous_iff {X : Type*} [TopologicalSpace X] (f : X → SL n) :
    Continuous (fun x => slMatrix (f x)) ↔ Continuous f :=
  (MatrixModels.subgroupMatrixVal_isEmbedding (SLValue n ℝ)).isInducing.continuous_iff.symm

private def logPath (H : Mat n) (hH : H.transpose = H) (htr : H.trace = 0)
    (t : ℝ) : SL n :=
  ofDetOne (exp (t • H)) (by
    rw [det_exp_of_symmetric _ (by simp [Matrix.transpose_smul, hH]),
      Matrix.trace_smul, htr, smul_zero, Real.exp_zero])

theorem pathConnected : pathConnectedType := by
  intro n hn
  have joinOne (g : SL n) : Joined 1 g := by
    by_cases h : n = 1
    · subst n
      let : Subsingleton (SL 1) := oneSubsingleton
      rw [Subsingleton.elim g 1]
    obtain ⟨P, H, k, _, _, _, _, hH, htr, hexp, hg⟩ := polar n hn g
    let : PathConnectedSpace (SO n) := specialOrthogonal_pathConnected n hn
    let inclusion := specialIsometryToSLValue n ℝ
    have hi : Continuous inclusion := continuous_subtype_val.subtype_mk _
    have h₁ : Joined 1 (inclusion k) := by
      simpa only [map_one] using (PathConnectedSpace.joined (1 : SO n) k).map hi
    let f : ℝ → SL n := fun t => logPath H hH htr t * inclusion k
    have hf : Continuous f := (slMatrix_continuous_iff _).mp (by
      change Continuous (fun t : ℝ => slMatrix (logPath H hH htr t * inclusion k))
      simp only [map_mul, logPath, slMatrix_ofDetOne]
      exact (exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mul
        continuous_const)
    have h₀ : f 0 = inclusion k := slMatrix_injective (by
      simp [f, logPath])
    have h₁' : f 1 = g := slMatrix_injective (by
      simp only [f, map_mul, logPath, slMatrix_ofDetOne, one_smul, hexp]
      change P * soMatrix k = slMatrix g
      exact hg.symm)
    have h₂ : Joined (f 0) (f 1) := (PathConnectedSpace.joined (0 : ℝ) 1).map hf
    rw [h₀, h₁'] at h₂
    exact h₁.trans h₂
  exact ⟨⟨1⟩, fun g g' => (joinOne g).symm.trans (joinOne g')⟩

end GeoEleven.D01.SpecialLinearCartan
