import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SpecialLinearQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearCartan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.HomogeneousSpace
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import Batteries.Tactic.OpenPrivate

open Set hiding matrix
open TopologicalSpace Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

noncomputable section

namespace GeoEleven.D01.SpecialLinearQuotient

open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.SpecialLinearQuotient
open Specs.GeoEleven.D01.SpecialLinearCartan (Mat SL slMatrix)
open Specs.GeoEleven.MatrixModels
open Specs.GeoEleven.EmbeddedCharts
open Specs.GeoEleven.AutomorphismLie

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] Specs.GeoEleven.AutomorphismLie.coordinateNorm
  Specs.GeoEleven.AutomorphismLie.coordinateNormedSpace Specs.GeoEleven.AutomorphismLie.endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private det_sl ofDetOne slMatrix_ofDetOne slMatrix_injective endMatrix
  endMatrix_symm_symmetric endMatrix_symm_posDef from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearCartan

variable {n : ℕ}

private theorem transpose_mul_self_eq_one_iff (hn : 1 ≤ n) (g : SL n) :
    (∀ X : SpecialLinearKilling.SLAlgebra n,
      (slMatrix g * X.val * slMatrix g⁻¹).transpose =
        slMatrix g * X.val.transpose * slMatrix g⁻¹) ↔
    (slMatrix g).transpose * slMatrix g = 1 := by
  let A := slMatrix g
  let B := slMatrix g⁻¹
  have hAB : A * B = 1 := by simp [A, B, ← map_mul]
  have hBA : B * A = 1 := by simp [A, B, ← map_mul]
  have ht : A.transpose * B.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hBA
  change (∀ X : SpecialLinearKilling.SLAlgebra n,
    (A * X.val * B).transpose = A * X.val.transpose * B) ↔ A.transpose * A = 1
  constructor
  · intro h
    have hcomm (X : SpecialLinearKilling.SLAlgebra n) :
        Commute X.val.transpose (A.transpose * A) := by
      have e := h X
      simp only [Matrix.transpose_mul] at e
      change X.val.transpose * (A.transpose * A) = (A.transpose * A) * X.val.transpose
      calc
        _ = A.transpose * (B.transpose * (X.val.transpose * A.transpose)) * A := by
          rw [← mul_assoc A.transpose B.transpose, ht, one_mul, mul_assoc]
        _ = A.transpose * (A * X.val.transpose * B) * A := by rw [e]
        _ = (A.transpose * A) * X.val.transpose * (B * A) := by simp only [mul_assoc]
        _ = _ := by rw [hBA, mul_one]
    obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := A.transpose * A) (fun i j hij => by
        let X : SpecialLinearKilling.SLAlgebra n :=
          ⟨Matrix.single j i 1, Matrix.trace_single_eq_of_ne j i 1 hij.symm⟩
        simpa [X, Matrix.transpose_single] using hcomm X)
    have hpos : (A.transpose * A).PosDef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.PosDef.conjTranspose_mul_self A
        (Matrix.mulVec_injective_iff_isUnit.mpr (show IsUnit A from g.val.isUnit))
    let i : Fin n := ⟨0, hn⟩
    have hrpos : 0 < r := by
      have hp := hpos.diag_pos (i := i)
      rw [← hr] at hp
      simpa [Matrix.scalar_apply] using hp
    have hrdet : r ^ n = 1 := by
      have hd := congrArg Matrix.det hr
      simpa [A, Matrix.scalar_apply, det_sl] using hd
    have hr1 := (pow_eq_one_iff_of_nonneg hrpos.le (Nat.ne_of_gt hn)).mp hrdet
    simpa [hr1] using hr.symm
  · intro h X
    have hBt : B = A.transpose := by
      calc
        B = (A.transpose * A) * B := by rw [h, one_mul]
        _ = A.transpose := by rw [mul_assoc, hAB, mul_one]
    simp [hBt, Matrix.transpose_mul, mul_assoc]

open CartanData AdjointPolar in
set_option backward.isDefEq.respectTransparency false in
theorem cartanSO : cartanSOType := by
  intro n hn A c m lg he L e hder d hd a ha
  letI := c
  letI := m
  letI := lg
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ A)
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := SL n)
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
  have hAd (g : SL n) (v : L) :
      (e ((a g).val.val v)).val = slMatrix g * (e v).val * slMatrix g⁻¹ := by
    rw [ha, hder, hder]
    exact GeoEleven.adjoint_of_unitsHom (SLValue n ℝ).subtype
      (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val he.1.1) g v
  ext g
  change (a g).val ∈ compactSubgroupValue d ↔ g.val ∈ SOValue n
  rw [compactSubgroupValue, Subgroup.mem_inf, and_iff_right (a g).property,
    Subgroup.mem_centralizer_singleton_iff]
  have hmSO : g.val ∈ SOValue n ↔ (slMatrix g).transpose * slMatrix g = 1 :=
    (MatrixModels.mem_SO g.val).trans (and_iff_left (det_sl g))
  rw [hmSO]
  rw [eq_comm (a := (a g).val * thetaUnit d), ← transpose_mul_self_eq_one_iff hn g]
  have hcomm : thetaUnit d * (a g).val = (a g).val * thetaUnit d ↔
      ∀ v : L, d.theta ((a g).val.val v) = (a g).val.val (d.theta v) := by
    constructor
    · intro h v
      exact congrArg (fun u : (End L)ˣ => u.val v) h
    · intro h
      apply Units.ext
      exact DFunLike.ext _ _ h
  rw [hcomm]
  constructor
  · intro h X
    obtain ⟨v, rfl⟩ := e.surjective X
    have hv := congrArg (fun w : L => (e w).val) (h v)
    rw [hd, hAd, hAd, hd, mul_neg, neg_mul] at hv
    exact neg_injective hv
  · intro h v
    apply e.injective
    apply Subtype.ext
    change (e (d.theta ((a g).val.val v))).val = (e ((a g).val.val (d.theta v))).val
    rw [hd, hAd, hAd, hd, mul_neg, neg_mul, h]

private def symmetricToEnd (n : ℕ) :
    symmetric n →L[ℝ] Specs.GeoEleven.PositiveLogSmooth.symmetricEnd (EuclideanSpace ℝ (Fin n)) :=
  (((endMatrix n).symm.toLinearEquiv.toLinearMap.comp (symmetric n).subtype).codRestrict _
    (fun M => (endMatrix_symm_symmetric M.val).mpr M.property)).toContinuousLinearMap

private theorem positive_isOpen (n : ℕ) : IsOpen (positive n) := by
  have h := SymmetricMatrixExponential.isOpenPositiveDefinite (E := EuclideanSpace ℝ (Fin n))
  convert h.preimage (symmetricToEnd n).continuous using 1
  ext M
  exact (endMatrix_symm_posDef M.val).symm

private theorem positiveInclusion_deriv (h : IsOpen (positive n))
    (x : (⟨positive n, h⟩ : Opens (symmetric n))) :
    mfderiv 𝓘(ℝ, symmetric n) 𝓘(ℝ, symmetric n)
      (Subtype.val : (⟨positive n, h⟩ : Opens (symmetric n)) → symmetric n) x =
      ContinuousLinearMap.id ℝ (symmetric n) := by
  have he : (extChartAt 𝓘(ℝ, symmetric n) x :
      (⟨positive n, h⟩ : Opens (symmetric n)) → symmetric n) = Subtype.val := rfl
  rw [← he]
  exact mfderiv_extChartAt_self

private theorem determinant_smooth (h : IsOpen (positive n)) :
    ContMDiff 𝓘(ℝ, symmetric n) 𝓘(ℝ, ℝ) ∞ (determinant h) :=
  ((SpecialLinear.det_contDiff n ℝ).comp (symmetric n).subtypeL.contDiff).contMDiff.comp
    contMDiff_subtype_val

private theorem determinant_regular (hn : 1 ≤ n) (h : IsOpen (positive n))
    (x : positiveDetOne h) :
    Function.Surjective (mfderiv 𝓘(ℝ, symmetric n) 𝓘(ℝ, ℝ) (determinant h) x.val) := by
  let U : Opens (symmetric n) := ⟨positive n, h⟩
  let f : symmetric n → ℝ := fun X => X.val.det
  have hf : ContDiff ℝ ∞ f :=
    (SpecialLinear.det_contDiff n ℝ).comp (symmetric n).subtypeL.contDiff
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, symmetric n)) (I' := 𝓘(ℝ, symmetric n))
    (I'' := 𝓘(ℝ, ℝ)) x.val (hf.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ, symmetric n)) (U := U) (n := ∞) x.val).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, symmetric n) 𝓘(ℝ, ℝ) (determinant h) x.val = _ at hcomp
  rw [positiveInclusion_deriv, mfderiv_eq_fderiv] at hcomp
  have hcomp' : mfderiv 𝓘(ℝ, symmetric n) 𝓘(ℝ, ℝ) (determinant h) x.val =
      (fderiv ℝ f x.val.val).comp (ContinuousLinearMap.id ℝ (symmetric n)) := hcomp
  rw [ContinuousLinearMap.comp_id] at hcomp'
  rw [hcomp']
  have hx : x.val.val.val.det = 1 := x.property
  have hline : HasDerivAt (fun t : ℝ => f (t • x.val.val)) (n : ℝ) 1 := by
    convert (hasDerivAt_pow n (1 : ℝ)) using 1
    · funext t
      change (t • x.val.val.val).det = _
      simp [hx]
    · simp
  let L : ℝ →L[ℝ] symmetric n :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight x.val.val
  have hcalc := (hf.differentiable (by simp) (L 1)).hasFDerivAt.comp
    (1 : ℝ) L.hasFDerivAt
  have hdir := DFunLike.congr_fun (hcalc.unique hline.hasFDerivAt) (1 : ℝ)
  have hnonzero : fderiv ℝ f x.val.val x.val.val = (n : ℝ) := by
    simpa [L] using hdir
  change Function.Surjective (fun y : symmetric n => (fderiv ℝ f x.val.val y : ℝ))
  intro t
  refine ⟨(t / (n : ℝ)) • x.val.val, ?_⟩
  change fderiv ℝ f x.val.val ((t / (n : ℝ)) • x.val.val) = t
  rw [map_smul, hnonzero, smul_eq_mul, div_mul_cancel₀]
  exact_mod_cast Nat.ne_of_gt hn


private theorem mem_orthogonal (g : SL n) :
    g ∈ orthogonal n ↔ (slMatrix g).transpose * slMatrix g = 1 := by
  change g.val ∈ SOValue n ↔ _
  exact (MatrixModels.mem_SO g.val).trans (and_iff_left (det_sl g))

private theorem orthogonal_closed (n : ℕ) : IsClosed (orthogonal n : Set (SL n)) := by
  have he := (MatrixModels.subgroupMatrixVal_isEmbedding (SLValue n ℝ)).continuous
  have ht := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.continuous_of_finiteDimensional
  convert isClosed_eq ((ht.comp he).matrix_mul he) (continuous_const (y := (1 : Mat n))) using 1
  ext g
  exact mem_orthogonal g

private def gram (g : SL n) : Mat n := slMatrix g * (slMatrix g).transpose

private theorem gram_posDef (g : SL n) : (gram g).PosDef := by
  rw [gram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_iff_isUnit.mpr (show IsUnit (slMatrix g) from g.val.isUnit))

private theorem gram_mul (x y : SL n) :
    gram (x * y) = slMatrix x * gram y * (slMatrix x).transpose := by
  simp [gram, map_mul, Matrix.transpose_mul, mul_assoc]

private theorem gram_eq_iff (x y : SL n) :
    gram x = gram y ↔ (x : SL n ⧸ orthogonal n) = y := by
  rw [QuotientGroup.eq, mem_orthogonal, ← mul_eq_one_comm]
  change gram x = gram y ↔ gram (x⁻¹ * y) = 1
  constructor
  · intro h
    rw [gram_mul, ← h, ← gram_mul, inv_mul_cancel]
    simp [gram]
  · intro h
    have e := gram_mul x (x⁻¹ * y)
    rw [mul_inv_cancel_left, h, mul_one] at e
    exact e.symm

private def gramInLevel (h : IsOpen (positive n)) (g : SL n) : positiveDetOne h :=
  ⟨⟨⟨gram g, (Matrix.isHermitian_iff_isSymm.mp (gram_posDef g).1).eq⟩, gram_posDef g⟩,
    by change (gram g).det = 1; simp [gram, det_sl]⟩

private theorem matrix_injective {h : IsOpen (positive n)} :
    Function.Injective (matrix (h := h)) :=
  fun _ _ hxy => Subtype.ext (Subtype.ext (Subtype.ext hxy))

private def symmetrize (n : ℕ) : Mat n →L[ℝ] symmetric n :=
  ((2 : ℝ)⁻¹ • (LinearMap.id + (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap))
    |>.codRestrict (symmetric n) (fun M => by
      change (((2 : ℝ)⁻¹) • (M + M.transpose)).transpose = _
      simp [Matrix.transpose_smul, Matrix.transpose_add, add_comm])
    |>.toContinuousLinearMap

private theorem symmetrize_apply_of_symm (M : Mat n) (hM : M.transpose = M) :
    symmetrize n M = ⟨M, hM⟩ := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • (M + M.transpose) = M
  rw [hM, ← two_smul ℝ M, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

private def rootMatrix {h : IsOpen (positive n)} (Q : positiveDetOne h) : Mat n :=
  endMatrix n (Specs.GeoEleven.PositiveLogSmooth.positiveSqrtValue
    ((symmetricToEnd n Q.val.val).val) ((endMatrix_symm_posDef (matrix Q)).mpr Q.val.property))

private theorem rootMatrix_spec {h : IsOpen (positive n)} (Q : positiveDetOne h) :
    (rootMatrix Q).PosDef ∧ (rootMatrix Q)^2 = matrix Q ∧
      ∀ P : Mat n, P.PosDef → P ^ 2 = matrix Q → P = rootMatrix Q := by
  let L := (endMatrix n).symm (matrix Q)
  have hL := (endMatrix_symm_posDef (matrix Q)).mpr Q.val.property
  obtain ⟨hp, hsq, hu⟩ := PositiveLogSmooth.positiveSqrtUnique L hL
  refine ⟨(endMatrix_symm_posDef _).mp ?_, ?_, ?_⟩
  · simpa [rootMatrix, symmetricToEnd] using hp
  · change endMatrix n (Specs.GeoEleven.PositiveLogSmooth.positiveSqrtValue L hL) ^ 2 = matrix Q
    simpa only [L, map_pow, AlgEquiv.apply_symm_apply] using congrArg (endMatrix n) hsq
  · intro P hP he
    apply (endMatrix n).symm.injective
    rw [show (endMatrix n).symm (rootMatrix Q) =
      Specs.GeoEleven.PositiveLogSmooth.positiveSqrtValue L hL from
        AlgEquiv.symm_apply_apply _ _]
    apply hu _ ((endMatrix_symm_posDef _).mpr hP)
    simpa only [map_pow] using congrArg (endMatrix n).symm he

private theorem rootMatrix_det {h : IsOpen (positive n)} (Q : positiveDetOne h) :
    (rootMatrix Q).det = 1 := by
  have hQ : (matrix Q).det = 1 := Q.property
  obtain ⟨hp, hsq, _⟩ := rootMatrix_spec Q
  have e := congrArg Matrix.det hsq
  rw [Matrix.det_pow, hQ] at e
  exact (pow_eq_one_iff_of_nonneg hp.det_pos.le (by decide : (2 : ℕ) ≠ 0)).mp e

private def rootSL {h : IsOpen (positive n)} (Q : positiveDetOne h) : SL n :=
  ofDetOne (rootMatrix Q) (rootMatrix_det Q)

private theorem gram_root {h : IsOpen (positive n)} (Q : positiveDetOne h) :
    gram (rootSL Q) = matrix Q := by
  obtain ⟨hp, hsq, _⟩ := rootMatrix_spec Q
  simpa [gram, rootSL, slMatrix_ofDetOne, (Matrix.isHermitian_iff_isSymm.mp hp.1).eq, pow_two]
    using hsq

open Specs.GeoEleven.MatrixGL in
set_option backward.isDefEq.respectTransparency false in
theorem quotient : quotientType := by
  intro n hn A B D H
  obtain ⟨c, hc, hm, hg, _, he, e, hder⟩ := SpecialLinear.specialLinearGeometry n ℝ hn
  letI : ChartedSpace A (SL n) := c
  letI : IsManifold 𝓘(ℝ, A) ∞ (SL n) := hm
  letI : LieGroup 𝓘(ℝ, A) ∞ (SL n) := hg
  refine ⟨c, hc, hm, hg, ?_⟩
  letI : SecondCountableTopology (SL n) :=
    (MatrixModels.subgroupMatrixVal_isEmbedding (SLValue n ℝ)).secondCountableTopology
  obtain ⟨ht2, hsecond, _, F, _, _, cq, hmq, _, hq⟩ :=
    GeoEleven.exists_homogeneousSpace (E := A) H (orthogonal_closed n)
  letI := ht2
  letI := hsecond
  letI := cq
  letI := hmq
  refine ⟨F, cq, hmq, hq, ?_⟩
  let h := positive_isOpen n
  let U : Opens (symmetric n) := ⟨positive n, h⟩
  obtain ⟨s, hs, hms, hi, _⟩ := GeoEleven.regularFiber (E := symmetric n) (F := ℝ) (determinant h) 1
    (determinant_smooth h) (determinant_regular hn h)
  letI := s
  letI := hms
  let IX := 𝓘(ℝ, symmetric n)
  let IM := 𝓘(ℝ, Mat n)
  let IS := 𝓘(ℝ, D)
  let IG := 𝓘(ℝ, A)
  let IQ := 𝓘(ℝ, F)
  let S := positiveDetOne h
  let j : S → U := Subtype.val
  let v : U → symmetric n := Subtype.val
  have hv : ContMDiff IX IX ∞ v := contMDiff_subtype_val
  have hvj : ContMDiff IS IX ∞ (v ∘ j) := hv.comp hi.1.1
  have hM : ContMDiff IS IM ∞ (matrix (h := h)) :=
    (symmetric n).subtypeL.contDiff.contMDiff.comp hvj
  have hEmb : SmoothEmbedding IS IM (matrix (h := h)) := by
    refine ⟨⟨hM, fun Q => ?_⟩,
      Topology.IsEmbedding.subtypeVal.comp
        (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)⟩
    have hsub : ContMDiff IX IM ∞ (symmetric n).subtypeL :=
      (symmetric n).subtypeL.contDiff.contMDiff
    have h₁ := mfderiv_comp Q (hsub.mdifferentiableAt (by simp)) (hvj.mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp Q (hv.mdifferentiableAt (by simp))
      (hi.1.1.mdifferentiableAt (by simp))
    change Function.Injective (mfderiv IS IM ((symmetric n).subtypeL ∘ (v ∘ j)) Q)
    rw [h₁, h₂, positiveInclusion_deriv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change Function.Injective
      (fun u : D => ((symmetric n).subtypeL (mfderiv IS IX j Q u) : Mat n))
    exact Subtype.val_injective.comp (hi.1.2 Q)
  refine ⟨h, s, hs, hms, hEmb, ?_⟩
  have hgSmooth : ContMDiff IG IS ∞ (gramInLevel h) := by
    have ht : ContMDiff IM IM ∞ (Matrix.transpose : Mat n → Mat n) :=
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap.contDiff.contMDiff
    have hmul : ContDiff ℝ ∞ (fun p : Mat n × Mat n => p.1 * p.2) := contDiff_mul
    have hG : ContMDiff IG IM ∞ (gram (n := n)) :=
      hmul.contMDiff.comp (he.1.1.prodMk_space (ht.comp he.1.1))
    have hG' := (symmetrize n).contDiff.contMDiff.comp hG
    have hf : ContMDiff IG IX ∞ (j ∘ gramInLevel h) := by
      apply (ContMDiff.subtypeVal_comp_iff U _).mp
      convert hG' using 1
      funext g
      exact (symmetrize_apply_of_symm (gram g)
        (Matrix.isHermitian_iff_isSymm.mp (gram_posDef g).1).eq).symm
    exact fun g => GeoEleven.embeddedSliceFactor hs (gramInLevel h) g (hf g)
  obtain ⟨f, ⟨hf, hfm⟩, _⟩ := GeoEleven.cosetDescend H hq (gramInLevel h) hgSmooth
    (fun x y hxy => matrix_injective ((gram_eq_iff x y).mpr hxy))
  have hfm' (g : SL n) : matrix (f (QuotientGroup.mk g)) = gram g :=
    congrArg matrix (congrFun hfm g)
  have hroot : ContMDiff IS IG ∞ (rootSL (h := h)) := by
    let L := symmetricToEnd n ∘ (v ∘ j)
    have hL := (symmetricToEnd n).contDiff.contMDiff.comp hvj
    have hsqrt := PositiveLogSmooth.positiveSqrtSmooth (E := EuclideanSpace ℝ (Fin n))
    have hr := hsqrt.contMDiffOn.comp_contMDiff hL
      (fun Q => (endMatrix_symm_posDef (matrix Q)).mpr Q.val.property)
    have hr' := (endMatrix n).toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff.contMDiff.comp
      hr
    have hmat : ContMDiff IS IM ∞ (rootMatrix (h := h)) := by
      refine hr'.congr ?_
      intro Q
      have hp : Specs.GeoEleven.SymmetricMatrixExponential.PositiveDefiniteValue
          ((symmetricToEnd n (v (j Q))).val) :=
        (endMatrix_symm_posDef (matrix Q)).mpr Q.val.property
      dsimp [L, rootMatrix]
      rw [dite_eq_left hp]
    have hunits : ContMDiff IS IM ∞ ((SLValue n ℝ).subtype ∘ rootSL (h := h)) := by
      apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      have heq : (Units.val : GLValue n ℝ → Mat n) ∘
          ((SLValue n ℝ).subtype ∘ rootSL (h := h)) = rootMatrix := by
        funext Q
        exact slMatrix_ofDetOne (rootMatrix Q) (rootMatrix_det Q)
      rw [heq]
      exact hmat
    letI : SecondCountableTopology (GLValue n ℝ) :=
      (MatrixModels.matrixVal_isOpenEmbedding n ℝ).isEmbedding.secondCountableTopology
    exact fun Q => GeoEleven.embeddedSliceFactor hc rootSL Q (hunits Q)
  let r : S → SL n ⧸ H := QuotientGroup.mk ∘ rootSL
  have hr : ContMDiff IS IQ ∞ r := hq.1.comp hroot
  have hright (Q : S) : f (r Q) = Q :=
    matrix_injective ((hfm' _).trans (gram_root Q))
  have hleft (y : SL n ⧸ H) : r (f y) = y := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact (gram_eq_iff _ _).mp ((gram_root _).trans (hfm' _))
  let equiv : (SL n ⧸ H) ≃ₘ⟮IQ, IS⟯ S :=
    { toEquiv := ⟨f, r, hleft, hright⟩
      contMDiff_toFun := hf
      contMDiff_invFun := hr }
  refine ⟨equiv, hfm', fun Q => ?_⟩
  obtain ⟨hp, hsq, hu⟩ := rootMatrix_spec Q
  exact ⟨rootSL Q, by simpa [rootSL, slMatrix_ofDetOne] using hp,
    by simpa [rootSL, slMatrix_ofDetOne] using hsq,
    fun P hP heq => (hu P hP heq).trans (slMatrix_ofDetOne _ _).symm, rfl⟩

end GeoEleven.D01.SpecialLinearQuotient
