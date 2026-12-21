import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.QuaternionAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SU2Sphere
import Batteries.Tactic.OpenPrivate

open scoped Quaternion ContDiff Manifold Matrix Matrix.Norms.Operator
open Function

namespace GeoEleven.QuaternionAction

open Specs.GeoEleven.QuaternionAction Specs.GeoEleven.QuaternionMatrices
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.IsometryMatrices
open Specs.GeoEleven.ClassicalGroups Specs.GeoEleven.SpecialIsometries

noncomputable section

abbrev conjugationMatrix : conjugationMatrixType :=
  Specs.GeoEleven.QuaternionAction.conjugationMatrix

abbrev commutatorMatrix : commutatorMatrixType :=
  Specs.GeoEleven.QuaternionAction.commutatorMatrix

private theorem imaginaryCoordinates_roundTrip (v : Fin 3 → ℝ) :
    imaginaryCoordinates (imaginaryQuaternion v) = v := by
  funext i
  fin_cases i <;> rfl

private theorem imaginaryQuaternion_roundTrip {v : ℍ} (hv : v.re = 0) :
    imaginaryQuaternion (imaginaryCoordinates v) = v := by
  ext <;> simp [imaginaryQuaternion, imaginaryCoordinates, hv]

private theorem conjugate_pure (q v : ℍ) (hv : v.re = 0) :
    (q * v * star q).re = 0 := by
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hv]
  ring

local macro "coordinates" : tactic =>
  `(tactic| simp [Specs.GeoEleven.QuaternionAction.conjugationMatrix,
    Specs.GeoEleven.QuaternionAction.commutatorMatrix,
    imaginaryCoordinates, imaginaryQuaternion, imaginaryBasisVector, Pi.single_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul])

private theorem conjugation_mulVec (q : ℍ) (v : Fin 3 → ℝ) :
    conjugationMatrix q *ᵥ v = imaginaryCoordinates (q * imaginaryQuaternion v * star q) := by
  funext i
  fin_cases i <;> coordinates <;> ring

theorem quaternionConjugationIsometry : quaternionConjugationIsometryType := by
  intro q v hv
  have hp := conjugate_pure (q : ℍ) v hv
  refine ⟨hp, ?_, ?_⟩
  · rw [norm_mul, norm_mul, Quaternion.norm_star, norm_eq_of_mem_sphere, one_mul, mul_one]
  · rw [conjugation_mulVec, imaginaryQuaternion_roundTrip hv, imaginaryQuaternion_roundTrip hp]

theorem quaternionCommutatorAction : quaternionCommutatorActionType := by
  intro u v hu hv
  ext
  · change 0 = (u * v - v * u).re
    simp [Quaternion.re_mul, hu, hv]
    ring
  all_goals
    simp only [imaginaryQuaternion]
    coordinates <;> ring

private theorem conjugation_one : conjugationMatrix (1 : ℍ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> coordinates

private theorem conjugation_neg (q : ℍ) : conjugationMatrix (-q) = conjugationMatrix q := by
  ext i j
  simp [Specs.GeoEleven.QuaternionAction.conjugationMatrix]

private theorem conjugation_mul (q r : ℍ) :
    conjugationMatrix (q * r) = conjugationMatrix q * conjugationMatrix r := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, conjugation_mulVec, conjugation_mulVec,
    conjugation_mulVec, imaginaryQuaternion_roundTrip (conjugate_pure r _
      (show (imaginaryQuaternion _).re = 0 from rfl)), star_mul]
  simp only [mul_assoc]

private theorem normSq_unit (q : UnitQuaternion) : Quaternion.normSq (q : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere, mul_one]

private theorem conjugation_gram (q : ℍ) :
    (conjugationMatrix q)ᵀ * conjugationMatrix q = Quaternion.normSq q ^ 2 • (1 : Mat₃) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (coordinates <;> (try simp only [Quaternion.normSq_def']) <;> ring)

private theorem conjugation_orthogonal (q : UnitQuaternion) :
    (conjugationMatrix (q : ℍ))ᵀ * conjugationMatrix (q : ℍ) = 1 := by
  rw [conjugation_gram, normSq_unit, one_pow, one_smul]

private def coordinateLinear (i : Fin 3) : ℍ →ₗ[ℝ] ℝ where
  toFun := fun q => imaginaryCoordinates q i
  map_add' q r := by fin_cases i <;> rfl
  map_smul' a q := by fin_cases i <;> rfl

private def quaternionStar : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' := Quaternion.star_smul

private def matrixAssembly : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat₃ :=
  (show (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] Mat₃ from
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem conjugation_contDiff : ContDiff ℝ ∞ conjugationMatrix := by
  apply matrixAssembly.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ∞ (coordinateLinear i ∘ (fun q : ℍ =>
    q * imaginaryBasisVector j * quaternionStar q))
  exact (coordinateLinear i).toContinuousLinearMap.contDiff.comp
    ((contDiff_id.mul contDiff_const).mul quaternionStar.toContinuousLinearMap.contDiff)

private theorem conjugation_det (q : UnitQuaternion) : (conjugationMatrix (q : ℍ)).det = 1 := by
  let f (x : UnitQuaternion) := (conjugationMatrix (x : ℍ)).det
  have hf : Continuous f :=
    (conjugation_contDiff.continuous.comp continuous_subtype_val).matrix_det
  have hsq (x : UnitQuaternion) : f x * f x = 1 := by
    simpa only [f, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det (conjugation_orthogonal x)
  have h₁ : f 1 = 1 := by
    change (conjugationMatrix (1 : ℍ)).det = 1
    rw [conjugation_one, Matrix.det_one]
  rcases mul_self_eq_one_iff.mp (hsq q) with h | h
  · exact h
  letI : SimplyConnectedSpace UnitQuaternion := GeoEleven.SU2Sphere.unitQuaternionSimplyConnected
  have hz : (0 : ℝ) ∈ Set.Icc (f q) (f 1) := by rw [h, h₁]; norm_num
  obtain ⟨x, hx⟩ := intermediate_value_univ q 1 hf hz
  have hx' := hsq x
  rw [hx, zero_mul] at hx'
  exact (zero_ne_one hx').elim

private def rotationUnits (q : UnitQuaternion) : GLValue 3 ℝ :=
  ((Matrix.isUnit_iff_isUnit_det (conjugationMatrix (q : ℍ))).2
    (by rw [conjugation_det q]; exact isUnit_one)).unit

private theorem rotationUnits_mem (q : UnitQuaternion) : rotationUnits q ∈ SO₃ :=
  (GeoEleven.MatrixModels.mem_SO (rotationUnits q)).mpr
    ⟨conjugation_orthogonal q, conjugation_det q⟩

private def unitQuaternionRotation : UnitQuaternion →* SO₃ where
  toFun q := ⟨rotationUnits q, rotationUnits_mem q⟩
  map_one' := Subtype.ext (Units.ext conjugation_one)
  map_mul' q r := Subtype.ext (Units.ext (conjugation_mul (q : ℍ) (r : ℍ)))

private theorem kernel_unitQuaternion (q : UnitQuaternion) :
    conjugationMatrix (q : ℍ) = 1 ↔ (q : ℍ) = 1 ∨ (q : ℍ) = -1 := by
  constructor
  · intro h
    have hstar : star (q : ℍ) * (q : ℍ) = 1 := by
      rw [Quaternion.star_mul_self, normSq_unit, Quaternion.coe_one]
    have hc (j : Fin 3) :
        (q : ℍ) * imaginaryBasisVector j = imaginaryBasisVector j * (q : ℍ) := by
      have he := (quaternionConjugationIsometry q (imaginaryBasisVector j) rfl).2.2
      change imaginaryQuaternion (conjugationMatrix (q : ℍ) *ᵥ
        imaginaryCoordinates (imaginaryBasisVector j)) = _ at he
      rw [h, Matrix.one_mulVec, imaginaryQuaternion_roundTrip rfl] at he
      calc
        (q : ℍ) * imaginaryBasisVector j =
            ((q : ℍ) * imaginaryBasisVector j * star (q : ℍ)) * (q : ℍ) := by
              rw [mul_assoc (_ * _), hstar, mul_one]
        _ = _ := congrArg (· * (q : ℍ)) he.symm
    have hI := congrArg (fun x : ℍ => x.imK) (hc 1)
    have hJ := congrArg (fun x : ℍ => x.imK) (hc 0)
    have hK := congrArg (fun x : ℍ => x.imJ) (hc 0)
    simp [imaginaryBasisVector, imaginaryQuaternion, Pi.single_apply,
      Quaternion.imJ_mul, Quaternion.imK_mul] at hI hJ hK
    have b : (q : ℍ).imI = 0 := by linarith
    have c : (q : ℍ).imJ = 0 := by linarith
    have d : (q : ℍ).imK = 0 := by linarith
    have hn := normSq_unit q
    simp [Quaternion.normSq_def', b, c, d, pow_two] at hn
    rcases mul_self_eq_one_iff.mp hn with hr | hr
    · left
      ext <;> simp [hr, b, c, d]
    · right
      ext <;> simp [hr, b, c, d]
  · rintro (h | h)
    · rw [h, conjugation_one]
    · rw [h, conjugation_neg, conjugation_one]

open private recoveryLinear contMDiff_of_embedded_comp from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.QuaternionMatrices

private theorem recovery_pure (A : traceZeroSkewHermitian 2) :
    (matrixQuaternionValue (A : Mat₂)).re = 0 := by
  have h := A.property
  change star (A : Mat₂) = -(A : Mat₂) ∧ Matrix.trace (A : Mat₂) = 0 at h
  have h₀ := congrArg (fun M : Mat₂ => (M 0 0).re) h.1
  simp [Matrix.star_apply] at h₀
  change ((A : Mat₂) 0 0).re = 0
  linarith

private theorem recovery_skew_inverse (A : traceZeroSkewHermitian 2) :
    quaternionMatrixValue (matrixQuaternionValue (A : Mat₂)) = (A : Mat₂) := by
  let M : Mat₂ := A
  have h : star M = -M ∧ Matrix.trace M = 0 := A.property
  have h₀ : M 1 0 = -star (M 0 1) := by
    have he := congrArg (fun B : Mat₂ => B 1 0) h.1
    simp [Matrix.star_apply] at he
    simpa using (congrArg Neg.neg he).symm
  have h₁ : M 1 1 = star (M 0 0) := by
    have he := congrArg (fun B : Mat₂ => B 0 0) h.1
    simp only [Matrix.star_apply, Matrix.neg_apply] at he
    rw [Matrix.trace_fin_two, add_eq_zero_iff_eq_neg] at h
    rw [he, h.2, neg_neg]
  change quaternionEntries (matrixQuaternionValue M) = M
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionEntries, matrixQuaternionValue, h₀, h₁,
    Complex.ext_iff]

private theorem quaternionMatrix_pure (q : imaginaryPart) :
    quaternionMatrixValue (q : ℍ) ∈ traceZeroSkewHermitian 2 := by
  have hq : (q : ℍ).re = 0 := q.property
  change star (quaternionEntries q) = -quaternionEntries q ∧
    Matrix.trace (quaternionEntries q) = 0
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply, quaternionEntries, Complex.ext_iff, hq]
  · simp [Matrix.trace_fin_two, quaternionEntries, Complex.ext_iff, hq]

private def skewHermitianToImaginary : traceZeroSkewHermitian 2 ≃ₗ[ℝ] imaginaryPart where
  toFun A := ⟨matrixQuaternionValue (A : Mat₂), recovery_pure A⟩
  invFun q := ⟨quaternionMatrixValue (q : ℍ), quaternionMatrix_pure q⟩
  left_inv A := Subtype.ext (recovery_skew_inverse A)
  right_inv q := Subtype.ext (by
    change matrixQuaternionValue (quaternionEntries (q : ℍ)) = (q : ℍ)
    cases (q : ℍ)
    rfl)
  map_add' A B := Subtype.ext (recoveryLinear.map_add (A : Mat₂) (B : Mat₂))
  map_smul' a A := Subtype.ext (recoveryLinear.map_smul a (A : Mat₂))

private theorem commutator_formula (u : ℍ) :
    commutatorMatrix u =
      !![0, -2*u.imK, 2*u.imJ; 2*u.imK, 0, -2*u.imI; -2*u.imJ, 2*u.imI, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> coordinates <;> ring

private def imaginaryToSkewSymmetric : imaginaryPart ≃ₗ[ℝ] skewSymmetric 3 where
  toFun u := ⟨commutatorMatrix (u : ℍ), by
    change (commutatorMatrix (u : ℍ))ᵀ = -commutatorMatrix (u : ℍ)
    rw [commutator_formula]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩
  invFun A := ⟨⟨0, (A : Mat₃) 2 1 / 2, (A : Mat₃) 0 2 / 2, (A : Mat₃) 1 0 / 2⟩, rfl⟩
  left_inv u := by
    apply Subtype.ext
    have hr : (u : ℍ).re = 0 := u.property
    change (⟨0, commutatorMatrix (u : ℍ) 2 1 / 2, commutatorMatrix (u : ℍ) 0 2 / 2,
      commutatorMatrix (u : ℍ) 1 0 / 2⟩ : ℍ) = (u : ℍ)
    rw [commutator_formula]
    ext <;> simp [hr]
  right_inv A := by
    apply Subtype.ext
    let M : Mat₃ := A
    have h : Mᵀ = -M := A.property
    have h' (i j : Fin 3) : M j i = -M i j :=
      congrArg (fun B : Mat₃ => B i j) h
    change commutatorMatrix ⟨0, M 2 1 / 2, M 0 2 / 2, M 1 0 / 2⟩ = M
    rw [commutator_formula]
    ext i j
    have hij := h' i j
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  map_add' u v := by
    apply Subtype.ext
    change commutatorMatrix ((u : ℍ) + (v : ℍ)) =
      commutatorMatrix (u : ℍ) + commutatorMatrix (v : ℍ)
    simp only [commutator_formula]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' a u := by
    apply Subtype.ext
    change commutatorMatrix (a • (u : ℍ)) = a • commutatorMatrix (u : ℍ)
    simp only [commutator_formula]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

/-- Differentiate the quaternion-valued polynomial making up a single column. -/
private theorem conjugation_column_derivative (b : ℍ) :
    ∃ D : ℍ →L[ℝ] ℍ, HasFDerivAt (fun q : ℍ => q * b * star q) D 1 ∧
      ∀ u, D u = u * b + b * star u := by
  let s := quaternionStar.toContinuousLinearMap
  have hs : HasFDerivAt (fun q : ℍ => star q) s 1 := s.hasFDerivAt
  have hi : HasFDerivAt (fun q : ℍ => q) (ContinuousLinearMap.id ℝ ℍ) 1 := hasFDerivAt_id 1
  have hb := hi.mul_const' b
  have h := hb.mul' hs
  refine ⟨_, h, ?_⟩
  intro u
  simp [s, quaternionStar, add_comm]

private theorem conjugation_derivative (u : ℍ) (hu : u.re = 0) :
    fderiv ℝ conjugationMatrix (1 : ℍ) u = commutatorMatrix u := by
  choose D hD hEval using conjugation_column_derivative
  let entry (i j : Fin 3) := (coordinateLinear i).toContinuousLinearMap.comp
    (D (imaginaryBasisVector j))
  let rows := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (entry i))
  have h : HasFDerivAt conjugationMatrix (matrixAssembly.comp rows) 1 := by
    apply matrixAssembly.hasFDerivAt.comp
    apply hasFDerivAt_pi.mpr
    intro i
    apply hasFDerivAt_pi.mpr
    intro j
    exact (coordinateLinear i).toContinuousLinearMap.hasFDerivAt.comp _ (hD _)
  rw [h.fderiv]
  ext i j
  change imaginaryCoordinates (D (imaginaryBasisVector j) u) i =
    imaginaryCoordinates (u * imaginaryBasisVector j - imaginaryBasisVector j * u) i
  rw [hEval, Quaternion.star_eq_neg.mpr hu, mul_neg, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem quaternionAction : quaternionActionType := by
  obtain ⟨c, hc, e, _, hInverse, hForwardMatrix, hInverseQuaternion⟩ :=
    GeoEleven.QuaternionMatrices.unitQuaternionSU2
  obtain ⟨_, _, _, d, _, _, _, hd, hLieSO, _, _, hSO, eSO', heSO⟩ :=
    GeoEleven.SpecialIsometries.specialOrthogonalGeometry 3 (by decide)
  letI : ChartedSpace SU2Model SU₂ := c
  letI : ChartedSpace SO3Model SO₃ := d
  obtain ⟨_, _, hSUManifold, hSU, hLieSU, eSU', heSU⟩ := hc
  letI : IsManifold 𝓘(ℝ, SU2Model) ∞ SU₂ := hSUManifold
  letI : IsManifold 𝓘(ℝ, SO3Model) ∞ SO₃ := hd
  letI : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ := hLieSU
  letI : LieGroup 𝓘(ℝ, SO3Model) ∞ SO₃ := hLieSO
  let f : SU₂ →* SO₃ := unitQuaternionRotation.comp e.symm.toMonoidHom
  let a := subgroupMatrixValValue SU₂
  let b := subgroupMatrixValValue SO₃
  let r : SU₂ → ℍ := matrixQuaternionValue ∘ a
  have hEntry (U : SU₂) : b (f U) = conjugationMatrix (r U) := by
    change conjugationMatrix ((e.symm U : UnitQuaternion) : ℍ) =
      conjugationMatrix (matrixQuaternionValue (a U))
    exact congrArg conjugationMatrix (hInverseQuaternion U)
  have hSmoothRot : ContMDiff (𝓡 3) 𝓘(ℝ, SO3Model) ∞ unitQuaternionRotation := by
    letI : SecondCountableTopology SO₃ := hSO.2.secondCountableTopology
    exact contMDiff_of_embedded_comp hSO (conjugation_contDiff.contMDiff.comp contMDiff_coe_sphere)
  have hf : ContMDiff 𝓘(ℝ, SU2Model) 𝓘(ℝ, SO3Model) ∞ f :=
    hSmoothRot.comp hInverse
  have hKernel (U : SU₂) : f U = 1 ↔ a U = 1 ∨ a U = -1 := by
    have hu := hForwardMatrix (e.symm U)
    rw [e.apply_symm_apply] at hu
    have ha₁ : a U = 1 ↔ ((e.symm U : UnitQuaternion) : ℍ) = 1 := by
      constructor
      · intro hh
        rw [hInverseQuaternion, hh]
        rfl
      · intro hh
        rw [hu, hh, map_one]
    have ha₂ : a U = -1 ↔ ((e.symm U : UnitQuaternion) : ℍ) = -1 := by
      constructor
      · intro hh
        rw [hInverseQuaternion, hh]
        ext <;> simp [matrixQuaternionValue]
      · intro hh
        rw [hu, hh, map_neg, map_one]
    rw [ha₁, ha₂, ← kernel_unitQuaternion]
    exact ⟨fun h => congrArg b h, fun h => Subtype.ext (Units.ext h)⟩
  let eSU := eSU'.toLinearEquiv.trans skewHermitianToImaginary
  let eSO := eSO'.toLinearEquiv
  have hr : ContMDiff 𝓘(ℝ, SU2Model) 𝓘(ℝ, ℍ) ∞ r :=
    recoveryLinear.toContinuousLinearMap.contDiff.contMDiff.comp hSU.1.1
  have hSource (u : TangentSpace 𝓘(ℝ, SU2Model) (1 : SU₂)) :
      (eSU u : ℍ) = mfderiv 𝓘(ℝ, SU2Model) 𝓘(ℝ, ℍ) r 1 u := by
    have h := mfderiv_comp_apply (1 : SU₂)
      (recoveryLinear.toContinuousLinearMap.mdifferentiableAt)
      (hSU.1.1.mdifferentiableAt (by simp)) u
    change matrixQuaternionValue (eSU' u : Mat₂) = _
    rw [ContinuousLinearMap.mfderiv_eq] at h
    exact (congrArg matrixQuaternionValue (heSU u)).trans h.symm
  have hDiff (u : TangentSpace 𝓘(ℝ, SU2Model) (1 : SU₂)) :
      (eSO (Specs.GeoEleven.LieGroups.groupHomDifferentialValue
        (E := SU2Model) (F := SO3Model) f u) : Mat₃) = commutatorMatrix (eSU u : ℍ) := by
    have hLeft := mfderiv_comp_apply_of_eq (x := (1 : SU₂))
      (hSO.1.1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) f.map_one u
    have hr₁ : r 1 = 1 := by
      change matrixQuaternionValue (1 : Mat₂) = 1
      rfl
    have hRight := mfderiv_comp_apply_of_eq (x := (1 : SU₂))
      (conjugation_contDiff.contMDiff.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) hr₁ u
    have heq : b ∘ (f : SU₂ → SO₃) = conjugationMatrix ∘ r := funext hEntry
    rw [heq] at hLeft
    change (eSO' (GeoEleven.groupHomDifferential (E := SU2Model) (F := SO3Model) f u)
      : Mat₃) = _
    let derivative := GeoEleven.groupHomDifferential (E := SU2Model) (F := SO3Model) f
    have hTransport : derivative u =
        tangentSpaceCast 𝓘(ℝ, SO3Model) (f 1) 1
          (mfderiv 𝓘(ℝ, SU2Model) 𝓘(ℝ, SO3Model) f 1 u) :=
      GeoEleven.groupHomDifferential_apply f u
    calc
      (eSO' (derivative u) : Mat₃) =
          mfderiv 𝓘(ℝ, SO3Model) 𝓘(ℝ, Mat₃) b 1 (derivative u) := heSO _
      _ = mfderiv 𝓘(ℝ, SO3Model) 𝓘(ℝ, Mat₃) b 1
          (mfderiv 𝓘(ℝ, SU2Model) 𝓘(ℝ, SO3Model) f 1 u) := by
            exact congrArg (mfderiv 𝓘(ℝ, SO3Model) 𝓘(ℝ, Mat₃) b 1) hTransport
      _ = mfderiv 𝓘(ℝ, SU2Model) 𝓘(ℝ, Mat₃) (conjugationMatrix ∘ r) 1 u := hLeft.symm
      _ = mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, Mat₃) conjugationMatrix 1 (eSU u : ℍ) :=
        hRight.trans (congrArg (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, Mat₃) conjugationMatrix 1)
          (hSource u).symm)
      _ = commutatorMatrix (eSU u : ℍ) := by
        rw [mfderiv_eq_fderiv]
        exact conjugation_derivative _ (eSU u).property

  refine ⟨c, d, hSUManifold, hLieSU, hd, hLieSO, f, hEntry, hf, hKernel,
    eSU, eSO, hSource, heSO, hDiff, ?_⟩
  have hEq : (Specs.GeoEleven.LieGroups.groupHomDifferentialValue
      (E := SU2Model) (F := SO3Model) f : _ → _) =
      eSU.trans (imaginaryToSkewSymmetric.trans eSO.symm) := by
    funext u
    apply eSO.injective
    apply Subtype.ext
    rw [hDiff]
    change commutatorMatrix (eSU u : ℍ) =
      (eSO (eSO.symm (imaginaryToSkewSymmetric (eSU u))) : Mat₃)
    rw [eSO.apply_symm_apply]
    rfl
  change Function.Bijective (Specs.GeoEleven.LieGroups.groupHomDifferentialValue
    (E := SU2Model) (F := SO3Model) f : _ → _)
  rw [hEq]
  exact (eSU.trans (imaginaryToSkewSymmetric.trans eSO.symm)).bijective

end

end GeoEleven.QuaternionAction
