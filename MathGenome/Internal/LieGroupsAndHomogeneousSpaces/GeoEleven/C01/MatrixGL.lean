import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixModels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Set Topology

noncomputable section

namespace GeoEleven.MatrixGL

open Specs.GeoEleven.MatrixGL

attribute [local instance] LieRing.ofAssociativeRing

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

local notation "IR" => 𝓘(ℝ, R)
local notation "ι" => (Units.val : Rˣ → R)

private theorem unitsDerivative (a : Rˣ) :
    mfderiv IR IR ι a = ContinuousLinearMap.id ℝ R := by
  have he : (extChartAt IR a : Rˣ → R) = ι := rfl
  rw [← he]
  exact mfderiv_extChartAt_self

private theorem invariantFieldInAlgebra (v : GroupLieAlgebra IR Rˣ) (a : Rˣ) :
    (mulInvariantVectorField v a : R) = (a : R) * (show R from v) := by
  let L : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R (a : R)
  have hcomp : ι ∘ (a * ·) = L ∘ ι := rfl
  have h₁ := mfderiv_comp (I := IR) (I' := IR) (I'' := IR) (1 : Rˣ)
    ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := IR) (n := ∞) (a := a)).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp (I := IR) (I' := IR) (I'' := IR) (1 : Rˣ)
    ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
  have h : mfderiv IR IR (a * ·) (1 : Rˣ) = L := by
    rw [hcomp, h₂, mfderiv_eq_fderiv, L.fderiv, unitsDerivative, unitsDerivative] at h₁
    exact h₁.symm
  exact DFunLike.congr_fun h v

omit [CompleteSpace R] in
set_option backward.isDefEq.respectTransparency false in
private theorem smoothRightMultiplicationField (v : R) :
    SmoothField IR (fun a : R => (a * v : R)) := by
  let L : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R).flip v
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IR) (n := ∞)).comp
    (contMDiff_id.prodMk_space L.contDiff.contMDiff)

private theorem invariantBracketInAlgebra [FiniteDimensional ℝ R]
    (v w : GroupLieAlgebra IR Rˣ) :
    (show R from (⁅v, w⁆ : GroupLieAlgebra IR Rˣ)) = (show R from v) * (show R from w) - (show R from w) * (show R from v) := by
  let : SecondCountableTopology Rˣ := (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  let U (a : R) : TangentSpace IR a := a * (show R from v)
  let V (a : R) : TangentSpace IR a := a * (show R from w)
  have hrel (z : GroupLieAlgebra IR Rˣ) :
      FieldsRelated IR IR ι (mulInvariantVectorField z) (fun a : R => a * (show R from z)) := by
    intro a
    rw [unitsDerivative]
    exact invariantFieldInAlgebra z a
  have hb := fieldsRelated_bracket
    (Units.contMDiff_val (𝕜 := ℝ) (n := ∞))
    (leftInvariantExtension (E := R) (G := Rˣ) v).1 (leftInvariantExtension (E := R) (G := Rˣ) w).1
    (smoothRightMultiplicationField (show R from v))
    (smoothRightMultiplicationField (show R from w)) (hrel v) (hrel w)
    (1 : Rˣ)
  change mfderiv IR IR ι (1 : Rˣ) ⁅v, w⁆ = VectorField.mlieBracket IR U V (1 : R) at hb
  rw [unitsDerivative, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ] at hb
  have hU : fderiv ℝ U (1 : R) = (ContinuousLinearMap.mul ℝ R).flip (show R from v) :=
    ((ContinuousLinearMap.mul ℝ R).flip (show R from v)).fderiv
  have hV : fderiv ℝ V (1 : R) = (ContinuousLinearMap.mul ℝ R).flip (show R from w) :=
    ((ContinuousLinearMap.mul ℝ R).flip (show R from w)).fderiv
  rw [VectorField.lieBracket, hU, hV] at hb
  let x : R := v
  let y : R := w
  change (show R from (⁅v, w⁆ : GroupLieAlgebra IR Rˣ)) =
    ((1 : R) * x) * y - ((1 : R) * y) * x at hb
  rw [one_mul, one_mul] at hb
  exact hb

end Units

theorem unitsGeometry : unitsGeometryType := by
  intro R _ _ _ _
  refine ⟨Units.isOpenEmbedding_val, Units.contMDiff_val, ?_, ?_, ?_⟩
  · intro a
    exact ⟨tangentSpaceCastModel 𝓘(ℝ, R) a, (unitsDerivative a).symm⟩
  · intro v a
    rw [unitsDerivative, unitsDerivative]
    exact invariantFieldInAlgebra v a
  · refine ⟨{ tangentSpaceCastModel 𝓘(ℝ, R) (1 : Rˣ) with
              map_lie' := fun {v w} => ?_ }, ?_⟩
    · exact invariantBracketInAlgebra v w
    · intro v
      rw [unitsDerivative]
      rfl

set_option backward.isDefEq.respectTransparency false in
theorem matrixGLGeometry : matrixGLGeometryType := by
  intro n 𝕜 _
  let R := Matrix (Fin n) (Fin n) 𝕜
  have h := unitsGeometry R
  exact ⟨h, MatrixModels.matrixVal_range n 𝕜, ⟨by exact Units.instLieGroupModelWithCornersSelf⟩,
    inferInstance, h.1.isEmbedding.t2Space, h.1.isEmbedding.secondCountableTopology⟩

noncomputable def endToContinuous : endToContinuousType := @endToContinuousValue

noncomputable def matrixGLToEnd : matrixGLToEndType := @matrixGLToEndValue

noncomputable def basisNorm : basisNormType := @basisNormValue

noncomputable def basisNormedSpace : basisNormedSpaceType := @basisNormedSpaceValue

private theorem endFinite (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] :
    FiniteDimensional ℝ (V →L[𝕜] V) := by
  let e := (endToContinuousValue (𝕜 := 𝕜) (V := V)).toLinearEquiv
  have : FiniteDimensional 𝕜 (V →L[𝕜] V) := e.finiteDimensional
  let : IsScalarTower ℝ 𝕜 (V →L[𝕜] V) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact FiniteDimensional.trans ℝ 𝕜 (V →L[𝕜] V)

theorem endGLGeometry : endGLGeometryType := by
  intro 𝕜 V _ _ _ _
  let : FiniteDimensional ℝ (V →L[𝕜] V) := endFinite 𝕜 V
  have h := unitsGeometry (V →L[𝕜] V)
  exact ⟨h, ⟨inferInstance⟩, inferInstance, h.1.isEmbedding.t2Space,
    h.1.isEmbedding.secondCountableTopology⟩

theorem contMDiff_endGL_iff : contMDiff_endGL_iffType := by
  intro 𝕜 V E M _ _ _ _ _ _ _ _ f
  exact ⟨fun h => Units.contMDiff_val.comp h,
    fun h => ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val h⟩

set_option backward.isDefEq.respectTransparency false in
theorem matrixGLToEnd_smooth : matrixGLToEnd_smoothType := by
  intro n 𝕜 V _ _ _ _ b
  let : FiniteDimensional ℝ (V →L[𝕜] V) := endFinite 𝕜 V
  let : NormedAlgebra ℝ (V →L[𝕜] V) := endRealAlgebra 𝕜 V
  let : IsScalarTower ℝ 𝕜 (V →L[𝕜] V) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e := ((Matrix.toLinAlgEquiv b).trans endToContinuousValue).toLinearEquiv
  let F := (e.toContinuousLinearEquiv : _ ≃L[𝕜] _).toContinuousLinearMap.restrictScalars ℝ
  let G := (e.symm.toContinuousLinearEquiv : _ ≃L[𝕜] _).toContinuousLinearMap.restrictScalars ℝ
  have hF : ContDiff ℝ ∞ (F : Matrix (Fin n) (Fin n) 𝕜 → (V →L[𝕜] V)) :=
    @ContinuousLinearMap.contDiff ℝ (Matrix (Fin n) (Fin n) 𝕜) (V →L[𝕜] V) _ _ _ _ _ ∞ F
  have hG : ContDiff ℝ ∞ (G : (V →L[𝕜] V) → Matrix (Fin n) (Fin n) 𝕜) :=
    @ContinuousLinearMap.contDiff ℝ (V →L[𝕜] V) (Matrix (Fin n) (Fin n) 𝕜) _ _ _ _ _ ∞ G
  constructor
  · apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    change ContMDiff _ _ _ (F ∘ Units.val)
    exact hF.contMDiff.comp Units.contMDiff_val
  · have h : ContMDiff 𝓘(ℝ, V →L[𝕜] V) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
        (G ∘ Units.val) :=
      hG.contMDiff.comp Units.contMDiff_val
    exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val h

theorem endGL_subsingleton : endGL_subsingletonType := by
  intro 𝕜 V _ _ _ _
  exact ⟨fun a b => Units.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)⟩

end GeoEleven.MatrixGL
