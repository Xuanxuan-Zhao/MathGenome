import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL

open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven

open Specs.GeoEleven.Adjoint

def adjointLinear : adjointLinearType := @adjointLinearValue

section Action

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

private theorem smooth_conjugationFamily :
    ContMDiff (ModelWithCorners.prod I I) I ∞ (fun p : G × G => p.1 * p.2 * p.1⁻¹) :=
  (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv

private theorem smooth_conjugation (g : G) :
    ContMDiff I I ∞ (MulAut.conj g : G → G) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem adjointLinear_one :
    adjointLinear (E := E) (1 : G) = ContinuousLinearMap.id ℝ E := by
  have h : conjugation (1 : G) = id := by
    funext x
    simp [conjugation]
  change mfderiv I I (conjugation 1) (1 : G) = _
  rw [h, mfderiv_id]
  rfl

private theorem adjointLinear_mul (g h : G) :
    adjointLinear (E := E) (g * h) = adjointLinear g * adjointLinear h := by
  have hc : (MulAut.conj (g * h) : G → G) = MulAut.conj g ∘ MulAut.conj h := by
    rw [map_mul]
    rfl
  change mfderiv I I (MulAut.conj (g * h)) (1 : G) = _
  rw [hc]
  change (show E →L[ℝ] E from mfderiv I I (MulAut.conj g ∘ MulAut.conj h) (1 : G)) =
    (adjointLinear (E := E) g).comp (adjointLinear (E := E) h)
  apply ContinuousLinearMap.ext
  intro v
  exact mfderiv_comp_apply_of_eq (I' := I) (I'' := I) (1 : G)
    ((smooth_conjugation g).mdifferentiableAt (by simp))
    ((smooth_conjugation h).mdifferentiableAt (by simp))
    ((MulAut.conj h).map_one) v

/-- The adjoint homomorphism in the fixed tangent coordinates at the identity. -/
def adjoint : G →* (E →L[ℝ] E)ˣ where
  toFun g :=
    { val := adjointLinear g
      inv := adjointLinear g⁻¹
      val_inv := by rw [← adjointLinear_mul, mul_inv_cancel, adjointLinear_one]; rfl
      inv_val := by rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one]; rfl }
  map_one' := Units.ext adjointLinear_one
  map_mul' g h := Units.ext (adjointLinear_mul g h)

@[simp]
theorem adjoint_val (g : G) : (adjoint (E := E) g : E →L[ℝ] E) = adjointLinear g := rfl

theorem contMDiff_adjointLinear :
    ContMDiff I 𝓘(ℝ, E →L[ℝ] E) ∞ (adjointLinear (E := E) (G := G)) := by
  let c : G → G → G := conjugation
  have hc (g : G) : c g 1 = 1 := (MulAut.conj g).map_one
  intro x
  have h := ContMDiffAt.mfderiv (m := ∞) c (fun _ : G => (1 : G))
    (smooth_conjugationFamily (E := E) (x, (1 : G))) contMDiffAt_const (by simp)
  have heq :
      inTangentCoordinates I I (fun _ : G => (1 : G)) (fun g => c g 1)
        (fun g => mfderiv I I (c g) (1 : G)) x = adjointLinear (E := E) (G := G) := by
    funext y
    rw [inTangentCoordinates_eq]
    · simp only [hc]
      have hcc : (tangentBundleCore I G).coordChange (achart E (1 : G)) (achart E (1 : G)) 1 =
          ContinuousLinearMap.id ℝ E :=
        ContinuousLinearMap.ext
          ((tangentBundleCore I G).coordChange_self (achart E (1 : G)) 1 (mem_chart_source E 1))
      rw [hcc]
      change (ContinuousLinearMap.id ℝ E).comp
        ((adjointLinear (E := E) y).comp (ContinuousLinearMap.id ℝ E)) = _
      rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
    · exact mem_chart_source E 1
    · simpa only [hc] using mem_chart_source E (1 : G)
  rwa [heq] at h

theorem contMDiff_adjoint [FiniteDimensional ℝ E] :
    let := FiniteDimensional.complete ℝ E
    ContMDiff I 𝓘(ℝ, E →L[ℝ] E) ∞ (adjoint (E := E) (G := G)) := by
  let := FiniteDimensional.complete ℝ E
  exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val contMDiff_adjointLinear

end Action

theorem exists_adjoint : exists_adjointType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  exact ⟨adjoint, contMDiff_adjoint, adjoint_val⟩

theorem adjoint_preservesBracket : adjoint_preservesBracketType := by
  intro E G _ _ _ _ _ _ _ _ _ _ g x y
  let f := (MulAut.conj g).toMonoidHom
  let D := lieHomDifferential (E := E) (F := E) f (smooth_conjugation g)
  have hD (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
      D v = (show GroupLieAlgebra 𝓘(ℝ, E) G from adjointLinear (E := E) g (show E from v)) := by
    change groupHomDifferential (E := E) (F := E) f v = _
    rw [groupHomDifferential_apply]
    rfl
  simpa only [hD, adjointLinear] using D.map_lie x y

theorem adjoint_natural : adjoint_naturalType := by
  intro E F G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf g
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let c : G → G := MulAut.conj g
  let d : H → H := MulAut.conj (f g)
  have h : (f : G → H) ∘ c = d ∘ f := by
    funext x
    simp [c, d, MulAut.conj_apply]
  have h₁ := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := J) (1 : G)
    (hf.mdifferentiableAt (by simp))
    ((smooth_conjugation (E := E) g).mdifferentiableAt (by simp)) ((MulAut.conj g).map_one)
  have h₂ := mfderiv_comp_apply_of_eq (I := I) (I' := J) (I'' := J) (1 : G)
    ((smooth_conjugation (E := F) (f g)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) f.map_one
  let D : E →L[ℝ] F := groupHomDifferential (E := E) (F := F) f
  have hD : D = mfderiv I J f (1 : G) :=
    ContinuousLinearMap.ext fun v => groupHomDifferential_apply (E := E) (F := F) f v
  change D.comp (adjointLinear (E := E) g) = (adjointLinear (E := F) (f g)).comp D
  rw [hD]
  apply ContinuousLinearMap.ext
  intro x
  exact (h₁ x).symm.trans ((congrArg (fun k : G → H => mfderiv I J k (1 : G) x) h).trans (h₂ x))

theorem adjoint_units : adjoint_unitsType := by
  intro R _ _ _ g x D
  let I := 𝓘(ℝ, R)
  let ι : Rˣ → R := Units.val
  let c : Rˣ → Rˣ := MulAut.conj g
  let L : R →L[ℝ] R :=
    ((ContinuousLinearMap.mul ℝ R).flip (↑g⁻¹ : R)).comp (ContinuousLinearMap.mul ℝ R (g : R))
  have hcomp : ι ∘ c = L ∘ ι := by
    funext a
    simp [ι, c, L, MulAut.conj_apply]
  have hι := Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)
  have h₁ := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) (1 : Rˣ)
    (hι.mdifferentiableAt (by simp)) ((smooth_conjugation g).mdifferentiableAt (by simp))
    ((MulAut.conj g).map_one) x
  have h₂ := mfderiv_comp_apply (I := I) (I' := I) (I'' := I) (1 : Rˣ)
    ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp)) x
  let D' : R →L[ℝ] R := D
  change D' (adjointLinear (E := R) g (show R from x)) =
    (g : R) * D' (show R from x) * (↑g⁻¹ : R)
  have hL : (show R →L[ℝ] R from mfderiv I I L (ι 1)) = L := by
    rw [mfderiv_eq_fderiv, L.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have h₂' : (show R from mfderiv I I (L ∘ ι) (1 : Rˣ) x) =
      (show R →L[ℝ] R from mfderiv I I L (ι 1)) (D' (show R from x)) := h₂
  rw [hL] at h₂'
  exact h₁.symm.trans ((congrArg (fun k : Rˣ → R => mfderiv I I k (1 : Rˣ) x) hcomp).trans h₂')

theorem adjoint_of_unitsHom : adjoint_of_unitsHomType := by
  intro E G R _ _ _ _ _ _ _ _ _ _ f hf g x D
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, R)
  let ι : Rˣ → R := Units.val
  let D₀ : R →L[ℝ] R := mfderiv J J ι (1 : Rˣ)
  let F : E →L[ℝ] R := groupHomDifferential (E := E) (F := R) f
  let D' : E →L[ℝ] R := D
  have hD : D' = D₀.comp F := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : F v = (show E →L[ℝ] R from mfderiv I J f (1 : G)) v :=
      groupHomDifferential_apply (E := E) (F := R) f v
    have h := mfderiv_comp_apply_of_eq (I := I) (I' := J) (I'' := J) (1 : G)
      ((Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) f.map_one v
    exact h.trans (congrArg D₀ hv.symm)
  change D' (adjointLinear (E := E) g (show E from x)) =
    (f g : Rˣ).val * D' (show E from x) * (↑((f g)⁻¹) : R)
  rw [hD]
  have hnat : F (adjointLinear (E := E) g (show E from x)) =
      adjointLinear (E := R) (f g) (F (show E from x)) :=
    DFunLike.congr_fun (adjoint_natural f hf g) (show E from x)
  change D₀ (F (adjointLinear (E := E) g (show E from x))) =
    (f g : Rˣ).val * D₀ (F (show E from x)) * (↑((f g)⁻¹) : R)
  rw [hnat]
  exact adjoint_units (f g) (groupHomDifferential (E := E) (F := R) f x)

section Matrices

open scoped Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

set_option backward.isDefEq.respectTransparency false in
/-- In the open matrix coordinates on GL, the adjoint acts by matrix conjugation. -/
theorem adjoint_matrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (g : Specs.GeoEleven.MatrixModels.GLValue n 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    adjointLinear (E := Matrix (Fin n) (Fin n) 𝕜) g X =
      (↑g : Matrix (Fin n) (Fin n) 𝕜) * X * (↑g⁻¹ : Matrix (Fin n) (Fin n) 𝕜) := by
  let R := Matrix (Fin n) (Fin n) 𝕜
  let I := 𝓘(ℝ, R)
  let D : R →L[ℝ] R := mfderiv I I (Units.val : Rˣ → R) (1 : Rˣ)
  have hD : D = ContinuousLinearMap.id ℝ R := by
    change (show R →L[ℝ] R from mfderiv I I (extChartAt I (1 : Rˣ)) (1 : Rˣ)) = _
    exact mfderiv_extChartAt_self
  have h : D (adjointLinear (E := R) g X) = (g : R) * D X * (↑g⁻¹ : R) :=
    adjoint_units g X
  simpa only [hD, ContinuousLinearMap.id_apply] using h

set_option backward.isDefEq.respectTransparency false in
/-- For a matrix subgroup, the inclusion derivative expresses the adjoint
on its Lie algebra as conjugation by the ambient matrices. -/
theorem adjoint_matrixSubgroup {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Subgroup (Specs.GeoEleven.MatrixModels.GLValue n 𝕜))
    [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
    (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞ H.subtype)
    (g : H) (X : GroupLieAlgebra 𝓘(ℝ, E) H) :
    let D : E →L[ℝ] Matrix (Fin n) (Fin n) 𝕜 := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜)
      (Specs.GeoEleven.MatrixModels.subgroupMatrixValValue H : H → Matrix (Fin n) (Fin n) 𝕜) (1 : H)
    D (adjointLinear (E := E) g (show E from X)) =
      (g : Specs.GeoEleven.MatrixModels.GLValue n 𝕜).val * D (show E from X) *
        ((g : Specs.GeoEleven.MatrixModels.GLValue n 𝕜)⁻¹).val :=
  adjoint_of_unitsHom H.subtype hι g X

end Matrices

end GeoEleven
