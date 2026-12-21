import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs

open Bundle ContinuousLinearMap Set
open scoped ContDiff Manifold Topology

namespace GeoEleven

open Specs.GeoEleven.RiemannianDefs

/-- A smooth Riemannian metric on the given manifold. -/
abbrev RiemannianMetric : RiemannianMetricType := RiemannianMetricValue

/-- Pullback of a tangent bilinear form, applying the derivative in both slots. -/
noncomputable abbrev pullbackTangentForm : pullbackTangentFormType := pullbackTangentFormValue

/-- A smooth diffeomorphism that pulls the target metric back to the source metric. -/
abbrev RiemannianIsometry : RiemannianIsometryType := RiemannianIsometryValue

/-- A local diffeomorphism on the indicated set that preserves the metric there. -/
abbrev IsLocalRiemannianIsometryOn : IsLocalRiemannianIsometryOnType :=
  IsLocalRiemannianIsometryOnValue

/-- A local diffeomorphism preserving the metric at every point. -/
abbrev IsLocalRiemannianIsometry : IsLocalRiemannianIsometryType := IsLocalRiemannianIsometryValue

section SmoothPullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}

/-- In positive or zero finite dimension, smoothness of the form in its tangent
trivializations is equivalent to smoothness of the scalar Gram coefficients. -/
theorem TangentBilinearForm.smooth_iff_coefficients [IsManifold I 1 M]
    {ι : Type*} [Fintype ι] (basis : Module.Basis ι ℝ E)
    (b : TangentBilinearForm (M := M) I) :
    b.Smooth ↔ ∀ (p : M) (i j : ι),
      ContMDiffAt I 𝓘(ℝ) ∞ (fun x => b.inFrame p x (basis i) (basis j)) p := by
  constructor
  · intro hb p i j
    exact ((hb p).clm_apply contMDiffAt_const).clm_apply contMDiffAt_const
  · intro hb p
    let coefficients : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (ι × ι → ℝ) :=
      { toFun := fun B ij => B (basis ij.1) (basis ij.2)
        map_add' := by intro B C; ext ij; rfl
        map_smul' := by intro c B; ext ij; rfl }
    have hinj : Function.Injective coefficients := by
      intro B C h
      have hrow (i : ι) : B (basis i) = C (basis i) := by
        have hmaps : (B (basis i)).toLinearMap = (C (basis i)).toLinearMap :=
          basis.ext (fun j => congrFun h (i, j))
        exact DFunLike.ext _ _ (LinearMap.congr_fun hmaps)
      have hmaps : B.toLinearMap = C.toLinearMap := basis.ext hrow
      exact DFunLike.ext _ _ (LinearMap.congr_fun hmaps)
    let reconstructLinear : (ι × ι → ℝ) →ₗ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      LinearMap.leftInverse (K := ℝ) (V := E →L[ℝ] E →L[ℝ] ℝ)
        (V' := ι × ι → ℝ) coefficients
    let reconstruct : (ι × ι → ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ι × ι → ℝ)
        (F' := E →L[ℝ] E →L[ℝ] ℝ) reconstructLinear
    have hcoeff : ContMDiffAt I 𝓘(ℝ, ι × ι → ℝ) ∞
        (fun x => coefficients (b.inFrame p x)) p :=
      contMDiffAt_pi_module_iff.2 (fun ij => hb p ij.1 ij.2)
    have hreconstruct : ContDiff ℝ ∞ (reconstruct : (ι × ι → ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ι × ι → ℝ)
        (F := E →L[ℝ] E →L[ℝ] ℝ) reconstruct
    convert hreconstruct.comp_contMDiffAt hcoeff using 1
    ext x : 1
    exact (coefficients.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj)
      (b.inFrame p x)).symm

private theorem contMDiffAt_pullbackBilinear
    {A : M → E →L[ℝ] F} {B : M → F →L[ℝ] F →L[ℝ] ℝ} {x : M}
    (hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ A x)
    (hB : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ B x) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y => pullbackBilinear (A y) (B y)) x := by
  have hflipEF : ContDiff ℝ ∞ (fun C : E →L[ℝ] F →L[ℝ] ℝ => C.flip) := by
    change ContDiff ℝ ∞ ⇑(flipₗᵢ ℝ E F ℝ).toLinearIsometry
    exact LinearIsometry.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] ℝ)
      (F := F →L[ℝ] E →L[ℝ] ℝ) (flipₗᵢ ℝ E F ℝ).toLinearIsometry
  have hflipEE : ContDiff ℝ ∞ (fun C : E →L[ℝ] E →L[ℝ] ℝ => C.flip) := by
    change ContDiff ℝ ∞ ⇑(flipₗᵢ ℝ E E ℝ).toLinearIsometry
    exact LinearIsometry.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (flipₗᵢ ℝ E E ℝ).toLinearIsometry
  have hflip : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y => ((B y).comp (A y)).flip) x :=
    hflipEF.comp_contMDiffAt (hB.clm_comp hA)
  exact hflipEE.comp_contMDiffAt (hflip.clm_comp hA)

end SmoothPullback

/-- A smooth map pulls a smooth tangent bilinear form back to a smooth form. -/
theorem pullbackTangentForm_smooth : pullbackTangentForm_smoothType := by
  intro E H M _ _ _ _ _ I F K N _ _ _ _ _ J _ _ f hf b hb p
  let A := inTangentCoordinates I J id f (mfderiv I J f) p
  let B := (TangentBilinearForm.inFrame b (f p)) ∘ f
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ A p :=
    (hf p).mfderiv_const (by simp)
  have hB : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ B p :=
    (hb (f p)).comp p (hf p)
  let e := trivializationAt F (TangentSpace J) (f p)
  have he : e.baseSet ∈ 𝓝 (f p) :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)
  refine (contMDiffAt_pullbackBilinear hA hB).congr_of_eventuallyEq ?_
  filter_upwards [(hf p).continuousAt.preimage_mem_nhds he] with x hx
  ext v w
  simp only [A, B, TangentBilinearForm.inFrame, pullbackTangentFormValue, pullbackBilinear,
    flip_apply, comp_apply, Function.comp_apply, inTangentCoordinates, inCoordinates, id_eq]
  rw [e.symmL_continuousLinearMapAt hx, e.symmL_continuousLinearMapAt hx]

/-- A smooth immersion pulls a Riemannian metric back to a Riemannian metric. -/
theorem exists_riemannianMetric_pullback : exists_riemannianMetric_pullbackType := by
  intro E H M _ _ _ _ _ I F K N _ _ _ _ _ J _ _ f hf h
  refine ⟨⟨pullbackTangentForm f h.inner, ?_, ?_, pullbackTangentForm_smooth hf.1 h.smooth⟩, rfl⟩
  · intro x v w
    exact h.symm (f x) (mfderiv I J f x v) (mfderiv I J f x w)
  · intro x v hv
    refine h.pos (f x) (mfderiv I J f x v) ?_
    intro hz
    exact hv (hf.2 x (hz.trans (map_zero _).symm))

end GeoEleven
