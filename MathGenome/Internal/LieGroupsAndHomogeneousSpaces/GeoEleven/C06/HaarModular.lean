import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarDensity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarModular
import Batteries.Tactic.OpenPrivate

open Set MeasureTheory Module
open scoped ContDiff Manifold ENNReal

namespace GeoEleven.HaarModular

open Specs.GeoEleven.Adjoint (adjointLinearValue)
open Specs.GeoEleven.HaarDensity (leftDifferentialValue)
open Specs.GeoEleven.DensityDefs
open GeoEleven.HaarDensity
open AN06.Groups.Haar (modularFunction)

open private leftDifferential_comp from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarDensity

noncomputable section

/-- In transported bases the matrix represents the composite back on the reference space. -/
private theorem coordinateAbsDet_map {V X Y : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] X) (K : V ≃ₗ[ℝ] Y)
    (D : X →ₗ[ℝ] Y) (A : V →ₗ[ℝ] V) (h : ∀ v, K.symm (D (L v)) = A v) :
    coordinateAbsDet (b.map L) (b.map K) (Equiv.refl _) D = |LinearMap.det A| := by
  classical
  have hmatrix : (b.map K).toMatrix (D ∘ ⇑(b.map L)) = LinearMap.toMatrix b b A := by
    ext i j
    simp only [Basis.toMatrix_apply, LinearMap.toMatrix_apply, Function.comp_apply,
      Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply, h]
  change |(((b.map K).toMatrix (D ∘ ⇑(b.map L))).submatrix (Equiv.refl _) id).det| =
    |LinearMap.det A|
  rw [hmatrix]
  exact congrArg abs (LinearMap.det_toMatrix b A)

section Geometry

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝕀" => 𝓘(ℝ, E)

theorem rightTranslation_in_leftCoords (a x : G) :
    (mfderiv 𝕀 𝕀 (fun y : G => (x * a)⁻¹ * y) (x * a)).comp
      ((mfderiv 𝕀 𝕀 (fun y : G => y * a) x).comp
        (mfderiv 𝕀 𝕀 (fun y : G => x * y) 1)) =
      adjointLinearValue (E := E) a⁻¹ := by
  let L : G → G := fun y => x * y
  let R : G → G := fun y => y * a
  let B : G → G := fun y => (x * a)⁻¹ * y
  have hL : ContMDiff 𝕀 𝕀 ∞ L := contMDiff_mul_left
  have hR : ContMDiff 𝕀 𝕀 ∞ R := contMDiff_mul_right
  have hB : ContMDiff 𝕀 𝕀 ∞ B := contMDiff_mul_left
  have h₁ : L 1 = x := mul_one x
  have h₂ : (R ∘ L) 1 = x * a := by simp [R, L]
  have hconj : B ∘ (R ∘ L) = conjugation a⁻¹ := by
    funext y
    simp [B, R, L, conjugation, mul_inv_rev, mul_assoc]
  change (mfderiv 𝕀 𝕀 B (x * a)).comp ((mfderiv 𝕀 𝕀 R x).comp (mfderiv 𝕀 𝕀 L 1)) =
    mfderiv 𝕀 𝕀 (conjugation a⁻¹) 1
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (mfderiv 𝕀 𝕀 B (x * a)) (mfderiv_comp_apply_of_eq (I' := 𝕀) (I'' := 𝕀) (1 : G)
    (hR.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp)) h₁ v).symm).trans
    ((mfderiv_comp_apply_of_eq (I' := 𝕀) (I'' := 𝕀) (1 : G) (hB.mdifferentiableAt (by simp))
      ((hR.comp hL).mdifferentiableAt (by simp)) h₂ v).symm.trans
      (congrArg (fun f : G → G => (mfderiv 𝕀 𝕀 f 1 v : E)) hconj))

variable [FiniteDimensional ℝ E]

private theorem leftDifferential_back (x : G) (v : TangentSpace 𝕀 (1 : G)) :
    leftDifferentialValue x⁻¹ x (leftDifferentialValue x 1 v) = v := by
  have h := DFunLike.congr_fun (leftDifferential_comp (E := E) x⁻¹ x 1) v
  have hx := congrArg
    (fun y : G => (leftDifferentialValue (E := E) x⁻¹ y (leftDifferentialValue x 1 v) : E))
    (mul_one x)
  have hid : leftDifferentialValue (E := E) (1 : G) 1 v = v := by
    change mfderiv 𝕀 𝕀 (fun y : G => 1 * y) 1 v = v
    rw [show (fun y : G => 1 * y) = id from funext one_mul, mfderiv_id]
    rfl
  exact hx.symm.trans (h.trans ((congrArg
    (fun y : G => (leftDifferentialValue (E := E) y 1 v : E)) (inv_mul_cancel x)).trans hid))

/-- The left-transported frame preserves the identity density coefficient. -/
private theorem leftDensity_on_leftFrame {ι : Type} [Fintype ι]
    (u : DensityValue (TangentSpace 𝕀 (1 : G)))
    (b : Basis ι ℝ (TangentSpace 𝕀 (1 : G))) (x : G) :
    (leftDensity u x).val (b.map (leftDifferentialValue x 1)) = u.val b := by
  change u.val ((b.map (leftDifferentialValue x 1)).map (leftDifferentialValue x⁻¹ x)) = u.val b
  apply congrArg (fun c => u.val c)
  ext i
  exact leftDifferential_back x (b i)

private theorem rightTranslation_absJacobian
    (u : DensityValue (TangentSpace 𝕀 (1 : G))) (hu : IsPositiveValue u) (a x : G) :
    absJacobianValue 𝕀 𝕀 rfl (fun y : G => y * a) (leftDensity u) (leftDensity u) x =
      |(adjointLinearValue (E := E) a⁻¹).det| := by
  classical
  let b := finBasis ℝ (TangentSpace 𝕀 (1 : G))
  let L := leftDifferentialValue (E := E) x 1
  let K := leftDifferentialValue (E := E) (x * a) 1
  let D := mfderiv 𝕀 𝕀 (fun y : G => y * a) x
  let A : TangentSpace 𝕀 (1 : G) →L[ℝ] TangentSpace 𝕀 (1 : G) :=
    adjointLinearValue (E := E) a⁻¹
  have hpos := (leftDensity_smooth_positive u hu).2
  have hK (w : TangentSpace 𝕀 (x * a)) :
      K.symm w = leftDifferentialValue (x * a)⁻¹ (x * a) w := by
    obtain ⟨v, rfl⟩ := K.surjective w
    exact (K.symm_apply_apply v).trans (leftDifferential_back (x * a) v).symm
  have hD : coordinateAbsDet (b.map L) (b.map K) (Equiv.refl _) D.toLinearMap = |A.det| := by
    apply coordinateAbsDet_map
    intro v
    change K.symm (D (L v)) = A v
    rw [hK]
    exact DFunLike.congr_fun (rightTranslation_in_leftCoords (E := E) a x) v
  calc
    _ = (leftDensity u (x * a)).val (b.map K) *
        coordinateAbsDet (b.map L) (b.map K) (Equiv.refl _) D.toLinearMap /
        (leftDensity u x).val (b.map L) :=
      absJacobian_apply rfl _ _ _ hpos x (b.map L) (b.map K) (Equiv.refl _)
    _ = _ := by
      rw [leftDensity_on_leftFrame, leftDensity_on_leftFrame, hD, mul_comm (u.val b),
        mul_div_cancel_right₀ _ (hu b).ne']
      rfl

end Geometry

local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

theorem modularFunction_eq_abs_det_adjoint_inv :
    Specs.GeoEleven.HaarModular.modularFunction_eq_abs_det_adjoint_invSpec := by
  intro E G _ _ _ _ _ _ _ _ _ _ μ hμ a
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  change modularFunction μ a = |(adjointLinearValue (E := E) a⁻¹).det|
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hHaar := (GeoEleven.C06.HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μ).mp hμ
  obtain ⟨u, ⟨hu, hden⟩, _⟩ := existsUnique_densityOf_leftHaar (E := E) μ hHaar
  obtain ⟨hs, hp⟩ := leftDensity_smooth_positive u hu
  let d := leftDensity u
  let e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G G ∞ :=
    { toEquiv := Equiv.mulRight a
      contMDiff_toFun := contMDiff_mul_right
      contMDiff_invFun := contMDiff_mul_right }
  let r := e.toHomeomorph.toOpenPartialHomeomorph
  have hsource : r.source = univ := rfl
  have hfun : (r : G → G) = fun y => y * a := rfl
  have hdet : 0 < |(adjointLinearValue (E := E) a⁻¹).det| := by
    apply abs_pos.mpr
    have hunit : IsUnit (adjointLinearValue (E := E) a⁻¹) :=
      (adjoint (E := E) a⁻¹).isUnit
    exact ((hunit.map (ContinuousLinearMap.toLinearMapRingHom : (E →L[ℝ] E) →+* (E →ₗ[ℝ] E))).map
      LinearMap.det).ne_zero
  symm
  apply (AN06.Groups.Haar.modularFunction_spec μ hμ a).2
  refine ⟨hdet, fun s hset => ?_⟩
  have himage := densityMeasure_image rfl r d d μ μ
    e.contMDiff.contMDiffOn e.symm.contMDiff.contMDiffOn hs hs hp hp hden hden
    s hset (by rw [hsource]; exact subset_univ s)
  rw [hfun] at himage
  refine himage.trans ?_
  calc
    _ = ∫⁻ _ in s, ENNReal.ofReal |(adjointLinearValue (E := E) a⁻¹).det| ∂μ :=
      lintegral_congr fun x => congrArg ENNReal.ofReal (rightTranslation_absJacobian u hu a x)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

-- The measure-theoretic conclusions use the same Borel modular function.
theorem modularFunction_properties : Specs.GeoEleven.HaarModular.modularFunction_propertiesSpec := by
  intro E G _ _ _ _ _ _ _ _ _ _ μ hμ
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  exact ⟨fun a => (AN06.Groups.Haar.modularFunction_spec μ hμ a).1.1,
    AN06.Groups.Haar.modularFunction_properties μ hμ⟩

theorem measure_rightTranslation : Specs.GeoEleven.HaarModular.measure_rightTranslationSpec := by
  intro E G _ _ _ _ _ _ _ _ _ _ μ hμ a s hs
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  exact (AN06.Groups.Haar.modularFunction_spec μ hμ a).1.2 s hs

theorem integral_rightTranslation : Specs.GeoEleven.HaarModular.integral_rightTranslationSpec := by
  intro E G 𝕜 _ _ _ _ _ _ _ _ _ _ _ μ hμ a f hf
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hm : Measurable (fun x : G => x * a) := (continuous_id.mul_const a).measurable
  have hΔ := (AN06.Groups.Haar.modularFunction_spec μ hμ a⁻¹).1
  have hmap : μ.map (fun x => x * a) = ENNReal.ofReal (modularFunction μ a⁻¹) • μ := by
    simpa only [D11.Ch21.ModularFunction.rightTranslatedMeasure,
      Specs.D11.Ch21.ModularFunction.rightTranslatedMeasure_value, inv_inv] using
      ((D11.Ch21.ModularFunction.factor_iff_measure_eq μ a⁻¹ _).mp hΔ).2
  have hfmap : Integrable f (μ.map (fun x => x * a)) := by
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hfmap.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hfmap.aestronglyMeasurable, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal hΔ.1.le]
  exact congrArg (fun c : ℝ => c • ∫ x, f x ∂μ)
    (D11.Ch21.ModularProperties.map_inv μ hμ a)

end

end GeoEleven.HaarModular
