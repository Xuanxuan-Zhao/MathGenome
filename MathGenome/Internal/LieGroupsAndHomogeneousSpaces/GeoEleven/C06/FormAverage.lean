import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormAverage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormIntegrals
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DeRhamAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability

open MeasureTheory Set
open scoped ContDiff Manifold

namespace GeoEleven.FormAverage

open GeoEleven.Forms
open Specs.GeoEleven.FormAverage Specs.GeoEleven.DeRhamAlgebra
open AN06.Groups.Haar (compactHaar)

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

def average : averageType := @averageValue

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  {I : ModelWithCorners ℝ F H} [IsManifold I ∞ M]
  [hAction : ContMDiffSMul 𝓘(ℝ, E) I ∞ G M] {q : ℕ}

include hAction in
private theorem smooth_translation (g : G) :
    ContMDiff I I ∞ (fun x : M => g • x) :=
  ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, E)) g

private theorem smooth_slice (g : G) :
    ContMDiff I (𝓘(ℝ, E).prod I) ∞ (fun x : M => (g, x)) :=
  contMDiff_const.prodMk contMDiff_id

/-- In product charts, restriction to a slice precomposes the form coefficients
with the linear inclusion of the second tangent factor. -/
private theorem coefficients_slice
    (β : Form (M := G × M) (𝓘(ℝ, E).prod I) q ℝ)
    {b g : G} {a : M} {w : E} {z : F}
    (hw : w ∈ (extChartAt 𝓘(ℝ, E) b).target) (hz : z ∈ (extChartAt I a).target)
    (hg : g = (extChartAt 𝓘(ℝ, E) b).symm w) :
    coefficients I (pullback I (𝓘(ℝ, E).prod I) (fun x : M => (g, x)) β) a z =
      (coefficients (𝓘(ℝ, E).prod I) β (b, a) (w, z)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ E F) := by
  have hsource : (g, (extChartAt I a).symm z) ∈ (extChartAt (𝓘(ℝ, E).prod I) (b, a)).source := by
    rw [extChartAt_prod]
    exact ⟨hg ▸ (extChartAt 𝓘(ℝ, E) b).map_target hw, (extChartAt I a).map_target hz⟩
  have hcoord : EqOn (chartMap I (𝓘(ℝ, E).prod I) (fun x : M => (g, x)) a (b, a))
      (fun y => (w, y)) (extChartAt I a).target := by
    intro y hy
    change (extChartAt (𝓘(ℝ, E).prod I) (b, a)) (g, (extChartAt I a).symm y) = (w, y)
    rw [extChartAt_prod]
    change ((extChartAt 𝓘(ℝ, E) b) g, (extChartAt I a) ((extChartAt I a).symm y)) = (w, y)
    rw [hg, (extChartAt 𝓘(ℝ, E) b).right_inv hw, (extChartAt I a).right_inv hy]
  rw [coefficients_pullback β hz hsource ((smooth_slice g).mdifferentiable (by simp) _),
    hcoord hz, fderivWithin_congr' hcoord hz,
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) w z).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_extChartAt_target a z hz)]

private theorem smooth_family_of_total_pullback
    {α : Form (M := M) I q ℝ}
    (htotal : IsSmooth (𝓘(ℝ, E).prod I)
      (pullback (𝓘(ℝ, E).prod I) I (fun p : G × M => p.1 • p.2) α)) :
    HasPartialSmoothFormFamily I (fun g : G => pullback I I (fun x : M => g • x) α) := by
  apply hasPartialSmoothFormFamily_of_isSmoothFormFamily (D := 𝓘(ℝ, E))
  intro b a p hp
  let β := pullback (𝓘(ℝ, E).prod I) I (fun p : G × M => p.1 • p.2) α
  have htarget : (extChartAt (𝓘(ℝ, E).prod I) (b, a)).target =
      (extChartAt 𝓘(ℝ, E) b).target ×ˢ (extChartAt I a).target := by
    rw [extChartAt_prod]
    rfl
  obtain ⟨U, A, hU, hpU, hA, hagree, _⟩ := htotal (b, a) p (htarget.symm ▸ hp)
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (F := ℝ) (ι := Fin q) (ContinuousLinearMap.inr ℝ E F)
  have heq : EqOn (fun y => L (A y))
      (fun y : E × F => coefficients I
        (pullback I I (fun x : M => (extChartAt 𝓘(ℝ, E) b).symm y.1 • x) α) a y.2)
      (((extChartAt 𝓘(ℝ, E) b).target ×ˢ (extChartAt I a).target) ∩ U) := by
    intro y hy
    have he := hagree ⟨htarget.symm ▸ hy.1, hy.2⟩
    have hslice := coefficients_slice β hy.1.1 hy.1.2 rfl
    let g := (extChartAt 𝓘(ℝ, E) b).symm y.1
    have hcomp := pullback_comp α ((smooth_slice (I := I) g).mdifferentiable (by simp))
      ((contMDiff_smul (I := 𝓘(ℝ, E)) (I' := I) (n := ∞)).mdifferentiable (by simp))
    change pullback I I (fun x : M => g • x) α =
      pullback I (𝓘(ℝ, E).prod I) (fun x : M => (g, x)) β at hcomp
    change L (A y) = coefficients I (pullback I I (fun x : M => g • x) α) a y.2
    rw [hcomp, hslice]
    exact congrArg L he
  exact ⟨U, fun y => L (A y), hU, hpU, L.contDiff.comp_contDiffOn hA, heq, heq ⟨hp, hpU⟩⟩

private theorem average_invariant
    {α : Form (M := M) I q ℝ}
    (hα : HasPartialSmoothFormFamily I (fun g : G => pullback I I (fun x : M => g • x) α))
    (h : G) :
    pullback I I (fun x : M => h • x) (average (E := E) (G := G) I α) =
      average (E := E) (G := G) I α := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let η := fun g : G => pullback I I (fun x : M => g • x) α
  change pullback I I (fun x : M => h • x) (integralForm I (compactHaar G) η) =
    integralForm I (compactHaar G) η
  have hpull : pullback I I (fun x : M => h • x) (integralForm I (compactHaar G) η) =
      integralForm I (compactHaar G) (fun g => pullback I I (fun x : M => h • x) (η g)) :=
    pullback_integralForm (μ := compactHaar G) _ hα
  rw [hpull]
  have hcomp (g : G) :
      pullback I I (fun x : M => h • x) (η g) = η (g * h) := by
    rw [← pullback_comp α ((smooth_translation (E := E) (I := I) h).mdifferentiable (by simp))
      ((smooth_translation (E := E) (I := I) g).mdifferentiable (by simp))]
    congr 1
    exact funext fun x => (mul_smul g h x).symm
  simp_rw [hcomp]
  funext x
  have hintegral := (C06.HaarProbability.compactHaar_measurePreserving_mul_right G h).integral_comp
    (MeasurableEquiv.mulRight h).measurableEmbedding
    (fun g => fiberCoordinates I (η g) x)
  exact congrArg (fun A => A.compContinuousLinearMap
    (tangentSpaceCastModel I x).toContinuousLinearMap) hintegral

private theorem average_fixed
    {α : Form (M := M) I q ℝ}
    (hα : HasPartialSmoothFormFamily I (fun g : G => pullback I I (fun x : M => g • x) α))
    (hfix : ∀ g : G, pullback I I (fun x : M => g • x) α = α) :
    average (E := E) (G := G) I α = α := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  change integralForm I (compactHaar G) (fun g : G => pullback I I (fun x : M => g • x) α) = α
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [integralForm_apply _ x v (integrable_formFamily (μ := compactHaar G) hα x)]
  simp only [hfix, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private theorem projection_of_smooth_family
    (hsmooth : ∀ {q : ℕ} {α : Form (M := M) I q ℝ}, IsSmooth I α →
      HasPartialSmoothFormFamily I (fun g : G => pullback I I (fun x : M => g • x) α))
    (C : Construction I (actionMaps (M := M) G)) :
    Nonempty (ChainProjection (E := E) I C) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have inputSmooth {q} (α : C.full.forms q) : IsSmooth I α.val :=
    ((C.full.mem_forms _).1 α.property).1
  let project (q : ℕ) : C.full.forms q →ₗ[ℝ] C.invariant.forms q :=
    { toFun := fun α => ⟨average (E := E) (G := G) I α.val, (C.invariant.mem_forms _).2
        ⟨isSmooth_integralForm (μ := compactHaar G) (hsmooth (inputSmooth α)), by
          rintro _ ⟨g, rfl⟩
          exact average_invariant (hsmooth (inputSmooth α)) g⟩⟩
      map_add' := by
        intro α β
        apply Subtype.ext
        change integralForm I (compactHaar G) _ = _
        exact integralForm_add (μ := compactHaar G)
          (hsmooth (inputSmooth α)) (hsmooth (inputSmooth β))
      map_smul' := by
        intro c α
        apply Subtype.ext
        exact integralForm_smul (I := I) (μ := compactHaar G) c
          (fun g : G => pullback I I (fun x : M => g • x) α.val) }
  have hretract (q : ℕ) (α : C.invariant.forms q) :
      project q (C.inclusion.forms q α) = α := by
    apply Subtype.ext
    change average (E := E) (G := G) I (C.inclusion.forms q α).val = α.val
    rw [C.inclusion.forms_eq]
    have hα := (C.invariant.mem_forms _).1 α.property
    exact average_fixed (hsmooth hα.1) (fun g => hα.2 _ ⟨g, rfl⟩)
  refine ⟨⟨project, fun _ _ => rfl, ?_, hretract, ?_⟩⟩
  · intro q α
    apply Subtype.ext
    change average (E := E) (G := G) I (C.full.d q α).val =
      (C.invariant.d q (project q α)).val
    rw [C.full.d_apply, C.invariant.d_apply]
    change integralForm I (compactHaar G)
        (fun g : G => pullback I I (fun x : M => g • x) (exteriorDerivative I α.val)) =
      exteriorDerivative I (integralForm I (compactHaar G)
        (fun g : G => pullback I I (fun x : M => g • x) α.val))
    have hdiff : exteriorDerivative I (integralForm I (compactHaar G)
        (fun g : G => pullback I I (fun x : M => g • x) α.val)) =
        integralForm I (compactHaar G)
          (fun g : G => exteriorDerivative I (pullback I I (fun x : M => g • x) α.val)) :=
      (exteriorDerivative_integralForm (μ := compactHaar G) (hsmooth (inputSmooth α))).2
    rw [hdiff]
    congr 1
    funext g
    exact (exteriorDerivative_pullback (smooth_translation (E := E) (I := I) g)
      (inputSmooth α)).symm
  · intro q α
    rw [hretract]

theorem exists_chainProjection : exists_chainProjectionType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _
  apply projection_of_smooth_family
  intro q α hα
  exact smooth_family_of_total_pullback (isSmooth_pullback_boundaryless hα
    (contMDiff_smul (I := 𝓘(ℝ, E)) (I' := I) (n := ∞)))

private theorem ambient_product_atlas (hAtlas : HasAmbientSmoothAtlas I M) :
    HasAmbientSmoothAtlas (𝓘(ℝ, E).prod I) (G × M) := by
  rintro _ _ ⟨c, hc, e, he, rfl⟩ ⟨d, hd, f, hf, rfl⟩
  rw [OpenPartialHomeomorph.prod_symm_trans_prod]
  let A := c.symm ≫ₕ d
  let B := e.symm ≫ₕ f
  let S := I.symm ⁻¹' B.source ∩ range I
  have hdom : (𝓘(ℝ, E).prod I).symm ⁻¹' (A.prod B).source ∩
      range (𝓘(ℝ, E).prod I) = A.source ×ˢ S := by
    rw [ModelWithCorners.range_prod]
    ext z
    change (z.1 ∈ A.source ∧ I.symm z.2 ∈ B.source) ∧
        (z.1 ∈ range 𝓘(ℝ, E) ∧ z.2 ∈ range I) ↔ _
    simp [S, and_assoc]
  rw [hdom]
  intro z hz
  have hA' := ((contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hc hd).1
  have hA : ContDiffOn ℝ ∞ A A.source := by
    simpa [A, contDiffPregroupoid, ModelWithCorners.Boundaryless.range_eq_univ] using hA'
  obtain ⟨U, u, hU, hzU, hu, heq, _⟩ := hAtlas e f he hf z.2 hz.2
  refine ⟨A.source ×ˢ U, Prod.map A u, A.open_source.prod hU, ⟨hz.1, hzU⟩,
    hA.prodMap hu, ?_, ?_⟩
  · intro y hy
    exact Prod.ext rfl (heq ⟨hy.1.2, hy.2.2⟩)
  · exact Prod.ext rfl (heq ⟨hz.2, hzU⟩)

theorem exists_chainProjection_ambient : exists_chainProjection_ambientType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hAtlas hAction
  letI : IsManifold I ∞ M := hasAmbientSmoothAtlas_isManifold hAtlas
  letI : ContMDiffSMul 𝓘(ℝ, E) I ∞ G M :=
    ⟨contMDiffOn_univ.1 (ambientSmoothOn_contMDiffOn hAction)⟩
  apply projection_of_smooth_family
  intro q α hα
  exact smooth_family_of_total_pullback
    (isSmooth_pullback_ambient (ambient_product_atlas hAtlas) hAction hα)

end
end GeoEleven.FormAverage
