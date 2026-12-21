import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LocalInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace GeoEleven

private theorem modelLocalInverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hbij : Bijective (fderiv ℝ g a)) :
    ∃ j : OpenPartialHomeomorph E F, a ∈ j.source ∧ j.source ⊆ U ∧
      (j : E → F) = g ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  let L : E ≃L[ℝ] F := (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap
    hbij).toContinuousLinearEquiv
  have hgAt := hg.contDiffAt (hU.mem_nhds ha)
  have hL : HasFDerivAt g (L : E →L[ℝ] F) a :=
    (hgAt.differentiableAt (by simp)).hasFDerivAt
  let j₀ := hgAt.toOpenPartialHomeomorph g hL (by simp)
  -- Restrict the inverse to the open locus on which its forward derivative is invertible.
  let W := U ∩ fderiv ℝ g ⁻¹' range (fun e : E ≃L[ℝ] F => (e : E →L[ℝ] F))
  have hW : IsOpen W :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
      hU ContinuousLinearEquiv.isOpen
  let j := j₀.restrOpen W hW
  refine ⟨j, ⟨hgAt.mem_toOpenPartialHomeomorph_source hL (by simp), ha, L, rfl⟩,
    fun _ hy => hy.2.1, rfl, ?_⟩
  intro y hy
  have hyW : j.symm y ∈ W := (j.map_target hy).2
  obtain ⟨D, hD⟩ := hyW.2
  have hgy := hg.contDiffAt (hU.mem_nhds hyW.1)
  have hd : HasFDerivAt g (D : E →L[ℝ] F) (j.symm y) := by
    change (D : E →L[ℝ] F) = fderiv ℝ g (j.symm y) at hD
    rw [hD]
    exact (hgy.differentiableAt (by simp)).hasFDerivAt
  exact (j.contDiffAt_symm hy hd hgy).contDiffWithinAt

private def smoothChart {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞ where
  toPartialEquiv := (chartAt E x).toPartialEquiv
  open_source := (chartAt E x).open_source
  open_target := (chartAt E x).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

open Specs.GeoEleven.LocalInverse

theorem localInverse : @localInverseType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f x hf hbij
  let a := chartAt E x
  let b := chartAt F (f x)
  let g : E → F := b ∘ f ∘ a.symm
  let U := a.target ∩ (f ∘ a.symm) ⁻¹' b.source
  have hx : x ∈ a.source := mem_chart_source E x
  have hfx : f x ∈ b.source := mem_chart_source F (f x)
  have hU : IsOpen U :=
    (hf.continuous.comp_continuousOn a.continuousOn_symm).isOpen_inter_preimage
      a.open_target b.open_source
  have ha : a x ∈ U := ⟨a.map_source hx, by
    change f (a.symm (a x)) ∈ b.source
    rwa [a.left_inv hx]⟩
  have hg : ContDiffOn ℝ ∞ g U := by
    apply ContMDiffOn.contDiffOn
    have hb : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ b b.source := contMDiffOn_chart
    have ha' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a.symm a.target := contMDiffOn_chart_symm
    exact hb.comp (hf.comp_contMDiffOn (ha'.mono inter_subset_left)) inter_subset_right
  have hd : Bijective (fderiv ℝ g (a x)) := by
    have hdg : fderiv ℝ g (a x) =
        tangentSpaceCastModel 𝓘(ℝ, F) (f x) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x ∘L (tangentSpaceCastModel 𝓘(ℝ, E) x).symm := by
      unfold mfderiv
      have hdiff := (hf x).mdifferentiableAt (by simp)
      simp only [hdiff, ↓reduceIte]
      simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      ext z
      rfl
    rw [hdg]
    exact (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).bijective.comp
      (hbij.comp (tangentSpaceCastModel 𝓘(ℝ, E) x).symm.bijective)
  obtain ⟨j, hjx, hjU, hjg, hji⟩ := modelLocalInverse hU ha hg hd
  let jSmooth : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ :=
    { toPartialEquiv := j.toPartialEquiv
      open_source := j.open_source
      open_target := j.open_target
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (j : E → F) j.source
        rw [hjg]
        exact (hg.mono hjU).contMDiffOn
      contMDiffOn_invFun := hji.contMDiffOn }
  let d := ((smoothChart x).trans jSmooth).trans (smoothChart (f x)).symm
  have hforward {y : M} (hy : y ∈ a.source) : j (a y) = b (f y) := by
    rw [hjg]
    change b (f (a.symm (a y))) = b (f y)
    rw [a.left_inv hy]
  have hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
    refine ⟨d, ⟨⟨hx, hjx⟩, ?_⟩, ?_⟩
    · change j (a x) ∈ b.target
      rw [hforward hx]
      exact b.map_source hfx
    · intro y hy
      have hya : y ∈ a.source := hy.1.1
      have hyU : a y ∈ U := hjU hy.1.2
      have hyb : f y ∈ b.source := by
        have hy' : f (a.symm (a y)) ∈ b.source := hyU.2
        rwa [a.left_inv hya] at hy'
      change f y = b.symm (j (a y))
      rw [hforward hya, b.left_inv hyb]
  refine ⟨hlocal, ?_⟩
  rw [← hlocal.mfderivToContinuousLinearEquiv_coe (by simp),
    ContinuousLinearMap.inverse_equiv]
  rfl

theorem injectiveLocalDiffeomorph : @injectiveLocalDiffeomorphType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hinj
  let U : Opens N := hf.image
  let e : M ≃ U := Equiv.ofInjective f hinj
  refine ⟨hf.isOpen_range, ⟨e, ?_, ?_⟩, fun _ => rfl⟩
  · exact (ContMDiff.subtypeVal_comp_iff U e).mp hf.contMDiff
  · intro y
    let x := e.symm y
    have hxy : f x = (y : N) := Equiv.apply_ofInjective_symm hinj y
    have hlocal := hf x
    have hs : (y : N) ∈ hlocal.localInverse.source :=
      hxy ▸ hlocal.localInverse_mem_source
    have hdiff := hlocal.contMDiffOn_localInverse.contMDiffAt
      (hlocal.localInverse_open_source.mem_nhds hs)
    refine (contMDiffAt_subtype_iff.mpr hdiff).congr_of_eventuallyEq ?_
    have hopen : IsOpen (Subtype.val ⁻¹' hlocal.localInverse.source : Set U) :=
      hlocal.localInverse_open_source.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hinj ((Equiv.apply_ofInjective_symm hinj z).trans
      (hlocal.localInverse_right_inv hz).symm)

end GeoEleven
