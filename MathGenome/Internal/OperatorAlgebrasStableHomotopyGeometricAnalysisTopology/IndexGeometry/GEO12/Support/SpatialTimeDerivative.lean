import Mathlib.Analysis.Calculus.Deriv.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpatialTimeDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
namespace IndexGeometry.GEO12.Support.SpatialTimeDerivative
variable {M : Manifold} {U : Set M} {I : Set ℝ}
    {F : ℝ → M → ℝ} {X : TangentField M} {t : ℝ} {R : M → ℝ}

private abbrev Joint (U : Set M) (I : Set ℝ) (F : ℝ → M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (I ×ˢ U)

private abbrev domain (M : Manifold) (I : Set ℝ) : Set (ℝ × Model M) :=
  I ×ˢ range M.model

private def pull (F : ℝ → M → ℝ) (a : M) (p : ℝ × Model M) :=
  F p.1 ((extChartAt M.model a).symm p.2)

variable {a y : M}

private theorem chartSmooth (ho : IsOpen U) (hf : Joint U I F)
    (ht : t ∈ I) (hy : y ∈ U) (ha : y ∈ (extChartAt M.model a).source) :
    ContDiffWithinAt ℝ ∞ (pull F a) (domain M I) (t, extChartAt M.model a y) := by
  let e := extChartAt M.model a
  let q := (t, e y)
  have h₁ : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, ℝ) ∞ Prod.fst (domain M I) q :=
    contDiffWithinAt_fst.contMDiffWithinAt
  have h₂ : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, Model M) ∞ Prod.snd (domain M I) q :=
    contDiffWithinAt_snd.contMDiffWithinAt
  have h₃ := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) a (e.map_source ha)).comp
    q h₂ (fun _ hp => hp.2)
  have hu : (e.symm ∘ Prod.snd) q ∈ U := by change e.symm (e y) ∈ U; rwa [e.left_inv ha]
  have h := h₁.prodMk h₃
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  exact ((hf _ (show (t, (e.symm ∘ Prod.snd) q) ∈ I ×ˢ U from ⟨ht,hu⟩)).comp q
    (h.mono (inter_subset_left (t := (e.symm ∘ Prod.snd) ⁻¹' U)))
    (by intro z hz; exact And.intro hz.1.1 hz.2)).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (h₃.continuousWithinAt (ho.mem_nhds hu)))

private theorem spaceEq {G : ℝ × Model M → ℝ} {L : ℝ × Model M →L[ℝ] ℝ}
    (ht : t ∈ I) (ha : y ∈ (extChartAt M.model a).source)
    (hg : HasFDerivWithinAt G L (domain M I) (t, extChartAt M.model a y))
    (heq : R =ᶠ[𝓝 y] fun z => G (t, extChartAt M.model a z)) (v : Tangent M y) :
    d R y v = L (0, components a y v) := by
  let e := extChartAt M.model a
  have h := hg.comp (e y)
    (((hasFDerivAt_const t (e y)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (e y))).hasFDerivWithinAt
      (s := range M.model)) (by intro z hz; exact ⟨ht,hz⟩)
  have hc : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e y :=
    contMDiffAt_extChartAt' (by simpa using ha)
  have hh := h.hasMFDerivWithinAt.comp y
    ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := univ))
    (fun z _ => mem_range_self _)
  unfold d
  rw [((hh.hasMFDerivAt univ_mem).congr_of_eventuallyEq heq).mfderiv]
  rfl

private theorem timeRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × E → ℝ} {L : ℝ × E →L[ℝ] ℝ} {z : E} {S : Set E}
    (hz : z ∈ S) (hg : HasFDerivWithinAt G L (I ×ˢ S) (t,z)) :
    HasDerivWithinAt (fun s => G (s,z)) (L (1,0)) I t :=
  hg.comp_hasDerivWithinAt t
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)).hasDerivWithinAt)
    (by intro s hs; exact ⟨hs,hz⟩)

private theorem chartD (ho : IsOpen U) (hf : Joint U I F)
    (ht : t ∈ I) (hy : y ∈ U) (ha : y ∈ (extChartAt M.model a).source)
    (v : Tangent M y) :
    d (F t) y v = fderivWithin ℝ (pull F a) (domain M I) (t, extChartAt M.model a y)
      (0, components a y v) := by
  apply spaceEq ht ha ((chartSmooth ho hf ht hy ha).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  filter_upwards [(isOpen_extChartAt_source a).mem_nhds ha] with z hz
  simp only [pull, (extChartAt M.model a).left_inv hz]

private theorem spatialAux (ho : IsOpen U) (hf : Joint U I F) (hx : VectorFieldOn M U X)
    (hu : UniqueDiffOn ℝ (domain M I)) :
    Joint U I (fun s z => d (F s) z (X z)) := by
  rintro ⟨s,z⟩ ⟨hs,hz⟩
  let e := extChartAt M.model z
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e z :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun p : ℝ × M => (p.1,e p.2)) (s,z) :=
    contMDiffAt_fst.prodMk_space (he.comp (s,z) contMDiffAt_snd)
  have hd := (chartSmooth ho hf hs hz (mem_extChartAt_source z)).fderivWithin_right
    (m := ∞) hu (by simp) ⟨hs,mem_range_self _⟩
  have hd' := hd.contMDiffWithinAt.comp (s,z) (hq.contMDiffWithinAt (s := I ×ˢ U))
    (by intro p hp; exact ⟨hp.1,mem_range_self _⟩)
  have ht := he.contMDiffAt_tangentMap (X := (⟨z, X z⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  have hc := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
    (n := ∞)).contMDiffAt.comp z (ht.comp z (hx.contMDiffAt (ho.mem_nhds hz)))
  have hv : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun p : ℝ × M => ((0 : ℝ),components z p.2 (X p.2))) (s,z) :=
    contMDiffAt_const.prodMk_space (hc.comp (s,z) contMDiffAt_snd)
  apply (hd'.clm_apply hv.contMDiffWithinAt).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := M.model) z).mem_nhds (mem_extChartAt_source z)))] with p hp he'
    exact chartD ho hf hp.1 hp.2 he' _
  · exact chartD ho hf hs hz (mem_extChartAt_source z) _

private theorem uniqueDomain (M : Manifold) (hi : Convex ℝ I) (hn : I.Nontrivial) :
    UniqueDiffOn ℝ (domain M I) :=
  (uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn)).prod M.model.uniqueDiffOn

theorem spatialSmooth : Specs.IndexGeometry.GEO12.SpatialTimeDerivative.spatialSmooth := by
  intro M U I F X ho hi hf hx
  by_cases hn : I.Nontrivial
  · exact spatialAux ho hf hx (uniqueDomain M hi hn)
  rintro ⟨s,z⟩ ⟨hs,hz⟩
  have hsub := not_nontrivial_iff.mp hn
  have hc : Joint U univ (fun _ => F s) := by
    apply ContMDiffOn.comp hf (contMDiffOn_const.prodMk contMDiffOn_snd)
    intro p hp
    exact ⟨hs,hp.2⟩
  have hh := (spatialAux ho hc hx (uniqueDomain M convex_univ nontrivial_univ)).mono
    (show I ×ˢ U ⊆ (univ : Set ℝ) ×ˢ U from prod_mono (subset_univ _) Subset.rfl)
  apply (hh (s,z) ⟨hs,hz⟩).congr_of_eventuallyEq _ rfl
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact congrArg (fun r => d (F r) p.2 (X p.2)) (hsub hp.1 hs)

private theorem evalD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] ℝ} {S : Set E} {q : E}
    (h : ContDiffWithinAt ℝ ∞ G S q) (v : E) :
    HasFDerivWithinAt (fun p => G p v) ((fderivWithin ℝ G S q).flip v) S q := by
  simpa using (h.differentiableWithinAt (by simp)).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const v q S)

private theorem rateEq (ho : IsOpen U) (hf : Joint U I F)
    (ht : t ∈ I) (hy : y ∈ U) (hu : UniqueDiffWithinAt ℝ I t)
    (hr : ∀ z ∈ U, HasDerivWithinAt (fun s => F s z) (R z) I t) :
    R =ᶠ[𝓝 y] fun z => fderivWithin ℝ (pull F y) (domain M I)
      (t,extChartAt M.model y z) (1,0) := by
  filter_upwards [ho.mem_nhds hy, (isOpen_extChartAt_source (I := M.model) y).mem_nhds
    (mem_extChartAt_source y)] with z hz ha
  have h := timeRate (S := range M.model) (z := extChartAt M.model y z) (mem_range_self _)
    ((chartSmooth ho hf ht hz ha).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [← h.derivWithin hu, ← (hr z hz).derivWithin hu]
  simp only [pull, (extChartAt M.model y).left_inv ha]

theorem spatialRate : Specs.IndexGeometry.GEO12.SpatialTimeDerivative.spatialRate := by
  intro M U I F X t R ho hi ht hf _ hr
  by_cases hn : I.Nontrivial
  · have hint := hi.nontrivial_iff_nonempty_interior.mp hn
    have hu := uniqueDiffOn_convex hi hint t ht
    have hud := uniqueDomain M hi hn
    constructor
    · intro _ y hy
      have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model y) y :=
        contMDiffAt_extChartAt' (mem_chart_source _ _)
      have hq : ContMDiffAt M.model 𝓘(ℝ, ℝ × Model M) ∞
          (fun z => (t,extChartAt M.model y z)) y :=
        contMDiffAt_const.prodMk_space he
      have hd := (chartSmooth ho hf ht hy (mem_extChartAt_source y)).fderivWithin_right
        (m := ∞) hud (by simp) ⟨ht,mem_range_self _⟩
      have hc := hd.contMDiffWithinAt.comp y (hq.contMDiffWithinAt (s := U))
        (by intro z _; exact ⟨ht,mem_range_self _⟩)
      have heq := rateEq ho hf ht hy hu hr
      exact (hc.clm_apply (contMDiffWithinAt_const (c := ((1 : ℝ),(0 : Model M))))).congr_of_eventuallyEq
        (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds
    · intro y hy
      have h := chartSmooth ho hf ht hy (mem_extChartAt_source y)
      have hq : (t,extChartAt M.model y y) ∈ domain M I := ⟨ht,mem_range_self _⟩
      have hd := h.fderivWithin_right (m := ∞) hud (by simp) hq
      have hcl : (t,extChartAt M.model y y) ∈ closure (interior (domain M I)) := by
        rw [(hi.prod M.model.convex_range).closure_interior_eq_closure_of_nonempty_interior
          (by rw [interior_prod_eq]; exact hint.prod M.model.nonempty_interior)]
        exact subset_closure hq
      have hsym := h.isSymmSndFDerivWithinAt (by simp) hud hcl hq
      let v : ℝ × Model M := (0,components y y (X y))
      have he := spaceEq ht (mem_extChartAt_source y) (evalD hd (1,0))
        (rateEq ho hf ht hy hu hr) (X y)
      rw [he, ContinuousLinearMap.flip_apply, hsym.eq]
      have hh := timeRate (S := range M.model) (z := extChartAt M.model y y)
        (mem_range_self _) (evalD hd v)
      exact hh.congr (fun s hs => chartD ho hf hs hy (mem_extChartAt_source y) _)
        (chartD ho hf ht hy (mem_extChartAt_source y) _)
  · refine ⟨fun h => (hn h).elim, ?_⟩
    intro y hy
    rw [hasDerivWithinAt_iff_tendsto_slope, (not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
    simp
