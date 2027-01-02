import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.StripCorrection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.StripExtension
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
namespace IndexGeometry.GEO12.StripCorrection
open private interval_extension from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.StripExtension

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def transpose (A : E →L[ℝ] V) : V →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E V ℝ).flip A).comp
    (innerSLFlip ℝ : V →L[ℝ] V →L[ℝ] ℝ)

private lemma regular {A : E →L[ℝ] V} (h : Function.Injective A) :
    ((transpose A).comp A).IsInvertible := by
  let G := (transpose A).comp A
  have hi : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro u hu
    have H : ⟪A u, A u⟫_ℝ = 0 := DFunLike.congr_fun hu u
    exact h ((inner_self_eq_zero.mp H).trans (map_zero A).symm)
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := G.toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective G (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

private def spaceD (g : ℝ × E → V) (y : ℝ × E) :=
  (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ ℝ E)

private def timeD (g : ℝ × E → V) (y : ℝ × E) := fderiv ℝ g y (1,0)

private def solve (g : ℝ × E → V) (y : ℝ × E) :=
  let A := spaceD g y
  ((transpose A).comp A).inverse (transpose A (-timeD g y))

private lemma solution {g : ℝ × E → V} {y : ℝ × E} {u : E}
    (hi : Function.Injective (spaceD g y))
    (h : ∀ v, ⟪spaceD g y v, timeD g y + spaceD g y u⟫_ℝ = 0) :
    solve g y = u := by
  apply (regular hi).inverse_apply_eq.mpr
  ext v
  change ⟪spaceD g y v, -timeD g y⟫_ℝ = ⟪spaceD g y v, spaceD g y u⟫_ℝ
  rw [inner_neg_right]
  simpa only [inner_add_right, neg_eq_iff_add_eq_zero, add_comm] using h v

private lemma smooth_solve {g : ℝ × E → V} {y : ℝ × E} (hg : ContDiff ℝ ∞ g)
    (hi : Function.Injective (spaceD g y)) :
    ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ (solve g) w := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hA : ContDiff ℝ ∞ (spaceD g) := hd.clm_comp contDiff_const
  let T : (E →L[ℝ] V) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ E V ℝ).flip
  let J : V →L[ℝ] V →L[ℝ] ℝ := innerSLFlip ℝ
  have hT : ContDiff ℝ ∞ T := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] V)
      (F := (V →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) T
  have hJ : ContDiff ℝ ∞ (fun _ : ℝ × E => J) := contDiff_const
  have hp : ContDiff ℝ ∞ (fun w => transpose (spaceD g w)) :=
    (hT.comp hA).clm_comp hJ
  have hG := hp.clm_comp hA
  have ht : ContDiff ℝ ∞ (timeD g) := hd.clm_apply contDiff_const
  filter_upwards [(hG.continuous.tendsto y).eventually (regular hi).eventually_nhds] with w hw
  exact (hw.contDiffAt_map_inverse.comp w hG.contDiffAt).clm_apply
    (hp.clm_apply ht.neg).contDiffAt
end

variable {M : Manifold} {m : ℕ} {a b : ℝ} {F : ℝ → M → Ambient m}
  {X : ℝ → TangentField M}

private def lift (p : M) (g : ℝ × Model M → Ambient m) (y : ℝ × Model M) :=
  tangentMap 𝓘(ℝ, Model M) M.model (extChartAt M.model p).symm
    (⟨y.2, solve (E := Model M) g y⟩ : TangentBundle 𝓘(ℝ, Model M) (Model M))

set_option maxHeartbeats 1000000 in
private lemma agree (hab : a < b) (hf : closedMCF (Icc a b) F)
    (hx : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Tangent M x,
      ⟪differential (F t) x v, derivWithin (fun s => F s x) (Icc a b) t +
        differential (F t) x (X t x)⟫_ℝ = 0)
    (p : M) {g : ℝ × Model M → Ambient m} (hg : ContDiff ℝ ∞ g)
    (y : ℝ × Model M) (ht : y.1 ∈ Icc a b)
    (hy : (extChartAt M.model p).target ∈ 𝓝 y.2)
    (he : ∀ᶠ w in 𝓝 y, w.1 ∈ Icc a b → g w = F w.1 ((extChartAt M.model p).symm w.2)) :
    Function.Injective (spaceD g y) ∧
    lift p g y = (⟨(extChartAt M.model p).symm y.2,
      X y.1 ((extChartAt M.model p).symm y.2)⟩ : TangentBundle M.model M) := by
  let e := extChartAt M.model p
  let x := e.symm y.2
  let D := mfderiv 𝓘(ℝ, Model M) M.model e.symm y.2
  have hD := isInvertible_mfderivWithin_extChartAt_symm (mem_of_mem_nhds hy)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset hy (extChartAt_target_subset_range p))] at hD
  have hd := (hg.differentiable (by simp) y).hasFDerivAt
  have hs := (hf.2.2.2.2 y.1 ht).1
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p
    (mem_of_mem_nhds hy)).contMDiffAt hy
  have hA : ∀ u : Model M, spaceD g y u = differential (F y.1) x (D u) := by
    have eq : F y.1 ∘ e.symm =ᶠ[𝓝 y.2] fun r => g (y.1,r) := by
      filter_upwards [((continuous_const.prodMk continuous_id :
        Continuous (fun r : Model M => (y.1,r))).tendsto y.2).eventually he] with r hr
      exact (hr ht).symm
    have ha := (hd.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)).congr_of_eventuallyEq eq
    have H := mfderiv_comp y.2 (hs.2.2.1.mdifferentiable (by simp) x)
      (hc.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, ha.fderiv] at H
    exact fun u => DFunLike.congr_fun H u
  have hi : Function.Injective (spaceD g y) := fun u v huv =>
    hD.bijective.1 (hs.2.2.2 x (by rw [← hA, ← hA]; exact huv))
  refine ⟨hi, ?_⟩
  have hT : derivWithin (fun s => F s x) (Icc a b) y.1 = timeD g y := by
    have eq : (fun s => F s x) =ᶠ[𝓝[Icc a b] y.1] fun s => g (s,y.2) := by
      filter_upwards [self_mem_nhdsWithin, (((continuous_id.prodMk continuous_const :
        Continuous (fun s : ℝ => (s,y.2))).tendsto y.1).eventually he).filter_mono
          nhdsWithin_le_nhds] with r hr hr'
      exact (hr' hr).symm
    exact ((hd.comp y.1 (hasFDerivAt_prodMk_left y.1 y.2)).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      eq ht).derivWithin (uniqueDiffOn_Icc hab _ ht)
  obtain ⟨u,hu⟩ : ∃ u : Model M, D u = X y.1 x := hD.bijective.2 (X y.1 x)
  change D u = X y.1 x at hu
  have H : solve (E := Model M) g y = u := by
    apply solution hi
    intro v
    erw [hA v, hA u, hu, ← hT]
    exact hx _ ht _ _
  change (⟨x, D (solve (E := Model M) g y)⟩ : TangentBundle M.model M) = ⟨x, X y.1 x⟩
  erw [H, hu]

private lemma smooth_lift (p : M) (g : ℝ × Model M → Ambient m) (y : ℝ × Model M)
    (hy : (extChartAt M.model p).target ∈ 𝓝 y.2) (hs : ContDiffAt ℝ ∞ (solve g) y) :
    ContMDiffAt 𝓘(ℝ, ℝ × Model M) M.model.tangent ∞ (lift p g) y := by
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p
    (mem_of_mem_nhds hy)).contMDiffAt hy
  have hpair := contDiffAt_snd.contMDiffAt.prodMk hs.contMDiffAt
  rw [chartedSpaceSelf_prod] at hpair
  have hv := (contMDiff_tangentBundleModelSpaceHomeomorph_symm
    (I := 𝓘(ℝ, Model M)) (n := ∞)).contMDiffAt.comp y hpair
  exact (hc.contMDiffAt_tangentMap
    (X := (⟨y.2, solve (E := Model M) g y⟩ : TangentBundle 𝓘(ℝ, Model M) (Model M)))
    (m := ∞) (by simp)).comp y hv

set_option maxHeartbeats 1200000 in
/-- Orthogonality determines a locally smooth correction, including at both endpoints. -/
theorem smooth_correction (hab : a < b) (hf : closedMCF (Icc a b) F)
    (hx : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Tangent M x,
      ⟪differential (F t) x v, derivWithin (fun s => F s x) (Icc a b) t +
        differential (F t) x (X t x)⟫_ℝ = 0) :
    Pullback.SmoothFieldOnStrip (Icc a b) X := by
  intro z hz
  let e := extChartAt M.model z.2
  have hi : M.model.IsInteriorPoint z.2 := by
    rw [M.model.isInteriorPoint_iff_not_isBoundaryPoint]
    change z.2 ∉ M.model.boundary M
    simp [hf.1.2]
  have ht : e.target ∈ 𝓝 (e z.2) :=
    mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp hi)
  let L : ℝ × Model M → ℝ × M := fun y => (y.1, e.symm y.2)
  let B : ℝ × M → ℝ × Model M := fun y => (y.1, e y.2)
  have hL : ContMDiffOn 𝓘(ℝ, ℝ × Model M) (𝓘(ℝ, ℝ).prod M.model) ∞ L (Icc a b ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := M.model) z.2).comp
        contDiff_snd.contMDiff.contMDiffOn (fun _ hy => hy.2))
  obtain ⟨g,hg,he⟩ := interval_extension hab hz.1 ht
    (hf.2.2.2.1.comp hL (fun _ hy => ⟨hy.1,trivial⟩)).contDiffOn
  have hB : ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞ B y := by
    filter_upwards [(continuous_snd.tendsto z).eventually
      (eventually_mem_nhds_iff.mpr ((chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) z.2).open_source.mem_nhds
        (mem_chart_source _ _)))] with y hy
    exact contMDiffAt_fst.prodMk_space
      (((contMDiffOn_extChartAt (I := M.model) (n := ∞) (x := z.2)).contMDiffAt hy).comp y
        contMDiffAt_snd)
  have hcont : Tendsto B (𝓝 z) (𝓝 (B z)) := hB.self_of_nhds.continuousAt
  have htarget : ∀ᶠ y in 𝓝 z, e.target ∈ 𝓝 (B y).2 :=
    (continuous_snd.continuousAt.tendsto.comp hcont).eventually (eventually_mem_nhds_iff.mpr ht)
  have hinj := (agree hab hf hx z.2 hg (B z) hz.1 ht he).1
  refine ⟨lift z.2 g ∘ B, ?_, eventually_nhdsWithin_iff.mpr ?_⟩
  · filter_upwards [hB, htarget, hcont.eventually (smooth_solve hg hinj)] with y hy ht' hs
    exact (smooth_lift z.2 g (B y) ht' hs).comp y hy
  · filter_upwards [htarget, hcont.eventually (eventually_eventually_nhds.mpr he),
      (continuous_snd.tendsto z).eventually (eventually_mem_set.mpr
        (extChartAt_source_mem_nhds (I := M.model) z.2))] with y hy he' hs hmem
    have H := (agree hab hf hx z.2 hg (B y) hmem.1 hy he').2
    change lift z.2 g (B y) = ⟨e.symm (e y.2), X y.1 (e.symm (e y.2))⟩ at H
    rw [e.left_inv hs] at H
    exact H

end IndexGeometry.GEO12.StripCorrection
