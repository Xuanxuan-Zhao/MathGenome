import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJetChartChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.JetSpec
open IndexGeometry.GEO12.Support.AtlasComparison
namespace IndexGeometry.TOP08.MultiJetChartChange

set_option backward.isDefEq.respectTransparency false
private theorem transition {X : Space} {c x : X}
    (hc : x ∈ (extChartAt X.model c).source) :
    let e := extChartAt X.model x
    ∃ C : E X → E X, Local C (e x) ∧ fderiv ℝ C (e x) = chartD c x ∧
      ∀ᶠ u in 𝓝 x, C (e u) = extChartAt X.model c u := by
  let e := extChartAt X.model x
  let g := extChartAt X.model c
  have h := (contMDiff_iff.mp (contMDiff_id (I := X.model) (M := X.carrier) (n := ∞))).2 x c
  have hn : g.source ∈ 𝓝 x := (isOpen_extChartAt_source c).mem_nhds hc
  rw [← map_extChartAt_symm_nhdsWithin_range (I := X.model) x] at hn
  obtain ⟨U,ho,hx,C,dC,eq⟩ := allCharts Seeley.halfSpaceExtension X x (E X) _ _
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := X.model) x) hn) h
  refine ⟨C,⟨U,ho,hx,dC⟩,?_,?_⟩
  · have md : MDifferentiableAt X.model 𝓘(ℝ,E X) g x := mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hc)
    have der := ((dC.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have de := (der.hasFDerivWithinAt.congr_of_eventuallyEq eq.symm
      (eq.symm.self_of_nhdsWithin (mem_range_self _))).fderivWithin
        X.model.uniqueDiffWithinAt_image
    unfold chartD mfderiv
    rw [ite_eq_left md]
    exact de.symm
  · rw [← map_extChartAt_nhds] at eq
    filter_upwards [eventually_map.mp eq, extChartAt_source_mem_nhds (I := X.model) x] with u hu hs
    change C (e u) = g (e.symm (e u)) at hu
    rwa [e.left_inv hs] at hu

variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem Local.near {H : V → W} {z : V} (h : Local H z) :
    ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ H u := by
  obtain ⟨s,hs,hz,hd⟩ := h
  filter_upwards [hs.mem_nhds hz] with u hu
  exact hd.contDiffAt (hs.mem_nhds hu)

private theorem diffD {H : V → W} {z : V} (h : Local H z) :
    DifferentiableAt ℝ (fderiv ℝ H) z :=
  (h.near.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

private theorem diffA {H : P × V → W} {z : P × V} (h : Local H z) :
    DifferentiableAt ℝ (A H) z :=
  (diffD h).clm_comp (differentiableAt_const _)

private def liftChart (C : V → V) (z : P × V) := (z.1,C z.2)

private theorem calculus {H G : P × V → W} {C : V → V} {B : W → W}
    {z : P × V} {s : Set (P × V)} (hz : z ∈ s) (hs : UniqueDiffOn ℝ s)
    (hH : Local H z) (hG : Local G (liftChart C z)) (hC : Local C z.2) (hB : Local B (H z))
    (he : G ∘ liftChart C =ᶠ[𝓝[s] z] B ∘ H) (r : P) (v : V) :
    fderiv ℝ G (liftChart C z) (r,fderiv ℝ C z.2 v) = fderiv ℝ B (H z) (fderiv ℝ H z (r,v)) ∧
    ∀ k : V, A H z k = 0 → ∃ w : V,
      fderiv ℝ (A G) (liftChart C z) (r,fderiv ℝ C z.2 v) (fderiv ℝ C z.2 k) +
        A G (liftChart C z) w = fderiv ℝ B (H z) (fderiv ℝ (A H) z (r,v) k) := by
  let L := fun u : P × V => (ContinuousLinearMap.fst ℝ P V).prod
    ((fderiv ℝ C u.2).comp (ContinuousLinearMap.snd ℝ P V))
  have dl (u : P × V) (h : ContDiffAt ℝ ∞ C u.2) : HasFDerivAt (liftChart C) (L u) u :=
    hasFDerivAt_fst.prodMk (((h.differentiableAt (by simp)).hasFDerivAt).comp u hasFDerivAt_snd)
  have dz := dl z hC.near.self_of_nhds
  have dh := (hH.near.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have first : ∀ᶠ u in 𝓝[s] z, (fderiv ℝ G (liftChart C u)).comp (L u) =
      (fderiv ℝ B (H u)).comp (fderiv ℝ H u) := by
    filter_upwards [he.fderivWithin (𝕜 := ℝ), self_mem_nhdsWithin,
      (continuous_snd.tendsto z).eventually hC.near |>.filter_mono nhdsWithin_le_nhds,
      (dz.continuousAt.eventually hG.near).filter_mono nhdsWithin_le_nhds,
      (dh.continuousAt.eventually hB.near).filter_mono nhdsWithin_le_nhds,
      hH.near.filter_mono nhdsWithin_le_nhds] with u eq hu dc dg db du
    have left := (dg.differentiableAt (by simp)).hasFDerivAt.comp u (dl u dc)
    have right := (db.differentiableAt (by simp)).hasFDerivAt.comp u
      (du.differentiableAt (by simp)).hasFDerivAt
    exact (left.hasFDerivWithinAt.fderivWithin (hs u hu)).symm.trans
      (eq.trans (right.hasFDerivWithinAt.fderivWithin (hs u hu)))
  refine ⟨DFunLike.congr_fun (first.self_of_nhdsWithin hz) (r,v),?_⟩
  intro k hk
  have spatial : (fun u => (A G (liftChart C u)).comp (fderiv ℝ C u.2)) =ᶠ[𝓝[s] z]
      (fun u => (fderiv ℝ B (H u)).comp (A H u)) := by
    filter_upwards [first] with u hu
    apply ContinuousLinearMap.ext
    intro l
    exact DFunLike.congr_fun hu (0,l)
  have eq := spatial.fderivWithin_eq_of_mem (𝕜 := ℝ) hz
  have lhs := ((diffA hG).hasFDerivAt.comp z dz).clm_comp
    ((diffD hC).hasFDerivAt.comp z hasFDerivAt_snd)
  have rhs := ((diffD hB).hasFDerivAt.comp z dh).clm_comp (diffA hH).hasFDerivAt
  have d := (lhs.hasFDerivWithinAt.fderivWithin (hs z hz)).symm.trans
    (eq.trans (rhs.hasFDerivWithinAt.fderivWithin (hs z hz)))
  have q := congrArg (fun F : P × V →L[ℝ] V →L[ℝ] W => F (r,v) k) d
  refine ⟨fderiv ℝ (fderiv ℝ C) z.2 v k,?_⟩
  change A G (liftChart C z) (fderiv ℝ (fderiv ℝ C) z.2 v k) +
    fderiv ℝ (A G) (liftChart C z) (r,fderiv ℝ C z.2 v) (fderiv ℝ C z.2 k) =
    fderiv ℝ B (H z) (fderiv ℝ (A H) z (r,v) k) +
      fderiv ℝ (fderiv ℝ B) (H z) (fderiv ℝ H z (r,v)) (A H z k) at q
  rwa [hk,map_zero,add_zero,add_comm] at q

theorem transfer : Transfer := by
  intro D _ _ _ b X M p t x c a f H G y e e' d d' z z' S hf hc ha hH hG h₁ h₂ r v
  obtain ⟨C,hC,dC,ec⟩ := transition hc
  obtain ⟨B,hB,dB,eb⟩ := transition ha
  have hz : z ∈ S := ⟨trivial,mem_range_self _⟩
  have center : liftChart C z = z' := Prod.ext rfl ec.self_of_nhds
  have val : H z = d y := by
    have h := h₁.self_of_nhdsWithin hz
    change H z = d (f (p,t,e.symm (e x))) at h
    rwa [e.left_inv (mem_extChartAt_source _)] at h
  let u := fun w : (D × Time b) × E X => e.symm w.2
  have ts : Tendsto (fun w : (D × Time b) × E X => w.2) (𝓝[S] z) (𝓝[range X.model] (e x)) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.2)
  have tu : Tendsto u (𝓝[S] z) (𝓝 x) := by
    have te : Tendsto e.symm (𝓝[range X.model] (e x)) (𝓝 x) :=
      (map_extChartAt_symm_nhdsWithin_range (I := X.model) x).le
    exact te.comp ts
  have ct : ∀ᶠ w in 𝓝[S] z, C w.2 = e' (u w) := by
    filter_upwards [tu.eventually ec,ts (extChartAt_target_mem_nhdsWithin x)] with w hw ht
    change C (e (e.symm w.2)) = e' (u w) at hw
    rwa [e.right_inv ht] at hw
  have tl : Tendsto (liftChart C) (𝓝[S] z) (𝓝[S] z') := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · rw [← center]
      exact (continuousAt_fst.prodMk_nhds
        (hC.near.self_of_nhds.continuousAt.comp (x := z) continuousAt_snd)).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [ct] with w hw
      refine ⟨trivial,?_⟩
      change C w.2 ∈ range X.model
      rw [hw]
      exact mem_range_self _
  have tf : Tendsto (fun w => f (w.1.1,w.1.2,u w)) (𝓝[S] z) (𝓝 y) :=
    hf.tendsto.comp ((continuousAt_fst.fst.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
      ((continuousAt_fst.snd.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds tu))
  have he : G ∘ liftChart C =ᶠ[𝓝[S] z] B ∘ H := by
    filter_upwards [tl.eventually h₂,h₁,ct,tf.eventually eb,
      tu ((isOpen_extChartAt_source c).mem_nhds hc)] with w hg hh hw hb hs
    change G (liftChart C w) = d' (f (w.1.1,w.1.2,e'.symm (C w.2))) at hg
    change H w = d (f (w.1.1,w.1.2,u w)) at hh
    change G (liftChart C w) = B (H w)
    rw [hg,hh,hw,e'.left_inv hs]
    exact hb.symm
  have h := calculus hz (uniqueDiffOn_univ.prod X.model.uniqueDiffOn) hH
    (C := C) (B := B) (by rwa [center]) hC (by rwa [val]) he r v
  rw [center,val,dB] at h
  change fderiv ℝ C z.2 = chartD c x at dC
  rwa [dC] at h

end IndexGeometry.TOP08.MultiJetChartChange
