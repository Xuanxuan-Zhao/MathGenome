import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandSphereIsotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingTraceCharts

noncomputable section
open scoped ContDiff Topology
namespace IndexGeometry.TOP08.BandSphereIsotopy
open Geometry Surgery JointTopology.HandleData Set SmoothManifolds.ModelData
open TraceCharts Atlas SmoothManifolds.BoundaryData Filter Topology IndexGeometry.TOP05.Collars
open IndexGeometry.TOP08.Rounding BandSphereIsotopySpec

variable {q : ℕ} {M : Space}

private def tests (q : ℕ) : Plots (S q) := ambient Subtype.val

/-- Move the Euclidean sphere charts into the interior of the half-space model. -/
private theorem sphereAtlas (n : ℕ) :
    ∃ L : SmoothManifolds.SmoothManifold (n+1) .halfSpace (S (n+1)),
      ∀ z, matchesAt (tests (n+1)) (charts L) id z := by
  let K : Set (ModelChart (n+1) .halfSpace (S (n+1))) := {c | adapted (tests (n+1)) ∅ c}
  have h : LocalModels n (tests (n+1)) ∅ := by
    intro z
    obtain ⟨c,hc,tc⟩ := flat_sphere z
    let l : V (n+1) ≃L[ℝ] Euclidean n × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,V,Euclidean])
    let i := Prod.map (id : Euclidean n → Euclidean n) positiveHeight
    have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap positive_open
    have hd : Module.finrank ℝ (Euclidean n) = n := by simp [Euclidean]
    let e := ((c.trans l.toHomeomorph.toOpenPartialHomeomorph).trans
      (hi.toOpenPartialHomeomorph i)).trans (halfE hd).toOpenPartialHomeomorph
    refine ⟨e,⟨?_,?_⟩,⟨⟨⟨hc,trivial⟩,trivial⟩,trivial⟩⟩
    · intro a _
      change False ↔ (halfE hd (i (l (c a)))).val ∈ _
      rw [halfE_face]
      exact iff_of_false id (Real.exp_pos _).ne'
    · intro d s g x hx
      have eq (cg : ContinuousAt g x) :
          tests (n+1) s g x ↔ Plot (fun y => (e (g y)).val) x := by
        refine Iff.trans ?_ (halfE_plot (x := x) hd (i ∘ l ∘ c ∘ g)).symm
        exact (tc s g x hx.1.1.1 cg).trans (((linear_plot (x := x) l (c ∘ g)).symm.trans
          (plot_pair (l ∘ c ∘ g))).trans (and_congr_right fun _ =>
            (exp_plot (fun y => (l (c (g y))).2)).symm))
      refine ⟨fun hg => ?_,fun hg => (eq hg.1).mpr hg.2⟩
      have cg := IsInducing.subtypeVal.continuousAt_iff.mpr
        (show ContinuousAt (Subtype.val ∘ g) x from (show Plot (Subtype.val ∘ g) x from hg).cont)
      exact ⟨cg,(eq cg).mp hg⟩
  have hs := atlas_of_extends K h (fun _ he _ ha _ hx hy => adapted_transition he ha hx hy)
  let W := fromAtlas (lastModel n) (lastModel_val _) K hs
  refine ⟨W.presentation,?_⟩
  intro z d s f x _
  let e := (gluedCharts K hs).chartAt (f x)
  have he : adapted (tests (n+1)) ∅ e := (gluedCharts K hs).chart_mem_atlas (f x)
  have hx : f x ∈ e.source := (gluedCharts K hs).mem_chart_source (f x)
  rw [he.2 s f x hx]
  exact ⟨fun h => Atlas.chartPlot (M := W) (g := f) h.1 h.2,
    fun h => ⟨h.1,Atlas.plotChart (M := W) (g := f) h⟩⟩

variable {L : SmoothManifolds.SmoothManifold q .halfSpace (S q)}
  {H : unitInterval × S q → M}

set_option maxHeartbeats 1500000 in
/-- Test on the range of time and chart coordinates. Only the chart value of
    the chosen preimage is used, so no global inverse of the chart is needed. -/
private lemma joint (hL : ∀ z, matchesAt (tests q) (charts L) id z) (h : Stage H) :
    JointTopology.IsSmoothPathFamily L M.presentation H := by
  refine ⟨h.1,?_⟩
  intro z c hc b hb hz hzb
  let l : (ℝ × Euclidean q) ≃L[ℝ] Euclidean (q+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,Module.finrank_prod,add_comm])
  let i := fun y : unitInterval × S q => l (y.1.val,(c y.2).val)
  let s := range i
  let j : unitInterval × S q → s := rangeFactorization i
  let o := j z
  let f : s → unitInterval := fun a => a.property.choose.1
  let u : s → ModelSpace q .halfSpace := fun a => c a.property.choose.2
  have eu (a : s) : (f a).val = (l.symm a.val).1 ∧ (u a).val = (l.symm a.val).2 := by
    have e : l ((f a).val,(u a).val) = a.val := a.property.choose_spec
    rw [← e,l.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  have pf : Plot (fun a => (f a).val) o :=
    ⟨univ,isOpen_univ,trivial,Prod.fst ∘ l.symm,
      (contDiff_fst.comp l.symm.contDiff).contDiffOn,Eventually.of_forall fun a => (eu a).1.symm⟩
  have pu : Plot (fun a => (u a).val) o :=
    ⟨univ,isOpen_univ,trivial,Prod.snd ∘ l.symm,
      (contDiff_snd.comp l.symm.contDiff).contDiffOn,Eventually.of_forall fun a => (eu a).2.symm⟩
  have ej (y : unitInterval × S q) : f (j y) = y.1 ∧ u (j y) = c y.2 := by
    have e := eu (j y)
    change (f (j y)).val = (l.symm (i y)).1 ∧ (u (j y)).val = (l.symm (i y)).2 at e
    unfold i at e
    rw [l.symm_apply_apply] at e
    exact ⟨Subtype.ext e.1,Subtype.ext e.2⟩
  have cu : ContinuousAt u o := IsInducing.subtypeVal.continuousAt_iff.mpr pu.cont
  have ho : u o ∈ c.target := (ej z).2.symm ▸ c.map_source hz
  let g := c.symm ∘ u
  have cg : ContinuousAt g o := (c.symm.continuousAt ho).comp cu
  have pg : charts L s g o := by
    apply (JointTopology.DGlue.testChart L hc s g o (c.map_target ho)).mpr
    refine ⟨cg,plot_congr pu ?_⟩
    filter_upwards [cu.eventually (c.open_target.eventually_mem ho)] with a ha
    exact congrArg Subtype.val (c.right_inv ha).symm
  have ph := (h.2.2 cg).1 f pf ((hL _ _ s g o rfl).mpr pg)
  have eg (y : unitInterval × S q) (hy : y.2 ∈ c.source) :
      (f (j y),g (j y)) = y := by
    unfold g
    rw [Function.comp_apply,(ej y).1,(ej y).2,c.left_inv hy]
  obtain ⟨U,hU,hu,G,hG,eG⟩ := ph.2 b hb (by change H (f (j z),g (j z)) ∈ _; rwa [eg z hz])
  have cj : ContinuousAt j z := IsInducing.subtypeVal.continuousAt_iff.mpr
    (l.continuous.continuousAt.comp ((continuous_fst.subtype_val.continuousAt).prodMk_nhds
      (continuous_subtype_val.continuousAt.comp ((c.continuousAt hz).comp continuous_snd.continuousAt))))
  refine ⟨l ⁻¹' U,hU.preimage l.continuous,hu,G ∘ l,
    hG.comp l.contDiff.contDiffOn (fun _ hx => hx),?_⟩
  filter_upwards [cj.eventually eG,continuous_snd.continuousAt.eventually
    (c.open_source.eventually_mem hz)] with y ey hy
  change G (i y) = (b (H (f (j y),g (j y)))).val at ey
  rw [eg y hy] at ey
  exact ey

private lemma isotopy (hL : ∀ z, matchesAt (tests q) (charts L) id z) (h : Stage H) :
    JointTopology.IsEmbeddingIsotopy L M.presentation H := by
  refine ⟨joint hL h,fun t => ?_⟩
  have ct : Continuous (fun a => H (t,a)) := h.1.comp (continuous_const.prodMk continuous_id)
  have emb := (ct.isClosedEmbedding (h.2.1 t)).isEmbedding
  apply JointTopology.Decomposition.plotEmbedding
    (X := (⟨S q,.halfSpace,L⟩ : Body q)) (Y := asBody M)
    (u := fun a => H (t,a)) emb
  intro z d s g x e
  refine (hL z d s g x e).symm.trans ?_
  constructor
  · intro hg
    have cg : ContinuousAt g x := ((hL z d s g x e).mp hg).1
    exact (h.2.2 cg).1 (fun _ => t)
      ⟨univ,isOpen_univ,trivial,fun _ => t.val,contDiff_const.contDiffOn,EventuallyEq.rfl⟩ hg
  · intro hg
    have cg : ContinuousAt g x := emb.isInducing.continuousAt_iff.mpr hg.1
    exact (h.2.2 cg).2 t hg

private def step (a : ℝ) (t : unitInterval) : unitInterval :=
  ⟨Real.smoothTransition (4*t.val-a),Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

/-- A motion locally given by a smooth time change inherits both plot tests. -/
private lemma localStage
    (loc : ∀ t : unitInterval, ∃ (F : unitInterval × S q → M) (a : ℝ), Stage F ∧
      ∀ᶠ w in 𝓝 t, ∀ x, H (w,x) = F (step a w,x)) : Stage H := by
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro z
    obtain ⟨F,a,hF,e⟩ := loc z.1
    have cs : Continuous (step a) := by
      unfold step
      exact Continuous.subtype_mk (Real.smoothTransition.continuous.comp (by fun_prop)) _
    apply (hF.1.comp ((cs.comp continuous_fst).prodMk continuous_snd)).continuousAt.congr
    filter_upwards [continuous_fst.continuousAt.eventually e] with y hy using (hy y.2).symm
  · intro t x y he
    obtain ⟨F,a,hF,e⟩ := loc t
    exact hF.2.1 _ ((e.self_of_nhds x).symm.trans (he.trans (e.self_of_nhds y)))
  intro d s o g cg
  constructor
  · intro f hf hg
    obtain ⟨F,a,hF,e⟩ := loc (f o)
    have pf : Plot (fun x => (f x).val) o := hf
    have cf : ContinuousAt f o := IsInducing.subtypeVal.continuousAt_iff.mpr pf.cont
    have ps : Plot (fun x => (step a (f x)).val) o :=
      pf.comp isOpen_univ trivial (H := fun r => Real.smoothTransition (4*r-a))
        (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn EventuallyEq.rfl
    apply CollarTransfer.chart_congr (N := M) ((hF.2.2 cg).1 (step a ∘ f) ps hg)
    filter_upwards [cf.eventually e] with y hy using (hy (g y)).symm
  · intro t ht
    obtain ⟨F,a,hF,e⟩ := loc t
    apply (hF.2.2 cg).2 (step a t)
    exact CollarTransfer.chart_congr (N := M) ht (Eventually.of_forall fun y => e.self_of_nhds (g y))

theorem result : BandSphereIsotopySpec.result := by
  intro q M hq U V hU hV meet
  obtain ⟨n,rfl⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
  obtain ⟨L,hL⟩ := sphereAtlas n
  let F := fun z : unitInterval × S (n+1) =>
    if z.1.val ≤ 1/2 then U (step 0 z.1,z.2) else V (step 3 z.1,z.2)
  have first (t : unitInterval) (ht : 1/4 ≤ t.val) : step 0 t = 1 :=
    Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
  have last (t : unitInterval) (ht : t.val ≤ 3/4) : step 3 t = 0 :=
    Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
  refine ⟨.halfSpace,L,F,isotopy hL (localStage ?_),?_,?_,?_⟩
  · intro t
    by_cases ht : t.val ≤ 1/2
    · refine ⟨U,0,hU,?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (gt_mem_nhds (show t.val < 3/4 by linarith))] with w hw
      intro x
      change w.val < 3/4 at hw
      dsimp [F]
      split
      · rfl
      · rw [last w hw.le,first w (by linarith),meet]
    · refine ⟨V,3,hV,?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge ht))] with w hw
      intro x
      exact ite_eq_right (not_le.mpr hw)
  · intro x
    have h0 : step 0 0 = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos (by norm_num))
    norm_num [F,h0]
  · intro x
    have h1 : step 3 1 = 1 := Subtype.ext (Real.smoothTransition.one_of_one_le (by norm_num))
    norm_num [F,h1]
  · intro t x
    by_cases ht : t.val ≤ 1/2
    · exact Or.inl ⟨step 0 t,ite_eq_left ht⟩
    · exact Or.inr ⟨step 3 t,ite_eq_right ht⟩

end IndexGeometry.TOP08.BandSphereIsotopy
