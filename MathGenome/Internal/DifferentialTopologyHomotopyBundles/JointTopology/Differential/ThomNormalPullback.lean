import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.ThomNormalPullback
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.ThomLocal
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace JointTopology.ThomNormalPullback
open CategoryTheory SmoothManifolds.ModelData SmoothManifolds.BundleOperationsData SmoothManifolds.AbstractTubularData
open SmoothManifolds.MapData SmoothManifolds.AtlasData
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs P202Specs.ThomClass
open scoped Topology
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
open P202.ThomClass ThomLocalSpec
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

private theorem contractBall {k : ℕ} (x : Euclidean k) (r : ℝ) (hr : 0 < r) :
    ContinuousMap.Homotopic (ContinuousMap.id (Metric.ball x r))
      (ContinuousMap.const _ (⟨x, Metric.mem_ball_self hr⟩ : Metric.ball x r)) := by
  refine ⟨⟨⟨fun p => ⟨p.1.val • x + (1 - p.1.val) • p.2.val, ?_⟩, ?_⟩,
    fun y => by simp, fun y => by simp⟩⟩
  · exact convex_ball x r (Metric.mem_ball_self hr) p.2.property
      p.1.property.1 (sub_nonneg.mpr p.1.property.2) (add_sub_cancel _ _)
  · fun_prop

theorem local_pullback : localPullbackType := by
  intro n k Y _ T s B _ _ N K hK G hG heG p a b ha hb R _ w u hu g hg
  obtain ⟨F, _, hF, _, heF, _⟩ := tubular_smoothRepresentatives N K p
  obtain ⟨c, _, hpc⟩ := B.smoothStructure.property.1.1 p
  let e := normalProductChart N a c
  let x := (c p).val
  obtain ⟨U, Φ, hU, h0, hΦ, hsupp, hform, hprop⟩ :=
    exists_tubular_product_target N K F hF heF a p ha c hpc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ h0
  rw [← ball_prod_same] at hball
  let V := Metric.ball x r ×ˢ Metric.ball (0 : Euclidean (n-k)) r
  have hpt : p.val ∈ K.target := K.inclusion_mem ⟨p, rfl⟩
  have hGp : G p.val = normalZero N p := by
    rw [heG _ hpt]
    have h : (⟨p.val, hpt⟩ : K.target) =
        K.homeomorph ⟨normalZero N p, K.zero_mem p⟩ := Subtype.ext (K.zero_eq p).symm
    rw [h, K.homeomorph.symm_apply_apply]
  have hsrc : normalZero N p ∈ e.source := by
    rw [normalProductChart_source]
    apply (SmoothManifolds.BundleData.mem_bundleChart_source _ _ _ _).mpr
    exact ⟨(normalBundle N).trivialization_baseSet a |>.symm ▸ ha, hpc⟩
  let W := K.target ∩ G ⁻¹' (e.source ∩ e ⁻¹' V)
  have hcont : ContinuousOn G K.target := fun y hy => (hG y hy).1.continuousWithinAt
  have hW : IsOpen W := hcont.isOpen_inter_preimage K.isOpen_target
    (e.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball))
  have hpW : p.val ∈ W := by
    refine ⟨hpt, ?_⟩
    change G p.val ∈ e.source ∩ e ⁻¹' V
    rw [hGp]
    refine ⟨hsrc, ?_⟩
    change normalProductChart N a c (normalZero N p) ∈ V
    rw [normalProductChart_zero N a p ha]
    exact ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  refine ⟨W, hW.mem_nhds hpW, ?_⟩
  intro P j hj
  let q : P.space → Euclidean k × Euclidean (n-k) := fun t => e (G (j.map t))
  have hq : Continuous q := e.continuousOn.comp_continuous
    (hcont.comp_continuous j.map.hom.continuous (fun t => (hj t).1))
      (fun t => (hj t).2.1)
  have hqV (t : P.space) : q t ∈ V := (hj t).2.2
  have hn (t : P.space) (ht : t ∈ P.subspace) : (q t).2 ≠ 0 := by
    intro hz
    have hzero := (normalProductChart_snd_eq_zero_iff N a c _ (hj t).2.1).mp hz
    have ht' := (hj t).1
    let z := K.homeomorph.symm ⟨j.map t, ht'⟩
    rw [heG _ ht'] at hzero
    have hmem := (tubular_mem_range_iff N K z.val.proj ⟨z.val, rfl, z.property⟩).mpr hzero
    apply j.mapsTo ht
    change (K.homeomorph (K.homeomorph.symm ⟨j.map t, ht'⟩)).val ∈ Set.range
      (@Subtype.val Y s) at hmem
    rwa [K.homeomorph.apply_symm_apply] at hmem
  let X := TopCat.of (Metric.ball x r)
  let x₀ : X := ⟨x, Metric.mem_ball_self hr⟩
  let m : X × P.space → U := fun z =>
    ⟨(z.1.val, (q z.2).2), hball ⟨z.1.property, (hqV z.2).2⟩⟩
  have hm : Continuous m := ((continuous_subtype_val.comp continuous_fst).prodMk
    (hq.comp continuous_snd).snd).subtype_mk _
  let f : prodPair X P ⟶ ambientPair (@Subtype.val Y s) :=
    { map := TopCat.ofHom ⟨Φ ∘ m, hΦ.comp hm⟩
      mapsTo := fun z hz => hsupp (m z) (hn z.2 hz) }
  let l : P ⟶ prodPair X P :=
    { map := TopCat.ofHom ⟨fun t => (⟨(q t).1, (hqV t).1⟩, t),
        (hq.fst.subtype_mk _).prodMk continuous_id⟩
      mapsTo := fun _ ht => ht }
  have hlf : l ≫ f = j := by
    refine PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun t => ?_))
    change Φ (m (l.map t)) = j.map t
    rw [hform]
    change F (e.symm (e (G (j.map t)))) = j.map t
    rw [e.left_inv (hj t).2.1, heG _ (hj t).1, heF _ (K.homeomorph.symm
      ⟨j.map t, (hj t).1⟩).property, K.homeomorph.apply_symm_apply]
  let z : P.space → NormalTotal N := fun t =>
    ⟨p, (fiberLinearCoordinates N a p ha).symm (q t).2⟩
  have hcentral (t : P.space) : e.symm (m (x₀,t)).val = z t :=
    normalProductChart_inverse_fiber N a p ha c hpc _
  have hz (t : P.space) : z t ∈ K.domain :=
    hcentral t ▸ (hprop (m (x₀,t))).2
  let d : P ⟶ slicePair N K p :=
    { map := TopCat.ofHom ⟨fun t => ⟨z t, rfl, hz t⟩,
        ((continuous_fiberLinearCoordinates_symm N a p ha).comp hq.snd).subtype_mk _⟩
      mapsTo := by
        intro t ht heq
        apply hn t ht
        change z t = normalZero N p at heq
        have he := congrArg (fun v => (normalProductChart N a c v).2) heq
        dsimp only [z] at he
        rw [normalProductChart_fiber N a p ha, normalProductChart_zero N a p ha] at he
        exact he }
  have hf : sectionAt X P x₀ ≫ f = d ≫ sliceToAmbient N K p := by
    refine PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun t => ?_))
    change Φ (m (x₀,t)) = (K.homeomorph ⟨z t, hz t⟩).val
    rw [hform, hcentral, heF _ (hz t)]
  have hprod := ThomLocal.product R N w u hu K hK b p hb g hg X x₀
    (contractBall x r hr) P d f hf
  let D := d ≫ sliceToFiber N K p ≫ fiberCoordinates N b p hb
  let h : P ⟶ localPair (Euclidean (n-k)) 0 :=
    { map := TopCat.ofHom ⟨fun t => (D.map t).down, continuous_uliftDown.comp D.map.hom.continuous⟩
      mapsTo := fun _ ht => D.mapsTo ht }
  refine ⟨h, ?_, ?_⟩
  · intro t
    have hsrc' := (hj t).2.1
    rw [normalProductChart_source] at hsrc'
    have hp := ((SmoothManifolds.BundleData.mem_bundleChart_source _ _ _ _).mp hsrc').1
    change fiberLinearCoordinates N b p hb
      ((fiberLinearCoordinates N a p ha).symm (normalProductChart N a c (G (j.map t))).2) = _
    rw [normalProductChart_apply, SmoothManifolds.BundleData.bundleChart_val _ _ _ _ hp,
      ContinuousLinearEquiv.symm_apply_apply]
  · have he : l ≫ proj X P ≫ D = h ≫ ThomCount.liftModel (n-k) :=
      PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))
    rw [← hlf, ← he, ThomLocal.pull_comp, ThomLocal.pull_comp R _ l (proj X P ≫ D)]
    exact congrArg (fun v => (relativeCohomologyFunctor R R ↑(n-k)).map l.op v) hprod
end JointTopology.ThomNormalPullback
