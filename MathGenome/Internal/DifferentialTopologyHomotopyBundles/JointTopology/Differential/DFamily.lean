import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFamily
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMapTopology
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JointTopology.DFamily
open SmoothManifolds SmoothManifolds.ModelData Filter Topology Set
noncomputable section
universe u v w
variable {r : ℕ} {k : ModelKind} {P : Type w} [TopologicalSpace P]
    {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {A : Manifold r k P} {S : Manifold m a M} {T : Manifold n b N}
    {F : P × M → N}

private theorem partialContinuous {D E H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set (D × E)} (ho : IsOpen U) {G : D × E → H}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) {z : D × E} (hz : z ∈ U) (j : ℕ) :
    ContinuousAt (fun y : D × E => iteratedFDeriv ℝ j (fun x => G (y.1,x)) y.2) z := by
  let L := ContinuousLinearMap.inr ℝ D E
  let B := ContinuousMultilinearMap.compContinuousLinearMapL (F := H)
    (E := fun _ : Fin j => E) (E₁ := fun _ => D × E) (fun _ => L)
  have hj : (j : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  apply (B.continuous.continuousAt.comp
    ((hG.contDiffAt (ho.mem_nhds hz)).continuousAt_iteratedFDeriv hj)).congr
  filter_upwards [ho.mem_nhds hz] with y hy
  let a : D × E := (y.1,0)
  let V := (fun x => a + x) ⁻¹' U
  have hv : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have hw := hv.preimage L.continuous
  have e (x : E) : a + L x = (y.1,x) := by
    change (y.1 + 0, (0 : E) + x) = _
    simp
  have h : L y.2 ∈ V := by
    change a + L y.2 ∈ U
    rwa [e]
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (a + x)) V :=
    hG.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have eq := L.iteratedFDerivWithin_comp_right hg hv.uniqueDiffOn hw.uniqueDiffOn h hj
  rw [iteratedFDerivWithin_of_isOpen j hw h, iteratedFDerivWithin_of_isOpen j hv h,
    iteratedFDeriv_comp_add_left, e] at eq
  simp only [Function.comp_def, e] at eq
  exact eq.symm

private theorem sliceSmooth (hf : IsSmoothFamily A S T F) (q : P) :
    IsSmooth S T (fun x => F (q,x)) := by
  obtain ⟨p,hp,hq⟩ := A.smoothStructure.property.1.1 q
  have hh : Continuous (fun x : M => (q,x)) := continuous_const.prodMk continuous_id
  intro x
  refine ⟨(hf.1.comp hh).continuousAt, ?_⟩
  intro c hc d hd hx hy
  obtain ⟨U,ho,hu,G,hG,he⟩ := hf.2 (q,x) p hp c hc d hd hq hx hy
  exact ⟨(fun t => ((p q).val,t)) ⁻¹' U, ho.preimage (continuous_const.prodMk continuous_id),
    hu, fun t => G ((p q).val,t),
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_preimage _ _),
    he.comp_tendsto (hh.continuousAt (x := x))⟩

private theorem derivativeContinuous (f : P → SmoothMaps S T)
    (hf : IsSmoothFamily A S T (fun z => (f z.1).val z.2))
    {c : ModelData.ModelChart m a M} {d : ModelData.ModelChart n b N}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    {z : P × M} (hx : z.2 ∈ c.source) (hy : (f z.1).val z.2 ∈ d.source) (j : ℕ) :
    ContinuousAt (fun y : P × M => chartDerivative c d (f y.1).val y.2 j) z := by
  obtain ⟨p,hp,hq⟩ := A.smoothStructure.property.1.1 z.1
  obtain ⟨U,ho,hu,G,hG,he⟩ := hf.2 z p hp c hc d hd hq hx hy
  let i := fun y : P × M => ((p y.1).val,(c y.2).val)
  have hi : ContinuousAt i z :=
    (continuous_subtype_val.continuousAt.comp ((p.continuousAt hq).comp continuousAt_fst)).prodMk
      (continuous_subtype_val.continuousAt.comp ((c.continuousAt hx).comp continuousAt_snd))
  apply ((partialContinuous (z := i z) ho hG hu j).comp (f := i) hi).congr
  filter_upwards [hi (ho.mem_nhds hu), he.eventuallyEq_nhds,
    continuousAt_snd (p := z) (c.open_source.mem_nhds hx),
    hf.1.continuousAt (x := z) (d.open_source.mem_nhds hy)] with y hU he' hc' hd'
  have hh : Continuous (fun x : M => (y.1,x)) := continuous_const.prodMk continuous_id
  symm
  apply (DMapTopology.chartDerivative_eq S T (f y.1) c d y.2 hc hd hc' hd').2
    (fun t => G ((p y.1).val,t)) _ j
  exact ⟨(fun t => ((p y.1).val,t)) ⁻¹' U, ho.preimage (continuous_const.prodMk continuous_id),
    hU, hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_preimage _ _),
    he'.comp_tendsto (hh.continuousAt (x := y.2))⟩

private theorem constantFamily (A : Manifold r k P) (g : SmoothMaps S T) :
    IsSmoothFamily A S T (fun z => g.val z.2) := by
  have hg : Continuous g.val := continuous_iff_continuousAt.mpr fun x => (g.property x).1
  refine ⟨hg.comp continuous_snd, ?_⟩
  intro z p _ c hc d hd _ hx hy
  obtain ⟨U,ho,hu,G,hG,he⟩ := (g.property z.2).2 c hc d hd hx hy
  exact ⟨Prod.snd ⁻¹' U, ho.preimage continuous_snd, hu, G ∘ Prod.snd,
    hG.comp contDiff_snd.contDiffOn (mapsTo_preimage _ _),
    he.comp_tendsto (continuousAt_snd (p := z))⟩

private theorem continuousLift (f : P → SmoothMaps S T)
    (hf : IsSmoothFamily A S T (fun z => (f z.1).val z.2)) (l : ℕ∞) :
    @Continuous P _ _ (mapTopology S T l) f := by
  unfold mapTopology
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨c,hc,d,hd,K,hK,hcK,g,hg,s,_,ε,_,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  change f q ∈ chartBall S T c d K g s ε at hq
  let W : Set (P × M) := {y | (f y.1).val y.2 ∈ d.source ∧
    ∀ j ≤ s, ‖chartDerivative c d (f y.1).val y.2 j - chartDerivative c d g.val y.2 j‖ < ε}
  have sub : ({q} : Set P) ×ˢ K ⊆ interior W := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change p = q at hp
    subst p
    apply mem_interior_iff_mem_nhds.mpr
    have h1 := hf.1.continuousAt (x := (q,x)) (d.open_source.mem_nhds (hq.1 hx))
    refine Filter.inter_mem h1 ?_
    change ∀ᶠ y : P × M in 𝓝 (q,x), ∀ j ∈ Iic s,
      ‖chartDerivative c d (f y.1).val y.2 j - chartDerivative c d g.val y.2 j‖ < ε
    apply (eventually_all_finite (finite_Iic s)).mpr
    intro j hj
    have h2 := derivativeContinuous f hf hc hd (z := (q,x)) (hcK hx) (hq.1 hx) j
    have h3 := derivativeContinuous (fun _ : P => g) (constantFamily A g) hc hd
      (z := (q,x)) (hcK hx) (hg hx) j
    exact ((h2.sub h3).norm).eventually (gt_mem_nhds (hq.2 x hx j hj))
  obtain ⟨U,V,ho,_,hu,hv,hw⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior sub
  apply mem_of_superset (ho.mem_nhds (hu (mem_singleton q)))
  intro p hp
  have h (x) (hx : x ∈ K) : (p,x) ∈ W := interior_subset (hw ⟨hp,hv hx⟩)
  exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩

theorem continuousSlices : FamilyContracts.continuousSlicesType := by
  intro r k P _ m a M _ n b N _ A S T F hf
  exact ⟨fun q => ⟨_, sliceSmooth hf q⟩, fun _ _ => rfl, continuousLift _ hf⟩

theorem radialSlices : FamilyContracts.radialSlicesType := by
  intro r k E _ _ m a M _ n b N _ R hR A S T F hf
  obtain ⟨f,he,hc⟩ := continuousSlices A S T F hf
  refine ⟨f,he,?_⟩
  let _ := smoothTopology S T
  let o : Metric.ball (0 : E) R := ⟨0, Metric.mem_ball_self hR⟩
  intro U hU
  have h : Continuous f := hc ⊤
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (h.continuousAt (x := o) hU)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hR hδ)] with p hp
  intro t
  have ht : ‖t.val • p‖ < min R δ := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg p) t.property.2)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
  have hm : t.val • p ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_min_iff.mp ht).1
  refine ⟨hm, hs ?_⟩
  change dist (t.val • p) (0 : E) < δ
  rw [dist_zero_right]
  exact (lt_min_iff.mp ht).2

end
end JointTopology.DFamily
