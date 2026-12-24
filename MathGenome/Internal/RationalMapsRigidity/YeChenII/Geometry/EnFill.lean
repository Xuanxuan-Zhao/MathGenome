import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnFill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.UniformSpace.HeineCantor
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped Topology

namespace YeChenII

open DiskSpec (S sphericalDiam sphericalDist)
open RatdefsSpec (Rat ratIterate)
open private homeChart homeChart_equiv analytic_germ identity_of_germ
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private sphericalDiam_mono sphericalDiam_le sphericalDist_le_diam
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill

private theorem rational_continuous {d : ℕ} (f : Rat d) : Continuous f.val :=
  continuous_iff_continuousAt.mpr fun x => ((rat_holomorphic f).2 x (mem_univ x)).1

private theorem rational_open {d : ℕ} (f : Rat d) : IsOpenMap f.val := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  obtain ⟨hc, a, b, hax, hbx, hgerm⟩ := (rat_holomorphic f).2 x (mem_univ x)
  let e := homeChart (M := .sphere) a
  let k := homeChart (M := .sphere) b
  have hea : e.toPartialEquiv = D12Complex.sphereCoordinate a := homeChart_equiv (M := .sphere) a
  have hkb : k.toPartialEquiv = D12Complex.sphereCoordinate b := homeChart_equiv (M := .sphere) b
  let g : ℂ → ℂ := fun z => k (f.val (e.symm z))
  have hax' : x ∈ e.source := by
    rwa [hea]
  have hbx' : f.val x ∈ k.source := by
    rwa [hkb]
  have hg : AnalyticAt ℂ g (e x) := by
    apply analytic_germ.mp
    change D12Complex.HolomorphicGermAt
      (fun z => k.toPartialEquiv (f.val (e.toPartialEquiv.symm z))) (e.toPartialEquiv x)
    rwa [hea, hkb]
  have hge : g (e x) = k (f.val x) := by
    dsimp only [g]
    rw [e.left_inv hax']
  have hconj : (k.symm ∘ g) ∘ e =ᶠ[𝓝 x] f.val := by
    filter_upwards [e.open_source.mem_nhds hax', hc (k.open_source.mem_nhds hbx')]
      with y hy hfy
    change k.symm (g (e y)) = f.val y
    dsimp only [g]
    rw [e.left_inv hy, k.left_inv hfy]
  have hnonconstant : ¬ (∀ᶠ z in 𝓝 (e x), g z = g (e x)) := by
    intro hconstant
    have h := (e.continuousAt hax').tendsto hconstant
    have heq : f.val =ᶠ[𝓝 x] (fun _ => f.val x) := by
      filter_upwards [h, hconj] with y hy he
      calc
        f.val y = k.symm (g (e y)) := he.symm
        _ = k.symm (g (e x)) := congrArg k.symm hy
        _ = f.val x := by rw [hge, k.left_inv hbx']
    have hall := identity_of_germ (M := .sphere) (N := .sphere) (U := univ) (V := univ)
      (rat_holomorphic f) (Germs.holomorphic_const univ (f.val x) isOpen_univ)
      isPreconnected_univ Subset.rfl (mem_univ x) heq
    exact rat_nonconstant f ⟨f.val x, funext fun y => hall (mem_univ y)⟩
  have hopen := hg.eventually_constant_or_nhds_le_map_nhds.resolve_left hnonconstant
  rw [hge, ← e.map_nhds_eq hax'] at hopen
  have hm := Filter.map_mono (m := k.symm) hopen
  rwa [k.symm_map_nhds_eq hbx', Filter.map_map, Filter.map_map,
    Filter.map_congr hconj] at hm

private theorem fill_image_of_small {f : S → S} (hf : Continuous f) (ho : IsOpenMap f)
    {E : Set S} (hEc : IsCompact E) (hE : IsConnected E)
    (hd : sphericalDiam E < Real.pi / 10)
    (hi : sphericalDiam (f '' fill E) < Real.pi / 10) :
    sphericalDiam (f '' E) < Real.pi / 10 ∧ f '' fill E ⊆ fill (f '' E) := by
  obtain ⟨hsub, hcompact, _, hfrontier, _⟩ := fill_properties E hEc hE hd
  have hsmall := (sphericalDiam_mono (hE.nonempty.image f) (image_mono hsub)).trans_lt hi
  refine ⟨hsmall, ?_⟩
  obtain ⟨⟨x, hx, hcomp⟩, hlarge⟩ :=
    (fill_omitted_component (f '' E) (hEc.image hf) (hE.image f hf.continuousOn) hsmall).2
  let C := (fill (f '' E))ᶜ
  change C = connectedComponentIn (f '' E)ᶜ x at hcomp
  change Real.pi / 3 ≤ sphericalDiam C at hlarge
  have hCsub : C ⊆ (f '' E)ᶜ := by
    rw [hcomp]
    exact connectedComponentIn_subset _ _
  have hC : IsPreconnected C := by
    rw [hcomp]
    exact isPreconnected_connectedComponentIn
  have hclosed := (hcompact.image hf).isClosed
  have hcover : C ⊆ f '' interior (fill E) ∪ (f '' fill E)ᶜ := by
    intro y hy
    by_cases hy' : y ∈ f '' fill E
    · obtain ⟨z, hz, rfl⟩ := hy'
      refine Or.inl ⟨z, ?_, rfl⟩
      by_contra hz'
      exact hCsub hy ⟨z, hfrontier ⟨subset_closure hz, hz'⟩, rfl⟩
    · exact Or.inr hy'
  have hdisjoint : Disjoint (f '' interior (fill E)) (f '' fill E)ᶜ :=
    disjoint_compl_right_iff_subset.mpr (image_mono interior_subset)
  have havoid : C ⊆ (f '' fill E)ᶜ := by
    refine (hC.subset_or_subset (ho _ isOpen_interior) hclosed.isOpen_compl hdisjoint hcover)
      |>.resolve_left ?_
    intro hinside
    have hnonempty : C.Nonempty := ⟨x, by rw [hcomp]; exact mem_connectedComponentIn hx⟩
    have hdiam := sphericalDiam_mono hnonempty (hinside.trans (image_mono interior_subset))
    linarith [Real.pi_pos]
  intro y hy
  by_contra hy'
  exact havoid hy' hy

private theorem spherical_uniform_control {f : S → S} (hf : Continuous f) :
    ∃ δ > (0 : ℝ), ∀ x y : S, sphericalDist x y < δ →
      sphericalDist (f x) (f y) < Real.pi / 20 := by
  obtain ⟨m, ht, hd, hc⟩ := sphericalMetric
  change @Continuous S S (inferInstance : TopologicalSpace D12Complex.RiemannSphere)
    (inferInstance : TopologicalSpace D12Complex.RiemannSphere) f at hf
  rw [← ht] at hf
  let : MetricSpace S := m
  have hu := @CompactSpace.uniformContinuous_of_continuous S S
    m.toUniformSpace m.toUniformSpace hc f hf
  obtain ⟨δ, hδ, hcontrol⟩ :=
    Metric.uniformContinuous_iff.mp hu (Real.pi / 20) (by positivity)
  refine ⟨δ, hδ, fun x y h => ?_⟩
  have hxy : @dist S m.toDist x y < δ := by rw [hd]; exact h
  simpa only [hd] using hcontrol hxy

theorem en_fill : EnFillSpec.en_fill_type := by
  intro d _ f
  have hc := rational_continuous f
  obtain ⟨δ, hδ, hcontrol⟩ := spherical_uniform_control hc
  let ν := min (Real.pi / 10) (δ / 2)
  have hν : 0 < ν := lt_min (by positivity) (by positivity)
  have hνle : ν ≤ Real.pi / 10 := min_le_left _ _
  have hstep (E : Set S) (hEc : IsCompact E) (hE : IsConnected E)
      (hd : sphericalDiam E < ν) :
      sphericalDiam (f.val '' E) < Real.pi / 10 ∧
        f.val '' fill E ⊆ fill (f.val '' E) := by
    have hd' := hd.trans_le hνle
    obtain ⟨_, _, hconn, _, hdiam⟩ := fill_properties E hEc hE hd'
    apply fill_image_of_small hc (rational_open f) hEc hE hd'
    refine (sphericalDiam_le (hconn.nonempty.image f.val) (r := Real.pi / 20) ?_).trans_lt
      (by linarith [Real.pi_pos])
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    apply (hcontrol x y ?_).le
    have hxy := (sphericalDist_le_diam hx hy).trans hdiam
    have hdδ := hd.trans_le (min_le_right (Real.pi / 10) (δ / 2))
    linarith
  refine ⟨ν, hν, hνle, hstep, ?_⟩
  intro E n hEc hE hsmall j
  induction j with
  | zero =>
      intro _
      simp [RatdefsSpec.ratIterate]
  | succ j ih =>
      intro hj
      have hj' : j ≤ n := (Nat.le_succ j).trans hj
      have hjc : Continuous (ratIterate f j) := hc.iterate j
      have hs := (hstep _ (hEc.image hjc) (hE.image _ hjc.continuousOn) (hsmall j hj')).2
      simp only [RatdefsSpec.ratIterate, Function.iterate_succ', Set.image_comp]
      exact (image_mono (ih hj')).trans hs

end YeChenII
