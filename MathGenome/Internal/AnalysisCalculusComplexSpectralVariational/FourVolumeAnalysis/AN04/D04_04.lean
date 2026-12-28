import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D04_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ExpCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.TorusCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C04_03
import Mathlib.Analysis.Convex.Contractible

open D12Complex D12Complex.Surfaces D12Complex.Ch20.ModelCoverings
open D12Complex.TorusSurface Set Filter Topology
open Specs.FourVolumeAnalysis.AN04.ExplicitCovers
namespace FourVolumeAnalysis.AN04.ExplicitCovers
noncomputable section

private theorem deck {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : RiemannSurface X) (p : X → Y) (hp : IsCoveringMap p)
    (e : ComplexChart X) (he : e ∈ S.atlas) (hs : ∀ x, x ∈ e.val.source)
    (emb : IsEmbedding e.val) (L : Set ℂ) (neg : ∀ l ∈ L, -l ∈ L)
    (fiber : ∀ x y, p y = p x → ∃ l ∈ L, e.val y = e.val x + l)
    (shift : ∀ l ∈ L, ∀ x, ∃ y, p y = p x ∧ e.val y = e.val x + l) :
    translations S p e.val L := by
  classical
  let := S.connected
  have holo (f : X → X) (l : ℂ) (h : ∀ x, e.val (f x) = e.val x + l) :
      HolomorphicMap S S f := by
    have cf : Continuous f := by
      apply emb.continuous_iff.mpr
      rw [show e.val ∘ f = fun x => e.val x + l from funext h]
      exact emb.continuous.add continuous_const
    intro x
    refine ⟨cf.continuousAt, e, he, e, he, hs x, hs _, ?_⟩
    have hg : HolomorphicGermAt (fun z => z + l) (e.val x) :=
      ⟨univ, trivial, isOpen_univ, fun _ _ => differentiableAt_id.add_const _⟩
    apply hg.congr
    filter_upwards [e.val.open_target.mem_nhds (e.val.map_source (hs x))] with z hz
    rw [coordinateMap, h, e.val.right_inv hz]
  have make (l : ℂ) (hl : l ∈ L) :
      ∃ g ∈ deckGroup S p, ∀ x, e.val (g x) = e.val x + l := by
    choose f hf heq using shift l hl
    choose r _ hr using shift (-l) (neg l hl)
    let g : Equiv.Perm X := ⟨f, r,
      fun x => emb.injective (by rw [hr, heq, add_neg_cancel_right]),
      fun x => emb.injective (by rw [heq, hr, neg_add_cancel_right])⟩
    exact ⟨g, ⟨⟨holo f l heq, holo r (-l) hr⟩, funext hf⟩, heq⟩
  refine ⟨?_, make⟩
  intro g hg
  let a := Classical.arbitrary X
  obtain ⟨l, hl, ha⟩ := fiber a (g a) (congrFun hg.2 a)
  obtain ⟨f, hf, h⟩ := make l hl
  have eq : (g : X → X) = f := hp.eq_of_comp_eq
    (continuous_iff_continuousAt.mpr fun x => (hg.1.1 x).1)
    (continuous_iff_continuousAt.mpr fun x => (hf.1.1 x).1)
    (hg.2.trans hf.2.symm) a (emb.injective (ha.trans (h a).symm))
  exact ⟨l, hl, fun x => (congrArg e.val (congrFun eq x)).trans (h x)⟩

private def standard : ComplexChart ℂ :=
  ⟨OpenPartialHomeomorph.refl ℂ, univ_nonempty, isOpen_univ, isPreconnected_univ⟩

private theorem negPeriods : ∀ l ∈ periods, -l ∈ periods := by
  rintro _ ⟨k, rfl⟩
  exact ⟨-k, by simp⟩

theorem puncturedPlane : Specs.FourVolumeAnalysis.AN04.ExplicitCovers.puncturedPlane := by
  refine ⟨⟨exp_holomorphicCovering, inferInstance⟩,
    deck plane expProjection Complex.isCoveringMap_exp standard rfl (fun _ => trivial)
      IsEmbedding.id periods negPeriods ?_ ?_⟩
  · intro x y h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val h)
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  · rintro _ ⟨k, rfl⟩ x
    exact ⟨x + k * period, Subtype.ext (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩), rfl⟩

theorem torus : Specs.FourVolumeAnalysis.AN04.ExplicitCovers.torus := by
  intro a b hab
  obtain ⟨d, hd, S, hS, _, hc⟩ := TorusCover.surface_cover a b hab
  have hp := ((P202.Topology.coveringBridge _ _ _).mp hc.1).1
  refine ⟨⟨d, hd, S, hS, hc, inferInstance⟩,
    deck plane (projection a b) hp standard rfl (fun _ => trivial) IsEmbedding.id
      _ (fun _ hl => (lattice a b).neg_mem hl) ?_ ?_⟩
  · intro x y h
    exact ⟨y - x, (projection_eq_iff y x).mp h, (sub_add_cancel y x).symm.trans (add_comm _ _)⟩
  · exact fun l hl x => ⟨x + l, periodic_projection a b x l hl, rfl⟩

private theorem localExp {U V : Set ℂ} (hu : IsDomain U) (hv : IsDomain V)
    (p : U → V) (pe : ∀ x, (p x).val = Complex.exp x.val) (x : U) :
    LocallyBiholomorphicAt (planeDomain U hu) (planeDomain V hv) p x := by
  let e := planeChart U hu
  let d := planeChart V hv
  let F := coordinateMap e d p
  have et : e.val.target = U := planeChart_target U hu
  have eq (z : ℂ) (hz : z ∈ U) : F =ᶠ[𝓝 z] Complex.exp := by
    filter_upwards [hu.2.1.mem_nhds hz] with w hw
    have he : (e.val.symm w).val = w := e.val.right_inv (et.symm ▸ hw)
    exact (pe _).trans (congrArg Complex.exp he)
  have hf : HolomorphicOn U F :=
    ⟨hu.2.1, fun z hz => (eq z hz).differentiableAt_iff.mpr Complex.differentiableAt_exp⟩
  have hn : deriv F x.val ≠ 0 := by
    rw [(eq _ x.property).deriv_eq, Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  obtain ⟨A, B, g, hx, _, ha, pair, _⟩ :=
    LocalHolomorphicInverse.local_holomorphic_inverse U F x.val hf x.property hn
  refine ⟨e, ?_, d, ?_, trivial, trivial, A, B, g, hx, ?_, ?_, pair⟩
  · rw [planeDomain_atlas]; exact mem_singleton _
  · rw [planeDomain_atlas]; exact mem_singleton _
  · exact fun z hz => ⟨et.symm ▸ ha hz, trivial⟩
  · intro z hz
    rw [← pair.2.2.2.2.2 hz]
    exact d.val.map_source trivial

private theorem model (U V : Set ℂ) (pre : Complex.exp ⁻¹' V = U)
    (op : IsOpen V) (nz : ∀ z ∈ V, z ≠ 0) (ne : U.Nonempty)
    (proper : U ≠ univ) (cv : Convex ℝ U) : diskModel U V := by
  subst U
  let A := Complex.exp ⁻¹' V
  have hu : IsDomain A := ⟨ne, op.preimage Complex.continuous_exp, cv.isPreconnected⟩
  have logmem (z : ℂ) (hz : z ∈ V) : Complex.log z ∈ A := by
    change Complex.exp (Complex.log z) ∈ V
    rwa [Complex.exp_log (nz z hz)]
  have im : Complex.exp '' A = V := by
    exact Subset.antisymm (image_preimage_subset _ _) fun z hz =>
      ⟨_, logmem z hz, Complex.exp_log (nz z hz)⟩
  have hv : IsDomain V := by
    refine ⟨im ▸ ne.image _, op, ?_⟩
    exact im ▸ hu.2.2.image _ Complex.continuous_exp.continuousOn
  let := cv.contractibleSpace ne
  have sc : SimplyConnectedSpace A := inferInstance
  obtain ⟨a, ha⟩ := ne
  obtain ⟨F, ⟨hF, _⟩, _⟩ := normalizedRiemannMapping A hu sc proper a ha
  let p : A → V := V.restrictPreimage Complex.exp
  have hp : IsCoveringMap p :=
    (Complex.isCoveringMapOn_exp.mono (show V ⊆ {0}ᶜ from fun z hz => nz z hz)).isCoveringMap_restrictPreimage
  have surj : Function.Surjective p := fun z =>
    ⟨⟨_, logmem z.val z.property⟩, Subtype.ext (Complex.exp_log (nz _ z.property))⟩
  refine ⟨rfl, ⟨F, hF⟩, hu, hv, p, fun _ => rfl,
    ⟨⟨(P202.Topology.coveringBridge _ _ p).mpr ⟨hp, surj⟩, localExp hu hv p (fun _ => rfl)⟩, sc⟩,
    deck (planeDomain A hu) p hp (planeChart A hu) ?_ (fun _ => trivial)
      IsEmbedding.subtypeVal periods negPeriods ?_ ?_⟩
  · rw [planeDomain_atlas]; exact mem_singleton _
  · intro x y h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val h)
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  · rintro _ ⟨k, rfl⟩ x
    have h : Complex.exp (x.val + k * period) = Complex.exp x.val :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩
    exact ⟨⟨_, show Complex.exp (x.val + k * period) ∈ V from h.symm ▸
      (show Complex.exp x.val ∈ V from x.property)⟩, Subtype.ext h, rfl⟩

theorem puncturedDisk : Specs.FourVolumeAnalysis.AN04.ExplicitCovers.puncturedDisk := by
  apply model
  · ext w
    simp [Complex.norm_exp, Complex.exp_ne_zero, Real.exp_lt_one_iff]
  · exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)
  · exact fun _ hz => hz.2
  · exact ⟨-1, by simp⟩
  · intro h
    have : (0 : ℂ).re < 0 := show (0 : ℂ) ∈ {w : ℂ | w.re < 0} by rw [h]; trivial
    simp at this
  · exact convex_halfSpace_lt Complex.reLm.isLinear 0

theorem annulus : Specs.FourVolumeAnalysis.AN04.ExplicitCovers.annulus := by
  intro r R hr hR
  have pos := hr.trans hR
  apply model
  · ext w
    simp only [mem_preimage, mem_ofPred_eq, Complex.norm_exp,
      Real.log_lt_iff_lt_exp hr, Real.lt_log_iff_exp_lt pos]
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  · exact fun _ hz => norm_pos_iff.mp (hr.trans hz.1)
  · obtain ⟨t, ht, ht'⟩ := exists_between (Real.log_lt_log hr hR)
    exact ⟨(t : ℂ), ht, ht'⟩
  · intro h
    have hm : (Real.log R : ℂ) ∈ {w : ℂ | Real.log r < w.re ∧ w.re < Real.log R} := by
      rw [h]; trivial
    exact lt_irrefl _ hm.2
  · exact (convex_halfSpace_gt Complex.reLm.isLinear (Real.log r)).inter
      (convex_halfSpace_lt Complex.reLm.isLinear (Real.log R))

end
end FourVolumeAnalysis.AN04.ExplicitCovers
