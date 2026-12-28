import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.DeckAction

open D12Complex.Surfaces P202Specs.Topology Set
universe u v w
namespace FourVolumeAnalysis.AN04

variable {X : Type u} {Y : Type v} {Q : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]
  {S : RiemannSurface X} {T : RiemannSurface Y} {p : X → Y}

private theorem transportCover (hp : HolomorphicCovering S T p)
    (e : Q ≃ₜ Y) (q : X → Q) (h : ∀ a, e (q a) = p a) :
    ∃ R : RiemannSurface Q,
      R.atlas = (fun c : ComplexChart Y =>
        (⟨e.transOpenPartialHomeomorph c.val, c.property⟩ : ComplexChart Q)) '' T.atlas ∧
      Biholomorphism R T e.toEquiv ∧ HolomorphicCovering S R q := by
  let pull : ComplexChart Y → ComplexChart Q :=
    fun c => ⟨e.transOpenPartialHomeomorph c.val, c.property⟩
  have ha : IsAtlas (pull '' T.atlas) := by
    constructor
    · intro a
      obtain ⟨c, hc, hx⟩ := T.isAtlas.1 (e a)
      exact ⟨pull c, ⟨c, hc, rfl⟩, hx⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      unfold CompatibleCharts
      dsimp only [pull]
      rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
      exact T.isAtlas.2 c hc d hd
  have := T.hausdorff
  have := T.secondCountable
  let R : RiemannSurface Q :=
    ⟨e.connectedSpace_iff.mpr T.connected, e.symm.t2Space, e.secondCountableTopology,
      pull '' T.atlas, ha⟩
  refine ⟨R, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    obtain ⟨c, hc, hx⟩ := T.isAtlas.1 (e a)
    refine ⟨e.continuous.continuousAt, pull c, ⟨c, hc, rfl⟩, c, hc, hx, hx, ?_⟩
    change D12Complex.HolomorphicGermAt
      (fun z => c.val (e (e.symm (c.val.symm z)))) (c.val (e a))
    simp only [Homeomorph.apply_symm_apply]
    exact compatibleCharts_germ (compatibleCharts_refl c) hx hx
  · intro b
    obtain ⟨c, hc, hx⟩ := T.isAtlas.1 b
    refine ⟨e.symm.continuous.continuousAt, c, hc, pull c, ⟨c, hc, rfl⟩, hx, ?_, ?_⟩
    · change e (e.symm b) ∈ c.val.source
      rwa [e.apply_symm_apply]
    · change D12Complex.HolomorphicGermAt
        (fun z => c.val (e (e.symm (c.val.symm z)))) (c.val b)
      simp only [Homeomorph.apply_symm_apply]
      exact compatibleCharts_germ (compatibleCharts_refl c) hx hx
  · have hq : q = e.symm ∘ p := funext fun a => by
      simp only [Function.comp_apply, ← h a, e.symm_apply_apply]
    rw [hq]
    exact (P202.Topology.coveringBridge X Q _).mpr
      ⟨(P202.Topology.covering_to_library hp.1).homeomorph_comp e.symm,
        e.symm.surjective.comp hp.1.1⟩
  · intro a
    obtain ⟨c, hc, d, hd, hx, hy, U, V, g, hu, hs, ht, hb⟩ := hp.2 a
    refine ⟨c, hc, pull d, ⟨d, hd, rfl⟩, hx, ?_, U, V, g, hu, ?_, ht, ?_⟩
    · change e (q a) ∈ d.val.source
      rwa [h]
    · intro z hz
      refine ⟨(hs hz).1, ?_⟩
      change e (q (c.val.symm z)) ∈ d.val.source
      rw [h]
      exact (hs hz).2
    · have he : coordinateMap c (pull d) q = coordinateMap c d p := by
        funext z
        exact congrArg d.val (h (c.val.symm z))
      rwa [he]

theorem deckQuotient : Specs.FourVolumeAnalysis.AN04.deckQuotient_type.{u,v} := by
  intro X Y _ _ S T p x y hp
  obtain ⟨iso, free, transitive⟩ := deckAction hp
  have cov := hp.1.1.1
  have over (F : deckGroup S p) (a : X) : p (F.val a) = p a :=
    congrFun F.property.2 a
  refine ⟨iso, free, transitive, ?_, ?_⟩
  · intro a
    obtain ⟨U, ha, hU⟩ := cov.2 (p a)
    refine ⟨U, hU, ?_⟩
    obtain ⟨sheets, _, hcover⟩ := hU.2
    have hm : a ∈ ⋃ s ∈ sheets, s.chart.source := by
      rw [hcover]
      exact ha
    obtain ⟨s, _, hs⟩ := mem_iUnion₂.mp hm
    refine ⟨s, hs, fun F hF => Set.disjoint_left.mpr ?_⟩
    rintro _ hb ⟨b, hb', rfl⟩
    apply hF
    apply free b F
    apply s.chart.injOn hb hb'
    rw [s.projection]
    exact over F b
  · have hr : MulAction.orbitRel (deckGroup S p) X = Setoid.ker p := by
      apply Setoid.ext
      intro a b
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      change (∃ F : deckGroup S p, F.val b = a) ↔ p a = p b
      constructor
      · rintro ⟨F, rfl⟩
        exact over F b
      · exact fun hab => transitive b a hab.symm
    dsimp only
    rw [hr]
    have cp := P202.Topology.covering_to_library cov
    let f : C(X, Y) := ⟨p, cp.continuous⟩
    have hf : Topology.IsQuotientMap f := cp.isQuotientMap cov.1
    let e : Quotient (Setoid.ker p) ≃ₜ Y := hf.homeomorph
    have he : ∀ a, e (Quotient.mk (Setoid.ker p) a) = p a := fun _ => rfl
    obtain ⟨R, ha, hb, hc⟩ := transportCover hp.1.1 e _ he
    exact ⟨e, R, he, ha, hb, hc⟩

end FourVolumeAnalysis.AN04
