import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LiftAtlas
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SheetCount
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch21.AnalyticEndPasting

open D12Complex D12Complex.Surfaces Set Filter P202Specs.Topology
open scoped Topology
namespace FourVolumeAnalysis.AN04
universe u v
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} {R : RiemannSurface X}

private def lifted (R : RiemannSurface X) (p : E → X) (e : ComplexChart E) : Prop :=
  ∃ d ∈ R.atlas, MapsTo p e.val.source d.val.source ∧
    ∀ x ∈ e.val.source, e.val x = d.val (p x)

private lemma lifted_cover (R : RiemannSurface X) (hp : Covering p) (x : E) :
    ∃ e : ComplexChart E, lifted R p e ∧ x ∈ e.val.source := by
  obtain ⟨U, hx, _, S, _, hS⟩ := hp.2 (p x)
  have hm : x ∈ p ⁻¹' U := hx
  rw [← hS] at hm
  obtain ⟨s, _, hs⟩ := mem_iUnion₂.mp hm
  obtain ⟨d, hd, hdx⟩ := R.isAtlas.1 (p x)
  let t := s.chart.trans d.val
  have ht : x ∈ t.source := ⟨hs, by change s.chart x ∈ d.val.source
                                    rw [s.projection]; exact hdx⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp t.open_target _ (t.map_source ht)
  let b := Metric.ball (t x) r
  let e := (t.symm.restrOpen b Metric.isOpen_ball).symm
  have he : e.target = b := inter_eq_self_of_subset_right hb
  have dom : IsDomain e.target := by
    rw [he]
    exact ⟨⟨_, Metric.mem_ball_self hr⟩, Metric.isOpen_ball,
      (convex_ball (t x) r).isPreconnected⟩
  refine ⟨⟨e, dom⟩, ⟨d, hd, ?_, ?_⟩, ht, Metric.mem_ball_self hr⟩
  · intro y hy
    rw [← s.projection]
    exact hy.1.2
  · intro y _
    rw [← s.projection]
    rfl

private lemma lift_coord {e : ComplexChart E} {d : ComplexChart X}
    (hm : MapsTo p e.val.source d.val.source)
    (he : ∀ x ∈ e.val.source, e.val x = d.val (p x)) {z : ℂ}
    (hz : z ∈ e.val.target) :
    p (e.val.symm z) = d.val.symm z := by
  have h := e.val.map_target hz
  exact (d.val.left_inv (hm h)).symm.trans
    (congrArg d.val.symm ((he _ h).symm.trans (e.val.right_inv hz)))

private lemma transition {e f : ComplexChart E} (he : lifted R p e) (hf : lifted R p f)
    (x : E) (hx : x ∈ e.val.source) (hy : x ∈ f.val.source) :
    HolomorphicGermAt (fun z => f.val (e.val.symm z)) (e.val x) := by
  obtain ⟨d, hd, hm, h⟩ := he
  obtain ⟨c, hc, hn, k⟩ := hf
  have hg := compatibleCharts_germ (R.isAtlas.2 d hd c hc) (hm hx) (hn hy)
  rw [← h x hx] at hg
  apply hg.congr
  have H : ∀ᶠ z in 𝓝 (e.val x), e.val.symm z ∈ f.val.source :=
    e.val.tendsto_symm hx (f.val.open_source.mem_nhds hy)
  filter_upwards [H, e.val.open_target.mem_nhds (e.val.map_source hx)] with z hz hz'
  rw [k _ hz, lift_coord hm h hz']

private lemma lift_local (S : RiemannSurface E) {e : ComplexChart E}
    (he : e ∈ S.atlas) (hl : lifted R p e) {x : E} (hx : x ∈ e.val.source) :
    LocallyBiholomorphicAt S R p x := by
  obtain ⟨d, hd, hm, h⟩ := hl
  have eq (z : ℂ) (hz : z ∈ e.val.target) : coordinateMap e d p z = z :=
    (h _ (e.val.map_target hz)).symm.trans (e.val.right_inv hz)
  refine ⟨e, he, d, hd, hx, hm hx, e.val.target, e.val.target, id,
    e.val.map_source hx, fun z hz => ⟨hz, hm (e.val.map_target hz)⟩, ?_,
    ⟨e.val.open_target, ?_⟩, ⟨e.val.open_target, fun _ _ => differentiableAt_id⟩,
    ?_, mapsTo_id _, ?_, ?_⟩
  · intro z hz
    have ht := d.val.map_source (hm (e.val.map_target hz))
    exact eq z hz ▸ (show coordinateMap e d p z ∈ d.val.target from ht)
  · intro z hz
    apply differentiableAt_id.congr_of_eventuallyEq
    filter_upwards [e.val.open_target.mem_nhds hz] with w hw
    exact eq w hw
  · intro z hz
    rw [eq z hz]
    exact hz
  · exact fun z hz => eq z hz
  · exact fun z hz => eq z hz

-- In coordinates the identity from S to T is the projection followed
-- by the local inverse supplied by T.
private lemma identity_germ {S T : RiemannSurface E}
    (hs : HolomorphicCovering S R p) (ht : HolomorphicCovering T R p)
    (e : ComplexChart E) (he : e ∈ S.atlas) (f : ComplexChart E) (hf : f ∈ T.atlas)
    (x : E) (hx : x ∈ e.val.source) (hy : x ∈ f.val.source) :
    HolomorphicGermAt (fun z => f.val (e.val.symm z)) (e.val x) := by
  obtain ⟨a, ha, b, hb, ax, bx, U, _, _, hu, _, _, pair⟩ := hs.2 x
  obtain ⟨c, hc, d, hd, cx, dx, W, V, g, hw, _, _, inv⟩ := ht.2 x
  obtain ⟨A, hxA, _, sheets, _, cov⟩ := hs.1.2 (p x)
  have hm : x ∈ p ⁻¹' A := hxA
  rw [← cov] at hm
  obtain ⟨s, _, sx⟩ := mem_iUnion₂.mp hm
  have cp : ContinuousAt p x := s.projection ▸ s.chart.continuousAt sx
  have H := coordinate_germ_change cp (S.isAtlas.2 e he a ha)
    (R.isAtlas.2 b hb d hd) ax hx bx dx ⟨U, hu, pair.1⟩
  have G : HolomorphicGermAt g (coordinateMap e d p (e.val x)) := by
    refine ⟨V, ?_, inv.2.1⟩
    simpa only [coordinateMap, c.val.left_inv cx, e.val.left_inv hx] using inv.2.2.1 hw
  have K : HolomorphicGermAt (coordinateMap e c (id : E → E)) (e.val x) := by
    apply (G.comp H).congr
    have h₁ : ∀ᶠ z in 𝓝 (e.val x), e.val.symm z ∈ c.val.source :=
      e.val.tendsto_symm hx (c.val.open_source.mem_nhds cx)
    have h₂ : ∀ᶠ z in 𝓝 (e.val x), c.val (e.val.symm z) ∈ W :=
      ((c.val.continuousAt cx).tendsto.comp (e.val.tendsto_symm hx))
        (inv.1.1.mem_nhds hw)
    filter_upwards [h₁, h₂] with z hz hz'
    simpa only [coordinateMap, c.val.left_inv hz, Function.comp_apply, id_eq] using
      inv.2.2.2.2.1 hz'
  exact coordinate_germ_change continuousAt_id (compatibleCharts_refl e)
    (T.isAtlas.2 c hc f hf) hx hx cx hy K

theorem liftAtlas : Specs.FourVolumeAnalysis.AN04.liftAtlas_type := by
  intro E X _ _ conn R p hp
  obtain ⟨haus, count⟩ := coveringTopology R hp
  have atlas : IsAtlas {e | lifted R p e} := by
    refine ⟨lifted_cover R hp, ?_⟩
    intro e he f hf
    exact AnalyticEndPasting.compatibleCharts_of_germs e f
      (transition he hf) (transition hf he)
  let S : RiemannSurface E := ⟨conn, haus, count, _, atlas⟩
  have hs : HolomorphicCovering S R p := by
    refine ⟨hp, fun x => ?_⟩
    obtain ⟨e, he, hx⟩ := lifted_cover R hp x
    exact lift_local S he he hx
  refine ⟨S, hs, fun T ht =>
    (compatibleAtlases_iff_maximalAtlas_eq S.isAtlas T.isAtlas).mp ?_⟩
  intro e he f hf
  exact AnalyticEndPasting.compatibleCharts_of_germs e f
    (identity_germ hs ht e he f hf) (identity_germ ht hs f hf e he)

end FourVolumeAnalysis.AN04
