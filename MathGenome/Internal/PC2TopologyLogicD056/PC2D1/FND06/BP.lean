import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BP
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BaireAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_13

namespace PC2D1.FND06
open Spaces Filter Set TopologicalSpace
open scoped symmDiff
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private theorem dense_residual_polish [PolishSpace X] {R : Set X}
    (h : R ∈ residual X) : Dense R := by
  obtain ⟨S, ho, hd, hc, hs⟩ := mem_residual_iff.mp h
  letI := hc.to_subtype
  letI := upgradeIsCompletelyMetrizable X
  have d : Dense (⋂ t : S, (t : Set X)) :=
    TOP01.completeMetricBaire (G := fun t : S => t.val)
      (fun t => ho t t.property) (fun t => hd t t.property)
  exact d.mono fun _ hx => hs (mem_sInter.mpr fun t ht => mem_iInter.mp hx ⟨t, ht⟩)

theorem localize_nonmeagre [PolishSpace X] {s : Set X}
    (hb : BaireMeasurableSet s) (hn : ¬ IsMeagre s) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U \ s) ∧
      ∀ R ∈ residual X, (U ∩ s ∩ R).Nonempty := by
  obtain ⟨U, ho, hm⟩ := (baire_iff_open_symmDiff s).mp hb
  have hu : U.Nonempty := by
    by_contra he
    apply hn
    exact hm.mono fun x hx => mem_symmDiff.mpr (.inl ⟨hx, fun h => he ⟨x, h⟩⟩)
  have hdiff : IsMeagre (U \ s) := hm.mono fun _ h => mem_symmDiff.mpr (.inr h)
  refine ⟨U, ho, hu, hdiff, fun R hR => ?_⟩
  have hr : (U \ s)ᶜ ∩ R ∈ residual X := inter_mem hdiff hR
  obtain ⟨x, hx, hxs, hxr⟩ := (dense_residual_polish hr).inter_open_nonempty U ho hu
  exact ⟨x, ⟨hx, by by_contra h; exact hxs ⟨hx, h⟩⟩, hxr⟩

private theorem dense_sections [SecondCountableTopology Y] {G : Set (X × Y)}
    (ho : IsOpen G) (hd : Dense G) :
    ∀ᶠ x in residual X, Dense (sectionAt G x) := by
  have tests : ∀ᶠ x in residual X, ∀ V ∈ countableBasis Y,
      (V ∩ sectionAt G x).Nonempty := by
    refine (eventually_countable_ball (countable_countableBasis Y)).mpr fun V hV => ?_
    have ov := isOpen_of_mem_countableBasis hV
    have nv := nonempty_of_mem_countableBasis hV
    let P := Prod.fst '' (G ∩ (univ ×ˢ V))
    have op : IsOpen P := isOpenMap_fst _ (ho.inter (isOpen_univ.prod ov))
    have dp : Dense P := by
      refine dense_iff_inter_open.mpr fun U ou nu => ?_
      obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hg⟩ :=
        hd.inter_open_nonempty _ (ou.prod ov) (nu.prod nv)
      exact ⟨x, hx, (x,y), ⟨hg, trivial, hy⟩, rfl⟩
    apply mem_of_superset (residual_of_dense_open op dp)
    rintro _ ⟨⟨x,y⟩, ⟨hg, _, hy⟩, rfl⟩
    exact ⟨y, hy, hg⟩
  exact tests.mono fun _ hx => (isBasis_countableBasis Y).dense_iff.mpr
    fun V hV _ => hx V hV

/-- The forward implication needs no regularity of the relation. -/
theorem meagre_sections [SecondCountableTopology Y] {s : Set (X × Y)}
    (hs : IsMeagre s) : ∀ᶠ x in residual X, IsMeagre (sectionAt s x) := by
  obtain ⟨S, ho, hd, hc, hsub⟩ := mem_residual_iff.mp hs
  have tests : ∀ᶠ x in residual X, ∀ G ∈ S, Dense (sectionAt G x) :=
    (eventually_countable_ball hc).mpr fun G hG => dense_sections (ho G hG) (hd G hG)
  refine tests.mono fun x hx => ?_
  have good : ∀ᶠ y in residual Y, ∀ G ∈ S, (x,y) ∈ G := by
    refine (eventually_countable_ball hc).mpr fun G hG => ?_
    have op : IsOpen (sectionAt G x) :=
      (ho G hG).preimage (continuous_const.prodMk continuous_id)
    exact residual_of_dense_open op (hx G hG)
  exact good.mono fun _ hy => hsub (mem_sInter.mpr hy)

theorem kuratowski_ulam [PolishSpace X] [PolishSpace Y] {s : Set (X × Y)}
    (hb : BaireMeasurableSet s) :
    IsMeagre s ↔ ∀ᶠ x in residual X, IsMeagre (sectionAt s x) := by
  refine ⟨meagre_sections, fun h => ?_⟩
  by_contra hn
  obtain ⟨W, ow, ⟨⟨a,b⟩, hw⟩, hm, _⟩ := localize_nonmeagre hb hn
  obtain ⟨U, V, ou, ov, ha, hb', hrect⟩ := isOpen_prod_iff.mp ow a b hw
  have good : {x | IsMeagre (sectionAt s x) ∧ IsMeagre (sectionAt (W \ s) x)}
      ∈ residual X := h.and (meagre_sections hm)
  obtain ⟨x, hx, h1, h2⟩ :=
    (dense_residual_polish good).inter_open_nonempty U ou ⟨a, ha⟩
  have ry : (sectionAt s x)ᶜ ∩ (sectionAt (W \ s) x)ᶜ ∈ residual Y :=
    inter_mem h1 h2
  obtain ⟨y, hy, hn1, hn2⟩ :=
    (dense_residual_polish ry).inter_open_nonempty V ov ⟨b, hb'⟩
  exact hn2 ⟨hrect ⟨hx, hy⟩, hn1⟩

end PC2D1.FND06
