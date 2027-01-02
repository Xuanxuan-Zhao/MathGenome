import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OpenSections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_01
import Mathlib.Topology.MetricSpace.PiNat

namespace PC2D1.FND06.C05_04
open Spaces TopologicalSpace Set
universe u v
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem compactTarget [CompactSpace Y] (P : Set (X × Y))
    (hp : MeasurableSet P) (hc : ∀ x, IsCompact (sectionAt P x)) :
    MeasurableSet (dom P) := by
  classical
  obtain ⟨V,B,hv,hb,eq⟩ := (OpenSections.openSections Pᶜ hp.compl
    (fun x => (hc x).isClosed.isOpen_compl)).1
  let C := {s : Finset ℕ | (univ : Set Y) ⊆ ⋃ i ∈ s, V i}
  have e : (dom P)ᶜ = ⋃ s : C, ⋂ i ∈ s.val, B i := by
    ext x
    constructor
    · intro hx
      let b := {i | x ∈ B i}
      have cover : (univ : Set Y) ⊆ ⋃ i ∈ b, V i := by
        intro y _
        have h : (x,y) ∈ Pᶜ := fun h => hx ⟨y,h⟩
        rw [eq] at h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion₂.mpr ⟨i,hi.1,hi.2⟩
      obtain ⟨a,ha,hf,hu⟩ := isCompact_univ.elim_finite_subcover_image
        (fun i _ => hv.isOpen (mem_range_self i)) cover
      have hC : hf.toFinset ∈ C := by simpa [C] using hu
      exact mem_iUnion.mpr ⟨⟨_,hC⟩,mem_iInter₂.mpr fun i hi =>
        ha (hf.mem_toFinset.mp hi)⟩
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      rintro ⟨y,hy⟩
      obtain ⟨i,hi,hv'⟩ := mem_iUnion₂.mp (s.property (mem_univ y))
      have hn : (x,y) ∈ Pᶜ := by
        rw [eq]
        exact mem_iUnion.mpr ⟨i, mem_iInter₂.mp hs i hi,hv'⟩
      exact hn hy
  apply MeasurableSet.of_compl
  rw [e]
  exact MeasurableSet.iUnion fun s => MeasurableSet.biInter s.val.finite_toSet.countable fun i _ => hb i

theorem compactProjection (P : Set (X × Y)) (hp : MeasurableSet P)
    (hc : ∀ x, IsCompact (sectionAt P x)) : MeasurableSet (dom P) := by
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨f,hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  let g := fun p : X × Y => (p.1,f p.2)
  have mg : Measurable g := measurable_fst.prodMk (hf.continuous.measurable.comp measurable_snd)
  have ig : Function.Injective g := fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (hf.injective (Prod.mk.inj h).2)
  have mq := (C01_05.image_isomorphism mg hp ig.injOn).1
  have es (x : X) : sectionAt (g '' P) x = f '' sectionAt P x := by
    ext z
    constructor
    · rintro ⟨⟨a,y⟩,hy,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(x,y),hy,rfl⟩
  have ed : dom P = dom (g '' P) := by
    ext x
    simp only [dom, mem_ofPred_eq, es, image_nonempty]
  rw [ed]
  exact compactTarget _ mq fun x => (es x).symm ▸ (hc x).image hf.continuous

theorem compactClosedHit (P : Set (X × Y)) (hp : MeasurableSet P)
    (hc : ∀ x, IsCompact (sectionAt P x)) {F : Set Y} (hF : IsClosed F) :
    MeasurableSet {x | ∃ y ∈ sectionAt P x, y ∈ F} :=
  compactProjection (P ∩ Prod.snd ⁻¹' F)
    (hp.inter (hF.measurableSet.preimage measurable_snd))
    (fun x => (hc x).inter_right hF)

theorem compactSections : Expected.compactSections.{u,v} := by
  intro X _ _ Y _ _ _ _ P hp hc
  let F : X → Closeds Y := fun x => ⟨sectionAt P x,(hc x).isClosed⟩
  have hm : Measurable F := by
    apply measurable_generateFrom
    rintro _ ⟨U,hU,rfl⟩
    obtain ⟨V,hv,eq⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
    have hu : U = ⋃ i, (V i)ᶜ := by rw [← compl_iInter, ← eq, compl_compl]
    have e : F ⁻¹' Effros.hit U = ⋃ i, {x | ∃ y ∈ sectionAt P x, y ∈ (V i)ᶜ} := by
      rw [hu]
      ext x
      constructor
      · rintro ⟨y,hy,hy'⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hy'
        exact mem_iUnion.mpr ⟨i,y,hy,hi⟩
      · intro h
        obtain ⟨i,y,hy,hi⟩ := mem_iUnion.mp h
        exact ⟨y,hy,mem_iUnion.mpr ⟨i,hi⟩⟩
    rw [e]
    exact MeasurableSet.iUnion fun i => compactClosedHit _ hp hc (hv i).isClosed_compl
  have hd := compactProjection _ hp hc
  refine ⟨?_,hd,?_⟩
  · rw [← (C02_10a.closed_sets Y).2.2, measurable_comap_iff]
    exact hm
  have sel : ∃ f : dom P → Y, Measurable f ∧ ∀ x, f x ∈ sectionAt P x.val := by
    cases isEmpty_or_nonempty Y with
    | inl h =>
      haveI : IsEmpty (dom P) := ⟨fun x => h.false x.property.choose⟩
      exact ⟨isEmptyElim,measurable_of_empty _,fun x => isEmptyElim x⟩
    | inr h =>
      obtain ⟨f,mf,hf,_⟩ := (C05_01.choosing Y).2 (dom P)
        (F ∘ Subtype.val) (hm.comp measurable_subtype_coe) (fun x => x.property)
      exact ⟨f 0,mf 0,hf 0⟩
  obtain ⟨f,mf,hf⟩ := sel
  refine ⟨f,mf,?_,?_,?_⟩
  · let := hd.standardBorel
    exact ((measurable_subtype_coe.prodMk mf).measurableEmbedding
      (fun a b h => Subtype.ext (congrArg Prod.fst h))).measurableSet_range
  · rintro _ ⟨x,rfl⟩
    exact hf x
  · intro x hx
    refine ⟨f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,?_⟩
    rintro y ⟨⟨z,hz⟩,h⟩
    cases h
    rfl

theorem openAndCompact : Expected.openAndCompact.{u,v} :=
  ⟨OpenSections.openSections, compactSections⟩

end PC2D1.FND06.C05_04
