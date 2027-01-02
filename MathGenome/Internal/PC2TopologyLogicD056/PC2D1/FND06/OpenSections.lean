import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OpenSections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_11a

namespace PC2D1.FND06.OpenSections
open Spaces Analytic TopologicalSpace Set
universe u v

private theorem selectRectangles {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)) (V : ℕ → Set Y) (B : ℕ → Set X) (hb : ∀ i, MeasurableSet (B i))
    (eq : P = ⋃ i, B i ×ˢ V i) :
    MeasurableSet (dom P) ∧
    ∃ f : dom P → Y, Measurable f ∧
      MeasurableSet (range fun x : dom P => (x.val, f x)) ∧
      IsUniformization P (range fun x : dom P => (x.val, f x)) := by
  classical
  let A (i : ℕ) := {x | x ∈ B i ∧ (V i).Nonempty}
  have ha (i : ℕ) : MeasurableSet (A i) := by
    by_cases h : (V i).Nonempty
    · simpa [A,h] using hb i
    · simp [A,h]
  have hd : dom P = ⋃ i, A i := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      change (x,y) ∈ P at hy
      rw [eq] at hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨i,hi.1,y,hi.2⟩
    · intro hx
      obtain ⟨i,hx, y,hy⟩ := mem_iUnion.mp hx
      refine ⟨y, show (x,y) ∈ P from ?_⟩
      rw [eq]
      exact mem_iUnion.mpr ⟨i,hx,hy⟩
  have hm : MeasurableSet (dom P) := hd.symm ▸ MeasurableSet.iUnion ha
  have hex (x : dom P) : ∃ i, x.val ∈ A i := mem_iUnion.mp (hd ▸ x.property)
  let idx (x : dom P) := Nat.find (hex x)
  have hi (x : dom P) : x.val ∈ A (idx x) := Nat.find_spec (hex x)
  have mi : Measurable idx :=
    measurable_find (p := fun (x : dom P) i => x.val ∈ A i) hex
      (fun i => (ha i).preimage measurable_subtype_coe)
  let pick (i : {i // (V i).Nonempty}) := i.property.choose
  let j (x : dom P) : {i // (V i).Nonempty} := ⟨idx x,(hi x).2⟩
  let f := pick ∘ j
  have mf : Measurable f :=
    (measurable_of_countable pick).comp (show Measurable j from mi.subtype_mk)
  refine ⟨hm,f,mf,?_,?_,?_⟩
  · let := hm.standardBorel
    exact ((measurable_subtype_coe.prodMk mf).measurableEmbedding
      (fun a b h => Subtype.ext (congrArg Prod.fst h))).measurableSet_range
  · rintro _ ⟨x,rfl⟩
    apply (le_of_eq eq.symm : (⋃ i, B i ×ˢ V i) ⊆ P)
    exact mem_iUnion.mpr ⟨idx x,(hi x).1,(j x).property.choose_spec⟩
  · intro x hx
    refine ⟨f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,?_⟩
    rintro y ⟨⟨z,hz⟩,h⟩
    cases h
    rfl

open C02_01

theorem shrinkBasis : Expected.shrinkBasis.{u,v} := by
  intro X _ _ Y _ _ _ _ P hp ho V hv
  let := upgradeStandardBorel X
  let D := {p : X × ℕ | V p.2 ⊆ sectionAt P p.1}
  let M := {p : ℕ × Y | p.2 ∈ V p.1}
  have hm : MeasurableSet M := by
    have em : M = ⋃ i, ({i} : Set ℕ) ×ˢ V i := by
      ext p
      simp [M]
    rw [em]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_singleton i).prod (hv.isOpen (mem_range_self i)).measurableSet
  let W := {p : (X × ℕ) × Y | (p.1.2,p.2) ∈ M ∧ (p.1.1,p.2) ∉ P}
  have hw : MeasurableSet W :=
    (hm.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).inter
      (hp.compl.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hd : coanalytic D := by
    change analytic Dᶜ
    have ed : Dᶜ = Prod.fst '' W := by
      ext p
      constructor
      · intro h
        obtain ⟨y,hy,hn⟩ := not_subset.mp (show ¬ V p.2 ⊆ sectionAt P p.1 from h)
        exact ⟨(p,y),⟨hy,hn⟩,rfl⟩
      · rintro ⟨⟨q,y⟩,⟨hy,hn⟩,rfl⟩ h
        exact hn (h hy)
    rw [ed]
    exact analytic_projection (analytic_of_borel hw)
  refine ⟨(standardCoanalytic_iff D).mpr hd,?_⟩
  let R : Set (X × ℕ × Y) := Prod.snd ⁻¹' Mᶜ
  have hr : MeasurableSet R := hm.compl.preimage measurable_snd
  have cov : D03_11a.Covers P D R := by
    intro x y h
    obtain ⟨_,⟨i,rfl⟩,hy,hs⟩ := hv.exists_subset_of_mem_open
      (show y ∈ sectionAt P x from h) (ho x)
    exact ⟨i,hs,fun hn => hn hy⟩
  obtain ⟨T,ht,mt,ct⟩ := D03_11a.classicalShrink P D R
    (analytic_of_borel hp) hd (analytic_of_borel hr) cov
  rw [← @BorelSpace.measurable_eq (X × ℕ) _ _ _] at mt
  let B (i : ℕ) := {x | (x,i) ∈ T}
  refine ⟨B,mt,fun i => mt.preimage (measurable_id.prodMk measurable_const),
    fun i x hx => ht (show (x,i) ∈ T from hx),?_⟩
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨i,hi,hy⟩ := ct x y h
    exact mem_iUnion.mpr ⟨i,hi,Classical.byContradiction hy⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (show V i ⊆ sectionAt P x from ht (show (x,i) ∈ T from hi.1)) hi.2

theorem openSections : Expected.openSections.{u,v} := by
  intro X _ _ Y _ _ _ _ P hp ho
  obtain ⟨V,hv⟩ := exists_seq_basis Y
  obtain ⟨B,_,hb,_,eq⟩ := (shrinkBasis P hp ho V hv).2
  exact ⟨⟨V,B,hv,hb,eq⟩,selectRectangles P V B hb eq⟩

end PC2D1.FND06.OpenSections
