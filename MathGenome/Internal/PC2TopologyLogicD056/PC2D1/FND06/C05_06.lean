import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_03

namespace PC2D1.FND06.C05_06
open Spaces ProbabilityTheory TopologicalSpace Set MeasureTheory
universe u v

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] {P : Set (X × Y)}

private theorem chooseSupport (hP : MeasurableSet P) (hd : MeasurableSet (dom P))
    [TopologicalSpace X] [T1Space X]
    [TopologicalSpace P] [PolishSpace P] [BorelSpace P] [Nonempty P]
    (hc : Continuous (fun p : P => p.val.1))
    (S : X → Set Y → Prop) (empty : ∀ x, S x ∅)
    (mono : ∀ x, ∀ a b, a ⊆ b → S x b → S x a)
    (union : ∀ x (ι : Type (max u v)) [Countable ι] (a : ι → Set Y),
      (∀ i, S x (a i)) → S x (⋃ i, a i))
    (test : ∀ A : Set (X × Y), MeasurableSet A → MeasurableSet {x | ¬ S x (sectionAt A x)})
    (large : ∀ x ∈ dom P, ¬ S x (sectionAt P x)) :
    ∃ G, MeasurableSet G ∧ IsUniformization P G := by
  classical
  let sec (x : X) (U : Set P) := sectionAt (Subtype.val '' U) x
  let bad (x : X) := {U : Set P | IsOpen U ∧ S x (sec x U)}
  let F : dom P → Closeds P := fun x =>
    ⟨(⋃₀ bad x.val)ᶜ, (isOpen_sUnion fun _ h => h.1).isClosed_compl⟩
  have hit (x : dom P) (U : Set P) (ho : IsOpen U) :
      F x ∈ Effros.hit U ↔ ¬ S x.val (sec x.val U) := by
    constructor
    · rintro ⟨p, hp, hu⟩ hs
      exact hp (mem_sUnion_of_mem hu (show U ∈ bad x.val from ⟨ho, hs⟩))
    · intro hn
      by_contra hn'
      obtain ⟨T, ht, hsub, he⟩ := isOpen_sUnion_countable (bad x.val) (fun _ h => h.1)
      let := ht.to_subtype
      apply hn
      refine mono _ _ _ ?_ (union x.val T (fun t => sec x.val t.val)
        (fun t => (hsub t.property).2))
      rintro y ⟨p, hp, eq⟩
      have hh : p ∈ ⋃₀ T := by
        rw [he]
        exact of_not_not fun h => hn' ⟨p, h, hp⟩
      obtain ⟨t, ht', hpt⟩ := hh
      exact mem_iUnion.mpr ⟨⟨t, ht'⟩, p, hpt, eq⟩
  have hm : Measurable F := by
    apply measurable_generateFrom
    rintro _ ⟨U, ho, rfl⟩
    have he : F ⁻¹' Effros.hit U =
        Subtype.val ⁻¹' {x | ¬ S x (sec x U)} := Set.ext fun x => hit x U ho
    rw [he]
    exact measurable_subtype_coe (test _ ((MeasurableEmbedding.subtype_coe hP).measurableSet_image.mpr
      ho.measurableSet))
  have hn (x : dom P) : (F x : Set P).Nonempty := by
    have h : F x ∈ Effros.hit univ := by
      rw [hit x _ isOpen_univ]
      simpa only [sec, image_univ, Subtype.range_coe] using large x.val x.property
    obtain ⟨p, hp, -⟩ := h
    exact ⟨p, hp⟩
  obtain ⟨f, hf, hmem, -⟩ := (C05_01.choosing P).2 (dom P) F hm hn
  let g : dom P → X × Y := fun x => (f 0 x).val
  have fst (x : dom P) : (g x).1 = x.val := by
    by_contra h
    let U := {p : P | p.val.1 ≠ x.val}
    have ho : IsOpen U := isClosed_singleton.isOpen_compl.preimage hc
    have hs : S x.val (sec x.val U) := by
      apply mono _ _ _ _ (empty x.val)
      rintro y ⟨p, hp, eq⟩
      exact (hp (congrArg Prod.fst eq)).elim
    exact (hit x U ho).mp ⟨f 0 x, hmem 0 x, h⟩ hs
  have inj : Function.Injective g := fun a b e =>
    Subtype.ext ((fst a).symm.trans ((congrArg Prod.fst e).trans (fst b)))
  have := hd.standardBorel
  have mg : Measurable g := measurable_subtype_coe.comp (hf 0)
  refine ⟨range g, (mg.measurableEmbedding inj).measurableSet_range, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (f 0 x).property
  · intro x hx
    let a : dom P := ⟨x, hx⟩
    refine ⟨(g a).2, ⟨a, Prod.ext (fst a) rfl⟩, ?_⟩
    rintro y ⟨b, e⟩
    have eb : b = a := Subtype.ext ((fst b).symm.trans (congrArg Prod.fst e))
    subst b
    exact (congrArg Prod.snd e).symm

private theorem chooseLarge (hP : MeasurableSet P)
    (S : X → Set Y → Prop) (empty : ∀ x, S x ∅)
    (mono : ∀ x, ∀ a b, a ⊆ b → S x b → S x a)
    (union : ∀ x (ι : Type (max u v)) [Countable ι] (a : ι → Set Y),
      (∀ i, S x (a i)) → S x (⋃ i, a i))
    (test : ∀ A : Set (X × Y), MeasurableSet A → MeasurableSet {x | ¬ S x (sectionAt A x)})
    (large : ∀ x ∈ dom P, ¬ S x (sectionAt P x)) :
    MeasurableSet (dom P) ∧ ∃ G, MeasurableSet G ∧ IsUniformization P G := by
  have hd : MeasurableSet (dom P) := by
    have e : dom P = {x | ¬ S x (sectionAt P x)} := by
      ext x
      refine ⟨large x, fun h => ?_⟩
      by_contra hn
      exact h (mono _ _ _ (Set.subset_empty_iff.mpr
        (Set.not_nonempty_iff_eq_empty.mp hn)) (empty x))
    rw [e]
    exact test P hP
  refine ⟨hd, ?_⟩
  by_cases h : Nonempty P
  · let := upgradeStandardBorel X
    have := hP.standardBorel
    obtain ⟨t, hb, hp⟩ := (inferInstance : StandardBorelSpace P).polish
    have hm : Measurable (fun p : P => p.val.1) := measurable_subtype_coe.fst
    have hm' : @Measurable P X (borel P) (borel X) (fun p => p.val.1) := by
      rw [← hb.measurable_eq, ← eq_borel_upgradeStandardBorel X]
      exact hm
    obtain ⟨r, -, hr, -, he, hc⟩ := C01_03.refine_map _ hm'
    have br : @BorelSpace P r _ := ⟨hb.measurable_eq.trans he.symm⟩
    exact chooseSupport hP hd hc S empty mono union test large
  · refine ⟨P, hP, Subset.rfl, ?_⟩
    rintro x ⟨y, hy⟩
    exact (h ⟨⟨(x,y), hy⟩⟩).elim

theorem category : Expected.category.{u,v} := by
  intro X Y mX sX tY pY mY bY P hP hl
  let := upgradeStandardBorel X
  refine chooseLarge hP (fun _ => IsMeagre) (fun _ => IsMeagre.empty)
    (fun _ _ _ h hs => hs.mono h) (fun _ _ _ _ h => isMeagre_iUnion h) ?_ hl
  intro A ha
  have ha' : @MeasurableSet _ (borel (X × Y)) A := by
    rw [← @BorelSpace.measurable_eq (X × Y) _ _ _]
    exact ha
  rw [eq_borel_upgradeStandardBorel X]
  exact (C03_07.borelCategory ha').1

theorem positive : Expected.positive.{u,v} := by
  intro X Y mX sX mY sY P hP κ hk hl
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  refine chooseLarge hP (fun x a => κ x a = 0) (fun _ => measure_empty)
    (fun _ _ _ h hs => measure_mono_null h hs)
    (fun _ _ _ _ h => measure_iUnion_null h) ?_ (fun x hx => (hl x hx).ne')
  intro A ha
  have ht := (C03_07.measureTests κ (A := A) 0).2 ha
  simpa only [Measure.real, ENNReal.toReal_pos_iff, measure_lt_top, and_true,
    pos_iff_ne_zero] using ht

end PC2D1.FND06.C05_06
