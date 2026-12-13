import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRefine
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import Mathlib.AlgebraicGeometry.SpreadingOut
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v
noncomputable section
namespace GeoVolumeTwo.MotRefine
open MotSite
open private liftField from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι : Type v} {X : Scheme.{u}} {Y : ι → Scheme.{u}}

private lemma genericSection (p : ∀ i, Y i ⟶ X) (h : Cover p)
    {Z : Scheme.{u}} [IsReduced Z] [IsLocallyNoetherian Z] (z : Z ⟶ X) (w : Z) :
    ∃ (U : Z.Opens) (_ : Set.Nonempty (U : Set Z)) (i : ι) (s : U.toScheme ⟶ Y i),
      s ≫ p i = U.ι ≫ z := by
  have hc := irreducibleComponent_mem_irreducibleComponents w
  have hi : IsIrreducible (irreducibleComponent w) := isIrreducible_irreducibleComponent
  let x := hi.genericPoint
  have hx : closure ({x} : Set Z) ∈ irreducibleComponents Z := by
    rw [hi.closure_genericPoint isClosed_irreducibleComponent]
    exact hc
  let : Field (Z.presheaf.stalk x) :=
    (isField_stalk_of_closure_mem_irreducibleComponents Z x hx).toField
  obtain ⟨y, b, hb⟩ := liftField (K := Z.presheaf.stalk x) (Z.fromSpecStalk x ≫ z)
  obtain ⟨i, a, ha⟩ := h.2 y
  have := h.1 i
  have : Z.IsGermInjectiveAt x := (inferInstance : Z.IsGermInjective) x
  obtain ⟨U, hu, s, _, hs⟩ := spread_out_of_isGermInjective' z (p i) (x := x)
    (b ≫ a) (by rw [Category.assoc, ha, hb])
  exact ⟨U, ⟨x, hu⟩, i, s, hs⟩

theorem filtration : Specs.GeoVolumeTwo.MotRefine.filtration.{u,v} := by
  intro ι X hX Y p h
  suffices ∀ U : X.Opens, Splits p U → Splits p Set.univ from this ⊥ .empty
  intro U
  induction U using (wellFounded_gt (α := X.Opens)).induction with
  | h U ih =>
    intro hu
    by_cases he : (U : Set X) = Set.univ
    · exact he ▸ hu
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr he
    let C := U.compl
    let I := Scheme.IdealSheafData.vanishingIdeal C
    let z := I.subschemeι
    have hr := SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure X C
    have : IsReduced I.subscheme := hr.1
    have hz : Set.range z = (U : Set X)ᶜ := hr.2.2.1
    have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian z
    obtain ⟨w, _⟩ := hz.ge hx
    obtain ⟨W, ⟨y, hy⟩, i, s, hs⟩ := genericSection p h z w
    obtain ⟨D, hD, hd⟩ := z.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
    let V : X.Opens := ⟨U ∪ D, U.isOpen.union hD⟩
    have hy' : z y ∈ D := show y ∈ z ⁻¹' D by rwa [hd]
    have lt : U < V := ⟨Set.subset_union_left, fun e =>
      (show z y ∉ U from hz.le ⟨y, rfl⟩) (e (show z y ∈ V from Or.inr hy'))⟩
    apply ih V lt
    refine .step hu lt V.isOpen (W.ι ≫ z) inferInstance inferInstance ?_ i s hs
    change Set.range (z ∘ W.ι) = ((U : Set X) ∪ D) \ U
    rw [Set.range_comp, W.range_ι, ← hd, Set.image_preimage_eq_inter_range, hz]
    grind

private lemma sectionOpen {Z B : Scheme.{u}} (s : Z ⟶ B) (b : B ⟶ Z) [Etale b]
    (e : s ≫ b = 𝟙 Z) : IsOpenImmersion s := by
  let : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion.{u} @Etale := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro A B f hf
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  exact MorphismProperty.of_postcomp _ (W' := @Etale) s b ‹_› (by rw [e]; infer_instance)

private lemma shrink {T B Z : Scheme.{u}} (b : B ⟶ T) [Etale b]
    (z : Z ⟶ T) [IsClosedImmersion z] (s : Z ⟶ B) (e : s ≫ b = z) :
    ∃ D : B.Opens, IsIso (pullback.snd (D.ι ≫ b) z) := by
  let a := pullback.lift s (𝟙 Z) (by rw [e, Category.id_comp] : s ≫ b = 𝟙 Z ≫ z)
  let f := pullback.fst b z
  let g := pullback.snd b z
  have ag : a ≫ g = 𝟙 Z := pullback.lift_snd ..
  have af : a ≫ f = s := pullback.lift_fst ..
  have := sectionOpen a g ag
  obtain ⟨d, hd, he⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp
    a.isOpenEmbedding.isOpen_range
  let D : B.Opens := ⟨d, hd⟩
  have hs : Set.range s ⊆ Set.range D.ι := by
    rw [D.range_ι, ← af]
    rintro _ ⟨x, rfl⟩
    exact show a x ∈ f ⁻¹' d from he.ge ⟨x, rfl⟩
  let r := IsOpenImmersion.lift D.ι s hs
  have hr : r ≫ D.ι = s := IsOpenImmersion.lift_fac ..
  let l := pullback.lift r (𝟙 Z) (by rw [← Category.assoc, hr, e, Category.id_comp] :
    r ≫ D.ι ≫ b = 𝟙 Z ≫ z)
  let m := pullback.fst (D.ι ≫ b) z
  let n := pullback.snd (D.ι ≫ b) z
  let c := pullback.lift (m ≫ D.ι) n (by rw [Category.assoc]; exact pullback.condition .. :
    (m ≫ D.ι) ≫ b = n ≫ z)
  have cf : c ≫ f = m ≫ D.ι := pullback.lift_fst ..
  have cg : c ≫ g = n := pullback.lift_snd ..
  have hc : Set.range c ⊆ Set.range a := by
    rw [← he]
    rintro _ ⟨x, rfl⟩
    change (c ≫ f) x ∈ d
    rw [cf]
    exact D.range_ι.le ⟨m x, rfl⟩
  let u := IsOpenImmersion.lift a c hc
  have hu : u ≫ a = c := IsOpenImmersion.lift_fac ..
  have hnu : n = u := by rw [← cg, ← hu, Category.assoc, ag, Category.comp_id]
  have lm : l ≫ m = r := pullback.lift_fst ..
  refine ⟨D, ⟨l, ?_, pullback.lift_snd ..⟩⟩
  change n ≫ l = _
  rw [← cancel_mono m, Category.assoc, lm, Category.id_comp, ← cancel_mono D.ι,
    Category.assoc, hr, hnu, ← af, ← Category.assoc, hu, cf]

private lemma elementaryOfClosed {T A B Z : Scheme.{u}} (j : A ⟶ T) [IsOpenImmersion j]
    (b : B ⟶ T) [Etale b] (z : Z ⟶ T) [IsClosedImmersion z] [IsReduced Z]
    (hz : Set.range z = (Set.range j)ᶜ) (h : IsIso (pullback.snd b z)) :
    Elementary j b := by
  refine (MotSite.complement j b z (fun x => hz.le ⟨x, rfl⟩) ?_).mpr
    ⟨inferInstance, inferInstance, h⟩
  intro S _ t ht
  have : Surjective (pullback.snd z t) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_snd, hz]
    exact Set.eq_univ_of_forall ht
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd z t)
  exact ⟨inv (pullback.snd z t) ≫ pullback.fst z t, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

variable {k : Type u} [Field k]

private lemma noeth {A : SchemeOverRing k} (h : smProperty k A) : IsNoetherian A.left := by
  have := h.2.1
  have := h.2.2.1
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom }

private lemma openSm {A : SchemeOverRing k} (h : smProperty k A)
    {T : Scheme.{u}} (t : T ⟶ A.left) [IsOpenImmersion t] :
    smProperty k (Over.mk (t ≫ A.hom)) := by
  have := h.1
  have := h.2.1
  have := noeth h
  have : TopologicalSpace.NoetherianSpace T := t.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨n, i, hi⟩ := h.2.2.2
  refine ⟨?_, ?_, ?_, n, Over.homMk (t ≫ i.left) (by rw [Category.assoc, Over.w]; rfl),
    (inferInstance : IsImmersion (t ≫ i.left))⟩ <;> dsimp only [Over.mk_hom] <;> infer_instance

private lemma isOpenSplits {p : ∀ i, Y i ⟶ X} {U : Set X}
    (h : Splits p U) : IsOpen U := by
  cases h with
  | empty => exact isOpen_empty
  | step _ _ op => exact op

private lemma refineChain {A : SchemeOverRing k} {B : ι → SchemeOverRing k}
    (p : ∀ i, B i ⟶ A) (ha : smProperty k A) (hb : ∀ i, smProperty k (B i))
    (hp : ∀ i, Etale (p i).left) {V : Set A.left}
    (h : Splits (fun i => (p i).left) V) :
    ∀ {T : Scheme.{u}} (t : T ⟶ A.left), IsOpenImmersion t → Set.range t = V → Refines p t := by
  induction h with
  | empty =>
    intro T t _ ht
    exact .empty t ⟨fun x => Set.notMem_empty _ (ht.le ⟨x, rfl⟩)⟩
  | @step U V prev lt op Z z red imm image i s sec ih =>
    intro T t hto ht
    let W : T.Opens := ⟨t ⁻¹' U, (isOpenSplits prev).preimage t.continuous⟩
    have hW : Set.range (W.ι ≫ t) = U := by
      change Set.range (t ∘ W.ι) = U
      rw [Set.range_comp, W.range_ι]
      exact Set.image_preimage_eq_of_subset (by rw [ht]; exact lt.1)
    have sub : Set.range z ⊆ Set.range t := by rw [image, ht]; exact Set.sdiff_subset
    let l := IsOpenImmersion.lift t z sub
    have hl : l ≫ t = z := IsOpenImmersion.lift_fac ..
    have eq : Set.range l = (Set.range W.ι)ᶜ := by
      rw [W.range_ι]
      ext x
      change x ∈ Set.range l ↔ t x ∉ U
      constructor
      · rintro ⟨y, rfl⟩
        exact (image.le ⟨y, by rw [← hl]; rfl⟩).2
      · intro hx
        obtain ⟨y, hy⟩ := image.ge (show t x ∈ V \ U from ⟨ht.le ⟨x, rfl⟩, hx⟩)
        exact ⟨y, t.isOpenEmbedding.injective (by change (l ≫ t) y = _; rw [hl, hy])⟩
    have : IsImmersion (l ≫ t) := hl.symm ▸ imm
    have := IsImmersion.of_comp l t
    have : IsClosedImmersion l := IsClosedImmersion.of_isPreimmersion l
      (by rw [eq]; exact W.ι.isOpenEmbedding.isOpen_range.isClosed_compl)
    let b := pullback.snd (p i).left t
    let a := pullback.fst (p i).left t
    have := hp i
    obtain ⟨D, hD⟩ := shrink b l (pullback.lift s l (sec.trans hl.symm)) (pullback.lift_snd ..)
    have fac : (D.ι ≫ a) ≫ (p i).left = (D.ι ≫ b) ≫ t := by
      rw [Category.assoc, Category.assoc, show a ≫ (p i).left = b ≫ t from pullback.condition ..]
    refine .square t W.ι (D.ι ≫ b) (elementaryOfClosed W.ι _ l eq hD)
      (openSm ha _) ?_ (ih _ inferInstance hW) (.leaf _ i _ fac)
    rw [← fac, Category.assoc, Over.w]
    exact openSm (hb i) _

theorem refineOpen : Specs.GeoVolumeTwo.MotRefine.refineOpen.{u,v} := by
  intro k _ ι A B p ha hb hp T t ht h
  exact refineChain p ha hb hp h t ht rfl

private lemma refineId {A : SchemeOverRing k} {B : ι → SchemeOverRing k}
    (p : ∀ i, B i ⟶ A) (ha : smProperty k A) (hb : ∀ i, smProperty k (B i))
    (h : Cover (fun i => (p i).left)) : Refines p (𝟙 A.left) := by
  have := noeth ha
  exact refineChain p ha hb h.1 (filtration _ h) _ inferInstance
    (Set.range_eq_univ.mpr (fun x => ⟨x, rfl⟩))

theorem refinement : Specs.GeoVolumeTwo.MotRefine.refinement.{u,v} := by
  intro k _ ι A B p ha hb h
  refine ⟨refineId p ha hb h, fun {T} f ht => ?_⟩
  exact refineId _ ht (fun i => MotSite.stable (p i) f ha (hb i) ht (h.1 i))
    (MotSite.covers (fun i => (p i).left) f.left h)

end GeoVolumeTwo.MotRefine
