import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteCovers
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Sites.LocallyBijective
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNonzeroLineCover
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.FieldTheory.Finiteness

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale Opposite
universe u
noncomputable section
namespace GeoVolumeTwo.EtaNonzeroLineCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A section nonzero on every nonempty object gives a locally injective map from the constant presheaf. Sheafification therefore gives a line. -/
lemma cyclicMono {l : ℕ} [Fact l.Prime] (L : AbSheaf X)
    (h : l • 𝟙 L = 0)
    (s : ∀ U : X.Etaleᵒᵖ, L.obj.obj U)
    (nat : ∀ {U V} (f : U ⟶ V), L.obj.map f (s U) = s V)
    (ne : ∀ U : X.Etaleᵒᵖ, Nonempty U.unop.left → s U ≠ 0) :
    ∃ a : (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l)) ⟶ L, Mono a := by
  let mod (U : X.Etaleᵒᵖ) : Module (ZMod l) (L.obj.obj U) := by
    apply AddCommGroup.zmodModule
    intro x
    let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation _ _).obj U
    have e := congrArg F.map h
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at e
    exact ConcreteCategory.congr_hom e x
  let α : (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (cyclicCoefficients X l)) ⟶ L.obj :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun a : ULift.{u} (ZMod l) => a.down • s U
          map_zero' := zero_smul _ _
          map_add' := fun a b => add_smul a.down b.down _ }
      naturality := by
        intro U V f
        ext a
        change a.down • s V = L.obj.map f (a.down • s U)
        rw [ZMod.map_smul, nat] }
  let J := X.smallEtaleTopology
  have hα : Presheaf.IsLocallyInjective J α := by
    constructor
    intro U a b e
    by_cases hn : Nonempty U.unop.left
    · have eq : a = b := ULift.ext (smul_left_injective (ZMod l) (ne U hn) e)
      subst b
      simp
    · let k : ∀ _ : Empty, U.unop ⟶ U.unop := fun _ => 𝟙 _
      have hk := (Scheme.ofArrows_mem_smallEtaleTopology_iff k).2 (by
        ext x
        exact (hn ⟨x⟩).elim)
      refine J.superset_covering ?_ hk
      rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
      exact fun a => a.elim
  have := (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J α).2 hα
  have := Sheaf.mono_of_isLocallyInjective ((presheafToSheaf J _).map α)
  exact ⟨(presheafToSheaf J _).map α ≫ (sheafificationAdjunction J _).counit.app L,
    mono_comp _ _⟩

/-- After deleting one distinguished lift, some component has fibre size prime to the given prime. -/
lemma pick {l : ℕ} (hl : l.Prime) {A B : Type u} [Finite A] [Finite B]
    (z : A) (h : l ∣ Nat.card A) (f : A → B) :
    ∃ b : B, ¬ l ∣ Nat.card {t : {a // a ≠ z} // f t.val = b} := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  by_contra! hn
  have hd : l ∣ Nat.card {a // a ≠ z} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun t : {a // a ≠ z} => f t.val)),
      Nat.card_sigma]
    exact Finset.dvd_sum fun i _ => hn i
  rw [← Nat.card_congr (Equiv.optionSubtypeNe z), Nat.card_eq_fintype_card,
    Fintype.card_option] at h
  rw [Nat.card_eq_fintype_card] at hd
  exact hl.not_dvd_one ((Nat.dvd_add_right hd).mp h)

lemma size {l : ℕ} [Fact l.Prime] (M : Type u) [AddCommGroup M] [Module (ZMod l) M]
    [Finite M] : Subsingleton M ∨ l ∣ Nat.card M := by
  cases subsingleton_or_nontrivial M with
  | inl h => exact Or.inl h
  | inr h =>
    let := Fintype.ofFinite M
    right
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod l), ZMod.card]
    exact dvd_pow_self _ (Module.finrank_pos (R := ZMod l) (M := M)).ne'

/-- The clopen section contains just the distinguished lift. Identify the chosen fibre of the component map with the geometric lifts through its open immersion. -/
lemma chooseComponent {l : ℕ} (hl : l.Prime) (p : Y ⟶ X) (i : X ⟶ Y)
    (x : Point X Ω) [Finite (Lifts p x)] [Finite (ConnectedComponents Y)]
    (hi : i ≫ p = 𝟙 X) (hc : IsClopen (Set.range i))
    (through : ∀ t : Point Y Ω, Set.range t ⊆ Set.range i → t ≫ p ≫ i = t)
    (comp : ∀ y : Y, ∃ U : Y.Opens, (U : Set Y) = connectedComponent y ∧
      IsClosedImmersion U.ι ∧ ConnectedSpace U ∧ IsFinite (U.ι ≫ p) ∧
      Etale (U.ι ≫ p) ∧ Surjective (U.ι ≫ p))
    (hd : l ∣ Nat.card (Lifts p x)) :
    ∃ U : Y.Opens, ConnectedSpace U ∧ IsFinite (U.ι ≫ p) ∧ Etale (U.ι ≫ p) ∧
      (∀ a, U.ι a ∉ Set.range i) ∧ ¬ l ∣ Nat.card (Lifts (U.ι ≫ p) x) := by
  let z : Lifts p x := ⟨x ≫ i, by rw [Category.assoc, hi, Category.comp_id]⟩
  let f (t : Lifts p x) := ConnectedComponents.mk (t.val default)
  obtain ⟨b,hb⟩ := pick hl z hd f
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
  obtain ⟨U,hU,_,hcon,hf,he,_⟩ := comp y
  have mem (t : Lifts p x) : f t = ConnectedComponents.mk y ↔ t.val default ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, hU, ← connectedComponents_preimage_singleton]
    rfl
  let B := {t : {a : Lifts p x // a ≠ z} // f t.val = ConnectedComponents.mk y}
  have hB : Nonempty B := by
    by_contra! h
    exact hb (by rw [show Nat.card B = 0 from (Nat.card_eq_zero.mpr (.inl h))]; simp)
  obtain ⟨⟨⟨t,ht⟩,hnt⟩,hm⟩ := hB
  have hn : t default ∉ Set.range i := by
    intro h
    have eq := through t (by
      rintro _ ⟨a,rfl⟩
      rwa [Subsingleton.elim a default])
    rw [← Category.assoc, ht] at eq
    exact hnt (Subtype.ext eq.symm)
  have hy : y ∉ Set.range i := by
    intro h
    apply hn
    apply hc.connectedComponent_subset h
    rw [← hU, ← Scheme.Opens.range_ι]
    exact (mem _).mp hm
  have dis (a) : U.ι a ∉ Set.range i := by
    apply hc.compl.connectedComponent_subset hy
    rw [← hU, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self a
  refine ⟨U,hcon,hf,he,dis,?_⟩
  let g (s : Lifts (U.ι ≫ p) x) : B :=
    ⟨⟨⟨s.val ≫ U.ι, by rw [Category.assoc]; exact s.property⟩, by
        intro e
        have h := congrArg (fun u : Lifts p x => u.val default) e
        exact dis (s.val default) ⟨x default, h.symm⟩⟩,
      (mem _).mpr ⟨s.val default,rfl⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro a b e
      exact Subtype.ext ((cancel_mono U.ι).mp (congrArg (fun u : B => u.val.val.val) e))
    · rintro ⟨⟨s,_⟩,hs⟩
      have sub : Set.range s.val ⊆ Set.range U.ι := by
        rintro _ ⟨a,rfl⟩
        rw [Subsingleton.elim a default]
        exact (mem _).mp hs
      let a := IsOpenImmersion.lift U.ι s.val sub
      have ha : a ≫ U.ι = s.val := IsOpenImmersion.lift_fac ..
      exact ⟨⟨a, by rw [← Category.assoc,ha,s.property]⟩,
        Subtype.ext (Subtype.ext (Subtype.ext ha))⟩
  rw [Nat.card_congr (Equiv.ofBijective g bij)]
  exact hb

abbrev underlying (L : AbSheaf X) :=
  (sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj L

abbrev base (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

variable {T : X.Etale} {L : AbSheaf X}
    (e : yoneda.obj T ≅ (underlying L).obj)

def zeroMap (e : yoneda.obj T ≅ (underlying L).obj) : base X ⟶ T :=
  e.inv.app (op (base X)) (0 : L.obj.obj (op (base X)))

lemma zeroMap_w : (zeroMap e).left ≫ T.hom = 𝟙 X :=
  MorphismProperty.Over.w (zeroMap e)

lemma zeroAt (W : X.Etale) :
    (e.inv.app (op W) (0 : L.obj.obj (op W)) : W ⟶ T).left =
    W.hom ≫ (zeroMap e).left := by
  let f : W ⟶ base X := MorphismProperty.Over.homMk W.hom (Category.comp_id _)
  have h := NatTrans.naturality_apply e.inv f.op (0 : L.obj.obj (op (base X)))
  change e.inv.app (op W) (L.obj.map f.op 0) = f ≫ zeroMap e at h
  rw [map_zero] at h
  exact congrArg (fun g : W ⟶ T => g.left) h

lemma zeroOfThrough (h : ∀ (Z : Scheme.{u}) (g : Z ⟶ T.left),
    g ≫ T.hom ≫ (zeroMap e).left = g) : IsZero L := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  ext W a
  change a = (0 : L.obj.obj W)
  apply (ConcreteCategory.bijective_of_isIso (e.inv.app W)).injective
  apply MorphismProperty.Over.Hom.ext
  rw [zeroAt e W.unop]
  let g : W.unop ⟶ T := e.inv.app W a
  change g.left = _
  simpa only [← Category.assoc, MorphismProperty.Over.w] using (h _ g.left).symm

/-- On the chosen component the tautological section never restricts to zero on a nonempty object. -/
lemma lineOfOpen {l : ℕ} [Fact l.Prime] (hl : l • 𝟙 L = 0)
    (U : T.left.Opens) [Etale (U.ι ≫ T.hom)]
    (hd : ∀ a, U.ι a ∉ Set.range (zeroMap e).left)
    (c : continuousPost.{u})
    (iso : inverseImage AddCommGrpCat.{u} (U.ι ≫ T.hom) ≅ restrict AddCommGrpCat.{u} c (U.ι ≫ T.hom)) :
    ∃ a : (constantAb U).obj (AddCommGrpCat.of (cyclicCoefficients U l)) ⟶
      (inverseImage AddCommGrpCat.{u} (U.ι ≫ T.hom)).obj L, Mono a := by
  let r := U.ι ≫ T.hom
  let R := restrict AddCommGrpCat.{u} c r
  have hr : l • 𝟙 (R.obj L) = 0 := by
    apply Sheaf.hom_ext
    ext1; funext W
    let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation _ _).obj (op ((post r).obj W.unop))
    have h := congrArg F.map hl
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
    exact h
  let g (W : U.toScheme.Etale) : (post r).obj W ⟶ T :=
    MorphismProperty.Over.homMk (W.hom ≫ U.ι) (Category.assoc ..)
  let s (W : U.toScheme.Etaleᵒᵖ) : (R.obj L).obj.obj W :=
    e.hom.app (op ((post r).obj W.unop)) (g W.unop)
  have nat {W V} (f : W ⟶ V) : (R.obj L).obj.map f (s W) = s V := by
    have h := NatTrans.naturality_apply e.hom ((post r).map f.unop).op (g W.unop)
    have eq : (post r).map f.unop ≫ g W.unop = g V.unop := by
      apply MorphismProperty.Over.Hom.ext
      change f.unop.left ≫ W.unop.hom ≫ U.ι = V.unop.hom ≫ U.ι
      rw [← Category.assoc, MorphismProperty.Over.w]
    change e.hom.app _ ((post r).map f.unop ≫ g W.unop) = _ at h
    rw [eq] at h
    exact h.symm
  have hn (W : U.toScheme.Etaleᵒᵖ) (h : Nonempty W.unop.left) : s W ≠ 0 := by
    obtain ⟨a⟩ := h
    intro he
    let D := (post r).obj W.unop
    have eq : g W.unop = e.inv.app (op D) (0 : L.obj.obj (op D)) := by
      rw [← show e.hom.app (op D) (g W.unop) = (0 : L.obj.obj (op D)) from he]
      exact (Iso.hom_inv_id_apply (e.app (op D)) _).symm
    have hh := congrArg (fun t : D ⟶ T => t.left) eq
    dsimp only at hh
    rw [zeroAt] at hh
    exact hd (W.unop.hom a) ⟨D.hom a, congrArg (fun f : D.left ⟶ T.left => f a) hh.symm⟩
  obtain ⟨a,ha⟩ := cyclicMono (R.obj L) hr s nat hn
  exact ⟨a ≫ iso.inv.app L, mono_comp _ _⟩

/-- Compare the lifts to a representing scheme with the underlying set of the abelian stalk. -/
lemma liftEquiv [X.smallEtaleTopology.Subcanonical] (x : Point X Ω)
    (E : X.smallEtaleTopology.yoneda.obj T ≅ underlying L)
    (fib : Specs.GeoVolumeTwo.EtaLocSys.fibres.{u}) :
    Nonempty (Lifts T.hom x ≃ ((stalkAb x).obj L)) := by
  obtain ⟨a⟩ := fib X Ω x
  let b := (a.app T).symm ≪≫ (stalkSet x).mapIso E ≪≫
    ((Scheme.pointSmallEtale x).sheafFiberCompIso (forget AddCommGrpCat.{u})).app L
  let c : Lifts T.hom x ≃ (Scheme.pointSmallEtale x).fiber.obj T :=
    { toFun := fun t => Over.homMk t.val t.property
      invFun := fun t => ⟨t.left, Over.w t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Over.OverMorphism.ext rfl }
  exact ⟨c.trans b.toEquiv⟩

theorem line : Specs.GeoVolumeTwo.EtaNonzeroLineCover.line.{u} := by
  intro k _ _ X p _ _ hp l hl L _ hL Ω _ _ x hset hfin inst
  have : Fact l.Prime := ⟨hl⟩
  have := hp.1.1
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have := EtaLocSys.subcanonical X
  obtain ⟨A,⟨E⟩⟩ := (EtaLocSys.classification X (underlying L)).mp hset
  let T := A.obj
  have : IsFinite T.hom := A.property
  let e : yoneda.obj T ≅ (underlying L).obj := (sheafToPresheaf _ _).mapIso E
  let i : X ⟶ T.left := (zeroMap e).left
  have hi : i ≫ T.hom = 𝟙 X := zeroMap_w e
  have := EtaLocSys.sectionOpen T.hom i hi
  have := EtaLocSys.sectionClosed T.hom i hi
  obtain ⟨b⟩ := liftEquiv (T := T) (L := L) x E EtaLocSys.fibres
  have hfx : Finite (Lifts T.hom x) := Finite.of_equiv _ b.symm
  rcases size (l := l) ((stalkAb x).obj L) with hs | hd
  · left
    have : Subsingleton (Lifts T.hom x) := b.injective.subsingleton
    have sur : Surjective i := by
      apply EtaFiniteCovers.surjectiveOfLifts x T.hom i
      intro t ht
      exact ⟨x, congrArg Subtype.val (Subsingleton.elim
        (⟨x ≫ i, by rw [Category.assoc,hi,Category.comp_id]⟩ : Lifts T.hom x) ⟨t,ht⟩)⟩
    apply zeroOfThrough e
    intro Z g
    exact EtaLocSys.sectionThrough T.hom i hi g fun a _ => sur.1 a
  · right
    rw [← Nat.card_congr b] at hd
    have hc : IsClopen (Set.range i) :=
      ⟨i.isClosedEmbedding.isClosed_range, i.isOpenEmbedding.isOpen_range⟩
    have hfy : Finite (ConnectedComponents T.left) := (EtaFiniteCovers.components A).1
    obtain ⟨U,hcU,hf,he,dis,hn⟩ := @chooseComponent X T.left Ω _ _ l hl T.hom i x hfx hfy hi hc
      (EtaLocSys.sectionThrough T.hom i hi) (EtaFiniteCovers.components A).2 hd
    let r := U.ι ≫ T.hom
    have hne : Nonempty (Lifts r x) := by
      by_contra! h
      apply hn
      rw [Nat.card_eq_zero.mpr (.inl h)]
      exact dvd_zero _
    obtain ⟨y,hy⟩ := hne.some
    obtain ⟨iso⟩ := (EtaImages.groups.1.2.2 r).1 EtaImages.continuity.2
    exact ⟨U,r,hf,he,hcU,y,hy,hn,lineOfOpen e hL U dis EtaImages.continuity.2 iso⟩

end GeoVolumeTwo.EtaNonzeroLineCover
