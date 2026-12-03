import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.StrictSplitBarModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations
import Mathlib.CategoryTheory.Adjunction.Limits
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits
open KTheoryFoundations.Waldhausen.StrictSplitBarSpec

universe u v

namespace KTheoryFoundations.Waldhausen

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

section Transport

variable {C : Type u} {D : Type v} [Category.{u} C] [Category.{v} D]

private theorem isZero_of_fullyFaithful {F : C ⥤ D} (hF : F.FullyFaithful)
    {Z : C} (h : IsZero (F.obj Z)) : IsZero Z where
  unique_to X := ⟨⟨⟨hF.preimage (h.to_ (F.obj X))⟩, fun _ => hF.map_injective (h.eq_of_src _ _)⟩⟩
  unique_from X := ⟨⟨⟨hF.preimage (h.from_ (F.obj X))⟩, fun _ => hF.map_injective (h.eq_of_tgt _ _)⟩⟩

private theorem map_pushout_desc (F : C ⥤ D) [PreservesColimitsOfShape WalkingSpan F]
    {A B X P T : C} {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (h : IsPushout i f j k) (a : B ⟶ T) (b : X ⟶ T) (w : i ≫ a = f ≫ b) :
    F.map (h.desc a b w) =
      (h.map F).desc (F.map a) (F.map b) (by simpa only [← F.map_comp] using congrArg F.map w) := by
  apply (h.map F).hom_ext
  · rw [(h.map F).inl_desc, ← F.map_comp, h.inl_desc]
  · rw [(h.map F).inr_desc, ← F.map_comp, h.inr_desc]

/-- Pull a Waldhausen structure back along an equivalence, fixing a chosen
preimage of its zero. -/
def transportWaldhausen (E : C ≌ D) (W : WaldhausenStructure D) (z : C)
    (hz : E.functor.obj z = W.zero) : WaldhausenStructure C where
  zero := z
  zeroIsZero := isZero_of_fullyFaithful E.fullyFaithfulFunctor (hz ▸ W.zeroIsZero)
  cofibrations := W.cofibrations.inverseImage E.functor
  weakEquivalences := W.weakEquivalences.inverseImage E.functor
  cofibrations_comp := by have := W.cofibrations_comp; infer_instance
  weakEquivalences_comp := by have := W.weakEquivalences_comp; infer_instance
  isomorphisms_le_cofibrations _ A f hf := by
    let : IsIso f := hf
    exact W.isomorphisms_le_cofibrations _ (MorphismProperty.isomorphisms.infer_property _)
  isomorphisms_le_weakEquivalences _ A f hf := by
    let : IsIso f := hf
    exact W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  cofibration_from_zero X f := by
    change W.cofibrations (E.functor.map f)
    have hc := W.cofibration_from_zero _ (eqToHom hz.symm ≫ E.functor.map f)
    simpa using W.cofibrations.comp_mem (eqToHom hz) _ (W.isomorphisms_le_cofibrations _
      (MorphismProperty.isomorphisms.infer_property _)) hc
  hasPushout i f hi := by
    have := W.hasPushout (E.functor.map i) (E.functor.map f) hi
    have : HasColimit (span i f ⋙ E.functor) :=
      hasColimit_of_iso (spanCompIso E.functor i f)
    exact Adjunction.hasColimit_of_comp_equivalence _ E.functor
  cofibration_of_isPushout h hi := W.cofibration_of_isPushout (h.map E.functor) hi
  gluing h h' a b x hb hx hi hi' ha hb' hx' := by
    change W.weakEquivalences (E.functor.map (h.desc _ _ _))
    simp only [map_pushout_desc, Functor.map_comp]
    apply W.gluing (h.map E.functor) (h'.map E.functor) (E.functor.map a)
      (E.functor.map b) (E.functor.map x)
    · simpa only [← Functor.map_comp] using congrArg E.functor.map hb
    · simpa only [← Functor.map_comp] using congrArg E.functor.map hx
    · exact hi
    · exact hi'
    · exact ha
    · exact hb'
    · exact hx'

theorem transportWaldhausen_isTransport (E : C ≌ D) (W : WaldhausenStructure D)
    (z : C) (hz : E.functor.obj z = W.zero) :
    IsTransport E W z (transportWaldhausen E W z hz) :=
  ⟨rfl, rfl, rfl, ⟨hz ▸ W.zeroIsZero, fun {_ _} _ h => h, fun {_ _} _ h => h,
    fun {_ _ _ _ _ _ _ _} _ h => h.map E.functor⟩, hz⟩

theorem waldhausenTransport : WaldhausenTransport.{u, v} :=
  fun E W z hz => ⟨_, transportWaldhausen_isTransport E W z hz⟩

private theorem property_of_naturalIso (P : MorphismProperty D) [P.IsStableUnderComposition]
    (hP : MorphismProperty.isomorphisms D ≤ P)
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (f : A ⟶ B) (hf : P (F.map f)) :
    P (G.map f) := by
  rw [show G.map f = (e.app A).inv ≫ F.map f ≫ (e.app B).hom by
    rw [show F.map f ≫ (e.app B).hom = (e.app A).hom ≫ G.map f from e.hom.naturality f,
      Iso.inv_hom_id_assoc]]
  exact P.comp_mem _ _ (hP _ (MorphismProperty.isomorphisms.infer_property _))
    (P.comp_mem _ _ hf (hP _ (MorphismProperty.isomorphisms.infer_property _)))

private theorem exact_of_naturalIso {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F G : C ⥤ D} (e : F ≅ G) (h : Exact W V F) : Exact W V G := by
  have := V.cofibrations_comp
  have := V.weakEquivalences_comp
  refine ⟨h.1.of_iso (e.app _).symm,
    fun {_ _} f hf => property_of_naturalIso _ V.isomorphisms_le_cofibrations e f (h.2.1 f hf),
    fun {_ _} f hf => property_of_naturalIso _ V.isomorphisms_le_weakEquivalences e f (h.2.2.1 f hf), ?_⟩
  intro A B X P i f j k hi hp
  exact (h.2.2.2 hi hp).of_iso (e.app A) (e.app B) (e.app X) (e.app P)
    (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

private theorem exact_id (W : WaldhausenStructure C) : Exact W W (𝟭 C) :=
  ⟨W.zeroIsZero, fun {_ _} _ h => h, fun {_ _} _ h => h, fun {_ _ _ _ _ _ _ _} _ h => h⟩

private theorem exact_to_transport {B : Type*} [Category* B]
    {E : C ≌ D} {W : WaldhausenStructure D} {z : C} {hz : E.functor.obj z = W.zero}
    {U : WaldhausenStructure B} {F : B ⥤ C} (h : Exact U W (F ⋙ E.functor)) :
    Exact U (transportWaldhausen E W z hz) F :=
  ⟨isZero_of_fullyFaithful E.fullyFaithfulFunctor h.1, h.2.1, h.2.2.1,
    fun {_ _ _ _ _ _ _ _} hi hp => IsPushout.of_map_of_faithful E.functor (h.2.2.2 hi hp)⟩

end Transport

section IsoArrows

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

private theorem identityArrow_source : identityArrow ⋙ isoSource = 𝟭 D := rfl

private theorem identityArrow_target : identityArrow ⋙ isoTarget = 𝟭 D := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun A B f => ?_)
  change (𝟙 A ≫ f ≫ 𝟙 B) = eqToHom rfl ≫ f ≫ eqToHom rfl
  simp

private def source_identityArrow : isoSource ⋙ identityArrow ≅ 𝟭 (IsoArrows D) :=
  NatIso.ofComponents (fun _ => InducedCategory.isoMk (Iso.refl _))
    (fun {A B} f => InducedCategory.hom_ext (by
      change f.hom ≫ 𝟙 B.source = 𝟙 A.source ≫ f.hom
      simp))

private def isoArrowEquivalence : IsoArrows D ≌ D :=
  CategoryTheory.Equivalence.mk isoSource identityArrow source_identityArrow.symm (eqToIso identityArrow_source)

private def sourceTargetIso : isoSource ≅ (isoTarget : IsoArrows D ⥤ D) :=
  NatIso.ofComponents (fun A => A.iso) (fun {A B} f => by
    change f.hom ≫ B.iso.hom = A.iso.hom ≫ A.iso.inv ≫ f.hom ≫ B.iso.hom
    simp)

private def isoArrowFactor {f g : C ⥤ D} (e : f ≅ g) : C ⥤ IsoArrows D where
  obj X := (show IsoArrow D from ⟨f.obj X, g.obj X, e.app X⟩)
  map φ := InducedCategory.homMk (f.map φ)
  map_id X := InducedCategory.hom_ext (f.map_id X)
  map_comp φ ψ := InducedCategory.hom_ext (f.map_comp φ ψ)

private theorem isoArrowFactor_target {f g : C ⥤ D} (e : f ≅ g) :
    isoArrowFactor e ⋙ isoTarget = g := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun A B φ => ?_)
  change (e.app A).inv ≫ f.map φ ≫ (e.app B).hom = eqToHom rfl ≫ g.map φ ≫ eqToHom rfl
  rw [show f.map φ ≫ (e.app B).hom = (e.app A).hom ≫ g.map φ from e.hom.naturality φ,
    Iso.inv_hom_id_assoc]
  simp

theorem factorStrictExactNaturalIso : FactorStrictExactNaturalIso.{u} := by
  intro C D _ _ W V f g hf hg e
  let z : IsoArrows D := identityArrow.obj V.zero
  let U := transportWaldhausen isoArrowEquivalence V z rfl
  have hp : StrictlyExact U V isoSource :=
    (transportWaldhausen_isTransport isoArrowEquivalence V z rfl).2.2.2
  refine ⟨U, isoArrowFactor e, ⟨exact_to_transport hf.1, ?_⟩, hp,
    ⟨exact_of_naturalIso sourceTargetIso hp.1, rfl⟩,
    ⟨exact_to_transport (exact_id V), rfl⟩, rfl, isoArrowFactor_target e,
    identityArrow_source, identityArrow_target, ⟨source_identityArrow⟩⟩
  change (show IsoArrow D from ⟨f.obj W.zero, g.obj W.zero, e.app W.zero⟩) =
    ⟨V.zero, V.zero, Iso.refl V.zero⟩
  generalize e.app W.zero = i
  revert i
  rw [hf.2, hg.2]
  intro i
  have hi : i = Iso.refl V.zero := Iso.ext (V.zeroIsZero.eq_of_src _ _)
  subst i
  rfl

end IsoArrows

section Words

open private FamilyCoproduct FamilyCoproduct.pt FamilyCoproduct.ι FamilyCoproduct.colimit
  FamilyCoproduct.choose FamilyCoproduct.choose_pt_of_isZero
  FamilyCoproduct.desc FamilyCoproduct.ι_desc FamilyCoproduct.hom_ext
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

variable {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)

private def wordCoproduct (a : List C) : FamilyCoproduct a.get :=
  FamilyCoproduct.choose W a.get

/-- Words in the objects of the base category, with arbitrary maps between their
finite coproducts. -/
abbrev CoproductWords :=
  InducedCategory C (fun a : List C => FamilyCoproduct.pt (wordCoproduct W a))

namespace CoproductWords

private abbrev evaluate : CoproductWords W ⥤ C :=
  inducedFunctor (fun a : List C => FamilyCoproduct.pt (wordCoproduct W a))

private abbrev empty : CoproductWords W := ([] : List C)

private theorem evaluate_empty : (evaluate W).obj (empty W) = W.zero :=
  FamilyCoproduct.choose_pt_of_isZero W ([] : List C).get
    (fun i => nomatch i)

private def singletonIso (X : C) : (evaluate W).obj ([X] : List C) ≅ X := by
  let s : Cofan ([X] : List C).get := Cofan.mk X (fun i => Fin.eq_zero i ▸ 𝟙 X)
  have hs : IsColimit s := Cofan.IsColimit.mk _
    (fun c => c.inj 0)
    (fun c i => by
      obtain rfl := Fin.eq_zero i
      change 𝟙 X ≫ c.inj 0 = _
      exact Category.id_comp _)
    (fun c m hm => by
      have h := hm 0
      change 𝟙 X ≫ m = c.inj 0 at h
      rwa [Category.id_comp] at h)
  exact (FamilyCoproduct.colimit (wordCoproduct W [X])).coconePointUniqueUpToIso hs

private def singletonOrEmpty (X : C) : CoproductWords W := by
  classical
  exact if X = W.zero then empty W else ([X] : List C)

private theorem singletonOrEmpty_zero : singletonOrEmpty W W.zero = empty W := by
  classical
  simp [singletonOrEmpty]

private def singletonOrEmptyIso (X : C) : (evaluate W).obj (singletonOrEmpty W X) ≅ X := by
  classical
  by_cases h : X = W.zero
  · subst X
    exact eqToIso (by rw [singletonOrEmpty_zero]; exact evaluate_empty W)
  · exact eqToIso (congrArg (evaluate W).obj (ite_eq_right h)) ≪≫ singletonIso W X

private def letters : C ⥤ CoproductWords W where
  obj := singletonOrEmpty W
  map {A B} f := InducedCategory.homMk
    ((singletonOrEmptyIso W A).hom ≫ f ≫ (singletonOrEmptyIso W B).inv)
  map_id A := InducedCategory.hom_ext (by
    change (_ ≫ 𝟙 A ≫ _) = 𝟙 _
    simp)
  map_comp {A B C} f g := InducedCategory.hom_ext (by
    change (singletonOrEmptyIso W A).hom ≫ (f ≫ g) ≫ (singletonOrEmptyIso W C).inv =
      ((singletonOrEmptyIso W A).hom ≫ f ≫ (singletonOrEmptyIso W B).inv) ≫
        ((singletonOrEmptyIso W B).hom ≫ g ≫ (singletonOrEmptyIso W C).inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc])

private def letters_evaluate : letters W ⋙ evaluate W ≅ 𝟭 C :=
  NatIso.ofComponents (singletonOrEmptyIso W) (fun {A B} f => by
    change ((singletonOrEmptyIso W A).hom ≫ f ≫ (singletonOrEmptyIso W B).inv) ≫
      (singletonOrEmptyIso W B).hom = (singletonOrEmptyIso W A).hom ≫ f
    simp)

private def evaluate_letters : evaluate W ⋙ letters W ≅ 𝟭 (CoproductWords W) :=
  NatIso.ofComponents (fun a => InducedCategory.isoMk (singletonOrEmptyIso W ((evaluate W).obj a)))
    (fun {a b} f => InducedCategory.hom_ext (by
      change ((singletonOrEmptyIso W ((evaluate W).obj a)).hom ≫ f.hom ≫
        (singletonOrEmptyIso W ((evaluate W).obj b)).inv) ≫
          (singletonOrEmptyIso W ((evaluate W).obj b)).hom =
        (singletonOrEmptyIso W ((evaluate W).obj a)).hom ≫ f.hom
      simp))

private def equivalence : CoproductWords W ≌ C :=
  CategoryTheory.Equivalence.mk (evaluate W) (letters W) (evaluate_letters W).symm (letters_evaluate W)

private def waldhausen : WaldhausenStructure (CoproductWords W) :=
  transportWaldhausen (equivalence W) W (empty W) (evaluate_empty W)

private theorem evaluate_strictlyExact : StrictlyExact (waldhausen W) W (evaluate W) :=
  (transportWaldhausen_isTransport (equivalence W) W (empty W) (evaluate_empty W)).2.2.2

private theorem letters_strictlyExact : StrictlyExact W (waldhausen W) (letters W) :=
  ⟨exact_to_transport (exact_of_naturalIso (letters_evaluate W).symm (exact_id W)),
    singletonOrEmpty_zero W⟩


section Concatenation

omit [Category.{u} C] in
private theorem concat_split (X : ℕ → List C) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    concatenateWords X a b ++ concatenateWords X b c = concatenateWords X a c := by
  unfold concatenateWords
  rw [← List.flatMap_append]
  have h : a + (b - a) = b := by omega
  have h' := List.range'_append_1 (s := a) (m := b - a) (n := c - b)
  rw [h, show b - a + (c - b) = c - a by omega] at h'
  rw [h']

omit [Category.{u} C] in
@[simp] private theorem concat_diag (X : ℕ → List C) (a : ℕ) :
    concatenateWords X a a = [] := by simp [concatenateWords]

omit [Category.{u} C] in
@[simp] private theorem concat_single (X : ℕ → List C) (a : ℕ) :
    concatenateWords X a (a + 1) = X a := by simp [concatenateWords]

omit [Category.{u} C] in
private theorem concat_reblock (X : ℕ → List C) (φ : ℕ →o ℕ) {a b : ℕ} (h : a ≤ b) :
    concatenateWords (fun t => concatenateWords X (φ t) (φ (t + 1))) a b =
      concatenateWords X (φ a) (φ b) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega,
      ← concat_split _ (show a ≤ a + d by omega) (Nat.le_succ _), ih (by omega), concat_single]
    exact concat_split X (φ.monotone (by omega : a ≤ a + d)) (φ.monotone (Nat.le_succ _))

omit [Category.{u} C] in
private theorem concat_empty (a b : ℕ) :
    concatenateWords (fun _ => ([] : List C)) a b = [] := by
  unfold concatenateWords
  generalize List.range' a (b - a) = l
  induction l <;> simp_all

omit [Category.{u} C] in
private theorem concat_decompose (X : ℕ → List C) {a b t : ℕ} (ha : a ≤ t) (hb : t < b) :
    (concatenateWords X a t ++ X t) ++ concatenateWords X (t + 1) b =
      concatenateWords X a b := by
  rw [← concat_single X t, concat_split X ha (Nat.le_succ _), concat_split X (by omega : a ≤ t + 1) hb]

private abbrev atom (a : List C) (k : Fin a.length) :
    a.get k ⟶ (evaluate W).obj a :=
  FamilyCoproduct.ι (wordCoproduct W a) k

private theorem atom_ext {a b : CoproductWords W} {f g : a ⟶ b}
    (h : ∀ k : Fin (show List C from a).length, atom W a k ≫ f.hom = atom W a k ≫ g.hom) :
    f = g :=
  InducedCategory.hom_ext (FamilyCoproduct.hom_ext (wordCoproduct W a) h)

private def concatIndex (X : ℕ → List C) {a b t : ℕ} (ha : a ≤ t) (hb : t < b)
    (k : Fin (X t).length) : Fin (concatenateWords X a b).length :=
  ⟨(concatenateWords X a t).length + k.val, by
    rw [← concat_decompose X ha hb]
    simp only [List.length_append]
    omega⟩

omit [Category.{u} C] in
private theorem concatIndex_get (X : ℕ → List C) {a b t : ℕ} (ha : a ≤ t) (hb : t < b)
    (k : Fin (X t).length) :
    (X t).get k = (concatenateWords X a b).get (concatIndex X ha hb k) := by
  simp only [List.get_eq_getElem, concatIndex]
  have h := concat_decompose X ha hb
  have hlt : (concatenateWords X a t).length + k.val <
      (concatenateWords X a t ++ X t).length := by
    simp only [List.length_append]
    exact Nat.add_lt_add_left k.isLt _
  calc
    _ = (concatenateWords X a t ++ X t)[(concatenateWords X a t).length + k.val] :=
      by simpa only [Nat.add_comm] using List.getElem_append_right' (concatenateWords X a t) k.isLt
    _ = ((concatenateWords X a t ++ X t) ++ concatenateWords X (t + 1) b)[(concatenateWords X a t).length + k.val]'(by simp only [List.length_append] at *; omega) :=
      List.getElem_append_left' hlt _
    _ = _ := List.getElem_of_eq h _

private abbrev word (a : List C) : CoproductWords W := a

private def concatLeg (X : ℕ → List C) {a b t : ℕ} (ha : a ≤ t) (hb : t < b) :
    (word W (X t)) ⟶ (word W (concatenateWords X a b)) :=
  InducedCategory.homMk (FamilyCoproduct.desc (wordCoproduct W (X t))
    (fun k => eqToHom (concatIndex_get X ha hb k) ≫
      atom W (concatenateWords X a b) (concatIndex X ha hb k)))

@[reassoc] private theorem atom_concatLeg (X : ℕ → List C) {a b t : ℕ} (ha : a ≤ t) (hb : t < b)
    (k : Fin (X t).length) :
    atom W (X t) k ≫ (concatLeg W X ha hb).hom =
      eqToHom (concatIndex_get X ha hb k) ≫
        atom W (concatenateWords X a b) (concatIndex X ha hb k) :=
  FamilyCoproduct.ι_desc _ _ _

omit [Category.{u} C] in
private theorem concatIndex_injective (X : ℕ → List C) {a b : ℕ} :
    Function.Injective (fun p : Σ t : {t // a ≤ t ∧ t < b}, Fin (X t).length =>
      concatIndex X p.1.property.1 p.1.property.2 p.2) := by
  rintro ⟨⟨t, hat, htb⟩, k⟩ ⟨⟨s, has, hsb⟩, l⟩ h
  have e : (concatenateWords X a t).length + k.val =
      (concatenateWords X a s).length + l.val := congrArg Fin.val h
  have prefix_lt {t s : ℕ} (hat : a ≤ t) (hts : t < s) (k : Fin (X t).length) :
      (concatenateWords X a t).length + k.val < (concatenateWords X a s).length := by
    rw [← concat_decompose X hat hts]
    simp only [List.length_append]
    omega
  have hts : t = s := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have := prefix_lt hat hlt k
      omega
    · have := prefix_lt has hgt l
      omega
  subst s
  have hkl : k = l := Fin.ext (by omega)
  subst l
  rfl

omit [Category.{u} C] in
private theorem concatIndex_surjective (X : ℕ → List C) {a b : ℕ} (hab : a ≤ b) :
    Function.Surjective (fun p : Σ t : {t // a ≤ t ∧ t < b}, Fin (X t).length =>
      concatIndex X p.1.property.1 p.1.property.2 p.2) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero =>
    intro k
    have := k.isLt
    simp at this
  | succ d ih =>
    intro k
    have hlen : (concatenateWords X a (a + (d + 1))).length =
        (concatenateWords X a (a + d)).length + (X (a + d)).length := by
      rw [show a + (d + 1) = (a + d) + 1 by omega,
        ← concat_split X (by omega : a ≤ a + d) (Nat.le_succ _), concat_single, List.length_append]
    by_cases hk : k.val < (concatenateWords X a (a + d)).length
    · obtain ⟨⟨⟨t, hat, htb⟩, j⟩, hj⟩ := ih (by omega) ⟨k.val, hk⟩
      refine ⟨⟨⟨t, hat, by omega⟩, j⟩, Fin.ext ?_⟩
      have hj' := congrArg Fin.val hj
      exact hj'
    · refine ⟨⟨⟨a + d, by omega, by omega⟩,
          ⟨k.val - (concatenateWords X a (a + d)).length, ?_⟩⟩, Fin.ext ?_⟩
      · change _ < (X (a + d)).length
        have := k.isLt
        omega
      · change (concatenateWords X a (a + d)).length +
          (k.val - (concatenateWords X a (a + d)).length) = k.val
        omega

private def concatCofan (X : ℕ → List C) {a b : ℕ} (hab : a ≤ b) :
    IsColimit (Cofan.mk (word W (concatenateWords X a b))
      (fun t : {t // a ≤ t ∧ t < b} => concatLeg W X t.property.1 t.property.2)) := by
  let e := Equiv.ofBijective (fun p : Σ t : {t // a ≤ t ∧ t < b}, Fin (X t).length =>
      concatIndex X p.1.property.1 p.1.property.2 p.2)
    ⟨concatIndex_injective X, concatIndex_surjective X hab⟩
  have hget (p : Σ t : {t // a ≤ t ∧ t < b}, Fin (X t).length) :
      (X p.1).get p.2 = (concatenateWords X a b).get (e p) :=
    concatIndex_get X p.1.property.1 p.1.property.2 p.2
  let legAt (s : Cofan (fun t : {t // a ≤ t ∧ t < b} => word W (X t)))
      (k : Fin (concatenateWords X a b).length)
      (p : Σ t : {t // a ≤ t ∧ t < b}, Fin (X t).length) (hp : e p = k) :
      (concatenateWords X a b).get k ⟶ (evaluate W).obj s.pt :=
    eqToHom ((hget p).trans (congrArg (concatenateWords X a b).get hp)).symm ≫
      atom W (X p.1) p.2 ≫ (s.inj p.1).hom
  let legs (s : Cofan (fun t : {t // a ≤ t ∧ t < b} => word W (X t)))
      (k : Fin (concatenateWords X a b).length) :=
    legAt s k (e.symm k) (e.apply_symm_apply k)
  have hlegs (s : Cofan (fun t : {t // a ≤ t ∧ t < b} => word W (X t)))
      (p : Σ t : {t // a ≤ t ∧ t < b}, Fin (X t).length) :
      legs s (e p) = eqToHom (hget p).symm ≫ atom W (X p.1) p.2 ≫ (s.inj p.1).hom := by
    have he (q) (hq : e q = e p) :
        legAt s (e p) q hq = eqToHom (hget p).symm ≫ atom W (X p.1) p.2 ≫ (s.inj p.1).hom := by
      obtain rfl := e.injective hq
      rfl
    exact he _ (e.apply_symm_apply _)
  refine Cofan.IsColimit.mk _
    (fun s => InducedCategory.homMk (FamilyCoproduct.desc (wordCoproduct W _) (legs s))) ?_ ?_
  · intro s t
    apply atom_ext W
    intro k
    change atom W (X t) k ≫ (concatLeg W X t.property.1 t.property.2).hom ≫
        FamilyCoproduct.desc (wordCoproduct W _) (legs s) = atom W (X t) k ≫ (s.inj t).hom
    rw [← Category.assoc, atom_concatLeg, Category.assoc, FamilyCoproduct.ι_desc]
    change eqToHom (hget ⟨t, k⟩) ≫ legs s (e ⟨t, k⟩) = _
    rw [hlegs]
    simp
  · intro s m hm
    apply atom_ext W
    intro k
    obtain ⟨p, rfl⟩ := e.surjective k
    change atom W (concatenateWords X a b) (e p) ≫ m.hom =
      atom W (concatenateWords X a b) (e p) ≫ FamilyCoproduct.desc (wordCoproduct W _) (legs s)
    rw [FamilyCoproduct.ι_desc, hlegs]
    have h := congrArg InducedCategory.Hom.hom (hm p.1)
    change (concatLeg W X p.1.property.1 p.1.property.2).hom ≫ m.hom = (s.inj p.1).hom at h
    rw [← h, ← Category.assoc (atom W _ _) (concatLeg W X _ _).hom, atom_concatLeg, Category.assoc]
    change _ = eqToHom (hget p).symm ≫ eqToHom (hget p) ≫
      atom W (concatenateWords X a b) (e p) ≫ m.hom
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-- This morphism sends each input letter to its indexed copy starting at the
given position in the output word. -/
private def HasOffset {a b : CoproductWords W} (f : a ⟶ b) (offset : ℕ) : Prop :=
  ∀ k : Fin (show List C from a).length,
    ∃ j : Fin (show List C from b).length, j.val = offset + k.val ∧
      ∃ h : (show List C from a).get k = (show List C from b).get j,
        atom W a k ≫ f.hom = eqToHom h ≫ atom W b j

private theorem HasOffset.eq {a b : CoproductWords W} {f g : a ⟶ b} {offset : ℕ}
    (hf : HasOffset W f offset) (hg : HasOffset W g offset) : f = g := by
  apply atom_ext W
  intro k
  obtain ⟨i, hi, wi, hfi⟩ := hf k
  obtain ⟨j, hj, wj, hgj⟩ := hg k
  obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
  exact hfi.trans hgj.symm

private theorem HasOffset.comp {a b c : CoproductWords W} {f : a ⟶ b} {g : b ⟶ c}
    {i j : ℕ} (hf : HasOffset W f i) (hg : HasOffset W g j) : HasOffset W (f ≫ g) (j + i) := by
  intro k
  obtain ⟨l, hl, hkl, hfl⟩ := hf k
  obtain ⟨m, hm, hlm, hgm⟩ := hg l
  refine ⟨m, by omega, hkl.trans hlm, ?_⟩
  change atom W a k ≫ f.hom ≫ g.hom = _
  rw [← Category.assoc, hfl, Category.assoc, hgm, eqToHom_trans_assoc]

private theorem offset_eqToHom {a b : CoproductWords W} (h : a = b) :
    HasOffset W (eqToHom h) 0 := by
  subst b
  intro k
  exact ⟨k, (Nat.zero_add _).symm, rfl, by rw [eqToHom_refl]; simp⟩

private theorem offset_concatLeg (X : ℕ → List C) {a b t : ℕ} (ha : a ≤ t) (hb : t < b) :
    HasOffset W (concatLeg W X ha hb) (concatenateWords X a t).length :=
  fun k => ⟨concatIndex X ha hb k, rfl, concatIndex_get X ha hb k, atom_concatLeg W X ha hb k⟩

end Concatenation


section Intervals

open SConstructionSpec
open RelativeCofibrationSpec (summands SplitFlagData)
open FlagAdditivitySpec (successiveInterval successiveQuotients)

private theorem wordAt_valid {n : ℕ} (X : Fin n → CoproductWords W) (t : Fin n) :
    wordAt X t.val = X t := dite_eq_left t.isLt

private abbrev intervalWord {n : ℕ} (X : Fin n → CoproductWords W) (p : Ar n) :
    CoproductWords W :=
  word W (concatenateWords (wordAt X) p.val.1.val p.val.2.val)

private def intervalIndex {n : ℕ} (p : Ar n) :
    summands p ≃ {t : ℕ // p.val.1.val ≤ t ∧ t < p.val.2.val} where
  toFun t := ⟨t.val.val, t.property⟩
  invFun t := ⟨⟨t.val, by have ht := t.property.2; have hb := p.val.2.isLt; omega⟩, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def intervalLeg {n : ℕ} (X : Fin n → CoproductWords W) (p : Ar n) (t : summands p) :
    X t.val ⟶ intervalWord W X p :=
  eqToHom (wordAt_valid W X t.val).symm ≫ concatLeg W (wordAt X) t.property.1 t.property.2

private def reindexCofan {D : Type u} [Category.{u} D] {I J : Type} {X : I → D} {Y : J → D}
    {P : D} {ι : ∀ j, Y j ⟶ P} (h : IsColimit (Cofan.mk P ι))
    (e : I ≃ J) (he : ∀ i, X i = Y (e i)) :
    IsColimit (Cofan.mk P (fun i => eqToHom (he i) ≫ ι (e i))) := by
  let a : ((Discrete.equivalence e).functor ⋙ Discrete.functor Y) ≅
      Discrete.functor X := Discrete.natIso (fun i => eqToIso (he i.as).symm)
  apply (IsColimit.equivOfNatIsoOfIso a _ _ ?_).toFun
    (h.whiskerEquivalence (Discrete.equivalence e))
  refine Cocone.ext (Iso.refl _) ?_
  rintro ⟨i⟩
  change (eqToHom (he i) ≫ ι (e i)) ≫ 𝟙 P = eqToHom (he i) ≫ ι (e i)
  exact Category.comp_id _

private def intervalCofan {n : ℕ} (X : Fin n → CoproductWords W) (p : Ar n) :
    IsColimit (Cofan.mk (intervalWord W X p) (intervalLeg W X p)) :=
  reindexCofan (concatCofan W (wordAt X) p.property) (intervalIndex p)
    (fun t => (wordAt_valid W X t.val).symm)

private theorem interval_ext {n : ℕ} {X : Fin n → CoproductWords W} {p : Ar n}
    {T : CoproductWords W} {f g : intervalWord W X p ⟶ T}
    (h : ∀ t, intervalLeg W X p t ≫ f = intervalLeg W X p t ≫ g) : f = g :=
  (intervalCofan W X p).hom_ext (fun ⟨t⟩ => h t)

private def zeroMap (A B : CoproductWords W) : A ⟶ B :=
  (waldhausen W).zeroIsZero.from_ A ≫ (waldhausen W).zeroIsZero.to_ B

@[simp, reassoc] private theorem zeroMap_comp {A B T : CoproductWords W} (f : B ⟶ T) :
    zeroMap W A B ≫ f = zeroMap W A T := by
  rw [zeroMap, Category.assoc, (waldhausen W).zeroIsZero.eq_of_src
    ((waldhausen W).zeroIsZero.to_ B ≫ f) ((waldhausen W).zeroIsZero.to_ T)]
  rfl

@[simp, reassoc] private theorem comp_zeroMap {A B T : CoproductWords W} (f : A ⟶ B) :
    f ≫ zeroMap W B T = zeroMap W A T := by
  rw [zeroMap, ← Category.assoc, (waldhausen W).zeroIsZero.eq_of_tgt
    (f ≫ (waldhausen W).zeroIsZero.from_ B) ((waldhausen W).zeroIsZero.from_ A)]
  rfl

private abbrev keptIndex {n : ℕ} {p q : Ar n} (f : p ⟶ q) (t : summands p)
    (h : q.val.1.val ≤ t.val.val) : summands q :=
  ⟨t.val, h, lt_of_lt_of_le t.property.2 (leOfHom f).2⟩

private def intervalArrow {n : ℕ} (X : Fin n → CoproductWords W) {p q : Ar n} (f : p ⟶ q) :
    intervalWord W X p ⟶ intervalWord W X q := by
  classical
  exact Cofan.IsColimit.desc (intervalCofan W X p) (fun t =>
    if h : q.val.1.val ≤ t.val.val then intervalLeg W X q (keptIndex f t h)
    else zeroMap W (X t.val) (intervalWord W X q))

@[reassoc] private theorem intervalArrow_retains {n : ℕ} (X : Fin n → CoproductWords W)
    {p q : Ar n} (f : p ⟶ q) (t : summands p) (h : q.val.1.val ≤ t.val.val) :
    intervalLeg W X p t ≫ intervalArrow W X f = intervalLeg W X q (keptIndex f t h) := by
  unfold intervalArrow
  exact (Cofan.IsColimit.fac (intervalCofan W X p) _ t).trans (dite_eq_left h)

@[reassoc] private theorem intervalArrow_kills {n : ℕ} (X : Fin n → CoproductWords W)
    {p q : Ar n} (f : p ⟶ q) (t : summands p) (h : t.val.val < q.val.1.val) :
    intervalLeg W X p t ≫ intervalArrow W X f = zeroMap W (X t.val) (intervalWord W X q) := by
  unfold intervalArrow
  exact (Cofan.IsColimit.fac (intervalCofan W X p) _ t).trans (dite_eq_right (Nat.not_le_of_lt h))

private def intervalDiagram {n : ℕ} (X : Fin n → CoproductWords W) :
    Ar n ⥤ CoproductWords W where
  obj := intervalWord W X
  map := intervalArrow W X
  map_id p := interval_ext W (fun t => by
    rw [intervalArrow_retains W X (𝟙 p) t t.property.1, Category.comp_id])
  map_comp {p q r} f g := interval_ext W (fun t => by
    by_cases hr : r.val.1.val ≤ t.val.val
    · have hq : q.val.1.val ≤ t.val.val := Nat.le_trans (show q.val.1.val ≤ r.val.1.val from (leOfHom g).1) hr
      rw [intervalArrow_retains W X (f ≫ g) t hr, intervalArrow_retains_assoc W X f t hq,
        intervalArrow_retains W X g (keptIndex f t hq) hr]
    · rw [intervalArrow_kills W X (f ≫ g) t (Nat.lt_of_not_ge hr)]
      by_cases hq : q.val.1.val ≤ t.val.val
      · rw [intervalArrow_retains_assoc W X f t hq,
          intervalArrow_kills W X g (keptIndex f t hq) (Nat.lt_of_not_ge hr)]
      · rw [intervalArrow_kills_assoc W X f t (Nat.lt_of_not_ge hq), zeroMap_comp])

private def intervalMap {n : ℕ} {X Y : Fin n → CoproductWords W} (f : X ⟶ Y) (p : Ar n) :
    intervalWord W X p ⟶ intervalWord W Y p :=
  Cofan.IsColimit.desc (intervalCofan W X p) (fun t => f t.val ≫ intervalLeg W Y p t)

@[reassoc] private theorem intervalMap_leg {n : ℕ} {X Y : Fin n → CoproductWords W}
    (f : X ⟶ Y) (p : Ar n) (t : summands p) :
    intervalLeg W X p t ≫ intervalMap W f p = f t.val ≫ intervalLeg W Y p t :=
  Cofan.IsColimit.fac (intervalCofan W X p) _ t

private def intervalNatTrans {n : ℕ} {X Y : Fin n → CoproductWords W} (f : X ⟶ Y) :
    intervalDiagram W X ⟶ intervalDiagram W Y where
  app := intervalMap W f
  naturality p q g := interval_ext W (fun t => by
    change intervalLeg W X p t ≫ intervalArrow W X g ≫ intervalMap W f q =
      intervalLeg W X p t ≫ intervalMap W f p ≫ intervalArrow W Y g
    rw [intervalMap_leg_assoc]
    by_cases h : q.val.1.val ≤ t.val.val
    · rw [intervalArrow_retains_assoc W X g t h, intervalMap_leg, intervalArrow_retains W Y g t h]
    · have ht := Nat.lt_of_not_ge h
      rw [intervalArrow_kills_assoc W X g t ht, intervalArrow_kills W Y g t ht,
        zeroMap_comp, comp_zeroMap])

private def intervalFunctors (n : ℕ) : (Fin n → CoproductWords W) ⥤ (Ar n ⥤ CoproductWords W) where
  obj := intervalDiagram W
  map := intervalNatTrans W
  map_id X := by
    apply NatTrans.ext
    funext p
    apply interval_ext W
    intro t
    change intervalLeg W X p t ≫ intervalMap W (𝟙 X) p = intervalLeg W X p t ≫ 𝟙 _
    rw [Category.comp_id]
    rw [intervalMap_leg, Pi.id_apply, Category.id_comp]
  map_comp f g := by
    apply NatTrans.ext
    funext p
    apply interval_ext W
    intro t
    change intervalLeg W _ p t ≫ intervalMap W (f ≫ g) p =
      intervalLeg W _ p t ≫ intervalMap W f p ≫ intervalMap W g p
    rw [intervalMap_leg, intervalMap_leg_assoc, intervalMap_leg, Pi.comp_apply,
      Category.assoc]


private def intervalIso {n : ℕ}
    {F : (Fin n → CoproductWords W) ⥤ S (waldhausen W) n}
    (d : SplitFlagData (waldhausen W) n F) (X : Fin n → CoproductWords W) (p : Ar n) :
    intervalWord W X p ≅ (F.obj X).obj.obj p :=
  (intervalCofan W X p).coconePointUniqueUpToIso (d.isColimit X p)

@[reassoc] private theorem intervalIso_leg {n : ℕ}
    {F : (Fin n → CoproductWords W) ⥤ S (waldhausen W) n}
    (d : SplitFlagData (waldhausen W) n F) (X : Fin n → CoproductWords W)
    (p : Ar n) (t : summands p) :
    intervalLeg W X p t ≫ (intervalIso W d X p).hom = d.ι X p t :=
  (intervalCofan W X p).comp_coconePointUniqueUpToIso_hom (d.isColimit X p) ⟨t⟩

set_option backward.isDefEq.respectTransparency false in
private def intervalDiagramIso {n : ℕ}
    {F : (Fin n → CoproductWords W) ⥤ S (waldhausen W) n}
    (d : SplitFlagData (waldhausen W) n F) (X : Fin n → CoproductWords W) :
    intervalDiagram W X ≅ (F.obj X).obj :=
  NatIso.ofComponents (intervalIso W d X) (fun {p q} g => by
    apply interval_ext W
    intro t
    change intervalLeg W X p t ≫ intervalArrow W X g ≫ (intervalIso W d X q).hom =
      intervalLeg W X p t ≫ (intervalIso W d X p).hom ≫ (F.obj X).obj.map g
    rw [intervalIso_leg_assoc]
    by_cases h : q.val.1.val ≤ t.val.val
    · rw [intervalArrow_retains_assoc W X g t h, intervalIso_leg]
      exact (d.retains X g t h).symm
    · have ht := Nat.lt_of_not_ge h
      rw [intervalArrow_kills_assoc W X g t ht, zeroMap_comp]
      exact (d.kills X g t ht).symm)

open private cofibration_of_arrow_iso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

private theorem interval_isSObject {n : ℕ} (X : Fin n → CoproductWords W) :
    IsSObject (waldhausen W) (intervalDiagram W X) := by
  let V := waldhausen W
  let F := splitFlag V n
  let e := intervalDiagramIso W (splitFlag_data V n) X
  refine ⟨fun i => concat_diag (wordAt X) i.val, ?_, ?_⟩
  · intro i j k h l
    exact cofibration_of_arrow_iso (V := V) (e.symm.app _) (e.symm.app _)
      (e.inv.naturality _) ((F.obj X).property.2.1 i j k h l)
  · intro i j k h l
    exact ((F.obj X).property.2.2 i j k h l).of_iso (e.symm.app _) (e.symm.app _)
      (e.symm.app _) (e.symm.app _)
      (e.inv.naturality _) (e.inv.naturality _) (e.inv.naturality _) (e.inv.naturality _)

private def split (n : ℕ) : (Fin n → CoproductWords W) ⥤ S (waldhausen W) n where
  obj X := ⟨(intervalFunctors W n).obj X, interval_isSObject W X⟩
  map f := ⟨(intervalFunctors W n).map f⟩
  map_id X := ObjectProperty.hom_ext _ ((intervalFunctors W n).map_id X)
  map_comp f g := ObjectProperty.hom_ext _ ((intervalFunctors W n).map_comp f g)

private def splitData (n : ℕ) : SplitFlagData (waldhausen W) n (split W n) where
  ι := intervalLeg W
  isColimit := intervalCofan W
  naturality := intervalMap_leg W
  retains := intervalArrow_retains W
  kills := intervalArrow_kills W

set_option backward.isDefEq.respectTransparency false in
private def splitIso {n : ℕ}
    {F : (Fin n → CoproductWords W) ⥤ S (waldhausen W) n}
    (d : SplitFlagData (waldhausen W) n F) : split W n ≅ F :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (intervalDiagramIso W d X))
    (fun {X Y} f => by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext p
      apply interval_ext W
      intro t
      change intervalLeg W X p t ≫ intervalMap W f p ≫ (intervalIso W d Y p).hom =
        intervalLeg W X p t ≫ (intervalIso W d X p).hom ≫ (F.map f).hom.app p
      rw [intervalMap_leg_assoc, intervalIso_leg, intervalIso_leg_assoc]
      exact (d.naturality f p t).symm)

private theorem split_zero (n : ℕ) :
    (split W n).obj (fun _ => (waldhausen W).zero) = zeroFlag (waldhausen W) n := by
  apply ObjectProperty.FullSubcategory.ext
  have he (t : ℕ) : wordAt (fun _ : Fin n => (waldhausen W).zero) t = ([] : List C) := by
    unfold wordAt
    split <;> rfl
  have ho (p : Ar n) : intervalWord W (fun _ => (waldhausen W).zero) p = (waldhausen W).zero := by
    change concatenateWords _ _ _ = []
    rw [funext he, concat_empty]
  refine CategoryTheory.Functor.ext ho (fun p q f => ?_)
  apply ((waldhausen W).zeroIsZero.of_iso (eqToIso (ho p))).eq_of_src

private theorem split_strictlyExact {n : ℕ}
    (U : WaldhausenStructure (Fin n → CoproductWords W))
    (Q : WaldhausenStructure (S (waldhausen W) n))
    (hU : RelativeCofibrationSpec.pointwiseFamily (waldhausen W) n U)
    (hQ : RelativeCofibrationSpec.IsRelativeStructure (waldhausen W) n Q) :
    StrictlyExact U Q (split W n) :=
  ⟨exact_of_naturalIso (splitIso W (splitFlag_data (waldhausen W) n)).symm
    (splitFlag_isExact U Q hU hQ), by rw [hU.1, hQ.1, split_zero]⟩


private theorem offset_intervalLeg {n : ℕ} (X : Fin n → CoproductWords W)
    (p : Ar n) (t : summands p) :
    HasOffset W (intervalLeg W X p t)
      (concatenateWords (wordAt X) p.val.1.val t.val.val).length := by
  unfold intervalLeg
  simpa only [Nat.add_zero] using (offset_eqToHom W (wordAt_valid W X t.val).symm).comp W
    (offset_concatLeg W (wordAt X) t.property.1 t.property.2)

private abbrev edgeIndex {n : ℕ} (i : Fin n) : summands (successiveInterval i) :=
  ⟨i, Nat.le_refl _, Nat.lt_succ_self _⟩

private theorem edgeIndex_unique {n : ℕ} (i : Fin n) (t : summands (successiveInterval i)) :
    t = edgeIndex i := by
  have h := t.property
  change i.val ≤ t.val.val ∧ t.val.val < i.val + 1 at h
  apply Subtype.ext
  apply Fin.ext
  change t.val.val = i.val
  omega

private theorem intervalWord_edge {n : ℕ} (X : Fin n → CoproductWords W) (i : Fin n) :
    intervalWord W X (successiveInterval i) = X i :=
  (concat_single (wordAt X) i.val).trans (wordAt_valid W X i)

private theorem intervalLeg_edge {n : ℕ} (X : Fin n → CoproductWords W) (i : Fin n) :
    intervalLeg W X (successiveInterval i) (edgeIndex i) =
      eqToHom (intervalWord_edge W X i).symm := by
  apply HasOffset.eq W ?_ (offset_eqToHom W _)
  have h := offset_intervalLeg W X (successiveInterval i) (edgeIndex i)
  change HasOffset W _ (concatenateWords (wordAt X) i.val i.val).length at h
  simpa using h

private theorem splitSection (n : ℕ) :
    split W n ⋙ successiveQuotients (waldhausen W) n = 𝟭 _ := by
  apply Functor.pi_ext
  intro i
  refine CategoryTheory.Functor.ext (fun X => intervalWord_edge W X i) (fun X Y f => ?_)
  change intervalMap W f (successiveInterval i) =
    eqToHom (intervalWord_edge W X i) ≫ f i ≫ eqToHom (intervalWord_edge W Y i).symm
  apply interval_ext W
  intro t
  obtain rfl := edgeIndex_unique i t
  rw [intervalMap_leg, intervalLeg_edge, intervalLeg_edge,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private def blocks {m n : SimplexCategory} (α : m ⟶ n) :
    (Fin n.len → CoproductWords W) ⥤ (Fin m.len → CoproductWords W) :=
  blockEvaluations (waldhausen W) α (split W n.len)

private def blocksIso {m n : SimplexCategory} (α : m ⟶ n)
    {F : (Fin n.len → CoproductWords W) ⥤ S (waldhausen W) n.len}
    (d : SplitFlagData (waldhausen W) n.len F) :
    blocks W α ≅ blockEvaluations (waldhausen W) α F :=
  NatIso.pi' (fun i => Functor.isoWhiskerRight (splitIso W d)
    (RelativeCofibrationSpec.eval (waldhausen W) (arMap α (successiveInterval i))))

open private family_pushout from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

private theorem blocks_strictlyExact {m n : SimplexCategory} (α : m ⟶ n)
    (U : WaldhausenStructure (Fin n.len → CoproductWords W))
    (U' : WaldhausenStructure (Fin m.len → CoproductWords W))
    (hU : RelativeCofibrationSpec.pointwiseFamily (waldhausen W) n.len U)
    (hU' : RelativeCofibrationSpec.pointwiseFamily (waldhausen W) m.len U') :
    StrictlyExact U U' (blocks W α) := by
  let V := waldhausen W
  let Q := sWaldhausen V n.len
  have hQ : RelativeCofibrationSpec.IsRelativeStructure V n.len Q := ⟨rfl, rfl, rfl⟩
  have he (i : Fin m.len) : Exact U V (split W n.len ⋙
      RelativeCofibrationSpec.eval V (arMap α (successiveInterval i))) :=
    SConstructionSpec.exactComposite (split_strictlyExact W U Q hU hQ).1 (evalS_exact V n.len Q hQ _)
  have hz : (blocks W α).obj U.zero = U'.zero := by
    rw [hU.1, hU'.1]
    funext i
    change ((((split W n.len).obj (fun _ => V.zero)).obj).obj (arMap α (successiveInterval i))) = V.zero
    rw [split_zero]
    rfl
  refine ⟨⟨hz.symm ▸ U'.zeroIsZero, ?_, ?_, ?_⟩, hz⟩
  · intro X Y f hf
    exact (hU'.2.1 _ _ _).mpr (fun i => (he i).2.1 f hf)
  · intro X Y f hf
    exact (hU'.2.2 _ _ _).mpr (fun i => (he i).2.2.1 f hf)
  · intro A B X P i f j k hi hp
    exact family_pushout (fun t => (he t).2.2.2 hi hp)


omit [Category.{u} C] in
private theorem concat_congr {X Y : ℕ → List C} {a b : ℕ}
    (h : ∀ t, a ≤ t → t < b → X t = Y t) :
    concatenateWords X a b = concatenateWords Y a b := by
  unfold concatenateWords
  have hmem : ∀ t ∈ List.range' a (b - a), X t = Y t := by
    intro t ht
    obtain ⟨k, hk, hk'⟩ := List.mem_range'.mp ht
    simp only [Nat.one_mul] at hk'
    exact h t (by omega) (by omega)
  exact List.flatMap_congr hmem

private def vertices {m n : SimplexCategory} (α : m ⟶ n) : ℕ →o ℕ where
  toFun t := (α.toOrderHom ⟨min t m.len, by omega⟩).val
  monotone' _ _ h := α.toOrderHom.monotone (show min _ _ ≤ min _ _ from min_le_min h le_rfl)

private theorem vertices_apply {m n : SimplexCategory} (α : m ⟶ n) (i : Fin (m.len + 1)) :
    vertices α i.val = (α.toOrderHom i).val := by
  have he : (⟨min i.val m.len, by omega⟩ : Fin (m.len + 1)) = i :=
    Fin.ext (Nat.min_eq_left (by omega))
  exact congrArg (fun t => (α.toOrderHom t).val) he

private theorem blocks_wordAt {m n : SimplexCategory} (α : m ⟶ n)
    (X : Fin n.len → CoproductWords W) {t : ℕ} (ht : t < m.len) :
    wordAt ((blocks W α).obj X) t =
      concatenateWords (wordAt X) (vertices α t) (vertices α (t + 1)) := by
  let i : Fin m.len := ⟨t, ht⟩
  rw [show t = i.val from rfl, wordAt_valid W _ i]
  have h0 := vertices_apply α i.castSucc
  have h1 := vertices_apply α i.succ
  change vertices α i.val = _ at h0
  change vertices α (i.val + 1) = _ at h1
  rw [h0, h1]
  rfl

private theorem blocks_concat {m n : SimplexCategory} (α : m ⟶ n)
    (X : Fin n.len → CoproductWords W) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m.len) :
    concatenateWords (wordAt ((blocks W α).obj X)) a b =
      concatenateWords (wordAt X) (vertices α a) (vertices α b) := by
  exact (concat_congr (fun t _ ht => blocks_wordAt W α X (lt_of_lt_of_le ht hb))).trans
    (concat_reblock (wordAt X) (vertices α) hab)

private theorem blocks_intervalWord {m n : SimplexCategory} (α : m ⟶ n)
    (X : Fin n.len → CoproductWords W) (p : Ar m.len) :
    intervalWord W ((blocks W α).obj X) p = intervalWord W X (arMap α p) := by
  change concatenateWords _ p.val.1.val p.val.2.val =
    concatenateWords _ (α.toOrderHom p.val.1).val (α.toOrderHom p.val.2).val
  rw [blocks_concat W α X p.property (by have := p.val.2.isLt; omega), vertices_apply, vertices_apply]

private abbrev innerInterval {m n : SimplexCategory} (α : m ⟶ n) (i : Fin m.len) : Ar n.len :=
  arMap α (successiveInterval i)

private abbrev mergedIndex {m n : SimplexCategory} (α : m ⟶ n) {p : Ar m.len}
    (i : summands p) (t : summands (innerInterval α i.val)) : summands (arMap α p) :=
  ⟨t.val,
    Nat.le_trans (show (α.toOrderHom p.val.1).val ≤ (α.toOrderHom i.val.castSucc).val from
      α.toOrderHom.monotone (show p.val.1 ≤ i.val.castSucc from i.property.1)) t.property.1,
    Nat.lt_of_lt_of_le t.property.2 (show (α.toOrderHom i.val.succ).val ≤
      (α.toOrderHom p.val.2).val from
      α.toOrderHom.monotone (show i.val.succ ≤ p.val.2 from i.property.2))⟩

private theorem regroupLeg {m n : SimplexCategory} (α : m ⟶ n)
    (X : Fin n.len → CoproductWords W) (p : Ar m.len) (i : summands p)
    (t : summands (innerInterval α i.val)) :
    intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫
        eqToHom (blocks_intervalWord W α X p) =
      intervalLeg W X (arMap α p) (mergedIndex α i t) := by
  have hInner := offset_intervalLeg W X (innerInterval α i.val) t
  have hOuter := offset_intervalLeg W ((blocks W α).obj X) p i
  have hEq := offset_eqToHom W (blocks_intervalWord W α X p)
  have h := hInner.comp W (hOuter.comp W hEq)
  simp only [Nat.zero_add] at h
  refine HasOffset.eq W h ?_
  have hprefix := blocks_concat W α X i.property.1 (Nat.le_of_lt i.val.isLt)
  have h₀ := vertices_apply α p.val.1
  have h₁ := vertices_apply α i.val.castSucc
  change vertices α i.val.val = _ at h₁
  rw [h₀, h₁] at hprefix
  have hlen := congrArg List.length (concat_split (wordAt X)
    (α.toOrderHom.monotone (show p.val.1 ≤ i.val.castSucc from i.property.1)) t.property.1)
  rw [List.length_append] at hlen
  have hoff := (congrArg (fun L : List C => L.length + _) hprefix).trans hlen
  change HasOffset W _ ((concatenateWords (wordAt ((blocks W α).obj X)) p.val.1.val i.val.val).length +
    (concatenateWords (wordAt X) (α.toOrderHom i.val.castSucc).val t.val.val).length)
  rw [hoff]
  exact offset_intervalLeg W X (arMap α p) (mergedIndex α i t)

private theorem regroupLeg_comp {m n : SimplexCategory} (α : m ⟶ n)
    (X : Fin n.len → CoproductWords W) (p : Ar m.len) (i : summands p)
    (t : summands (innerInterval α i.val)) {Z : CoproductWords W}
    (f : intervalWord W X (arMap α p) ⟶ Z) :
    intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫
        eqToHom (blocks_intervalWord W α X p) ≫ f =
      intervalLeg W X (arMap α p) (mergedIndex α i t) ≫ f := by
  let l := intervalLeg W X (innerInterval α i.val) t
  let r := intervalLeg W ((blocks W α).obj X) p i
  let e := eqToHom (blocks_intervalWord W α X p)
  exact (congrArg (fun k => l ≫ k) (Category.assoc r e f).symm).trans
    ((Category.assoc l (r ≫ e) f).symm.trans (congrArg (fun h => h ≫ f) (regroupLeg W α X p i t)))

private theorem regroup_ext {m n : SimplexCategory} (α : m ⟶ n)
    {X : Fin n.len → CoproductWords W} {p : Ar m.len} {T : CoproductWords W}
    {f g : intervalWord W ((blocks W α).obj X) p ⟶ T}
    (h : ∀ (i : summands p) (t : summands (innerInterval α i.val)),
      intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫ f =
      intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫ g) :
    f = g :=
  interval_ext W (fun i => interval_ext W (fun t => h i t))


set_option backward.isDefEq.respectTransparency false in
private def regroupDiagramIso {m n : SimplexCategory} (α : m ⟶ n)
    (X : Fin n.len → CoproductWords W) :
    intervalDiagram W ((blocks W α).obj X) ≅ (arMap α).toFunctor ⋙ intervalDiagram W X :=
  NatIso.ofComponents (fun p => eqToIso (blocks_intervalWord W α X p)) (fun {p q} g => by
    apply regroup_ext W α
    intro i t
    let g' : arMap α p ⟶ arMap α q := (arMap α).toFunctor.map g
    change intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫
        intervalArrow W ((blocks W α).obj X) g ≫ eqToHom (blocks_intervalWord W α X q) =
      intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫
        eqToHom (blocks_intervalWord W α X p) ≫ intervalArrow W X g'
    rw [regroupLeg_comp W α X p i t (intervalArrow W X g')]
    by_cases hi : q.val.1.val ≤ i.val.val
    · have ht : (arMap α q).val.1.val ≤ t.val.val :=
        Nat.le_trans (show (α.toOrderHom q.val.1).val ≤ (α.toOrderHom i.val.castSucc).val from
          α.toOrderHom.monotone (show q.val.1 ≤ i.val.castSucc from hi)) t.property.1
      rw [intervalArrow_retains_assoc W _ g i hi, intervalArrow_retains W X g' (mergedIndex α i t) ht]
      exact regroupLeg W α X q (keptIndex g i hi) t
    · have hilt := Nat.lt_of_not_ge hi
      have ht : t.val.val < (arMap α q).val.1.val :=
        Nat.lt_of_lt_of_le t.property.2
          (show (α.toOrderHom i.val.succ).val ≤ (α.toOrderHom q.val.1).val from
            α.toOrderHom.monotone (show i.val.succ ≤ q.val.1 from hilt))
      rw [intervalArrow_kills_assoc W _ g i hilt, intervalArrow_kills W X g' (mergedIndex α i t) ht,
        zeroMap_comp]
      exact comp_zeroMap W (intervalLeg W X (innerInterval α i.val) t))

set_option backward.isDefEq.respectTransparency false in
private def regroupSplitIso {m n : SimplexCategory} (α : m ⟶ n) :
    blocks W α ⋙ split W m.len ≅ split W n.len ⋙ restrict (waldhausen W) α :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (regroupDiagramIso W α X))
    (fun {X Y} f => by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext p
      apply regroup_ext W α
      intro i t
      change intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫
          intervalMap W ((blocks W α).map f) p ≫ eqToHom (blocks_intervalWord W α Y p) =
        intervalLeg W X (innerInterval α i.val) t ≫ intervalLeg W ((blocks W α).obj X) p i ≫
          eqToHom (blocks_intervalWord W α X p) ≫ intervalMap W f (arMap α p)
      rw [regroupLeg_comp W α X p i t (intervalMap W f (arMap α p)), intervalMap_leg_assoc]
      change intervalLeg W X (innerInterval α i.val) t ≫ intervalMap W f (innerInterval α i.val) ≫
          intervalLeg W ((blocks W α).obj Y) p i ≫ eqToHom (blocks_intervalWord W α Y p) =
        intervalLeg W X (arMap α p) (mergedIndex α i t) ≫ intervalMap W f (arMap α p)
      rw [intervalMap_leg_assoc, intervalMap_leg, regroupLeg])

private theorem fullSubcategory_eqToHom {E : Type*} [Category* E]
    {P : ObjectProperty E} {A B : P.FullSubcategory} (h : A = B) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  cases h
  rfl

private theorem split_restrict_eq {m n : SimplexCategory} (α : m ⟶ n) :
    blocks W α ⋙ split W m.len = split W n.len ⋙ restrict (waldhausen W) α := by
  have hObj (X : Fin n.len → CoproductWords W) :
      intervalDiagram W ((blocks W α).obj X) = (arMap α).toFunctor ⋙ intervalDiagram W X :=
    CategoryTheory.Functor.ext_of_iso (regroupDiagramIso W α X)
      (blocks_intervalWord W α X) (fun _ => rfl)
  refine CategoryTheory.Functor.ext_of_iso (regroupSplitIso W α)
    (fun X => ObjectProperty.FullSubcategory.ext (hObj X)) ?_
  intro X
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  rw [fullSubcategory_eqToHom, eqToHom_app]
  rfl

private theorem blocks_id (n : SimplexCategory) :
    blocks W (𝟙 n) = 𝟭 _ :=
  splitSection W n.len

private theorem blocks_comp {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n) :
    blocks W (α ≫ β) = blocks W β ⋙ blocks W α := by
  change (split W n.len ⋙ restrict (waldhausen W) β) ⋙
      (restrict (waldhausen W) α ⋙ successiveQuotients (waldhausen W) l.len) =
    (blocks W β ⋙ split W m.len) ⋙
      (restrict (waldhausen W) α ⋙ successiveQuotients (waldhausen W) l.len)
  rw [split_restrict_eq]

end Intervals

end CoproductWords
end Words

open private FamilyCoproduct.ι FamilyCoproduct.colimit from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

theorem strictSplitFlagDiagram : StrictSplitFlagDiagram.{u} := by
  intro C _ W
  let : Category.{u} (List C) := inferInstanceAs (Category.{u} (CoproductWords W))
  refine ⟨(inferInstance : Category.{u} (List C)), CoproductWords.waldhausen W,
    CoproductWords.letters W, CoproductWords.evaluate W, rfl, ?_,
    CoproductWords.letters_strictlyExact W, CoproductWords.evaluate_strictlyExact W,
    ⟨CoproductWords.letters_evaluate W⟩, ⟨CoproductWords.evaluate_letters W⟩,
    @CoproductWords.blocks _ _ W, (fun n => CoproductWords.split W n.len), ?_, ?_, ?_⟩
  · intro L
    exact ⟨FamilyCoproduct.ι (wordCoproduct W L), ⟨FamilyCoproduct.colimit (wordCoproduct W L)⟩⟩
  · exact ⟨@CoproductWords.blocks_strictlyExact _ _ W,
      fun _ => CoproductWords.split_strictlyExact W, CoproductWords.blocks_id W,
      @CoproductWords.blocks_comp _ _ W, fun α _ d => ⟨CoproductWords.blocksIso W α d⟩,
      fun _ _ d => ⟨CoproductWords.splitIso W d⟩,
      fun n => ⟨CoproductWords.splitData W n.len⟩,
      fun n => CoproductWords.splitSection W n.len, @CoproductWords.split_restrict_eq _ _ W⟩
  · intros
    rfl
  · intros
    rfl

end KTheoryFoundations.Waldhausen
