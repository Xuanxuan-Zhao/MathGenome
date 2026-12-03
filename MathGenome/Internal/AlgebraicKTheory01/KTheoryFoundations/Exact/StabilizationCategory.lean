import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationCategory

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v w

noncomputable section

namespace KTheoryFoundations.Stabilization

open Specs.C07 Specs.C07.Slots

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

abbrev Addition := Specs.C07.Addition
abbrev Fractions := Specs.C07.Fractions
abbrev denominator := @Specs.C07.denominator

abbrev pair := @Specs.C07.pair
abbrev single := @Specs.C07.single
abbrev Representative := @Specs.C07.Slots.Rep
abbrev represented := @Specs.C07.Slots.arrow

theorem represented_eq_iff : Contract.ArrowEquality :=
  fun {_} _ _ _ {_ _ _ _ _} => arrow_eq_iff

theorem represented_comp : Contract.Composition :=
  fun {_} _ _ _ {_ _ _ _} f g => arrow_comp f g

theorem identity_representative : Contract.ZeroIdentity :=
  fun {_} _ _ _ {_} _ => rfl

theorem initialZero : InitialZero (E := E) := by
  refine ⟨IsInitial.ofUniqueHom (fun Y => arrow ⟨Y.obj (), fun i => rightUnit _⟩) ?_⟩
  intro Y f
  refine Quotient.inductionOn f (fun rep => ?_)
  apply arrow_eq_iff.mpr
  refine ⟨(rightUnit _).symm ≪≫ rep.leg (), fun i => ?_⟩
  cases i
  apply biprod.hom_ext'
  · simp
  · exact (isZero_zero E).eq_of_src _ _

theorem translationFaithful : TranslationFaithful (E := E) := by
  intro T X e e' h
  apply Iso.ext
  simpa using congrArg (fun k : T ⊞ X ⟶ T ⊞ X => biprod.inr ≫ k ≫ biprod.snd) (congrArg Iso.hom h)

section Anchored

variable {X Y Z : Fractions E}

private lemma combine_injective (f : Rep (denominator.obj X) (denominator.obj Y)) :
    Function.Injective (fun e => arrow (combine f e)) := by
  intro e e' h
  obtain ⟨a, ha⟩ := arrow_eq_iff.mp h
  have haid : a.hom = 𝟙 f.summand := by
    have h₁ : biprod.map a.hom (𝟙 (X.obj false)) = 𝟙 _ := by
      apply (cancel_mono (f.leg ()).hom).mp
      simpa using ha false
    simpa using congrArg (fun k : f.summand ⊞ X.obj false ⟶ _ =>
      biprod.inl ≫ k ≫ biprod.fst) h₁
  apply Iso.ext
  simpa [haid, map_id_id] using (ha true).symm

/-- Fixing a representative of the denominator leaves exactly the isomorphism in the other slot. -/
def overEquiv (f : Rep (denominator.obj X) (denominator.obj Y)) :
    (f.summand ⊞ X.obj true ≅ Y.obj true) ≃
      { g : X ⟶ Y // denominator.map g = arrow f } :=
  Equiv.ofBijective (fun e => ⟨arrow (combine f e), by
    apply arrow_eq_iff.mpr
    refine ⟨Iso.refl _, ?_⟩
    rintro ⟨⟩
    simp only [Iso.refl_hom, map_id_id, Category.id_comp]⟩) (by
    constructor
    · intro e e' h
      exact combine_injective f (congrArg Subtype.val h)
    · intro g
      obtain ⟨r, hr⟩ := Quotient.exists_rep g.val
      have eq : arrow (baseRep r) = arrow f := by
        rw [← g.property, ← hr]
        rfl
      obtain ⟨a, ha⟩ := arrow_eq_iff.mp eq
      refine ⟨biprod.mapIso a.symm (Iso.refl _) ≪≫ r.leg true, Subtype.ext ?_⟩
      rw [← hr]
      apply arrow_eq_iff.mpr
      refine ⟨a.symm, fun i => ?_⟩
      cases i
      · have h := ha ()
        rw [← h, ← Category.assoc, map_comp_map]
        simp only [Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
        change biprod.map (𝟙 f.summand) (𝟙 (X.obj false)) ≫ (f.leg ()).hom = (f.leg ()).hom
        rw [map_id_id, Category.id_comp]
      · rfl)

@[simp] lemma overEquiv_val (f : Rep (denominator.obj X) (denominator.obj Y))
    (e : f.summand ⊞ X.obj true ≅ Y.obj true) :
    (overEquiv f e).val = arrow (combine f e) := rfl

end Anchored

theorem chosenLift : ChosenLift (E := E) := by
  intro X Y f
  revert f
  have eq : ∃ L : E, Y = single L := by
    refine ⟨Y.obj (), ?_⟩
    ext i
    cases i
    rfl
  obtain ⟨L, rfl⟩ := eq
  intro f
  refine { toIsHomLift := ?_, universal_property' := ?_ }
  · apply IsHomLift.of_fac' _ _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · intro Z g ψ hψ
    refine Quotient.inductionOn (motive := fun g => ∀ ψ : X ⟶ Z,
      denominator.IsHomLift (arrow f ≫ g) ψ →
        ∃! χ : transported f ⟶ Z, denominator.IsHomLift g χ ∧
          arrow (liftRep f) ≫ χ = ψ) g ?_ ψ hψ
    intro r ψ hψ
    have hψ' : denominator.map ψ = arrow (compRep f r) :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ denominator X Z (arrow f ≫ arrow r) ψ hψ).symm
    let e := (overEquiv (compRep f r)).symm ⟨ψ, hψ'⟩
    let a := biprod.associator r.summand f.summand (X.obj true)
    have hψeq : arrow (combine (compRep f r) e) = ψ := by
      exact congrArg Subtype.val ((overEquiv (compRep f r)).apply_symm_apply ⟨ψ, hψ'⟩)
    have composition (k : r.summand ⊞ (transported f).obj true ≅ Z.obj true) :
        arrow (liftRep f) ≫ arrow (combine r k) = arrow (combine (compRep f r) (a ≪≫ k)) := by
      rw [arrow_comp]
      apply congrArg arrow
      apply rep_mk_eq
      intro b
      cases b
      · rfl
      · apply Iso.ext
        simp [map_id_id, a]
    refine ⟨arrow (combine r (a.symm ≪≫ e)), ⟨?_, ?_⟩, ?_⟩
    · apply IsHomLift.of_fac' _ (arrow r) _ rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, denominator_arrow]
      apply arrow_eq_iff.mpr
      refine ⟨Iso.refl r.summand, ?_⟩
      rintro ⟨⟩
      simp only [Iso.refl_hom, map_id_id, Category.id_comp]
    · rw [composition]
      simpa only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans] using hψeq
    · rintro k ⟨hk, hkcomp⟩
      have hk' : denominator.map k = arrow r :=
        (@IsHomLift.eq_of_isHomLift _ _ _ _ denominator (transported f) Z (arrow r) k hk).symm
      let d := (overEquiv r).symm ⟨k, hk'⟩
      have hkeq : arrow (combine r d) = k :=
        congrArg Subtype.val ((overEquiv r (X := transported f) (Y := Z)).apply_symm_apply ⟨k, hk'⟩)
      rw [← hkeq, composition, ← hψeq] at hkcomp
      have hde : a ≪≫ d = e := combine_injective _ hkcomp
      have hd : d = a.symm ≪≫ e := by rw [← hde, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      rw [← hkeq, hd]

theorem stronglyCofibered : StronglyCofibered (E := E) := by
  intro X Y f
  refine Quotient.inductionOn f fun r => ?_
  exact ⟨transported r, arrow (liftRep r), chosenLift r⟩

private abbrev baseId (L : E) : Rep (single L) (single L) :=
  isoRep (fun _ => Iso.refl L)

theorem fiberEquivalence : FiberEquivalence (E := E) := by
  intro L
  refine { full := ?_, faithful := ?_, essSurj := ?_ }
  · constructor
    intro P Q f g h
    have hh : arrow (combine (baseId L) (X := pair L P.of) (Y := pair L Q.of) (leftUnit _ ≪≫ f.iso)) =
        arrow (combine (baseId L) (leftUnit _ ≪≫ g.iso)) :=
      by
        have hh' := congrArg (fun k : (fiberFunctor L).obj P ⟶ (fiberFunctor L).obj Q => k.val) h
        change isoArrow _ = isoArrow _ at hh'
        convert hh' using 1 <;> apply congrArg arrow <;> apply rep_mk_eq <;>
          intro b <;> cases b <;> rfl
    have eq := combine_injective _ hh
    apply Core.hom_ext
    have e := congrArg Iso.hom eq
    apply (cancel_epi (leftUnit P.of).hom).mp
    exact e
  · constructor
    intro P Q h
    have hh : denominator.map h.val = arrow (baseId L) :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ denominator (pair L P.of) (pair L Q.of)
        (𝟙 (single L)) h.val h.prop).symm
    let e := (overEquiv (baseId L) (X := pair L P.of) (Y := pair L Q.of)).symm ⟨h.val, hh⟩
    refine ⟨⟨(leftUnit _).symm ≪≫ e⟩, Subtype.ext ?_⟩
    have he : arrow (combine (baseId L) e) = h.val :=
      congrArg Subtype.val ((overEquiv _).apply_symm_apply ⟨h.val, hh⟩)
    rw [← he]
    apply congrArg arrow
    apply rep_mk_eq
    intro b
    cases b
    · rfl
    · simp [← Iso.trans_assoc]
  · constructor
    intro X
    refine ⟨⟨X.val.obj true⟩, ⟨eqToIso (Subtype.ext ?_)⟩⟩
    ext b
    cases b
    · exact (congrArg (fun (Y : Addition E) => Y.obj ()) X.property).symm
    · rfl

def fiber (L : E) : Core E ≌ denominator.Fiber (single L) :=
  letI := fiberEquivalence L
  (fiberFunctor L).asEquivalence


private lemma braid_as_desc (A B : E) :
    (biprod.braiding A B).hom = biprod.desc biprod.inr biprod.inl := by
  rw [← biprod.braiding'_eq_braiding]
  rfl

local macro "sum_diagram" : tactic =>
  `(tactic|
    (repeat' apply biprod.hom_ext'
     all_goals try exact (isZero_zero _).eq_of_src _ _
     all_goals try simp [-biprod.associator_hom, -biprod.associator_inv, -biprod.braiding_hom,
       assoc_as_desc, assoc_inv_as_desc, braid_as_desc, middleIso, middleHom,
       Iso.trans_hom, biprod.mapIso_hom, Core.isoMk_hom_iso, Core.isoMk_inv_iso,
       Iso.refl_hom, Category.id_comp, Category.comp_id, map_id_id,
       biprod.inl_fst, biprod.inr_snd, biprod.inl_fst_assoc, biprod.inr_snd_assoc,
       Category.assoc]
     all_goals rfl))


section DirectSum

open MonoidalCategory

variable {ι : Type w}

@[simp] theorem sumMap_isoArrow {X X' Y Y' : Slots E ι}
    (e : ∀ i, X.obj i ≅ X'.obj i) (d : ∀ i, Y.obj i ≅ Y'.obj i) :
    sumMap (isoArrow e) (isoArrow d) = isoArrow (fun i => biprod.mapIso (e i) (d i)) := by
  apply arrow_eq_iff.mpr
  refine ⟨leftUnit 0, fun i => ?_⟩
  dsimp [middleIso]
  sum_diagram

private lemma sumMap_comp {X X' X'' Y Y' Y'' : Slots E ι}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    sumMap f g ≫ sumMap f' g' = sumMap (f ≫ f') (g ≫ g') := by
  refine Quotient.inductionOn₂ f g (fun a b => ?_)
  refine Quotient.inductionOn₂ f' g' (fun c d => ?_)
  apply arrow_eq_iff.mpr
  refine ⟨middleIso _ _ _ _, fun i => ?_⟩
  dsimp [middleIso]
  sum_diagram

private lemma sum_assoc_natural {X X' Y Y' Z Z' : Slots E ι}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    sumMap (sumMap f g) h ≫ isoArrow (fun i => biprod.associator (X'.obj i) (Y'.obj i) (Z'.obj i)) =
      isoArrow (fun i => biprod.associator (X.obj i) (Y.obj i) (Z.obj i)) ≫ sumMap f (sumMap g h) := by
  refine Quotient.inductionOn₃ f g h (fun a b c => ?_)
  change arrow (sumRep (sumRep a b) c) ≫ isoArrow _ =
    isoArrow _ ≫ arrow (sumRep a (sumRep b c))
  rw [post_iso, pre_iso]
  apply arrow_eq_iff.mpr
  refine ⟨biprod.associator _ _ _, fun i => ?_⟩
  dsimp [middleIso]
  sum_diagram

private lemma sum_left_natural {X Y : Slots E ι} (f : X ⟶ Y) :
    sumMap (𝟙 (zeroSlots : Slots E ι)) f ≫ isoArrow (fun i => leftUnit (Y.obj i)) =
      isoArrow (fun i => leftUnit (X.obj i)) ≫ f := by
  refine Quotient.inductionOn f fun a => ?_
  apply arrow_eq_iff.mpr
  refine ⟨leftUnit _ ≪≫ leftUnit _ ≪≫ (rightUnit _).symm, fun i => ?_⟩
  dsimp [middleIso]
  sum_diagram

private lemma sum_right_natural {X Y : Slots E ι} (f : X ⟶ Y) :
    sumMap f (𝟙 (zeroSlots : Slots E ι)) ≫ isoArrow (fun i => rightUnit (Y.obj i)) =
      isoArrow (fun i => rightUnit (X.obj i)) ≫ f := by
  refine Quotient.inductionOn f fun a => ?_
  apply arrow_eq_iff.mpr
  refine ⟨leftUnit _, fun i => ?_⟩
  dsimp [middleIso]
  sum_diagram

private lemma tensor_ids (X Y : Slots E ι) : sumMap (𝟙 X) (𝟙 Y) = 𝟙 (sumObj X Y) := by
  rw [← isoArrow_id (X := X), ← isoArrow_id (X := Y), sumMap_isoArrow]
  apply congrArg isoArrow
  funext i
  apply Iso.ext
  exact map_id_id _ _

/-- The symmetric tensor product uses the direct sum in each slot. -/
instance sumMonoidal : MonoidalCategory (Slots E ι) where
  toMonoidalCategoryStruct := sumStruct
  tensorHom_def f g := by
    change sumMap f g = sumMap f (𝟙 _) ≫ sumMap (𝟙 _) g
    rw [sumMap_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id := tensor_ids
  tensorHom_comp_tensorHom := sumMap_comp
  whiskerLeft_id := tensor_ids
  id_whiskerRight := tensor_ids
  associator_naturality := sum_assoc_natural
  leftUnitor_naturality := sum_left_natural
  rightUnitor_naturality := sum_right_natural
  pentagon := by
    intro W X Y Z
    dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.whiskerRight,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.tensorUnit, slotIso]
    rw [← isoArrow_id (X := W), ← isoArrow_id (X := Z)]
    simp only [sumMap_isoArrow, isoArrow_comp]
    apply congrArg isoArrow
    funext i
    apply Iso.ext
    sum_diagram
  triangle := by
    intro X Y
    dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.whiskerRight,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.tensorUnit, slotIso]
    rw [← isoArrow_id (X := X), ← isoArrow_id (X := Y)]
    simp only [sumMap_isoArrow, isoArrow_comp]
    apply congrArg isoArrow
    funext i
    apply Iso.ext
    sum_diagram

private lemma sum_braid_natural {X X' Y Y' : Slots E ι} (f : X ⟶ X') (g : Y ⟶ Y') :
    sumMap f g ≫ isoArrow (fun i => biprod.braiding (X'.obj i) (Y'.obj i)) =
      isoArrow (fun i => biprod.braiding (X.obj i) (Y.obj i)) ≫ sumMap g f := by
  refine Quotient.inductionOn₂ f g fun a b => ?_
  change arrow (sumRep a b) ≫ isoArrow _ = isoArrow _ ≫ arrow (sumRep b a)
  rw [post_iso, pre_iso]
  apply arrow_eq_iff.mpr
  refine ⟨biprod.braiding _ _, fun i => ?_⟩
  dsimp [middleIso]
  sum_diagram

instance sumSymmetric : SymmetricCategory (Slots E ι) where
  braiding X Y := slotIso (fun i => biprod.braiding (X.obj i) (Y.obj i))
  braiding_naturality_left f Z := sum_braid_natural f (𝟙 Z)
  braiding_naturality_right X _ _ f := sum_braid_natural (𝟙 X) f
  hexagon_forward := by
    intro X Y Z
    dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.whiskerRight,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategory.toMonoidalCategoryStruct,
      sumMonoidal, sumStruct, slotIso]
    rw [← isoArrow_id (X := Y), ← isoArrow_id (X := Z)]
    simp only [sumMap_isoArrow, isoArrow_comp]
    apply congrArg isoArrow
    funext i
    apply Iso.ext
    sum_diagram
  hexagon_reverse := by
    intro X Y Z
    dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.whiskerRight,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategory.toMonoidalCategoryStruct,
      sumMonoidal, sumStruct, slotIso]
    rw [← isoArrow_id (X := X), ← isoArrow_id (X := Y)]
    simp only [sumMap_isoArrow, isoArrow_comp]
    apply congrArg isoArrow
    funext i
    apply Iso.ext
    sum_diagram
  symmetry X Y := by
    change isoArrow _ ≫ isoArrow _ = 𝟙 (sumObj X Y)
    rw [isoArrow_comp, ← isoArrow_id (X := sumObj X Y)]
    apply congrArg isoArrow
    funext i
    apply Iso.ext
    exact biprod.symmetry _ _

end DirectSum


section Translations

abbrev firstTranslation := @Specs.C07.firstTranslation
abbrev secondTranslation := @Specs.C07.secondTranslation
abbrev diagonalTranslation := @Specs.C07.diagonalTranslation
abbrev commonAddition := @Specs.C07.commonAddition

private lemma slotIso_of_eq {X Y : Fractions E} (h : X = Y) :
    slotIso (fun i => eqToIso (congrArg (fun S : Fractions E => S.obj i) h)) = eqToIso h := by
  subst Y
  apply Iso.ext
  exact isoArrow_id

/-- Verify equality of representative-defined functors one slot at a time. -/
private lemma sameSlots
    {F G : Fractions E ⥤ Fractions E} (objEq : ∀ X, F.obj X = G.obj X)
    (FRep : ∀ {X Y}, Rep X Y → Rep (F.obj X) (F.obj Y))
    (GRep : ∀ {X Y}, Rep X Y → Rep (G.obj X) (G.obj Y))
    (hF : ∀ {X Y} (r : Rep X Y), F.map (arrow r) = arrow (FRep r))
    (hG : ∀ {X Y} (r : Rep X Y), G.map (arrow r) = arrow (GRep r))
    (h : ∀ {X Y} (r : Rep X Y), Related
      ⟨(FRep r).summand, fun i =>
        (FRep r).leg i ≪≫ eqToIso (congrArg (fun S : Fractions E => S.obj i) (objEq Y))⟩
      ⟨(GRep r).summand, fun i =>
        biprod.mapIso (Iso.refl _) (eqToIso (congrArg (fun S : Fractions E => S.obj i) (objEq X))) ≪≫
          (GRep r).leg i⟩) :
    F = G := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun X => eqToIso (objEq X)) ?_)
    objEq (fun _ => rfl)
  intro X Y f
  refine Quotient.inductionOn f fun r => ?_
  change F.map (arrow r) ≫ _ = _ ≫ G.map (arrow r)
  rw [hF, hG, ← slotIso_of_eq (objEq X), ← slotIso_of_eq (objEq Y)]
  change arrow (FRep r) ≫ isoArrow _ = isoArrow _ ≫ arrow (GRep r)
  rw [post_iso, pre_iso]
  exact arrow_eq_iff.mpr (h r)

theorem translationsCommute (T U : E) : FirstThenSecond T U := by
  apply sameSlots
    (fun X => by ext b; cases b <;> rfl)
    (fun r => translateRep U id (translateRep T Bool.not r))
    (fun r => translateRep T Bool.not (translateRep U id r))
    (by intros; rfl) (by intros; rfl)
  intro X Y r
  refine ⟨Iso.refl r.summand, fun b => ?_⟩
  cases b <;> simp [map_id_id] <;> rfl

theorem translationsComposite (T : E) : CompositeDiagonal T := by
  apply sameSlots
    (fun X => by ext b; cases b <;> rfl)
    (fun r => translateRep T id (translateRep T Bool.not r))
    (fun r => translateRep T (fun _ => true) r)
    (by intros; rfl) (by intros; rfl)
  intro X Y r
  refine ⟨Iso.refl r.summand, fun b => ?_⟩
  cases b <;> simp [map_id_id] <;> rfl

/-- The two composite translations receive natural transformations from the identity. -/
def commonFirstSecond (T : E) : 𝟭 (Fractions E) ⟶ firstTranslation T ⋙ secondTranslation T :=
  commonAddition T ≫ eqToHom (translationsComposite T).symm

def commonSecondFirst (T : E) : 𝟭 (Fractions E) ⟶ secondTranslation T ⋙ firstTranslation T :=
  commonFirstSecond T ≫ eqToHom (translationsCommute T T)

theorem commonCompositeTranslations : Contract.HasCommonAddition :=
  fun {_} _ _ _ T => ⟨⟨commonFirstSecond T⟩, ⟨commonSecondFirst T⟩⟩

end Translations


section CoreSum

open MonoidalCategory

local macro "core_sum_diagram" : tactic =>
  `(tactic|
    (apply Core.hom_ext
     dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
       MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.whiskerLeft,
       MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.associator,
       MonoidalCategoryStruct.leftUnitor, MonoidalCategoryStruct.rightUnitor,
       coreSumStruct, coreSumMap, coreSumObj]
     simp only [coreCategory_comp_iso, Iso.trans_hom, Core.isoMk_hom_iso, Core.isoMk_inv_iso,
       coreCategory_id_iso, Iso.refl_hom, biprod.mapIso_hom]
     sum_diagram))

scoped instance coreMonoidal : MonoidalCategory (Core E) where
  toMonoidalCategoryStruct := coreSumStruct
  tensorHom_def _ _ := by core_sum_diagram
  id_tensorHom_id _ _ := by core_sum_diagram
  tensorHom_comp_tensorHom _ _ _ _ := by core_sum_diagram
  whiskerLeft_id _ _ := by core_sum_diagram
  id_whiskerRight _ _ := by core_sum_diagram
  associator_naturality _ _ _ := by core_sum_diagram
  leftUnitor_naturality _ := by core_sum_diagram
  rightUnitor_naturality _ := by core_sum_diagram
  pentagon _ _ _ _ := by core_sum_diagram
  triangle _ _ := by core_sum_diagram

scoped instance coreSymmetric : SymmetricCategory (Core E) where
  braiding X Y := Core.isoMk (biprod.braiding X.of Y.of)
  braiding_naturality_left _ _ := by
    core_sum_diagram
  braiding_naturality_right _ _ _ _ := by
    core_sum_diagram
  hexagon_forward _ _ _ := by
    core_sum_diagram
  hexagon_reverse _ _ _ := by
    core_sum_diagram
  symmetry _ _ := by
    core_sum_diagram

theorem coreSymmetricDirectSum : SymmetricCore (E := E) :=
  ⟨coreMonoidal, rfl, coreSymmetric, fun _ _ => HEq.rfl⟩

abbrev inclusion := @Specs.C07.inclusion

local macro "inclusion_diagram" : tactic =>
  `(tactic|
    (dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.whiskerRight,
       MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.leftUnitor,
       MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.tensorUnit,
       MonoidalCategoryStruct.tensorObj, MonoidalCategory.toMonoidalCategoryStruct,
       sumMonoidal, sumStruct, coreMonoidal, coreSumStruct, fixFirst, inclusionUnit, inclusionTensor,
       slotIso, Functor.map]
     try simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
     try rw [CategoryTheory.Functor.map_id]
     try simp only [← isoArrow_id]
     simp only [sumMap_isoArrow, isoArrow_comp]
     apply congrArg isoArrow
     funext b
     cases b <;> apply Iso.ext <;> first | rfl | (dsimp; sum_diagram)))

def inclusionMonoidal : (inclusion (E := E)).CoreMonoidal where
  εIso := inclusionUnit
  μIso := inclusionTensor
  μIso_hom_natural_left _ _ := by inclusion_diagram
  μIso_hom_natural_right _ _ := by inclusion_diagram
  associativity _ _ _ := by inclusion_diagram
  left_unitality _ := by inclusion_diagram
  right_unitality _ := by inclusion_diagram

instance : (inclusion (E := E)).Monoidal := inclusionMonoidal.toMonoidal

theorem monoidalInclusion : MonoidalInclusion (E := E) :=
  ⟨coreMonoidal, rfl, sumMonoidal, rfl, inclusionMonoidal, HEq.rfl, fun _ _ => HEq.rfl⟩

theorem symmetricDirectSum {ι : Type w} : SymmetricDirectSum (E := E) (ι := ι) :=
  ⟨sumMonoidal, rfl, sumSymmetric, fun _ _ => HEq.rfl⟩

abbrev addCore := @Specs.C07.addCore

theorem transportOnArrows : Contract.TransportOnArrows := by
  intro E _ _ _ L L' f X Y g
  change isoArrow _ ≫ arrow (liftRep (X := pair L Y.of) f) =
    arrow (liftRep (X := pair L X.of) f) ≫ isoArrow _
  rw [pre_iso, post_iso]
  apply congrArg arrow
  apply rep_mk_eq
  intro b
  cases b <;> apply Iso.ext <;> simp [map_id_id]

theorem coreTranslationsCommute : Contract.CoreTranslationsCommute := by
  intro E _ _ _ T U
  refine ⟨NatIso.ofComponents (fun X => Core.isoMk (swapSummands U T X.of)) ?_⟩
  intro X Y g
  apply Core.hom_ext
  dsimp [Specs.C07.addCore, swapSummands]
  apply biprod.hom_ext'
  · simp [swapHom]
  · apply biprod.hom_ext' <;> simp [swapHom, Category.assoc]

end CoreSum

abbrev directSumRepresentative := @Specs.C07.sumRep
abbrev directSumMap := @Specs.C07.sumMap

end KTheoryFoundations.Stabilization
