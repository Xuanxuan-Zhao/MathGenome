import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PushoutProduct
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
namespace IndexGeometry.TOP05.DerivedSmash
open SmashSpec
universe u v w t
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

def BoxLaw (C : Type u) [Category.{v} C] [ModelCategory C] [MonoidalCategory C] : Prop :=
  ∀ {A B K L : C} (i : A ⟶ B) (j : K ⟶ L), Cofibration i → Cofibration j →
    ∀ s : (curriedTensor C).PushoutObjObj i j,
      Cofibration s.ι ∧ (WeakEquivalence i ∨ WeakEquivalence j → WeakEquivalence s.ι)

def leftGood (F : C ⥤ C) : Prop :=
  ∀ {A B : C} (i : A ⟶ B), Cofibration i →
    Cofibration (F.map i) ∧ (WeakEquivalence i → WeakEquivalence (F.map i))

def rightGood (F : C ⥤ C) : Prop :=
  ∀ {A B : C} (p : A ⟶ B), Fibration p →
    Fibration (F.map p) ∧ (WeakEquivalence p → WeakEquivalence (F.map p))

lemma leftTensor (h : BoxLaw C) (X : C) (hx : IsCofibrant X) :
    leftGood (tensorLeft X) := by
  intro A B j hj
  let i := initial.to X
  have z := IsInitial.isInitialObj (tensorRight A) _ initialIsInitial
  have z' := IsInitial.isInitialObj (tensorRight B) _ initialIsInitial
  have : IsIso (((curriedTensor C).obj (⊥_ C)).map j) := isIso_of_isInitial z z' _
  let s : (curriedTensor C).PushoutObjObj i j :=
    { pt := X ⊗ A
      inl := 𝟙 _
      inr := z'.to _
      isPushout := by exact IsPushout.of_vert_isIso ⟨z.hom_ext _ _⟩
      ι := X ◁ j
      inl_ι := Category.id_comp _
      inr_ι := z'.hom_ext _ _ }
  exact ⟨(h i j hx hj s).1,fun w => (h i j hx hj s).2 (.inr w)⟩

lemma rightTensor (h : BoxLaw C) (X : C) (hx : IsCofibrant X) :
    leftGood (tensorRight X) := by
  intro A B i hi
  let j := initial.to X
  have z := IsInitial.isInitialObj (tensorLeft A) _ initialIsInitial
  have z' := IsInitial.isInitialObj (tensorLeft B) _ initialIsInitial
  have : IsIso (((curriedTensor C).map i).app (⊥_ C)) := isIso_of_isInitial z z' _
  let s : (curriedTensor C).PushoutObjObj i j :=
    { pt := A ⊗ X
      inl := z'.to _
      inr := 𝟙 _
      isPushout := by exact IsPushout.of_horiz_isIso ⟨z.hom_ext _ _⟩
      ι := i ▷ X
      inl_ι := z'.hom_ext _ _
      inr_ι := Category.id_comp _ }
  exact ⟨(h i j hi hx s).1,fun w => (h i j hi hx s).2 (.inl w)⟩

lemma rightHom (h : BoxLaw C) (X : C) (hx : IsCofibrant X) :
    rightGood (ihom X) := by
  intro A B p hp
  have hp' : Fibration ((ihom X).map p) := by
    rw [fibration_iff, ← trivialCofibrations_rlp]
    intro K L j hj
    obtain ⟨hj,w⟩ := (mem_trivialCofibrations_iff j).mp hj
    obtain ⟨a,b⟩ := leftTensor h X hx j hj
    rw [← (ihom.adjunction X).hasLiftingProperty_iff]
    have := b w
    exact ModelCategory.cm4a _ _
  refine ⟨hp',fun wp => ?_⟩
  suffices trivialFibrations C ((ihom X).map p) from
    ((mem_trivialFibrations_iff _).mp this).2
  rw [← cofibrations_rlp]
  intro K L j hj
  rw [← (ihom.adjunction X).hasLiftingProperty_iff]
  have := (leftTensor h X hx j ((cofibration_iff _).mpr hj)).1
  exact ModelCategory.cm4b _ _

lemma restrictionFib (h : BoxLaw C) {A B : C} (i : A ⟶ B) (hi : Cofibration i)
    (Z : C) (hz : IsFibrant Z) : Fibration ((MonoidalClosed.pre i).app Z) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L j hj
  obtain ⟨hj,w⟩ := (mem_trivialCofibrations_iff j).mp hj
  apply (Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
    (f := i) (g := j) terminalIsTerminal).mp
  obtain ⟨a,b⟩ := h i j hi hj (.ofHasPushout ..)
  have := b (.inr w)
  exact @ModelCategory.cm4a C _ _ _ _ _ _ _ _ a this hz

lemma leftObj (F : C ⥤ C) [F.IsLeftAdjoint] (h : leftGood F)
    (X : C) (hx : IsCofibrant X) : IsCofibrant (F.obj X) :=
  (isCofibrant_iff_of_isInitial _ (IsInitial.isInitialObj F _ initialIsInitial)).mpr
    (h (initial.to X) hx).1

lemma homObj (h : BoxLaw C) (X Z : C) (hx : IsCofibrant X) (hz : IsFibrant Z) :
    IsFibrant ((ihom X).obj Z) :=
  (isFibrant_iff_of_isTerminal _ (IsTerminal.isTerminalObj (ihom X) _ terminalIsTerminal)).mpr
    (rightHom h X hx (terminal.from Z) hz).1

lemma mapCo (F : C ⥤ C) [F.IsLeftAdjoint] (h : leftGood F)
    {A B D : C} {i : A ⟶ B} {q : B ⟶ D} (s : cofiber i q) :
    cofiber (F.map i) (F.map q) := by
  obtain ⟨ha,hi,O,z,f,g,t⟩ := s
  exact ⟨leftObj F h A ha,(h i hi).1,_,IsInitial.isInitialObj F _ z,_,_,t.map F⟩

lemma exactness (h : BoxLaw C) : exactModels (C := C) := by
  refine ⟨fun X hx _ _ _ _ _ s =>
    ⟨mapCo _ (leftTensor h X hx) s,mapCo _ (rightTensor h X hx) s⟩,?_,?_⟩
  · rintro Z hz A B D i q ⟨ha,hi,O,z,f,g,s⟩
    let F := MonoidalClosed.internalHom.flip.obj Z
    exact ⟨homObj h A Z ha hz,restrictionFib h i hi Z hz,_,
      IsTerminal.isTerminalObj F _ (IsInitial.op C z),_,_,s.op.flip.map F⟩
  · rintro X hx D B A k p ⟨ha,hp,O,z,f,g,s⟩
    exact ⟨homObj h X A hx ha,(rightHom h X hx p hp).1,_,
      IsTerminal.isTerminalObj (ihom X) _ z,_,_,s.map (ihom X)⟩

lemma brownLeft (F : C ⥤ C) (h : leftGood F) {A B : C} [IsCofibrant A] [IsCofibrant B]
    (f : A ⟶ B) (w : WeakEquivalence f) : WeakEquivalence (F.map f) := by
  let d := Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have wi := (h d.i ((cofibration_iff _).mpr d.hi)).2 inferInstance
  have ws := (h d.s inferInstance).2 inferInstance
  have wp : WeakEquivalence (F.map d.p) := weakEquivalence_of_precomp_of_fac
    (show F.map d.s ≫ F.map d.p = 𝟙 _ by rw [← F.map_comp,d.s_p,F.map_id])
  rw [← d.fac,F.map_comp]
  infer_instance

lemma brownRight (F : C ⥤ C) (h : rightGood F) {A B : C} [IsFibrant A] [IsFibrant B]
    (f : A ⟶ B) (w : WeakEquivalence f) : WeakEquivalence (F.map f) := by
  let d := Classical.choice (inferInstance : Nonempty (FibrantBrownFactorization f))
  have wp := (h d.p ((fibration_iff _).mpr d.hp)).2 inferInstance
  have wr := (h d.r inferInstance).2 inferInstance
  have wi : WeakEquivalence (F.map d.i) := weakEquivalence_of_postcomp_of_fac
    (show F.map d.i ≫ F.map d.r = 𝟙 _ by rw [← F.map_comp,d.i_r,F.map_id])
  rw [← d.fac,F.map_comp]
  infer_instance

variable [(cofibrantObjects C).IsMonoidal]

lemma weakTensor (h : BoxLaw C) : (weakEquivalences (CofibrantObject C)).IsMonoidal where
  whiskerLeft X {_ _} f w := (weakEquivalence_iff (X.obj ◁ f.hom)).mp
    (brownLeft _ (leftTensor h X.obj X.property) f.hom ((weakEquivalence_iff _).mpr w))
  whiskerRight f w X := (weakEquivalence_iff (f.hom ▷ X.obj)).mp
    (brownLeft _ (rightTensor h X.obj X.property) f.hom ((weakEquivalence_iff _).mpr w))

variable {H : Type w} [Category.{t} H] (Q : C ⥤ H) [Q.IsLocalization (weakEquivalences C)]

lemma invert {A B : C} (f : A ⟶ B) (hf : WeakEquivalence f) : IsIso (Q.map f) :=
  Localization.inverts Q (weakEquivalences C) f ((weakEquivalence_iff _).mp hf)

section
variable [MonoidalCategory H] [(CofibrantObject.ι ⋙ Q).Monoidal]
open CofibrantObject.HoCat Functor.LaxMonoidal
local notation "L" => CofibrantObject.ι ⋙ Q

def compHom (X : CofibrantObject C) (Y : C) :
    Q.obj X.obj ⊗ Q.obj Y ⟶ Q.obj (X.obj ⊗ Y) :=
  have := invert Q (pResolutionObj Y) inferInstance
  (Q.obj X.obj ◁ inv (Q.map (pResolutionObj Y))) ≫
    μ (L) X (CofibrantObject.mk (resolutionObj Y)) ≫ Q.map (X.obj ◁ pResolutionObj Y)

lemma compFac (X : CofibrantObject C) (Y : C) :
    Q.obj X.obj ◁ Q.map (pResolutionObj Y) ≫ compHom Q X Y =
    μ (L) X (CofibrantObject.mk (resolutionObj Y)) ≫ Q.map (X.obj ◁ pResolutionObj Y) := by
  have := invert Q (pResolutionObj Y) inferInstance
  unfold compHom
  rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp,IsIso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id,Category.id_comp]

def comparison (X : CofibrantObject C) :
    Q ⋙ tensorLeft (Q.obj X.obj) ⟶ tensorLeft X.obj ⋙ Q where
  app := compHom Q X
  naturality := by
    intro A B f
    have := invert Q (pResolutionObj A) inferInstance
    change Q.obj X.obj ◁ Q.map f ≫ compHom Q X B = compHom Q X A ≫ Q.map (X.obj ◁ f)
    rw [← cancel_epi (Q.obj X.obj ◁ Q.map (pResolutionObj A)),← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp,← Q.map_comp,← resolutionMap_fac,
      Q.map_comp,MonoidalCategory.whiskerLeft_comp,Category.assoc,compFac,
      ← Category.assoc _ (compHom Q X A),compFac]
    have m := μ_natural_right (L) X (CofibrantObject.homMk (resolutionMap f))
    change Q.obj X.obj ◁ Q.map (resolutionMap f) ≫ _ =
      _ ≫ Q.map (X.obj ◁ resolutionMap f) at m
    rw [← Category.assoc,m,Category.assoc,Category.assoc,← Q.map_comp,← Q.map_comp,
      ← MonoidalCategory.whiskerLeft_comp,← MonoidalCategory.whiskerLeft_comp,resolutionMap_fac]

lemma compFirst {X Y : CofibrantObject C} (f : X ⟶ Y) (Z : C) :
    Q.map f.hom ▷ Q.obj Z ≫ compHom Q Y Z =
      compHom Q X Z ≫ Q.map (f.hom ▷ Z) := by
  have := invert Q (pResolutionObj Z) inferInstance
  have m := μ_natural_left (L) f (CofibrantObject.mk (resolutionObj Z))
  change Q.map f.hom ▷ Q.obj (resolutionObj Z) ≫ _ =
    _ ≫ Q.map (f.hom ▷ resolutionObj Z) at m
  unfold compHom
  rw [← whisker_exchange_assoc,← Category.assoc (Q.map f.hom ▷ _),m,
    Category.assoc,Category.assoc,Category.assoc,← Q.map_comp,← Q.map_comp,whisker_exchange]

lemma compIso (h : BoxLaw C) (X Y : CofibrantObject C) :
    IsIso ((comparison Q X).app Y.obj) := by
  have := invert Q (pResolutionObj Y.obj) inferInstance
  have w := brownLeft _ (leftTensor h X.obj X.property) (pResolutionObj Y.obj) inferInstance
  have := invert Q (X.obj ◁ pResolutionObj Y.obj) w
  change IsIso (compHom Q X Y.obj)
  unfold compHom
  infer_instance

lemma derivePair (h : BoxLaw C) (X : CofibrantObject C) :
    ∃ (R : H ⥤ H) (a : tensorLeft (Q.obj X.obj) ⊣ R) (b : ihom X.obj ⋙ Q ⟶ Q ⋙ R),
      (∀ Z, IsFibrant Z → IsIso (b.app Z)) ∧ ∀ Z,
        Q.obj X.obj ◁ b.app Z ≫ a.counit.app (Q.obj Z) =
        compHom Q X ((ihom X.obj).obj Z) ≫ Q.map ((ihom.ev X.obj).app Z) := by
  let F := tensorLeft X.obj
  let G := ihom X.obj
  let T := tensorLeft (Q.obj X.obj)
  let W := weakEquivalences C
  have dl : (CofibrantObject.localizerMorphism C).Derives (F ⋙ Q) := by
    intro A B f w
    exact invert Q _ (brownLeft _ (leftTensor h X.obj X.property) f.hom
      ((weakEquivalence_iff _).mpr w))
  have dr : (FibrantObject.localizerMorphism C).Derives (G ⋙ Q) := by
    intro A B f w
    exact invert Q _ (brownRight _ (rightHom h X.obj X.property) f.hom
      ((weakEquivalence_iff _).mpr w))
  have := dr.hasPointwiseRightDerivedFunctor
  let R := (G ⋙ Q).totalRightDerived Q W
  let b := (G ⋙ Q).totalRightDerivedUnit Q W
  let c := comparison Q X
  have ib (Z : FibrantObject C) : IsIso (b.app Z.obj) := dr.isIso_of_isRightDerivedFunctor b Z
  have lc : T.IsLeftDerivedFunctor c W := dl.isLeftDerivedFunctor_of_isIso c (compIso Q h X)
  have dl' : (CofibrantObject.localizerMorphism C).Derives ((F ⋙ Q) ⋙ R) :=
    fun _ _ f w => by
      have : IsIso ((F ⋙ Q).map ((CofibrantObject.localizerMorphism C).functor.map f)) := dl f w
      exact R.map_isIso _
  have dr' : (FibrantObject.localizerMorphism C).Derives (G ⋙ Q ⋙ T) :=
    fun _ _ f w => by
      have : IsIso (Q.map (G.map ((FibrantObject.localizerMorphism C).functor.map f))) := dr f w
      exact T.map_isIso _
  have lc' : (T ⋙ R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight c R) W :=
    dl'.isLeftDerivedFunctor_of_isIso _ fun Y => by
      have := compIso Q h X Y
      change IsIso (𝟙 _ ≫ R.map ((comparison Q X).app Y.obj))
      infer_instance
  have rb' : (R ⋙ T).IsRightDerivedFunctor
      (Functor.whiskerRight b T ≫ (Functor.associator _ _ _).hom) W :=
    dr'.isRightDerivedFunctor_of_isIso _ fun Y => by
      have := ib Y
      change IsIso (T.map (b.app Y.obj) ≫ 𝟙 _)
      infer_instance
  exact ⟨R,(ihom.adjunction X.obj).derived W W c b,b,fun Z hz => ib ⟨Z,hz⟩,
    (ihom.adjunction X.obj).derivedε_fac_app W c b⟩

lemma mate {X Y : CofibrantObject C} (f : X ⟶ Y) (Z : C)
    {R S : H ⥤ H} (a : tensorLeft (Q.obj X.obj) ⊣ R) (d : tensorLeft (Q.obj Y.obj) ⊣ S)
    (b : Q.obj ((ihom X.obj).obj Z) ⟶ R.obj (Q.obj Z))
    (e : Q.obj ((ihom Y.obj).obj Z) ⟶ S.obj (Q.obj Z))
    (hb : Q.obj X.obj ◁ b ≫ a.counit.app (Q.obj Z) =
      compHom Q X ((ihom X.obj).obj Z) ≫ Q.map ((ihom.ev X.obj).app Z))
    (he : Q.obj Y.obj ◁ e ≫ d.counit.app (Q.obj Z) =
      compHom Q Y ((ihom Y.obj).obj Z) ≫ Q.map ((ihom.ev Y.obj).app Z)) :
    Q.map ((MonoidalClosed.pre f.hom).app Z) ≫ b =
      e ≫ (conjugateEquiv d a ((tensoringLeft H).map (Q.map f.hom))).app (Q.obj Z) := by
  let g := (MonoidalClosed.pre f.hom).app Z
  let r := (conjugateEquiv d a ((tensoringLeft H).map (Q.map f.hom))).app (Q.obj Z)
  have hr : Q.obj X.obj ◁ r ≫ a.counit.app (Q.obj Z) =
      Q.map f.hom ▷ S.obj (Q.obj Z) ≫ d.counit.app (Q.obj Z) :=
    conjugateEquiv_counit d a _ _
  have n : Q.obj X.obj ◁ Q.map g ≫ compHom Q X _ =
      compHom Q X _ ≫ Q.map (X.obj ◁ g) := (comparison Q X).naturality g
  apply (a.homEquiv _ _).symm.injective
  change Q.obj X.obj ◁ (Q.map g ≫ b) ≫ a.counit.app (Q.obj Z) =
    Q.obj X.obj ◁ (e ≫ r) ≫ a.counit.app (Q.obj Z)
  rw [whiskerLeft_comp,whiskerLeft_comp,Category.assoc,Category.assoc,hb,hr,
    whisker_exchange_assoc,he,← Category.assoc,n,← Category.assoc (Q.map f.hom ▷ _),
    compFirst,Category.assoc,Category.assoc,← Q.map_comp,← Q.map_comp]
  exact congrArg (fun m => compHom Q X _ ≫ Q.map m)
    (MonoidalClosed.id_tensor_pre_app_comp_ev f.hom Z)
end

lemma descend (h : BoxLaw C) : descent Q := by
  let := weakTensor h
  let L := CofibrantObject.ι ⋙ Q
  let W := weakEquivalences (CofibrantObject C)
  let ε := Iso.refl (L.obj (𝟙_ _))
  let : MonoidalCategory H := (inferInstance : (MonoidalCategory (LocalizedMonoidal L W ε)))
  let : SymmetricCategory H := (inferInstance : (SymmetricCategory (LocalizedMonoidal L W ε)))
  let : (CofibrantObject.ι ⋙ Q).Braided :=
    (inferInstance : (Localization.Monoidal.toMonoidalCategory L W ε).Braided)
  choose R a b iso eq using derivePair Q h
  refine ⟨inferInstance,inferInstance,inferInstance,R,a,b,iso,?_,?_,?_⟩
  · exact fun {X Y} f Z => mate Q f Z (a X) (a Y) _ _ (eq X Z) (eq Y Z)
  · let := Localization.essSurj L W
    exact fun Z => ⟨L.objPreimage Z,⟨L.objObjPreimageIso Z⟩⟩
  · let G := FibrantObject.ι ⋙ Q
    let := Localization.essSurj G (weakEquivalences (FibrantObject C))
    exact fun Z => ⟨(G.objPreimage Z).obj,(G.objPreimage Z).property,⟨G.objObjPreimageIso Z⟩⟩
end

open ConvolutionSpec OrthogonalComparison LevelSpec OrthogonalSpec StableModelSpec
open PushoutProductSpec
/-- Replacing the leg to zero by a cofibration followed by a weak
equivalence gives a weak comparison to the strict quotient. In fact only
the weak equivalence is needed for this comparison. -/
lemma compareCofiber [ModelCategory Sp.{u}]
    (hc : cofibrations Sp.{u} = cof orth) (hp : proper orth restriction (fibrations Sp.{u}))
    {A B K O D E : Sp.{u}} {i : A ⟶ B} {j : A ⟶ K} {w : K ⟶ O}
    {q : B ⟶ D} {r : K ⟶ D} {s : B ⟶ E} {t : O ⟶ E}
    (hi : Cofibration i) (hw : orthWeak w)
    (a : IsPushout i j q r) (b : IsPushout i (j ≫ w) s t) :
    ∃ e : D ⟶ E, q ≫ e = s ∧ r ≫ e = w ≫ t ∧ orthWeak e := by
  have z : i ≫ s = j ≫ w ≫ t := by rw [b.w,Category.assoc]
  let e := a.desc s (w ≫ t) z
  have l : q ≫ e = s := a.inl_desc ..
  have m : r ≫ e = w ≫ t := a.inr_desc ..
  have c : IsPushout r w e t := IsPushout.of_top (by rw [l]; exact b) m a
  have hr := (cofibrations Sp).of_isPushout a.flip ((cofibration_iff i).mp hi)
  rw [hc] at hr
  exact ⟨e,l,m,hp.1 c hr hw⟩

/-- Dual comparison for the strict fiber, resolving the leg out of zero. -/
lemma compareFiber [ModelCategory Sp.{u}]
    (hp : proper orth restriction (fibrations Sp.{u}))
    {A B K O D E : Sp.{u}} {p : B ⟶ A} {j : K ⟶ A} {w : O ⟶ K}
    {q : D ⟶ B} {r : D ⟶ K} {s : E ⟶ B} {t : E ⟶ O}
    (hf : Fibration p) (hw : orthWeak w)
    (a : IsPullback q r p j) (b : IsPullback s t p (w ≫ j)) :
    ∃ e : E ⟶ D, e ≫ q = s ∧ e ≫ r = t ≫ w ∧ orthWeak e := by
  have z : s ≫ p = (t ≫ w) ≫ j := by rw [b.w,Category.assoc]
  let e := a.lift s (t ≫ w) z
  have l : e ≫ q = s := a.lift_fst ..
  have m : e ≫ r = t ≫ w := a.lift_snd ..
  have c : IsPullback e t r w := IsPullback.of_right (by rw [l]; exact b) m a
  have hr := (fibrations Sp).of_isPullback a ((fibration_iff p).mp hf)
  exact ⟨e,l,m,hp.2 c hr hw⟩


lemma boxOfDay [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    (hw : weakEquivalences Sp.{u} = orthWeak) (hc : cofibrations Sp.{u} = cof orth)
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (m : ∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      induced (d A C) (d B D) i j (i ⊗ₘ j)) : BoxLaw Sp.{u} := by
  intro A B K N i j hi hj s
  rw [cofibration_iff,hc] at hi hj
  have l : s.inl ≫ s.ι = 𝟙 B ⊗ₘ j := by rw [id_tensorHom]; exact s.inl_ι
  have r : s.inr ≫ s.ι = i ⊗ₘ 𝟙 N := by rw [tensorHom_id]; exact s.inr_ι
  have u : induced (d A K) (d B K) i (𝟙 K) (((curriedTensor Sp).map i).app K) := by
    simpa only [tensorHom_id] using! m i (𝟙 K)
  have v : induced (d A K) (d A N) (𝟙 A) j (((curriedTensor Sp).obj A).map j) := by
    simpa only [id_tensorHom] using! m (𝟙 A) j
  rw [cofibration_iff,hc,weakEquivalence_iff,weakEquivalence_iff,weakEquivalence_iff,hw]
  exact PushoutProduct.pushoutProduct i j hi hj _ _ _ _ s.ι u v s.isPushout
    (l.symm ▸ m (𝟙 B) j) (r.symm ▸ m i (𝟙 N))

theorem result : SmashSpec.result.{u} := by
  obtain ⟨G,_,_,_,_,hp,_,_,M,hw,hf,hc,hl⟩ := StableModel.both.{u}.2
  obtain ⟨T,S,d,s,base,act,m,_,_,_,adj⟩ := Convolution.coherent.{u}
  have maps : ∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      induced (d A C) (d B D) i j (i ⊗ₘ j) :=
    fun {A B C D} i j => m A C B D i j
  let cl : MonoidalClosed Sp.{u} := ⟨fun B =>
    ⟨(adj B).choose, (adj B).choose_spec.choose.ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩⟩
  have h : BoxLaw Sp.{u} := boxOfDay hw hc d maps
  have unitC : IsCofibrant (𝟙_ Sp.{u}) := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact PushoutProduct.sphereCofibrant _ s base act _ initialIsInitial _
  have cm : (cofibrantObjects Sp.{u}).IsMonoidal := {
    prop_unit := unitC
    prop_tensor A B ha hb := leftObj _ (leftTensor h A ha) B hb }
  refine ⟨M,T,S,cl,cm,d,s,base,act,maps,hw,hc,?_,exactness h,descend orthQ h⟩
  rw [hf]
  exact hp

end IndexGeometry.TOP05.DerivedSmash
