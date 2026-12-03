import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.LocalizationCylinderNerves
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.ComplexCylinderComparison
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped Simplicial Topology
open KTheoryFoundations.Waldhausen.SConstructionSpec

universe u v u' v'

namespace KTheoryFoundations.Complexes.LocalizationCylinderNerves

open Specs.LocalizationCylinderNerves hiding relativeNerve
open Specs.ComplexCylinder BoundedComplexes TopologyModelSpec
open TopologyBisimplicialSpec (rows realizedRows transpose)
open Waldhausen (WaldhausenStructure)

abbrev relativeNerve := @Specs.LocalizationCylinderNerves.relativeNerve

set_option backward.isDefEq.respectTransparency false

open private weakEquivalence_of_homotopyInverse weakTop_comp weakTop_iso
  exists_realizationCylinderIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

section Realization

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

/-- A degreewise equivalence before taking the isomorphism nerve gives a weak
equivalence after realizing the horizontal and common vertical degrees. -/
theorem nerveOfRows_weak {R T : Degrees ⥤ Cat.{v, max u v}} (f : R ⟶ T)
    (hf : ∀ p, (f.app p).toFunctor.IsEquivalence) :
    IsWeakEquivalence (bisimplicialRealization.map (nerveOfRowsMap f)).hom := by
  apply Topology.bisimplicialWeakEquivalence
  left
  intro j
  let s := CategoryTheory.Prod.sectR j SimplexCategoryᵒᵖ
  let a := Functor.uncurry.map (Functor.whiskerRight (Functor.whiskerLeft s f) nerveFunctor)
  change IsWeakEquivalence (bisimplicialRealization.map a).hom
  apply Topology.bisimplicialWeakEquivalence
  left
  intro n
  letI := hf (j, n)
  let b := Functor.whiskerRight (Functor.whiskerLeft s f) nerveFunctor
  let eR := realization.mapIso ((Functor.currying.unitIso.app (s ⋙ R ⋙ nerveFunctor)).app n)
  let eT := realization.mapIso ((Functor.currying.unitIso.app (s ⋙ T ⋙ nerveFunctor)).app n)
  have he : (classifyingSpace.map (f.app (j, n))) ≫ eT.hom =
      eR.hom ≫ (realizedRows.map a).app n := by
    change realization.map (b.app n) ≫
        realization.map ((Functor.currying.unitIso.hom.app (s ⋙ T ⋙ nerveFunctor)).app n) =
      realization.map ((Functor.currying.unitIso.hom.app (s ⋙ R ⋙ nerveFunctor)).app n) ≫
        realization.map (((Functor.currying.functor ⋙ Functor.currying.inverse).map b).app n)
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg realization.map (congrArg (fun k => k.app n)
      (Functor.currying.unitIso.hom.naturality b))
  have hcat : IsWeakEquivalence (classifyingSpace.map (f.app (j, n))).hom :=
    weakEquivalence_of_homotopyInverse _
      (Topology.classifyingEquivalence (f.app (j, n)).toFunctor.asEquivalence)
  have he' : (realizedRows.map a).app n =
      eR.inv ≫ classifyingSpace.map (f.app (j, n)) ≫ eT.hom := by
    rw [he, Iso.inv_hom_id_assoc]
  rw [he']
  exact weakTop_comp (weakTop_iso eR.symm) (weakTop_comp hcat (weakTop_iso eT))

theorem transpose_realization_weak {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (h : IsWeakEquivalence (bisimplicialRealization.map f).hom) :
    IsWeakEquivalence (bisimplicialRealization.map (transpose.map f)).hom := by
  exact h

theorem cylinderMapsWeak
    {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (a : Bool) :
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none a)]
      (B : ExactStructureData (Complexes i none a)), B.IsConflation = conflations D →
      ∀ (W : WaldhausenStructure (Complexes i none a)), W.weakEquivalences = w →
        IsWeakEquivalence (bisimplicialRealization.map (cylinderInclusion B W)).hom ∧
        IsWeakEquivalence (bisimplicialRealization.map (constantVertical B W)).hom := by
  letI := h.additive
  intro _ B hB W hW
  obtain ⟨h₁, h₂⟩ := (ComplexCylinder.cylinderComparison h a B hB W hW).2 1
  exact ⟨transpose_realization_weak _ h₁, transpose_realization_weak _ h₂⟩

/-- The actual first-row comparison is simplicial in both flag axes. -/
theorem firstRowComparison
    {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (a : Bool) :
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none a)]
      (B : ExactStructureData (Complexes i none a)), B.IsConflation = conflations D →
      ∀ (W : WaldhausenStructure (Complexes i none a)), W.weakEquivalences = w →
        ∃ f : relativeRows B (acyclicObjects i a) ⟶ flagRows B W.weakEquivalences,
          (∀ p, (f.app p).toFunctor.IsEquivalence ∧
            (f.app p).toFunctor ⋙ forgetFlag B W.weakEquivalences
              (verticalDegree p.2.unop.len) 0 p.1.unop.len =
            rowOfArray B (acyclicObjects i a) (verticalDegree p.2.unop.len) 0 p.1.unop.len) ∧
          IsWeakEquivalence (bisimplicialRealization.map (nerveOfRowsMap f)).hom := by
  letI := h.additive
  intro _ B hB W hW
  obtain ⟨F, hF, hnat⟩ := ComplexCylinder.relativeFlagIdentification h a B hB W hW 1
  let f : relativeRows B (acyclicObjects i a) ⟶ flagRows B W.weakEquivalences :=
    { app := fun p => (F (verticalDegree p.2.unop.len) 0 p.1.unop.len).toCatHom
      naturality := by
        intro p q g
        rw [relativeRows_map]
        exact congrArg Functor.toCatHom (hnat (𝟙 _) (fun _ => g.2.unop) g.1.unop).symm }
  exact ⟨f, fun _ => hF _ _ _, nerveOfRows_weak f (fun _ => (hF _ _ _).1)⟩

end Realization

section Rectangles

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

private theorem functor_comp_injective {J C D : Type*} [Category* J] [Category* C] [Category* D]
    (L : C ⥤ D) [L.Faithful] (hL : Function.Injective L.obj) :
    Function.Injective (fun F : J ⥤ C => F ⋙ L) := by
  intro F G h
  have ho (x : J) : F.obj x = G.obj x := hL (congrArg (fun H : J ⥤ D => H.obj x) h)
  refine CategoryTheory.Functor.ext ho ?_
  intro x y f
  apply L.map_injective
  have hm := Functor.congr_hom h f
  simpa only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, eqToHom_map]
    using hm

variable (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative]
  (cof : Bool) {n m j : ℕ}

private theorem gridForget_obj_injective :
    Function.Injective (gridForget B w cof n m).obj := by
  rintro ⟨⟨X, hX⟩⟩ ⟨⟨Y, hY⟩⟩ h
  change X = Y at h
  subst Y
  rfl

private instance : (gridForget B w cof n m).Faithful where
  map_injective h := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ h)

private theorem horizontalRectangle_injective :
    Function.Injective (horizontalRectangle B w cof (n := n) (m := m) (j := j)) := by
  intro X Y h
  apply functor_comp_injective (gridForget B w cof n m) (gridForget_obj_injective B w cof)
  exact Functor.uncurry_obj_injective h

private def horizontalOfRectangle
    (R : (Fin (j + 1) × GridIndex (verticalDegree n) m) ⥤ V)
    (hv : ∀ a, IsVerticalGrid B (verticalDegree n) m ((Functor.curry.obj R).obj a))
    (hh : ∀ a b (f : a ⟶ b) p, w (R.map (CategoryTheory.Prod.mkHom f (𝟙 p))) ∧
      (cof = true → ExactStructureData.IsFirstLeg B.IsConflation (R.map (CategoryTheory.Prod.mkHom f (𝟙 p))))) :
    ComposableArrows (Horizontal B w cof (verticalDegree n) m) j where
  obj a := ⟨⟨(Functor.curry.obj R).obj a, hv a⟩⟩
  map {a b} f := ⟨⟨(Functor.curry.obj R).map f⟩, hh a b f⟩
  map_id a := by
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    exact (Functor.curry.obj R).map_id a
  map_comp f g := by
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    exact (Functor.curry.obj R).map_comp f g

private theorem horizontalRectangle_ofRectangle
    (R : (Fin (j + 1) × GridIndex (verticalDegree n) m) ⥤ V) (hv hh) :
    horizontalRectangle B w cof (horizontalOfRectangle B w cof R hv hh) = R :=
  Functor.uncurry_obj_curry_obj R

end Rectangles

open Specs.RelativeFlags (IsExactDiagram)

section RectangleExchange

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative] {n m j : ℕ}

private theorem flagRectangle_grid
    (X : ComposableArrows (HorizontalFlags B w (verticalDegree n) 0 j) m) (a : Fin (j + 1)) :
    IsVerticalGrid B (verticalDegree n) m ((Functor.curry.obj (flagRectangle B w X)).obj a) := by
  constructor
  · intro p k
    have h := ((X.obj p.fst).obj.obj a).obj.property.1 (⟨0, p.snd⟩) k
    suffices he : (line p k).toFunctor ⋙ (Functor.curry.obj (flagRectangle B w X)).obj a =
        (line (⟨0, p.snd⟩ : GridIndex (verticalDegree n) 0) k).toFunctor ⋙
          ((X.obj p.fst).obj.obj a).obj.obj by rw [he]; exact h
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    simp [flagRectangle, gridForget, horizontalForget, line]
    rfl
  · intro p a' b' h
    let f : a' ⟶ b' := homOfLE h
    have : IsIso (X.map f).hom := (X.map f).property
    let eval := (CategoryTheory.evaluation _ _).obj a ⋙ gridForget B w true n 0 ⋙
      (CategoryTheory.evaluation _ _).obj (⟨0, p⟩ : GridIndex (verticalDegree n) 0)
    have he := eval.map_isIso (X.map f).hom
    simpa [eval, flagRectangle, gridForget, horizontalForget, stringLine, f] using he

private theorem flagRectangle_weak
    (X : ComposableArrows (HorizontalFlags B w (verticalDegree n) 0 j) m)
    (a b : Fin (j + 1)) (f : a ⟶ b) (p : GridIndex (verticalDegree n) m) :
    w ((flagRectangle B w X).map (CategoryTheory.Prod.mkHom f (𝟙 p))) ∧
      (true = true →
        ExactStructureData.IsFirstLeg B.IsConflation ((flagRectangle B w X).map (CategoryTheory.Prod.mkHom f (𝟙 p)))) := by
  simpa [flagRectangle, gridForget, horizontalForget] using
    ((X.obj p.fst).obj.map f).property (⟨0, p.snd⟩)

private def exchangeRectangle
    (X : ComposableArrows (HorizontalFlags B w (verticalDegree n) 0 j) m) :
    ComposableArrows (Horizontal B w true (verticalDegree n) m) j :=
  horizontalOfRectangle B w true (flagRectangle B w X)
    (flagRectangle_grid B w X) (flagRectangle_weak B w X)

private theorem exchangeRectangle_spec
    (X : ComposableArrows (HorizontalFlags B w (verticalDegree n) 0 j) m) :
    horizontalRectangle B w true (exchangeRectangle B w X) = flagRectangle B w X :=
  horizontalRectangle_ofRectangle B w true _ _ _

private def atStringVertex (a : Fin (m + 1)) :
    Horizontal B w true (verticalDegree n) m ⥤ Horizontal B w true (verticalDegree n) 0 :=
  restrictHorizontal B w true (SimplexCategory.Hom.mk (OrderHom.const _ a)) (fun _ => 𝟙 _)

private def betweenStringVertices (hw : MorphismProperty.isomorphisms V ≤ w)
    {a b : Fin (m + 1)} (hab : a ≤ b) :
    atStringVertex B w (n := n) a ≅ atStringVertex B w b :=
  NatIso.ofComponents (fun X =>
    let η : ((atStringVertex B w a).obj X).obj.obj ⟶
        ((atStringVertex B w b).obj X).obj.obj :=
      { app := fun p => X.obj.obj.map (homOfLE (show
          (⟨a, p.snd⟩ : GridIndex (verticalDegree n) m) ≤ ⟨b, p.snd⟩ from ⟨hab, le_rfl⟩))
        naturality := by
          intro p q f
          dsimp [atStringVertex, restrictHorizontal, restrictGrid]
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          exact X.obj.obj.congr_map (Subsingleton.elim _ _) }
    haveI (p : GridIndex (verticalDegree n) 0) : IsIso (η.app p) :=
      X.obj.property.2 p.snd a b hab
    haveI : IsIso η := NatIso.isIso_of_isIso_app η
    let e := ObjectProperty.isoMk (IsVerticalGrid B (verticalDegree n) 0) (asIso η)
    WideSubcategory.isoMk e
      (fun p => ⟨hw _ (inferInstanceAs (IsIso (η.app p))), fun _ =>
        ExactStructure.admissibleMono_of_iso B (B.admissibleMono_id _) (Iso.refl _) (asIso (η.app p)) (by change (𝟙 _) ≫ η.app p = (𝟙 _) ≫ η.app p; rfl)⟩)
      (fun p => ⟨hw _ (inferInstanceAs (IsIso ((inv η).app p))), fun _ =>
        ExactStructure.admissibleMono_of_iso B (B.admissibleMono_id _) (Iso.refl _) (asIso ((inv η).app p)) (by change (𝟙 _) ≫ (inv η).app p = (𝟙 _) ≫ (inv η).app p; rfl)⟩))
    (by
      intro X Y f
      apply WideSubcategory.hom_ext
      apply ObjectProperty.hom_ext
      ext p
      exact (f.hom.hom.naturality (homOfLE
        (show (⟨a, p.snd⟩ : GridIndex (verticalDegree n) m) ≤ ⟨b, p.snd⟩ from
          ⟨hab, le_rfl⟩))).symm)

private def unexchangeRectangle (hw : MorphismProperty.isomorphisms V ≤ w)
    (X : ComposableArrows (Horizontal B w true (verticalDegree n) m) j) :
    ComposableArrows (HorizontalFlags B w (verticalDegree n) 0 j) m where
  obj a := ⟨X ⋙ atStringVertex B w a⟩
  map f := ⟨(Functor.isoWhiskerLeft X (betweenStringVertices B w hw (leOfHom f))).hom,
    inferInstance⟩
  map_id a := by
    apply WideSubcategory.hom_ext
    apply NatTrans.ext
    funext b
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    ext p
    exact ((X.obj b).obj.obj).map_id _
  map_comp f g := by
    apply WideSubcategory.hom_ext
    apply NatTrans.ext
    funext b
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    ext p
    exact ((X.obj b).obj.obj).map_comp _ _

private theorem unexchangeRectangle_spec (hw : MorphismProperty.isomorphisms V ≤ w)
    (X : ComposableArrows (Horizontal B w true (verticalDegree n) m) j) :
    flagRectangle B w (unexchangeRectangle B w hw X) = horizontalRectangle B w true X := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨i,p⟩ ⟨j,q⟩ ⟨f,g⟩
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  let p' : GridIndex (verticalDegree n) m := ⟨q.fst, p.snd⟩
  let e : p ⟶ p' := homOfLE ⟨(leOfHom g).1, le_rfl⟩
  let d : p' ⟶ q := homOfLE ⟨le_rfl, (leOfHom g).2⟩
  change (X.obj i).obj.obj.map e ≫
      ((X.map f).hom.hom.app p' ≫ (X.obj j).obj.obj.map d) =
    (X.map f).hom.hom.app p ≫ (X.obj j).obj.obj.map g
  rw [← Category.assoc, (X.map f).hom.hom.naturality e, Category.assoc,
    ← (X.obj j).obj.obj.map_comp]
  exact congrArg _ ((X.obj j).obj.obj.congr_map (Subsingleton.elim _ _))


private def rectangleIndex (n m j : ℕ) :
    (Fin (j + 1) × GridIndex (verticalDegree n) m) ⥤
      Fin (m + 1) × (Fin (j + 1) × GridIndex (verticalDegree n) 0) where
  obj p := (p.2.fst, p.1, ⟨0, p.2.snd⟩)
  map f := (homOfLE (leOfHom f.2).1, f.1, homOfLE ⟨le_rfl, (leOfHom f.2).2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

private def rectangleIndexInverse (n m j : ℕ) :
    (Fin (m + 1) × (Fin (j + 1) × GridIndex (verticalDegree n) 0)) ⥤
      Fin (j + 1) × GridIndex (verticalDegree n) m where
  obj p := (p.2.1, ⟨p.1, p.2.2.snd⟩)
  map f := (f.2.1, homOfLE ⟨leOfHom f.1, (leOfHom f.2.2).2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem rectangleIndexInverse_comp (n m j : ℕ) :
    rectangleIndexInverse n m j ⋙ rectangleIndex n m j = 𝟭 _ := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨a,b,⟨c,d⟩⟩
    obtain rfl : c = 0 := Fin.eq_zero _
    rfl
  · rintro ⟨a,b,⟨c,d⟩⟩ ⟨a',b',⟨c',d'⟩⟩ f
    obtain rfl : c = 0 := Fin.eq_zero _
    obtain rfl : c' = 0 := Fin.eq_zero _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private def flagForgetRect :
    HorizontalFlags B w (verticalDegree n) 0 j ⥤
      Fin (j + 1) ⥤ GridIndex (verticalDegree n) 0 ⥤ V :=
  wideSubcategoryInclusion (MorphismProperty.isomorphisms _) ⋙
    (Functor.whiskeringRight _ _ _).obj (gridForget B w true n 0)

private instance : (flagForgetRect B w (n := n) (j := j)).Faithful where
  map_injective h := by
    apply WideSubcategory.hom_ext
    apply NatTrans.ext
    funext a
    apply (gridForget B w true n 0).map_injective
    exact congrArg (fun f => f.app a) h

private theorem flagForgetRect_obj_injective :
    Function.Injective (flagForgetRect B w (n := n) (j := j)).obj := by
  rintro ⟨X⟩ ⟨Y⟩ h
  congr
  exact functor_comp_injective _ (gridForget_obj_injective B w true) h

private theorem flagRectangle_injective :
    Function.Injective (flagRectangle B w (n := n) (m := m) (j := j)) := by
  intro X Y h
  apply functor_comp_injective (flagForgetRect B w) (flagForgetRect_obj_injective B w)
  apply functor_comp_injective (Functor.uncurry :
    (Fin (j + 1) ⥤ GridIndex (verticalDegree n) 0 ⥤ V) ⥤
      (Fin (j + 1) × GridIndex (verticalDegree n) 0 ⥤ V)) (fun _ _ h => Functor.uncurry_obj_injective h)
  apply Functor.uncurry_obj_injective
  have he := congrArg (fun F => rectangleIndexInverse n m j ⋙ F) h
  change rectangleIndexInverse n m j ⋙ rectangleIndex n m j ⋙ _ =
    rectangleIndexInverse n m j ⋙ rectangleIndex n m j ⋙ _ at he
  simpa only [← CategoryTheory.Functor.assoc, rectangleIndexInverse_comp,
    CategoryTheory.Functor.id_comp, flagForgetRect, ← CategoryTheory.Functor.assoc] using he


private def rectangleRestrict {n' m' j' : ℕ}
    (α : SimplexCategory.mk m' ⟶ SimplexCategory.mk m)
    (β : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (γ : SimplexCategory.mk j' ⟶ SimplexCategory.mk j) :
    (Fin (j' + 1) × GridIndex (verticalDegree n') m') ⥤
      Fin (j + 1) × GridIndex (verticalDegree n) m :=
  γ.toOrderHom.toFunctor.prod (reindex α (fun _ : Fin 1 => β)).toFunctor

private theorem flagRectangle_restrict {n' m' j' : ℕ}
    (α : SimplexCategory.mk m' ⟶ SimplexCategory.mk m)
    (β : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (γ : SimplexCategory.mk j' ⟶ SimplexCategory.mk j)
    (X : ComposableArrows (HorizontalFlags B w (verticalDegree n) 0 j) m) :
    flagRectangle B w (α.toOrderHom.toFunctor ⋙ X ⋙
      restrictHorizontalFlags B w (𝟙 _) (fun _ => β) γ) =
      rectangleRestrict α β γ ⋙ flagRectangle B w X := rfl

private theorem horizontalRectangle_restrict {n' m' j' : ℕ}
    (cof : Bool) (α : SimplexCategory.mk m' ⟶ SimplexCategory.mk m)
    (β : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (γ : SimplexCategory.mk j' ⟶ SimplexCategory.mk j)
    (X : ComposableArrows (Horizontal B w cof (verticalDegree n) m) j) :
    horizontalRectangle B w cof (γ.toOrderHom.toFunctor ⋙ X ⋙
      restrictHorizontal B w cof α (fun _ => β)) =
      rectangleRestrict α β γ ⋙ horizontalRectangle B w cof X := rfl

/-- Transpose the two string axes of the rectangular diagram. -/
def rectangleExchange (hw : MorphismProperty.isomorphisms V ≤ w) :
    nerveOfRows (flagRows B w) ≅ cylinderNerve B w true :=
  NatIso.ofComponents (fun p => Equiv.toIso
    { toFun := exchangeRectangle B w (m := p.2.unop.len) (n := p.2.unop.len) (j := p.1.unop.len)
      invFun := unexchangeRectangle B w hw
      left_inv := fun X => flagRectangle_injective B w
        ((unexchangeRectangle_spec B w hw _).trans (exchangeRectangle_spec B w X))
      right_inv := fun X => horizontalRectangle_injective B w true
        ((exchangeRectangle_spec B w _).trans (unexchangeRectangle_spec B w hw X)) })
    (by
      intro p q f
      apply ConcreteCategory.hom_ext
      intro X
      apply horizontalRectangle_injective B w true
      change horizontalRectangle B w true (exchangeRectangle B w (_ : ComposableArrows _ _)) =
        horizontalRectangle B w true
          (f.1.unop.toOrderHom.toFunctor ⋙ exchangeRectangle B w X ⋙
            restrictHorizontal B w true f.2.unop (fun _ => f.2.unop))
      rw [exchangeRectangle_spec, horizontalRectangle_restrict, exchangeRectangle_spec]
      exact flagRectangle_restrict B w f.2.unop f.2.unop f.1.unop X)

theorem rectangleExchange_spec (hw : MorphismProperty.isomorphisms V ≤ w) :
    IsRectangleExchange B w (rectangleExchange B w hw) :=
  fun _ X => exchangeRectangle_spec B w X

end RectangleExchange

/-- The exchange of string indices is a weak equivalence on the diagonal. -/
theorem rectangleExchange_weak
    {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    {B : ExactStructureData V} {U : ObjectProperty V} {W : WaldhausenStructure V}
    (P : Comparison B U W) :
    IsWeakEquivalence (bisimplicialRealization.map P.exchange.hom).hom :=
  weakTop_iso (bisimplicialRealization.mapIso P.exchange)

section IsomorphismRectangle

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (B : ExactStructureData V) (W : WaldhausenStructure V)

private abbrev IsoSimplex (n : ℕ) :=
  ComposableArrows (Horizontal B (MorphismProperty.isomorphisms V) false (verticalDegree n) 0) n

private def selectIndex {n : ℕ} (l : (Fin (n + 1) × Fin (n + 1)) →o Fin (n + 1)) :
    (Fin (n + 1) × GridIndex (verticalDegree n) n) ⥤
      Fin (n + 1) × GridIndex (verticalDegree n) 0 where
  obj p := (l (p.1, p.2.fst), ⟨0, p.2.snd⟩)
  map {p q} f := (homOfLE (l.monotone ⟨leOfHom f.1, (leOfHom f.2).1⟩),
    homOfLE ⟨le_rfl, (leOfHom f.2).2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

private def selectedRectangle {n : ℕ} (l : (Fin (n + 1) × Fin (n + 1)) →o Fin (n + 1))
    (X : IsoSimplex B n) :=
  selectIndex l ⋙ horizontalRectangle B (MorphismProperty.isomorphisms V) false X

private theorem selectedRectangle_grid {n : ℕ}
    (l : (Fin (n + 1) × Fin (n + 1)) →o Fin (n + 1)) (X : IsoSimplex B n)
    (a : Fin (n + 1)) :
    IsVerticalGrid B (verticalDegree n) n
      ((Functor.curry.obj (selectedRectangle B l X)).obj a) := by
  constructor
  · intro p k
    have h := (X.obj (l (a, p.fst))).obj.property.1 (⟨0, p.snd⟩) k
    suffices he : (line p k).toFunctor ⋙ (Functor.curry.obj (selectedRectangle B l X)).obj a =
        (line (⟨0, p.snd⟩ : GridIndex (verticalDegree n) 0) k).toFunctor ⋙
          (X.obj (l (a, p.fst))).obj.obj by rw [he]; exact h
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    simp [selectedRectangle, selectIndex, horizontalRectangle, gridForget, horizontalForget, line]
    rfl
  · intro p s t h
    have hh := (X.map (homOfLE (l.monotone (show (a, s) ≤ (a, t) from ⟨le_rfl, h⟩)))).property
      (⟨0, p⟩ : GridIndex (verticalDegree n) 0)
    simpa [selectedRectangle, selectIndex, horizontalRectangle, gridForget, horizontalForget,
      stringLine] using hh.1

private theorem selectedRectangle_weak {n : ℕ}
    (l : (Fin (n + 1) × Fin (n + 1)) →o Fin (n + 1)) (X : IsoSimplex B n)
    (a b : Fin (n + 1)) (f : a ⟶ b) (p : GridIndex (verticalDegree n) n) :
    W.weakEquivalences ((selectedRectangle B l X).map (CategoryTheory.Prod.mkHom f (𝟙 p))) ∧
      (false = true → ExactStructureData.IsFirstLeg B.IsConflation
        ((selectedRectangle B l X).map (CategoryTheory.Prod.mkHom f (𝟙 p)))) := by
  refine ⟨W.isomorphisms_le_weakEquivalences _ ?_, by simp⟩
  have hh := (X.map (homOfLE
    (l.monotone (show (a, p.fst) ≤ (b, p.fst) from ⟨leOfHom f, le_rfl⟩)))).property
      (⟨0, p.snd⟩ : GridIndex (verticalDegree n) 0)
  simpa [selectedRectangle, selectIndex, horizontalRectangle, gridForget, horizontalForget]
    using hh.1

private def selectIsoSimplex {n : ℕ}
    (l : (Fin (n + 1) × Fin (n + 1)) →o Fin (n + 1)) (X : IsoSimplex B n) :
    ComposableArrows (Horizontal B W.weakEquivalences false (verticalDegree n) n) n :=
  horizontalOfRectangle B W.weakEquivalences false (selectedRectangle B l X)
    (selectedRectangle_grid B l X) (selectedRectangle_weak B W l X)

private def intervalSelector {n : ℕ} (useHorizontal : Bool)
    (cut : Fin (n + 1) →o Fin 2) : (Fin (n + 1) × Fin (n + 1)) →o Fin (n + 1) := by
  let proj : (Fin (n + 1) × Fin (n + 1)) →o Fin (n + 1) :=
    if useHorizontal then OrderHom.fst else OrderHom.snd
  refine ⟨fun p => if cut (proj p) = 0 then min p.1 p.2 else proj p, ?_⟩
  intro p q h
  dsimp only
  have hproj := proj.monotone h
  by_cases hp : cut (proj p) = 0
  · rw [ite_eq_left hp]
    by_cases hq : cut (proj q) = 0
    · rw [ite_eq_left hq]
      exact min_le_min h.1 h.2
    · rw [ite_eq_right hq]
      have hmin : min p.1 p.2 ≤ proj p := by
        cases useHorizontal
        · exact min_le_right _ _
        · exact min_le_left _ _
      exact hmin.trans hproj
  · have hq : cut (proj q) ≠ 0 := fun hq =>
      hp (le_antisymm (hq ▸ cut.monotone hproj) (Fin.zero_le _))
    rw [ite_eq_right hp, ite_eq_right hq]
    exact hproj

private theorem intervalSelector_reindex {n k : ℕ}
    (α : Fin (k + 1) →o Fin (n + 1)) (s : Bool) (cut : Fin (n + 1) →o Fin 2)
    (a b : Fin (k + 1)) :
    α (intervalSelector s (cut.comp α) (a,b)) =
      intervalSelector s cut (α a, α b) := by
  cases s
  · change α (if cut (α b) = 0 then min a b else b) =
      (if cut (α b) = 0 then min (α a) (α b) else α b)
    split_ifs
    · exact α.monotone.map_min
    · rfl
  · change α (if cut (α a) = 0 then min a b else a) =
      (if cut (α a) = 0 then min (α a) (α b) else α a)
    split_ifs
    · exact α.monotone.map_min
    · rfl

end IsomorphismRectangle

section ConstantFlags

open Specs.RelativeFlags (constantActive constantActive_between constantActive_augmented IsRelativeDiagram)

private def stageAt {C : Type*} (z x : C) (a : Bool) : C :=
  match a with
  | .false => z
  | .true => x

private def stageArrow {C : Type*} [Category* C] [HasZeroMorphisms C]
    (z : C) {x y : C} (f : x ⟶ y) (a b : Bool) : stageAt z x a ⟶ stageAt z y b :=
  match a, b with
  | .false, .false => 0
  | .false, .true => 0
  | .true, .false => 0
  | .true, .true => f

private theorem stageArrow_comp {C : Type*} [Category* C] [HasZeroMorphisms C]
    (z : C) {x y t : C} (f : x ⟶ y) (g : y ⟶ t) (a b c : Bool)
    (h : a = true → c = true → b = true) :
    stageArrow z f a b ≫ stageArrow z g b c = stageArrow z (f ≫ g) a c := by
  cases a <;> cases b <;> cases c
  all_goals first
    | rfl
    | exact zero_comp
    | exact comp_zero
    | exact Bool.noConfusion (h rfl rfl)

private theorem map_stageArrow {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (z : C) {x y : C} (f : x ⟶ y) (a b : Bool) :
    HEq (F.map (stageArrow z f a b)) (stageArrow (F.obj z) (F.map f) a b) := by
  cases a <;> cases b
  all_goals first | rfl | exact heq_of_eq (F.map_zero _ _)

private def constantStages {C : Type*} [Category* C] [HasZeroMorphisms C]
    (z : C) (hz : IsZero z) (j : ℕ) : C ⥤ (Ar (j + 1) ⥤ C) where
  obj x :=
    { obj := fun p => stageAt z x (constantActive p)
      map := fun {p q} _ => stageArrow z (𝟙 x) (constantActive p) (constantActive q)
      map_id p := by
        cases h : constantActive p
        · exact hz.eq_of_src _ _
        · rfl
      map_comp f g := by
        symm
        simpa only [Category.id_comp] using
          stageArrow_comp z (𝟙 x) (𝟙 x) _ _ _
            (constantActive_between (leOfHom f) (leOfHom g)) }
  map f :=
    { app := fun p => stageArrow z f (constantActive p) (constantActive p)
      naturality := by
        intro a b h
        change stageArrow z (𝟙 _) (constantActive a) (constantActive b) ≫
          stageArrow z f (constantActive b) (constantActive b) =
          stageArrow z f (constantActive a) (constantActive a) ≫
            stageArrow z (𝟙 _) (constantActive a) (constantActive b)
        calc
          _ = stageArrow z f (constantActive a) (constantActive b) := by
            simpa only [Category.id_comp] using stageArrow_comp z (𝟙 _) f _ _ _ (fun _ h => h)
          _ = _ := by
            simpa only [Category.comp_id] using (stageArrow_comp z f (𝟙 _) _ _ _ (fun h _ => h)).symm }

  map_id x := by
    ext p
    change stageArrow z (𝟙 x) (constantActive p) (constantActive p) = 𝟙 _
    generalize constantActive p = b
    cases b
    · exact hz.eq_of_src _ _
    · rfl
  map_comp f g := by
    ext p
    exact (stageArrow_comp z f g _ _ _ (fun h _ => h)).symm

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

private theorem constantStages_exact (B : ExactStructureData V) (z : V) (hz : IsZero z)
    (j : ℕ) (x : V) : IsExactDiagram B ((constantStages z hz j).obj x) := by
  refine ⟨fun p => ?_, fun i j k h l => ?_⟩
  · simpa [constantStages, constantActive, stageAt] using hz
  · let a := constantActive (interval i j h)
    let b := constantActive (interval i k (h.trans l))
    let c := constantActive (interval j k l)
    change ∃ (e : stageArrow z (𝟙 x) a b ≫ stageArrow z (𝟙 x) b c = 0),
      B.IsConflation (ShortComplex.mk _ _ e)
    have hh : (a = false ∧ b = false ∧ c = false) ∨
        (a = true ∧ b = true ∧ c = false) ∨ (a = false ∧ b = true ∧ c = true) := by
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · by_cases hk : k = 0 <;> simp [a, b, c, constantActive, hi, hj, hk]
        · have hk : k ≠ 0 := fun hk => hj (le_antisymm (hk ▸ l) (Fin.zero_le _))
          simp [a, b, c, constantActive, hi, hj, hk]
      · have hj : j ≠ 0 := fun hj => hi (le_antisymm (hj ▸ h) (Fin.zero_le _))
        simp [a, b, c, constantActive, hi, hj]
    rcases hh with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> rw [ha, hb, hc]
    · exact ⟨zero_comp, ExactStructure.split_isConflation B
        ⟨ShortComplex.Splitting.ofIsZero _ hz hz hz⟩⟩
    · exact ⟨comp_zero, ExactStructure.split_isConflation B
        ⟨ShortComplex.Splitting.ofIsIsoOfIsZero _ (show IsIso (𝟙 x) from inferInstance) hz⟩⟩
    · exact ⟨zero_comp, ExactStructure.split_isConflation B
        ⟨ShortComplex.Splitting.ofIsZeroOfIsIso _ hz (show IsIso (𝟙 x) from inferInstance)⟩⟩

private def constantZeroGrid (B : ExactStructureData V) {n : ℕ} (z : V) (hz : IsZero z) :
    VerticalGrid B (verticalDegree n) 0 :=
  ⟨(Functor.const _).obj z,
    fun _ _ => ⟨fun _ => hz, fun _ _ _ _ _ =>
      ⟨hz.eq_of_src _ _, ExactStructure.split_isConflation B
        ⟨ShortComplex.Splitting.ofIsZero _ hz hz hz⟩⟩⟩,
    fun _ _ _ _ => inferInstanceAs (IsIso (𝟙 z))⟩

private theorem constantZeroGrid_isZero (B : ExactStructureData V) {n : ℕ} (z : V)
    (hz : IsZero z) : IsZero (constantZeroGrid B (n := n) z hz) := by
  apply IsZero.of_full_of_faithful_of_isZero (IsVerticalGrid B (verticalDegree n) 0).ι
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext p
  exact hz.eq_of_src _ _

private def constantArray (B : ExactStructureData V) (U : ObjectProperty V)
    (z : V) (hz : IsZero z) (hU : U z) {n j : ℕ} :
    VerticalGrid B (verticalDegree n) 0 ⥤ RelativeArray B U (verticalDegree n) 0 j where
  obj X :=
    let Z := constantZeroGrid B z hz
    ⟨(constantStages Z (constantZeroGrid_isZero B z hz) j).obj X, by
      intro p
      let L := (IsVerticalGrid B (verticalDegree n) 0).ι ⋙ (CategoryTheory.evaluation _ _).obj p
      have hl :
          (constantStages Z (constantZeroGrid_isZero B z hz) j).obj X ⋙ L =
            (constantStages z hz j).obj (X.obj.obj p) := by
        refine CategoryTheory.Functor.hext (fun a => ?_) ?_
        · cases h : constantActive a <;> simp only [Functor.comp_obj, constantStages, h, stageAt] <;> rfl
        · intro a b f
          letI : L.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
          change HEq (L.map (stageArrow Z (𝟙 X) (constantActive a) (constantActive b)))
            (stageArrow z (𝟙 (X.obj.obj p)) (constantActive a) (constantActive b))
          have h := map_stageArrow L Z (𝟙 X) (constantActive a) (constantActive b)
          rw [L.map_id] at h
          exact h
      change IsRelativeDiagram B U ((constantStages Z (constantZeroGrid_isZero B z hz) j).obj X ⋙ L)
      rw [hl]
      exact ⟨constantStages_exact B z hz j _, fun a ha => by
        have hh : constantActive a = false := by simp [constantActive, ha]
        simpa only [constantStages, hh, stageAt] using hU⟩⟩
  map f := ⟨(constantStages _ (constantZeroGrid_isZero B z hz) j).map f⟩
  map_id X := ObjectProperty.hom_ext _ ((constantStages _ (constantZeroGrid_isZero B z hz) j).map_id X)
  map_comp f g :=
    ObjectProperty.hom_ext _ ((constantStages _ (constantZeroGrid_isZero B z hz) j).map_comp f g)


private theorem natTrans_heq {C D : Type*} [Category* C] [Category* D]
    {F G F' G' : C ⥤ D} {a : F ⟶ G} {b : F' ⟶ G'} (hF : F = F') (hG : G = G')
    (h : ∀ p, HEq (a.app p) (b.app p)) : HEq a b := by
  subst F'
  subst G'
  apply heq_of_eq
  exact NatTrans.ext (funext fun p => eq_of_heq (h p))

private theorem stageAt_map {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {z x : C} {z' : D} (h : F.obj z = z') {a b : Bool} (e : a = b) :
    F.obj (stageAt z x a) = stageAt z' (F.obj x) b := by
  subst z'
  subst b
  cases a <;> rfl

private theorem stageArrow_map {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {z x y : C} {z' : D} (h : F.obj z = z') (f : x ⟶ y) {a a' b b' : Bool}
    (e : a = a') (e' : b = b') :
    HEq (F.map (stageArrow z f a b)) (stageArrow z' (F.map f) a' b') := by
  subst z'
  subst a'
  subst b'
  exact map_stageArrow F z f a b

private theorem constantStages_reindex {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {z : C} {z' : D} (hz : IsZero z) (hz' : IsZero z') (hF : F.obj z = z')
    {j k : ℕ} (γ : SimplexCategory.mk k ⟶ SimplexCategory.mk j) :
    constantStages z hz j ⋙
      (Functor.whiskeringLeft _ _ _).obj (arMap (Specs.RelativeFlags.augmented γ)).toFunctor ⋙
      (Functor.whiskeringRight _ _ _).obj F =
    F ⋙ constantStages z' hz' k := by
  have objEq (X : C) :
      (arMap (Specs.RelativeFlags.augmented γ)).toFunctor ⋙
        (constantStages z hz j).obj X ⋙ F = (constantStages z' hz' k).obj (F.obj X) := by
    refine CategoryTheory.Functor.hext (fun p => stageAt_map F hF (constantActive_augmented γ p)) ?_
    intro p q f
    change HEq (F.map (stageArrow z (𝟙 X) _ _)) (stageArrow z' (𝟙 (F.obj X)) _ _)
    rw [← F.map_id]
    exact stageArrow_map F hF _ (constantActive_augmented γ p) (constantActive_augmented γ q)
  refine CategoryTheory.Functor.hext objEq ?_
  intro X Y f
  apply natTrans_heq (objEq X) (objEq Y)
  intro p
  exact stageArrow_map F hF f (constantActive_augmented γ p) (constantActive_augmented γ p)

private def constantRowFunctor (B : ExactStructureData V) (U : ObjectProperty V)
    (W : WaldhausenStructure V) (hU : U W.zero) (n j : ℕ) :
    Horizontal B (MorphismProperty.isomorphisms V) false (verticalDegree n) 0 ⥤
      relativeRowCategory B U n j where
  obj X := ⟨(constantArray B U W.zero W.zeroIsZero hU).obj X.obj⟩
  map f := ⟨(constantArray B U W.zero W.zeroIsZero hU).map f.hom, by
    haveI (p : GridIndex (verticalDegree n) 0) : IsIso (f.hom.hom.app p) := (f.property p).1
    haveI : IsIso f.hom.hom := NatIso.isIso_of_isIso_app _
    haveI hf : IsIso f.hom := (isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)).1
      (inferInstanceAs (IsIso f.hom.hom))
    exact Functor.map_isIso (constantArray B U W.zero W.zeroIsZero hU) f.hom⟩

private def arrayForget (B : ExactStructureData V) (U : ObjectProperty V) (n j : ℕ) :
    relativeRowCategory B U n j ⥤ (Ar (j + 1) ⥤ VerticalGrid B (verticalDegree n) 0) :=
  wideSubcategoryInclusion (arrayIsos B U (verticalDegree n) 0 j) ⋙ (IsRelativeArray B U _ _ _).ι

private theorem arrayForget_obj_injective (B : ExactStructureData V) (U : ObjectProperty V)
    (n j : ℕ) : Function.Injective (arrayForget B U n j).obj := by
  rintro ⟨⟨X, hX⟩⟩ ⟨⟨Y, hY⟩⟩ h
  change X = Y at h
  subst Y
  rfl

private instance (B : ExactStructureData V) (U : ObjectProperty V) (n j : ℕ) :
    (arrayForget B U n j).Faithful where
  map_injective h := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ h)

/-- Insert the same vertical diagram in every horizontal stage. -/
def constantHorizontalRows (B : ExactStructureData V) (U : ObjectProperty V)
    (W : WaldhausenStructure V) (hU : U W.zero) :
    isoRows B ⟶ relativeRows B U where
  app p := (constantRowFunctor B U W hU p.2.unop.len p.1.unop.len).toCatHom
  naturality := by
    intro p q f
    rw [relativeRows_map]
    apply Cat.Hom.ext
    apply functor_comp_injective (arrayForget B U _ _) (arrayForget_obj_injective B U _ _)
    let G := restrictGrid B (𝟙 ⦋0⦌) (fun _ : Fin 1 => f.2.unop)
    haveI : G.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    let z := constantZeroGrid B (n := p.2.unop.len) W.zero W.zeroIsZero
    let z' := constantZeroGrid B (n := q.2.unop.len) W.zero W.zeroIsZero
    have hG : G.obj z = z' := rfl
    have h := constantStages_reindex G (constantZeroGrid_isZero B W.zero W.zeroIsZero)
      (constantZeroGrid_isZero B W.zero W.zeroIsZero) hG f.1.unop
    exact congrArg (fun k => horizontalForget B (MorphismProperty.isomorphisms V) false _ 0 ⋙ k) h.symm


private theorem stageAt_grid_obj (B : ExactStructureData V) (W : WaldhausenStructure V)
    {n : ℕ} (X : VerticalGrid B (verticalDegree n) 0) (a : Bool)
    (t : GridIndex (verticalDegree n) 0) :
    (stageAt (constantZeroGrid B W.zero W.zeroIsZero) X a).obj.obj t =
      if a then X.obj.obj t else W.zero := by
  cases a <;> rfl

private theorem stageArrow_grid_zero (B : ExactStructureData V) (W : WaldhausenStructure V)
    {n : ℕ} (X : VerticalGrid B (verticalDegree n) 0) (a b : Bool)
    {s t : GridIndex (verticalDegree n) 0} (g : s ⟶ t) (h : a = false ∨ b = false) :
    HEq ((stageArrow (constantZeroGrid B W.zero W.zeroIsZero) (𝟙 X) a b).hom.app s ≫
        (stageAt (constantZeroGrid B W.zero W.zeroIsZero) X b).obj.map g)
      (0 : (if a then X.obj.obj s else W.zero) ⟶ (if b then X.obj.obj t else W.zero)) := by
  cases a <;> cases b
  all_goals first
    | exact heq_of_eq zero_comp
    | simp at h

theorem constantHorizontalRows_spec (B : ExactStructureData V) (U : ObjectProperty V)
    (W : WaldhausenStructure V) (hU : U W.zero) :
    IsConstantFlagMap B U W.zero (constantHorizontalRows B U W hU) := by
  intro p X
  dsimp only
  let Z := constantZeroGrid B (n := p.2.unop.len) W.zero W.zeroIsZero
  refine ⟨fun a t => ?_, fun a b f s t g => ⟨?_, ?_⟩, fun X' f a t => ⟨?_, ?_⟩⟩
  · exact stageAt_grid_obj B W X.obj _ t
  · intro ha hb
    change HEq ((stageArrow Z (𝟙 X.obj) (constantActive a) (constantActive b)).hom.app s ≫
      (stageAt Z X.obj (constantActive b)).obj.map g) (X.obj.obj.map g)
    rw [ha, hb]
    simp [stageAt, stageArrow]
  · exact fun h => stageArrow_grid_zero B W X.obj _ _ g h
  · intro h
    change HEq ((stageArrow Z f.hom (constantActive a) (constantActive a)).hom.app t) _
    rw [h]
    rfl
  · intro h
    change HEq ((stageArrow Z f.hom (constantActive a) (constantActive a)).hom.app t) _
    rw [h]
    rfl
end ConstantFlags

section SimplicialHomotopies

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (B : ExactStructureData V) (W : WaldhausenStructure V)

private theorem selectIndex_restrict {n k : ℕ}
    (α : SimplexCategory.mk k ⟶ SimplexCategory.mk n) (s : Bool) (cut : Fin (n + 1) →o Fin 2) :
    selectIndex (intervalSelector s (cut.comp α.toOrderHom)) ⋙ rectangleRestrict (𝟙 _) α α =
      rectangleRestrict α α α ⋙ selectIndex (intervalSelector s cut) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro p
    exact Prod.ext (intervalSelector_reindex α.toOrderHom s cut p.1 p.2.fst) rfl
  · intro p q f
    apply CategoryTheory.Prod.hom_ext <;> apply Subsingleton.elim

/-- With vertical degree equal to the isomorphism-nerve degree, the common
rectangle at time zero uses the earlier vertex of the two string indices. -/
def rectangleHomotopy (s : Bool) :
    bisimplicialDiagonal.obj (isoNerve B) ⊗ Δ[1] ⟶
      bisimplicialDiagonal.obj (cylinderNerve B W.weakEquivalences false) where
  app _ := ↾fun p =>
    selectIsoSimplex B W (intervalSelector s (SSet.stdSimplex.asOrderHom p.2)) p.1
  naturality := by
    intro p q α
    apply ConcreteCategory.hom_ext
    intro x
    let cut := SSet.stdSimplex.asOrderHom x.2
    let X : IsoSimplex B p.unop.len := x.1
    let T := restrictHorizontal B (MorphismProperty.isomorphisms V) false
      (𝟙 ⦋0⦌) (fun _ : Fin 1 => α.unop)
    apply horizontalRectangle_injective B W.weakEquivalences false
    change horizontalRectangle B W.weakEquivalences false
        (selectIsoSimplex B W (intervalSelector s (cut.comp α.unop.toOrderHom))
          (α.unop.toOrderHom.toFunctor ⋙ X ⋙ T)) =
      horizontalRectangle B W.weakEquivalences false
        (α.unop.toOrderHom.toFunctor ⋙ selectIsoSimplex B W (intervalSelector s cut) X ⋙
          restrictHorizontal B W.weakEquivalences false α.unop (fun _ => α.unop))
    rw [horizontalRectangle_restrict, selectIsoSimplex, horizontalRectangle_ofRectangle,
      selectIsoSimplex, horizontalRectangle_ofRectangle]
    unfold selectedRectangle T
    rw [horizontalRectangle_restrict, ← CategoryTheory.Functor.assoc,
      selectIndex_restrict, CategoryTheory.Functor.assoc]

private theorem rectangleHomotopy_zero :
    SSet.ι₀ ≫ rectangleHomotopy B W false = SSet.ι₀ ≫ rectangleHomotopy B W true := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨⟨n⟩⟩ := n
  change selectIsoSimplex B W
      (intervalSelector false (SSet.stdSimplex.asOrderHom ((SSet.ι₀.app _ x).2))) x =
    selectIsoSimplex B W
      (intervalSelector true (SSet.stdSimplex.asOrderHom ((SSet.ι₀.app _ x).2))) x
  rfl

open KTheoryFoundations.Topology (topologicalCylinderEnd)

private theorem cylinderEnd_weak (X : TopCat.{u}) (s : unitInterval) :
    IsWeakEquivalence (topologicalCylinderEnd X s).hom := by
  apply weakEquivalence_of_homotopyInverse
  refine ⟨ContinuousMap.fst, ⟨ContinuousMap.Homotopy.refl _⟩, ?_⟩
  let homotopy : C(unitInterval × (X × unitInterval), X × unitInterval) :=
    ⟨fun p => (p.2.1, Set.Icc.convexComb s p.2.2 p.1), by fun_prop⟩
  exact ⟨⟨homotopy, fun p => Prod.ext rfl (Set.Icc.convexComb_zero _ _),
    fun p => Prod.ext rfl (Set.Icc.convexComb_one _ _)⟩⟩

theorem simplicialEnds_weak (X : SSet.{u}) :
    IsWeakEquivalence (realization.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1])).hom ∧
      IsWeakEquivalence (realization.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1])).hom := by
  obtain ⟨e, h₀, h₁, _⟩ := exists_realizationCylinderIso X
  have hh₀ : realization.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) =
      topologicalCylinderEnd (realization.obj X) 0 ≫ e.inv := by rw [← h₀, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hh₁ : realization.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) =
      topologicalCylinderEnd (realization.obj X) 1 ≫ e.inv := by rw [← h₁, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [hh₀, hh₁]
  exact ⟨weakTop_comp (cylinderEnd_weak _ _) (weakTop_iso e.symm),
    weakTop_comp (cylinderEnd_weak _ _) (weakTop_iso e.symm)⟩

end SimplicialHomotopies

section FirstRows

open private compareRelativeRows compareRelativeRows_isEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.ComplexCylinderComparison

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  (B : ExactStructureData V) (U : ObjectProperty V) (W : WaldhausenStructure V)

/-- The first-row functors are the actual restriction to the stages of the flag. -/
def firstRows (hU : ∀ S : ShortComplex V, B.IsConflation S →
    (W.weakEquivalences S.f ↔ U S.X₃)) :
    relativeRows B U ⟶ flagRows B W.weakEquivalences where
  app p := (compareRelativeRows B (verticalDegree p.2.unop.len) 0 p.1.unop.len U
    W.weakEquivalences W.isomorphisms_le_weakEquivalences hU).toCatHom
  naturality := by
    intro p q f
    rw [relativeRows_map]
    rfl

theorem firstRows_equivalence (hU : ∀ S : ShortComplex V, B.IsConflation S →
    (W.weakEquivalences S.f ↔ U S.X₃)) (p : Degrees) :
    ((firstRows B U W hU).app p).toFunctor.IsEquivalence :=
  compareRelativeRows_isEquivalence B _ _ _ U W.weakEquivalences W.isomorphisms_le_weakEquivalences hU

private theorem relativeRow_constActive {j : ℕ} (a : Fin (j + 1)) :
    Specs.RelativeFlags.constantActive (relativeRow j a) = true := by
  simp [relativeRow, row, Specs.RelativeFlags.constantActive]

private theorem rectangleHomotopy_one_vertical :
    SSet.ι₁ ≫ rectangleHomotopy B W true = enlarge B W ≫ diagonalMap (constantVertical B W) := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro X
  obtain ⟨⟨n⟩⟩ := p
  apply horizontalRectangle_injective B W.weakEquivalences false
  change horizontalRectangle B W.weakEquivalences false
      (selectIsoSimplex B W (intervalSelector true
        (SSet.stdSimplex.asOrderHom ((SSet.ι₁.app _ X).2))) X) = _
  rw [selectIsoSimplex, horizontalRectangle_ofRectangle]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro p q f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem rectangleHomotopy_one_horizontal
    (hz : U W.zero)
    (hU : ∀ S : ShortComplex V, B.IsConflation S → (W.weakEquivalences S.f ↔ U S.X₃)) :
    SSet.ι₁ ≫ rectangleHomotopy B W false =
      diagonalMap (nerveOfRowsMap (constantHorizontalRows B U W hz) ≫
        nerveOfRowsMap (firstRows B U W hU) ≫
        (rectangleExchange B W.weakEquivalences W.isomorphisms_le_weakEquivalences).hom ≫
        cylinderInclusion B W) := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro X
  obtain ⟨⟨n⟩⟩ := p
  let xf := X ⋙ ((constantHorizontalRows B U W hz ≫ firstRows B U W hU).app (op ⦋n⦌, op ⦋n⦌)).toFunctor
  apply horizontalRectangle_injective B W.weakEquivalences false
  change horizontalRectangle B W.weakEquivalences false
      (selectIsoSimplex B W (intervalSelector false
        (SSet.stdSimplex.asOrderHom ((SSet.ι₁.app _ X).2))) X) =
    horizontalRectangle B W.weakEquivalences true (exchangeRectangle B W.weakEquivalences xf)
  rw [selectIsoSimplex, horizontalRectangle_ofRectangle, exchangeRectangle_spec]
  refine CategoryTheory.Functor.hext (fun p => ?_) ?_
  · change _ = (stageAt (constantZeroGrid B W.zero W.zeroIsZero)
      (X.obj p.2.fst).obj (Specs.RelativeFlags.constantActive (relativeRow n p.1))).obj.obj _
    rw [relativeRow_constActive]
    rfl
  · rintro ⟨a,p⟩ ⟨b,q⟩ ⟨f,g⟩
    let d : p.fst ⟶ q.fst := homOfLE (leOfHom g).1
    let k : (⟨0, p.snd⟩ : GridIndex (verticalDegree n) 0) ⟶ ⟨0, q.snd⟩ :=
      homOfLE ⟨le_rfl, (leOfHom g).2⟩
    let e := (X.map d).hom.hom.app (⟨0, p.snd⟩ : GridIndex (verticalDegree n) 0)
    apply heq_of_eq
    change e ≫ (X.obj q.fst).obj.obj.map k =
      e ≫ 𝟙 _ ≫ (X.obj q.fst).obj.obj.map k
    rw [Category.id_comp]

end FirstRows

section Naturality

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  {V' : Type u} [Category.{v} V'] [Preadditive V'] [HasFiniteBiproducts V']
  {B : ExactStructureData V} {B' : ExactStructureData V'}
  {U : ObjectProperty V} {U' : ObjectProperty V'}
  {W : WaldhausenStructure V} {W' : WaldhausenStructure V'}
  (F : Entrywise B U W B' U' W')

private theorem constantHorizontalRows_natural (hz : U W.zero) (hz' : U' W'.zero) :
    constantHorizontalRows B U W hz ≫ F.relativeRows =
      F.isoRows ≫ constantHorizontalRows B' U' W' hz' := by
  apply NatTrans.ext
  funext p
  apply Cat.Hom.ext
  apply functor_comp_injective (arrayForget B' U' _ _) (arrayForget_obj_injective B' U' _ _)
  let G := F.grid (n := p.2.unop.len) (m := 0)
  letI := F.additive
  haveI : G.PreservesZeroMorphisms := ⟨fun X Y => by
    apply ObjectProperty.hom_ext
    ext a
    exact F.functor.map_zero _ _⟩
  let z := constantZeroGrid B (n := p.2.unop.len) W.zero W.zeroIsZero
  let z' := constantZeroGrid B' (n := p.2.unop.len) W'.zero W'.zeroIsZero
  have hG : G.obj z = z' := by
    apply ObjectProperty.FullSubcategory.ext
    refine CategoryTheory.Functor.ext (fun _ => F.zero) ?_
    intro x y f
    change F.functor.map (𝟙 W.zero) = eqToHom F.zero ≫ 𝟙 W'.zero ≫ eqToHom F.zero.symm
    simp
  have h := constantStages_reindex G (constantZeroGrid_isZero B W.zero W.zeroIsZero)
    (constantZeroGrid_isZero B' W'.zero W'.zeroIsZero) hG (𝟙 (unop p.1))
  rw [Specs.RelativeFlags.augmented_id] at h
  exact congrArg (fun k => horizontalForget B (MorphismProperty.isomorphisms V) false _ 0 ⋙ k) h

private theorem firstRows_natural
    (hU : ∀ S : ShortComplex V, B.IsConflation S → (W.weakEquivalences S.f ↔ U S.X₃))
    (hU' : ∀ S : ShortComplex V', B'.IsConflation S → (W'.weakEquivalences S.f ↔ U' S.X₃)) :
    firstRows B U W hU ≫ F.flagRows = F.relativeRows ≫ firstRows B' U' W' hU' := rfl

private theorem horizontalRectangle_postcomp {n m j : ℕ} (cof : Bool)
    (X : ComposableArrows (Horizontal B W.weakEquivalences cof (verticalDegree n) m) j) :
    horizontalRectangle B' W'.weakEquivalences cof (X ⋙ F.horizontal F.weak cof) =
      horizontalRectangle B W.weakEquivalences cof X ⋙ F.functor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  rintro ⟨i,p⟩ ⟨j,q⟩ ⟨f,g⟩
  apply heq_of_eq
  exact (F.functor.map_comp _ _).symm

private theorem flagRectangle_postcomp (p : Degrees) (X : (nerveOfRows (flagRows B W.weakEquivalences)).obj p) :
    flagRectangle B' W'.weakEquivalences ((nerveOfRowsMap F.flagRows).app p X) =
      flagRectangle B W.weakEquivalences X ⋙ F.functor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  rintro ⟨i,p⟩ ⟨j,q⟩ ⟨f,g⟩
  apply heq_of_eq
  change F.functor.map _ ≫ (F.functor.map _ ≫ F.functor.map _) = F.functor.map (_ ≫ (_ ≫ _))
  simp only [F.functor.map_comp]
  rfl

private theorem exchange_natural :
    (rectangleExchange B W.weakEquivalences W.isomorphisms_le_weakEquivalences).hom ≫ F.cylinder true =
      nerveOfRowsMap F.flagRows ≫
        (rectangleExchange B' W'.weakEquivalences W'.isomorphisms_le_weakEquivalences).hom := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro X
  apply horizontalRectangle_injective B' W'.weakEquivalences true
  change horizontalRectangle B' W'.weakEquivalences true
      (exchangeRectangle B W.weakEquivalences X ⋙ F.horizontal F.weak true) =
    horizontalRectangle B' W'.weakEquivalences true
      (exchangeRectangle B' W'.weakEquivalences ((nerveOfRowsMap F.flagRows).app p X))
  rw [horizontalRectangle_postcomp, exchangeRectangle_spec, exchangeRectangle_spec, flagRectangle_postcomp]

private theorem rectangleHomotopy_natural (s : Bool) :
    rectangleHomotopy B W s ≫ diagonalMap (F.cylinder false) =
      (diagonalMap (nerveOfRowsMap F.isoRows) ⊗ₘ 𝟙 (Δ[1] : SSet.{max u v})) ≫
        rectangleHomotopy B' W' s := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro x
  let l := intervalSelector s (SSet.stdSimplex.asOrderHom x.2)
  apply horizontalRectangle_injective B' W'.weakEquivalences false
  change horizontalRectangle B' W'.weakEquivalences false
      (selectIsoSimplex B W l x.1 ⋙ F.horizontal F.weak false) =
    horizontalRectangle B' W'.weakEquivalences false (selectIsoSimplex B' W' l _)
  rw [horizontalRectangle_postcomp, selectIsoSimplex, selectIsoSimplex,
    horizontalRectangle_ofRectangle, horizontalRectangle_ofRectangle]
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  rintro ⟨i,p⟩ ⟨j,q⟩ ⟨f,g⟩
  apply heq_of_eq
  change F.functor.map (_ ≫ _) = F.functor.map _ ≫ F.functor.map _
  exact F.functor.map_comp _ _

end Naturality

open private quasiIso_f_of_acyclic from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes

/-- The same construction applies to bounded complexes and to bounded acyclic
complexes using their ambient quasi-isomorphisms. -/
def boundedComparisonFamily : BoundedComparisonFamily.{u,v,u',v'} := by
  intro E _ _ _ A _ _ D i h a
  letI := h.additive
  intro _ B hB W hW
  let U := acyclicObjects i a
  have hz : U W.zero := HomologicalComplex.acyclic_of_isZero _
    ((inclusion i none a).map_isZero W.zeroIsZero)
  have hU (S : ShortComplex (Complexes i none a)) (hS : B.IsConflation S) :
      W.weakEquivalences S.f ↔ U S.X₃ := by
    rw [hB] at hS
    rw [hW]
    have hS' := (conflation_iff h S).mp hS
    exact ⟨hS'.acyclic_X₃, quasiIso_f_of_acyclic hS'⟩
  obtain ⟨hw₁, hw₂⟩ := cylinderMapsWeak h a B hB W hW
  obtain ⟨he₀, he₁⟩ := simplicialEnds_weak (bisimplicialDiagonal.obj (isoNerve B))
  exact
    { constantRows := constantHorizontalRows B U W hz
      constantRows_spec := constantHorizontalRows_spec B U W hz
      firstRow := firstRows B U W hU
      firstRow_spec := fun _ => rfl
      firstRow_equivalence := firstRows_equivalence B U W hU
      exchange := rectangleExchange B W.weakEquivalences W.isomorphisms_le_weakEquivalences
      exchange_spec := rectangleExchange_spec B W.weakEquivalences W.isomorphisms_le_weakEquivalences
      firstRow_weak := nerveOfRows_weak _ (firstRows_equivalence B U W hU)
      inclusion_weak := hw₁
      constantVertical_weak := hw₂
      compatibility :=
        { middle := SSet.ι₀ ≫ rectangleHomotopy B W false
          toFirst := rectangleHomotopy B W false
          toSecond := rectangleHomotopy B W true
          first_zero := rfl
          second_zero := (rectangleHomotopy_zero B W).symm
          first_one := rectangleHomotopy_one_horizontal B U W hz hU
          second_one := rectangleHomotopy_one_vertical B W
          zero_weak := he₀
          one_weak := he₁ } }

theorem naturalBoundedComparison : NaturalBoundedComparison.{u,v,u',v'} := by
  refine ⟨boundedComparisonFamily, ?_⟩
  intro E E' _ _ _ _ _ _ A A' _ _ _ _ D D' i i' h h' a a'
  letI := h.additive
  letI := h'.additive
  intro _ _ B B' hB hB' W W' hW hW' F
  refine ⟨constantHorizontalRows_natural F _ _, firstRows_natural F _ _, exchange_natural F,
    rfl, rfl, rfl, ?_, rectangleHomotopy_natural F false, rectangleHomotopy_natural F true⟩
  change (SSet.ι₀ ≫ rectangleHomotopy B W false) ≫ diagonalMap (F.cylinder false) =
    diagonalMap (nerveOfRowsMap F.isoRows) ≫ SSet.ι₀ ≫ rectangleHomotopy B' W' false
  rw [Category.assoc, rectangleHomotopy_natural, ← Category.assoc]
  rfl

section NormalizedInclusion

open private acyclic_of_iso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes

/-- The full acyclic inclusion, followed by target zero normalization, is
entrywise exact and strictly preserves the chosen zeros. The underlying
inclusion is specified by its commuting triangle of complex diagrams. -/
def normalizedAcyclicEntrywise
    {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) :
    letI := h.additive
    ∀ [HasFiniteBiproducts (BoundedAcyclic i)] [HasFiniteBiproducts (Bounded i)]
      (B : ExactStructureData (BoundedAcyclic i)) (B' : ExactStructureData (Bounded i)),
      B.IsConflation = conflations D → B'.IsConflation = conflations D →
      ∀ (W : WaldhausenStructure (BoundedAcyclic i)) (W' : WaldhausenStructure (Bounded i)),
        W.weakEquivalences = BoundedComplexes.w → W'.weakEquivalences = BoundedComplexes.w →
        ∀ (I : BoundedAcyclic i ⥤ Bounded i),
          I ⋙ (objects i none false).ι = (objects i none true).ι →
          {F : Entrywise B (acyclicObjects i true) W B' (acyclicObjects i false) W' //
            F.functor = I ⋙ normalizeZeros W'} := by
  letI := h.additive
  intro _ _ B B' hB hB' W W' hW hW' I hI
  let N := normalizeZeros W'
  haveI : (I ⋙ (objects i none false).ι).Additive := by
    rw [hI]
    infer_instance
  haveI : I.Additive := Functor.additive_of_comp_faithful I (objects i none false).ι
  haveI : N.Additive := by
    constructor
    intro X Y f g
    simp [N, normalizeZeros, Preadditive.add_comp, Preadditive.comp_add]
  have hI' : I ⋙ inclusion i none false = inclusion i none true :=
    congrArg (fun F => F ⋙ ambient i) hI
  let e : 𝟭 (Bounded i) ≅ N := NatIso.ofComponents (normalizationIso W') (by
    intro X Y f
    simp [N, normalizeZeros])
  refine ⟨⟨I ⋙ N, inferInstance, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro S hS
    apply B'.conflation_of_iso (S.mapNatIso (Functor.isoWhiskerLeft I e))
    rw [hB']
    apply (conflation_iff h _).mpr
    rw [← ShortComplex.map_comp]
    change (S.map (I ⋙ inclusion i none false)).ShortExact
    exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso (eqToIso hI'))).mpr
      ((conflation_iff h S).mp (hB ▸ hS))
  · intro X hX
    have hX' : ((inclusion i none false).obj (I.obj X)).Acyclic := by
      change ((I ⋙ inclusion i none false).obj X).Acyclic
      rw [hI']
      exact hX
    exact acyclic_of_iso ((inclusion i none false).mapIso (normalizationIso W' (I.obj X))) hX'
  · intro X Y f hf
    have hwf : W'.weakEquivalences (I.map f) := by
      rw [hW', BoundedComplexes.w]
      change QuasiIso ((I ⋙ inclusion i none false).map f)
      rw [hI']
      rw [hW] at hf
      exact hf
    exact (normalize_isExact W').2.2.1 (I.map f) hwf
  · change normalizedObj W' (I.obj W.zero) = W'.zero
    simp [normalizedObj, I.map_isZero W.zeroIsZero]


/-- Apply target zero normalization to the full acyclic inclusion. -/
def canonicalAcyclicEntrywise
    {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) :
    letI := h.additive
    ∀ [HasFiniteBiproducts (BoundedAcyclic i)] [HasFiniteBiproducts (Bounded i)]
      (B : ExactStructureData (BoundedAcyclic i)) (B' : ExactStructureData (Bounded i)),
      B.IsConflation = conflations D → B'.IsConflation = conflations D →
      ∀ (W : WaldhausenStructure (BoundedAcyclic i)) (W' : WaldhausenStructure (Bounded i)),
        W.weakEquivalences = BoundedComplexes.w → W'.weakEquivalences = BoundedComplexes.w →
        let I := ObjectProperty.ιOfLE (show objects i none true ≤ objects i none false from
          fun _ hX => ⟨hX.1, by simp⟩)
        {F : Entrywise B (acyclicObjects i true) W B' (acyclicObjects i false) W' //
          F.functor = I ⋙ normalizeZeros W'} := by
  letI := h.additive
  intro _ _ B B' hB hB' W W' hW hW'
  exact normalizedAcyclicEntrywise h B B' hB hB' W W' hW hW' _ rfl

end NormalizedInclusion
end KTheoryFoundations.Complexes.LocalizationCylinderNerves
