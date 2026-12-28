import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiberedData

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open Specs.JointFoundations.FND08.Fibered
namespace JointFoundations.FND08.Fibered
noncomputable section
universe t v w u z
variable {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  {p : E ⥤ C} {A B D : C}

abbrev CartesianLift (p : E ⥤ C) {A B : C} (f : A ⟶ B) {x y : E} (a : x ⟶ y) :=
  IsStronglyCartesian p f a

section
variable (R : System p) (h : Coherent R) {ι : Type t} {S : C} {X : ι → C}
  {f : ∀ i, X i ⟶ S} (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-- The diagonal and triple equations are the two pullHom' fields.
Mathlib derives IsIso for each overlap map from these equations. -/
abbrev Data := Specs.JointFoundations.FND08.Fibered.Data R h sq tr

/-- Pull back along the family and evaluate the comparison maps on the overlaps. -/
abbrev restriction : p.Fiber S ⥤ Data R h sq tr :=
  Specs.JointFoundations.FND08.Fibered.restriction R h sq tr
end

private lemma cancelLift {f : A ⟶ B} {x y : p.Fiber A} {b : E} (d : y.1 ⟶ b)
    (hd : IsStronglyCartesian p f d) (a a' : x ⟶ y)
    (h : a.1 ≫ d = a'.1 ≫ d) : a = a' := by
  have := a.2
  have := a'.2
  exact Fiber.hom_ext (IsCartesian.ext p f d a.1 a'.1 h)

theorem compareChoices : Choices.{v,w,u,z} := by
  intro C _ E _ p A B f x y b a d ha hd
  let e := IsCartesian.domainUniqueUpToIso p f d a
  let i : x ≅ y :=
    { hom := ⟨e.hom, inferInstanceAs (IsHomLift p (𝟙 A)
        (IsCartesian.domainUniqueUpToIso p f d a).hom)⟩
      inv := ⟨e.inv, inferInstanceAs (IsHomLift p (𝟙 A)
        (IsCartesian.domainUniqueUpToIso p f d a).inv)⟩
      hom_inv_id := Fiber.hom_ext e.hom_inv_id
      inv_hom_id := Fiber.hom_ext e.inv_hom_id }
  have hi : i.hom.1 ≫ d = a := IsCartesian.fac p f d a
  exact ⟨i, hi, fun j hj => Iso.ext (cancelLift d hd j.hom i.hom (hj.trans hi.symm))⟩

private lemma val_comp {x y z : p.Fiber A} (a : x ⟶ y) (b : y ⟶ z) :
    (a ≫ b).1 = a.1 ≫ b.1 := rfl
private lemma val_id (x : p.Fiber A) : (𝟙 x : x ⟶ x).1 = 𝟙 x.1 := rfl

theorem compareFunctors : NaturalChoices.{v,w,u,z} := by
  intro C _ E _ p A B f L K
  choose e he hu using fun x => compareChoices p f (x := L.F.obj x) (y := K.F.obj x)
    (L.π x) (K.π x) (L.cart x) (K.cart x)
  refine ⟨NatIso.ofComponents e ?_, he, ?_⟩
  · intro x y a
    apply cancelLift _ (K.cart y)
    simp only [val_comp, Category.assoc, he, K.natural, L.natural]
    rw [← Category.assoc, he]
  · intro j hj
    apply Iso.ext
    apply NatTrans.ext
    funext x
    exact cancelLift _ (K.cart x) _ _ ((hj x).trans (he x).symm)

private def identityLifts (p : E ⥤ C) (A : C) : Lifts p (𝟙 A) where
  F := 𝟭 _
  π x := 𝟙 x.1
  cart x := by
    have : IsHomLift p (𝟙 A) (Iso.refl x.1).hom := IsHomLift.id x.2
    exact IsStronglyCartesian.of_iso p (𝟙 A) (Iso.refl x.1)
  natural a := by simp

private def composite {f : A ⟶ B} {g : B ⟶ D} (L : Lifts p f) (K : Lifts p g) :
    Lifts p (f ≫ g) where
  F := K.F ⋙ L.F
  π x := L.π (K.F.obj x) ≫ K.π x
  cart x := by
    have := L.cart (K.F.obj x)
    have := K.cart x
    infer_instance
  natural {x y} a := by
    dsimp
    rw [← Category.assoc, L.natural, Category.assoc, K.natural, Category.assoc]

private def chosen (p : E ⥤ C) [p.IsFibered] (f : A ⟶ B) : Lifts p f := by
  let F : p.Fiber B → p.Fiber A := fun x => ⟨_, IsPreFibered.pullbackObj_proj x.2 f⟩
  let π : ∀ x : p.Fiber B, (F x).1 ⟶ x.1 := fun x => IsPreFibered.pullbackMap x.2 f
  have c (x) : IsStronglyCartesian p f (π x) :=
    IsFibered.isStronglyCartesian_of_isCartesian p f (IsPreFibered.pullbackMap x.2 f)
  have lift (x y : p.Fiber B) (a : x ⟶ y) : IsHomLift p f (π x ≫ a.1) := by
    have := a.2
    have := c x
    infer_instance
  let m : ∀ {x y : p.Fiber B}, (x ⟶ y) → (F x ⟶ F y) :=
    fun {x y} a => ⟨IsCartesian.map p f (π y) (π x ≫ a.1), by infer_instance⟩
  have hm {x y : p.Fiber B} (a : x ⟶ y) : (m a).1 ≫ π y = π x ≫ a.1 :=
    IsCartesian.fac p f _ _
  refine ⟨{ obj := F, map := m, map_id := ?_, map_comp := ?_ }, π, c, hm⟩
  · intro x
    apply cancelLift _ (c x)
    simp [hm, val_id]
  · intro x y z a b
    apply cancelLift _ (c z)
    rw [hm, val_comp, val_comp, Category.assoc, hm, ← Category.assoc (m a).1, hm, Category.assoc]

theorem existence : Existence.{v,w,u,z} := by
  intro C _ E _ p h
  let := IsFibered.of_exists_isStronglyCartesian (p := p) h
  refine ⟨{ L := chosen p
            unit := fun A => (compareFunctors (chosen p (𝟙 A)) (identityLifts p A)).choose
            mul := fun f g => (compareFunctors (chosen p (f ≫ g))
              (composite (chosen p f) (chosen p g))).choose
            unit_fac := ?_
            mul_fac := ?_ }⟩
  · intro A x
    simpa [identityLifts] using
      (compareFunctors (chosen p (𝟙 A)) (identityLifts p A)).choose_spec.1 x
  · intro A B D f g x
    exact (compareFunctors (chosen p (f ≫ g)) (composite (chosen p f) (chosen p g))).choose_spec.1 x

private lemma overEq (R : System p) (f g : A ⟶ B) (h : f = g) (x : p.Fiber B)
    (a : (R.L f).F.obj x ⟶ (R.L g).F.obj x)
    (ha : a.1 ≫ (R.L g).π x = (R.L f).π x) :
    a = eqToHom (by rw [h]) := by
  subst g
  apply cancelLift _ ((R.L f).cart x)
  simp [ha, val_id]

private lemma inv_fac (R : System p) (f : A ⟶ B) (g : B ⟶ D) (x : p.Fiber D) :
    ((R.mul f g).inv.app x).1 ≫ (R.L (f ≫ g)).π x =
      (R.L f).π ((R.L g).F.obj x) ≫ (R.L g).π x := by
  rw [← R.mul_fac f g x, ← Category.assoc, ← val_comp, Iso.inv_hom_id_app, val_id,
    Category.id_comp]

theorem coherence : Coherence.{v,w,u,z} := by
  intro C _ E _ p R
  constructor
  · intro W X Y Z f g h
    ext1
    simp [two, action]
    apply NatTrans.ext
    funext x
    simp
    apply overEq R _ _ (Category.assoc h.unop g.unop f.unop).symm x
    simp only [val_comp, Category.assoc, inv_fac]
    rw [← Category.assoc ((R.mul h.unop g.unop).inv.app _).1, inv_fac, Category.assoc ((R.L h.unop).π _),
      ← Category.assoc ((R.L h.unop).F.map _).1, Lifts.natural, Category.assoc,
      R.mul_fac, R.mul_fac]
  · intro X Y f
    ext1
    simp [two, one, action]
    apply NatTrans.ext
    funext x
    simp
    apply overEq R _ _ (Category.comp_id f.unop) x
    rw [val_comp, Category.assoc, Lifts.natural, R.unit_fac, R.mul_fac]
  · intro X Y f
    ext1
    simp [two, one, action]
    apply NatTrans.ext
    funext x
    simp
    apply overEq R _ _ (Category.id_comp f.unop) x
    rw [val_comp, Category.assoc, R.unit_fac, R.mul_fac]

end
end JointFoundations.FND08.Fibered
