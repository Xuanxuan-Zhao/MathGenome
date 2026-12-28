import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_02

open CategoryTheory
namespace JointFoundations.FND08
universe u v w z

-- CoreHomEquiv records left naturality of the inverse and right naturality
-- of the forward bijection. Adjunction records the two triangle equations.
theorem adjunction_presentations :
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    (F : A ⥤ B) (U : B ⥤ A),
    ∃ e : (F ⊣ U) ≃ Adjunction.CoreHomEquiv F U,
      (∀ a, (e a).homEquiv = a.homEquiv) ∧
      (∀ h, e.symm h = Adjunction.mkOfHomEquiv h) := by
  intro A _ B _ F U
  let toHom : (F ⊣ U) → Adjunction.CoreHomEquiv F U := fun a =>
    { homEquiv := a.homEquiv
      homEquiv_naturality_left_symm := a.homEquiv_naturality_left_symm
      homEquiv_naturality_right := a.homEquiv_naturality_right }
  have left : Function.LeftInverse Adjunction.mkOfHomEquiv toHom := by
    intro a
    apply Adjunction.ext
    ext X
    exact a.homEquiv_id X
  have right : Function.RightInverse Adjunction.mkOfHomEquiv toHom := by
    intro h
    have he : (toHom (Adjunction.mkOfHomEquiv h)).homEquiv = h.homEquiv :=
      Adjunction.mkOfHomEquiv_homEquiv h
    generalize toHom (Adjunction.mkOfHomEquiv h) = k at he ⊢
    cases k
    cases h
    cases he
    rfl
  exact ⟨⟨toHom, Adjunction.mkOfHomEquiv, left, right⟩, fun _ => rfl, fun _ => rfl⟩

theorem adjunction_formulas :
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ X Y (f : F.obj X ⟶ Y), a.homEquiv X Y f = a.unit.app X ≫ U.map f) ∧
    (∀ X Y (g : X ⟶ U.obj Y), (a.homEquiv X Y).symm g = F.map g ≫ a.counit.app Y) ∧
    (∀ X, a.homEquiv X (F.obj X) (𝟙 _) = a.unit.app X) ∧
    (∀ Y, (a.homEquiv (U.obj Y) Y).symm (𝟙 _) = a.counit.app Y) := by
  intro A _ B _ F U a
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, a.homEquiv_id, a.homEquiv_symm_id⟩

theorem adjunction_representations :
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ X, ∃ c : (U ⋙ coyoneda.obj (Opposite.op X)).CorepresentableBy (F.obj X),
      ∀ Y, c.homEquiv (Y := Y) = a.homEquiv X Y) ∧
    (∀ Y, ∃ r : (F.op ⋙ yoneda.obj Y).RepresentableBy (U.obj Y),
      ∀ X, r.homEquiv (X := X) = (a.homEquiv X Y).symm) := by
  intro A _ B _ F U a
  exact ⟨fun X => ⟨a.corepresentableBy X, fun _ => rfl⟩,
    fun Y => ⟨a.representableBy Y, fun _ => rfl⟩⟩

theorem preorder_adjunction :
  ∀ {P : Type u} {Q : Type w} [Preorder P] [Preorder Q],
    (∀ (F : P ⥤ Q) (U : Q ⥤ P), Nonempty (F ⊣ U) ↔ GaloisConnection F.obj U.obj) ∧
    (∀ (l : P → Q) (r : Q → P), GaloisConnection l r ↔
      ∃ (F : P ⥤ Q) (U : Q ⥤ P), F.obj = l ∧ U.obj = r ∧ Nonempty (F ⊣ U)) := by
  intro P Q _ _
  constructor
  · intro F U
    refine ⟨fun ⟨a⟩ => a.gc, fun h => ⟨Adjunction.mkOfHomEquiv ?_⟩⟩
    exact {
      homEquiv := fun X Y =>
        { toFun := fun f => homOfLE ((h X Y).mp f.le)
          invFun := fun g => homOfLE ((h X Y).mpr g.le)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  · intro l r
    constructor
    · intro h
      exact ⟨h.monotone_l.functor, h.monotone_u.functor, rfl, rfl, ⟨h.adjunction⟩⟩
    · rintro ⟨F, U, rfl, rfl, ⟨a⟩⟩
      exact a.gc

end JointFoundations.FND08
