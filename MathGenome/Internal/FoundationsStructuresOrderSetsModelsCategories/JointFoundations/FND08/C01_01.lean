import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_01

open CategoryTheory Opposite
namespace JointFoundations.FND08.C01_01
universe v u

theorem categoryLaws :
  ∀ (C : Type u) [Category.{v} C],
    (∀ {X Y : C} (f : X ⟶ Y), 𝟙 X ≫ f = f ∧ f ≫ 𝟙 Y = f) ∧
    (∀ {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
      (f ≫ g) ≫ h = f ≫ (g ≫ h)) := by
  intro C inst
  exact ⟨fun f => ⟨Category.id_comp f, Category.comp_id f⟩, fun f g h => Category.assoc f g h⟩

theorem oppositeLaws :
  ∀ (C : Type u) [Category.{v} C],
    Function.Bijective (op : C → Cᵒᵖ) ∧
    (∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => f.op)) ∧
    (∀ X : C, (𝟙 X).op = 𝟙 (op X)) ∧
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).op = g.op ≫ f.op) := by
  intro C inst
  refine ⟨⟨fun _ _ h => congrArg unop h, fun X => ⟨X.unop, rfl⟩⟩, ?_, fun _ => rfl,
    fun _ _ => rfl⟩
  intro X Y
  exact ⟨fun _ _ h => congrArg Quiver.Hom.unop h, fun f => ⟨f.unop, rfl⟩⟩

theorem doubleOpposite :
  ∀ (C : Type u) [Category.{v} C],
    (∀ X : C, (op (op X)).unop.unop = X) ∧
    (∀ X : Cᵒᵖᵒᵖ, op (op X.unop.unop) = X) ∧
    (∀ {X Y : C} (f : X ⟶ Y), f.op.op.unop.unop = f) ∧
    (∀ {X Y : Cᵒᵖᵒᵖ} (f : X ⟶ Y), f.unop.unop.op.op = f) ∧
    (∀ X : C, (𝟙 (op (op X))).unop.unop = 𝟙 X) ∧
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      (f.op.op ≫ g.op.op).unop.unop = f ≫ g) := by
  intro C inst
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩

theorem uniqueInverse :
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y) [IsIso f],
    ∃! g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y := by
  intro C inst X Y f hf
  refine ⟨inv f, ⟨IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩, ?_⟩
  intro g hg
  exact (cancel_epi f).mp (hg.1.trans (IsIso.hom_inv_id f).symm)

theorem cancellation :
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y),
    (Mono f ↔ ∀ {W : C} (a b : W ⟶ X), a ≫ f = b ≫ f → a = b) ∧
    (Epi f ↔ ∀ {Z : C} (a b : Y ⟶ Z), f ≫ a = f ≫ b → a = b) := by
  intro C inst X Y f
  constructor
  · exact ⟨fun _ {_} _ _ h => (cancel_mono f).mp h, fun h => ⟨h⟩⟩
  · exact ⟨fun _ {_} _ _ h => (cancel_epi f).mp h, fun h => ⟨h⟩⟩

theorem isoMonoEpi :
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y) [IsIso f],
    Mono f ∧ Epi f := by
  intro C inst X Y f hf
  exact ⟨inferInstance, inferInstance⟩

theorem compositionClosure :
  ∀ (C : Type u) [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    (Mono f → Mono g → Mono (f ≫ g)) ∧ (Epi f → Epi g → Epi (f ≫ g)) := by
  intro C inst X Y Z f g
  constructor <;> intro hf hg <;> infer_instance

theorem oppositeCancellation :
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y),
    (Epi f.op ↔ Mono f) ∧ (Mono f.op ↔ Epi f) := by
  intro C inst X Y f
  exact ⟨op_epi_iff f, op_mono_iff f⟩

theorem posetCategory :
  ∀ (P : Type u) [PartialOrder P],
    (∀ x y : P, Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ x ≤ y)) ∧
    (∀ x : P, homOfLE (le_refl x) = 𝟙 x) ∧
    (∀ {x y z : P} (h : x ≤ y) (k : y ≤ z),
      homOfLE h ≫ homOfLE k = homOfLE (h.trans k)) ∧
    (∀ x y : P, Subsingleton (op x ⟶ op y) ∧ (Nonempty (op x ⟶ op y) ↔ y ≤ x)) := by
  intro P inst
  refine ⟨fun x y => ⟨inferInstance, ?_⟩, fun _ => rfl, fun _ _ => rfl, ?_⟩
  · exact ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩
  · intro x y
    exact ⟨⟨fun a b => congrArg Quiver.Hom.op (Subsingleton.elim a.unop b.unop)⟩,
      fun ⟨f⟩ => leOfHom f.unop, fun h => ⟨(homOfLE h).op⟩⟩

theorem monoidCategory :
  ∀ (M : Type u) [m : Monoid M],
    (∀ X : SingleObj M, X = SingleObj.star M) ∧
    (∀ X Y : SingleObj M, (X ⟶ Y) = M) ∧
    (∀ X : SingleObj M, 𝟙 X = (1 : M)) ∧
    (∀ {X Y Z : SingleObj M} (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ g = (g : M) * (f : M)) ∧
    ((∀ (X Y : SingleObj M) (f : X ⟶ Y), IsIso f) ↔ ∃ G : Group M, G.toMonoid = m) := by
  intro M m
  refine ⟨fun _ => Subsingleton.elim _ _, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl, ?_⟩
  constructor
  · intro h
    have units : ∀ a : M, IsUnit a := by
      intro a
      obtain ⟨⟨b, hba, hab⟩⟩ := h (SingleObj.star M) (SingleObj.star M) a
      exact ⟨⟨a, b, hab, hba⟩, rfl⟩
    exact ⟨groupOfIsUnit units, rfl⟩
  · rintro ⟨G, rfl⟩ X Y f
    exact ⟨⟨(f : M)⁻¹, inv_mul_cancel (f : M), mul_inv_cancel (f : M)⟩⟩

end JointFoundations.FND08.C01_01
