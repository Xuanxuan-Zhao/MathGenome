import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.DerivedAdjunction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.DerivedHom
import Batteries.Tactic.OpenPrivate

open CategoryTheory HomotopicalAlgebra DerivedFormalization.Model Opposite
open Specs.JointFoundations.FND08.DerivedAdjunction

namespace JointFoundations.FND08.DerivedAdjunction
universe v₁ v₂ u₁ u₂

open private homBifunctor adjunctionOfHomBifunctor adjunctionOfHomBifunctor_homEquiv from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.DerivedAdjunction

/-- Extend a comparison while retaining its components on the original objects. -/
private theorem extendIso {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (q : A ⥤ B) (W : MorphismProperty A) [q.IsLocalization W]
    (S T : B ⥤ E) (e : q ⋙ S ≅ q ⋙ T) :
    ∃ i : S ≅ T, ∀ X, i.hom.app (q.obj X) = e.hom.app X := by
  let h := Localization.fullyFaithfulWhiskeringLeft q W E
  refine ⟨h.preimageIso (X := S) (Y := T) e, fun X => ?_⟩
  exact NatTrans.congr_app (h.map_preimage (X := S) (Y := T) e.hom) X

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {U : D ⥤ C}
  {adj : L ⊣ U} {c : Replacement C} {d : Replacement D}

set_option backward.isDefEq.respectTransparency false in
private theorem extendHom (t : Specs.JointFoundations.FND08.DerivedHom.Data adj c d) :
    ∃ a : t.F ⊣ t.G, ∀ (X : C) (Y : D)
      (k : t.F.obj (c.localization.obj X) ⟶ d.localization.obj Y),
      a.homEquiv _ _ k = t.H X Y k := by
  have hc := (D03_01.localization c).1
  have hd := (D03_01.localization d).1
  let q := c.localization.op.prod d.localization
  let S := homBifunctor.{v₁} t.F (𝟭 _)
  let T := homBifunctor.{v₂} (𝟭 _) t.G
  let e : q ⋙ S ≅ q ⋙ T := NatIso.ofComponents (fun X =>
    (Equiv.ulift.trans ((t.H X.1.unop X.2).trans Equiv.ulift.symm)).toIso) (by
      intro X Y m
      apply ConcreteCategory.hom_ext
      intro k
      exact congrArg ULift.up (t.naturality m.1.unop m.2 k.down))
  obtain ⟨i, hi⟩ := extendIso q ((weakEquivalences C).op.prod (weakEquivalences D)) S T e
  refine ⟨adjunctionOfHomBifunctor i, ?_⟩
  intro X Y k
  rw [adjunctionOfHomBifunctor_homEquiv]
  exact congrArg (fun z => z.down) (types_congr_hom (hi (op X, Y)) (ULift.up k))

set_option backward.isDefEq.respectTransparency false in
theorem derivedAdjunction :
    Specs.JointFoundations.FND08.DerivedAdjunction.derivedAdjunction.{v₁,v₂,u₁,u₂} := by
  intro C D _ _ _ _ L U adj h c d
  obtain ⟨t⟩ := DerivedHom.derivedHom adj h c d
  obtain ⟨a, ha⟩ := extendHom t
  refine ⟨⟨t.F, t.G, t.a, t.b, a, ?_⟩⟩
  intro X Y f k hk
  rw [← t.I_hom] at hk
  have rep : k = t.a.hom.app X ≫ d.localization.map f ≫ t.I.inv.app Y := by
    rw [← Category.assoc, ← hk, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  simp only [Functor.id_obj]
  rw [← t.P_hom, ha X Y k, rep, t.formula X Y f]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

end JointFoundations.FND08.DerivedAdjunction
