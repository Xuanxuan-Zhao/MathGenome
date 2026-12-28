import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Quillen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.DerivedAdjunction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

open CategoryTheory HomotopicalAlgebra DerivedFormalization.Model
open Specs.JointFoundations.FND08.DerivedAdjunction

namespace JointFoundations.FND08.Quillen
universe w v₁ v₂ u₁ u₂

private theorem sandwich {A : Type*} [Category* A] {X Y Z T : A}
    (i : X ⟶ Y) (f : Y ⟶ Z) (j : Z ⟶ T) [IsIso i] [IsIso j] :
    IsIso (i ≫ f ≫ j) ↔ IsIso f :=
  (isIso_comp_left_iff _ _).trans (isIso_comp_right_iff _ _)

private theorem criterion {C D A B : Type*} [Category* C] [Category* D]
    [Category* A] [Category* B] (p : C ⥤ A) (q : D ⥤ B) [p.EssSurj] [q.EssSurj]
    {F : A ⥤ B} {G : B ⥤ A} (a : F ⊣ G) :
    F.IsEquivalence ↔ ∀ X Y (k : F.obj (p.obj X) ⟶ q.obj Y),
      IsIso k ↔ IsIso (a.homEquiv _ _ k) := by
  constructor
  · intro h X Y k
    have : G.IsEquivalence := a.isEquivalence_right_of_isEquivalence_left
    rw [a.homEquiv_unit, isIso_comp_left_iff]
    exact ⟨fun _ => inferInstance, fun _ => isIso_of_reflects_iso k G⟩
  · intro h
    have allMaps (X : A) (Y : B) (k : F.obj X ⟶ Y) :
        IsIso k ↔ IsIso (a.homEquiv X Y k) := by
      let e := p.objObjPreimageIso X
      let i := q.objObjPreimageIso Y
      have t := h _ _ (F.map e.hom ≫ k ≫ i.inv)
      rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right,
        sandwich, sandwich] at t
      exact t
    have (X : A) : IsIso (a.unit.app X) := by
      rw [← a.homEquiv_id]
      exact (allMaps X (F.obj X) (𝟙 _)).mp inferInstance
    have (Y : B) : IsIso (a.counit.app Y) := by
      rw [← a.homEquiv_symm_id]
      apply (allMaps (G.obj Y) Y ((a.homEquiv _ Y).symm (𝟙 _))).mpr
      rw [Equiv.apply_symm_apply]
      infer_instance
    exact a.toEquivalence.isEquivalence_functor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {U : D ⥤ C}
  {adj : L ⊣ U} {c : Replacement C} {d : Replacement D}

set_option backward.isDefEq.respectTransparency false in
private theorem compareTests (t : Data adj c d) (X : C) (Y : D)
    (f : L.obj (c.Q.obj X) ⟶ d.R.obj Y)
    (k : t.F.obj (c.localization.obj X) ⟶ d.localization.obj Y)
    (hk : k ≫ d.localization.map (d.i.app Y) = t.a.hom.app X ≫ d.localization.map f) :
    (IsIso k ↔ IsIso (t.derived.homEquiv _ _ k)) ↔
      (weakEquivalences D f ↔ weakEquivalences C (adj.homEquiv _ _ f)) := by
  have := ((D03_01.localization d).2 _).mpr (d.trivialCofibration Y).2
  have := ((D03_01.localization c).2 _).mpr (c.trivialFibration X).2
  apply iff_congr
  · rw [← isIso_comp_right_iff k (d.localization.map (d.i.app Y)), hk,
      isIso_comp_left_iff, (D03_01.localization d).2]
  · have he := t.formula X Y f k hk
    simp only [Functor.id_obj] at he
    rw [← sandwich (c.localization.map (c.p.app X)) _ (t.b.hom.app Y),
      he, (D03_01.localization c).2]

private theorem weakSandwich (r : Replacement C) {X Y Z T : C}
    (i : X ⟶ Y) (f : Y ⟶ Z) (j : Z ⟶ T)
    (hi : weakEquivalences C i) (hj : weakEquivalences C j) :
    weakEquivalences C (i ≫ f ≫ j) ↔ weakEquivalences C f := by
  obtain ⟨_, e⟩ := D03_01.localization r
  have := (e i).mpr hi
  have := (e j).mpr hj
  rw [← e, ← e f, Functor.map_comp, Functor.map_comp, sandwich]

set_option backward.isDefEq.respectTransparency false in
theorem isEquivalence_iff (h : IsQuillen adj) (t : Data adj c d) :
    t.F.IsEquivalence ↔
      ∀ (A : C) (B : D) [IsCofibrant A] [IsFibrant B] (f : L.obj A ⟶ B),
        weakEquivalences D f ↔ weakEquivalences C (adj.homEquiv A B f) := by
  have := (D03_01.localization c).1
  have := (D03_01.localization d).1
  have := Localization.essSurj c.localization (weakEquivalences C)
  have := Localization.essSurj d.localization (weakEquivalences D)
  rw [criterion c.localization d.localization t.derived]
  constructor
  · intro H A B _ _ f
    have := c.cofibrant A
    have := d.fibrant B
    have hp := h.map_weakEquivalence_cofibrant (X' := A) (c.p.app A) (c.trivialFibration A).2
    have hi := h.map_weakEquivalence_fibrant (Y := B) (d.i.app B) (d.trivialCofibration B).2
    let g : L.obj (c.Q.obj A) ⟶ d.R.obj B := L.map (c.p.app A) ≫ f ≫ d.i.app B
    have := ((D03_01.localization d).2 _).mpr (d.trivialCofibration B).2
    let k : t.F.obj (c.localization.obj A) ⟶ d.localization.obj B :=
      (t.a.hom.app A ≫ d.localization.map g) ≫ inv (d.localization.map (d.i.app B))
    have test := (compareTests t A B g k (by simp only [k, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id])).mp (H A B k)
    unfold g at test
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
      weakSandwich d _ _ _ hp (d.trivialCofibration B).2,
      weakSandwich c _ _ _ (c.trivialFibration A).2 hi] at test
    exact test
  · intro H X Y k
    have := c.cofibrant X
    have := h.isCofibrant_obj (c.cofibrant X)
    have := d.fibrant Y
    obtain ⟨φ, hφ⟩ := D03_01.naturalHom d
    obtain ⟨hb, hm, _⟩ := hφ (L.obj (c.Q.obj X)) (d.R.obj Y)
    obtain ⟨z, hz⟩ := hb.surjective (t.a.inv.app X ≫ k ≫ d.localization.map (d.i.app Y))
    obtain ⟨f, rfl⟩ := z.mk_surjective
    rw [hm] at hz
    refine (compareTests t X Y f k ?_).mpr (H _ _ f)
    rw [hz, Iso.hom_inv_id_app_assoc]

theorem quillen : Specs.JointFoundations.FND08.Quillen.quillen.{w,v₁,v₂,u₁,u₂} := by
  intro C D _ _ W Cof Fib V Cof' Fib' hc hd
  obtain ⟨m, hw, hco, hfi, ⟨c⟩⟩ := D03_01.replacements C W Cof Fib hc
  obtain ⟨n, hv, hco', hfi', ⟨d⟩⟩ := D03_01.replacements D V Cof' Fib' hd
  refine ⟨m, n, hw, hco, hfi, hv, hco', hfi', c, d, ?_⟩
  intro L U adj
  refine ⟨DerivedHom.quillen_iff_right adj, fun h => ?_⟩
  obtain ⟨t⟩ := DerivedAdjunction.derivedAdjunction adj h c d
  refine ⟨t, ?_⟩
  rw [← hw, ← hv]
  exact isEquivalence_iff h t

end JointFoundations.FND08.Quillen
