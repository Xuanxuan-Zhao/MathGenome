/-
The multifork argument below is adapted from Mathlib/CategoryTheory/Sites/Limits.lean.
Copyright (c) 2021 Adam Topaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SheafLimits
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Sites
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Pointwise
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits

open CategoryTheory CategoryTheory.Limits Opposite

namespace JointFoundations.FND08
open CategoryTheory.Sheaf

universe i j u v w
variable {K : Type i} [Category.{j} K] {C : Type u} [Category.{v} C]
  {J : GrothendieckTopology C}

-- Adapted from Mathlib's Sheaf.isLimitMultiforkOfIsLimit (Sites/Limits).
-- Only evaluation on this particular diagram needs to preserve its limit.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem sheafOfEvaluatedLimit {D : Type*} [Category* D]
    (F : K ⥤ Sheaf J D) (E : Cone (F ⋙ sheafToPresheaf J D))
    (hE : IsLimit E)
    [∀ X, PreservesLimit (F ⋙ sheafToPresheaf J D) ((evaluation Cᵒᵖ D).obj X)] :
    Presheaf.IsSheaf J E.pt := by
  rw [Presheaf.isSheaf_iff_multifork]
  intro X W
  refine ⟨?_⟩
  exact Multifork.IsLimit.mk _
    (fun S => (isLimitOfPreserves ((evaluation Cᵒᵖ D).obj (op X)) hE).lift <|
      multiforkEvaluationCone F E X W S)
    (by
      intro S i
      apply (isLimitOfPreserves ((evaluation Cᵒᵖ D).obj (op i.Y)) hE).hom_ext
      intro k
      dsimp [Multifork.ofι]
      erw [Category.assoc, (E.π.app k).naturality]
      dsimp
      rw [← Category.assoc]
      erw [(isLimitOfPreserves ((evaluation Cᵒᵖ D).obj (op X)) hE).fac
        (multiforkEvaluationCone F E X W S)]
      dsimp [multiforkEvaluationCone, Presheaf.isLimitOfIsSheaf]
      rw [Presheaf.IsSheaf.amalgamate_map])
    (by
      intro S m hm
      apply (isLimitOfPreserves ((evaluation Cᵒᵖ D).obj (op X)) hE).hom_ext
      intro k
      dsimp
      erw [(isLimitOfPreserves ((evaluation Cᵒᵖ D).obj (op X)) hE).fac]
      apply Presheaf.IsSheaf.hom_ext (F.obj k).2 W
      intro i
      dsimp only [multiforkEvaluationCone, Presheaf.isLimitOfIsSheaf]
      rw [(F.obj k).property.amalgamate_map]
      dsimp [Multifork.ofι]
      change _ = S.ι i ≫ _
      erw [← hm, Category.assoc, ← (E.π.app k).naturality, Category.assoc]
      rfl)

private theorem liftSheafCone (F : K ⥤ Sheaf J (Type w))
    (s : Cone (F ⋙ sheafToPresheaf J (Type w))) (hs : IsLimit s)
    (h : Presheaf.IsSheaf J s.pt) :
    ∃ t : Cone F, (sheafToPresheaf J (Type w)).mapCone t = s ∧ Nonempty (IsLimit t) := by
  let t : Cone F := {
    pt := ⟨s.pt, h⟩
    π := {
      app k := ObjectProperty.homMk (s.π.app k)
      naturality := by
        intro k l f
        apply (sheafToPresheaf J (Type w)).map_injective
        exact s.π.naturality f
    }
  }
  exact ⟨t, rfl, ⟨isLimitOfReflects (sheafToPresheaf J (Type w)) (c := t) hs⟩⟩

theorem sheafLimits : Specs.JointFoundations.FND08.SheafLimits.{i,j,u,v,w} := by
  intro K _ C _ J F U ev h
  obtain ⟨⟨s, hs, _⟩, lim, p⟩ := pointwiseLimits (F ⋙ U)
    (fun X => limit.cone ((F ⋙ U) ⋙ ev.obj X)) (fun X => limit.isLimit _)
  obtain ⟨ls⟩ := lim s hs
  have lift (r : Cone (F ⋙ U)) (lr : IsLimit r) :
      Specs.JointFoundations.FND08.SiteSheaf J r.pt ∧
      ∃ t : Cone F, U.mapCone t = r ∧ Nonempty (IsLimit t) := by
    have hr := sheafOfEvaluatedLimit F r lr
    exact ⟨(siteSheaf_iff J _).mpr hr, liftSheafCone F r lr hr⟩
  obtain ⟨t, ht, ⟨lt⟩⟩ := (lift s ls).2
  have lmap : IsLimit (U.mapCone t) := ht.symm ▸ ls
  exact ⟨⟨⟨⟨t, lt⟩⟩⟩, preservesLimit_of_preserves_limit_cone lt lmap, p, lift⟩

theorem smallSheafLimits : Specs.JointFoundations.FND08.SmallSheafLimits.{u,v,w} := by
  intro K _ C _ J F
  obtain ⟨h, p, e, _⟩ := sheafLimits J F (fun X => by infer_instance)
  exact ⟨h, p, e⟩

end JointFoundations.FND08
