import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SheafLimits
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Pointwise
import Mathlib.CategoryTheory.Limits.Types.Colimits

open CategoryTheory CategoryTheory.Limits
namespace JointFoundations.FND08

universe i j u v w

private theorem reflectCocone {K : Type i} [Category.{j} K]
    {P S : Type*} [Category* P] [Category* S]
    {A : P ⥤ S} {U : S ⥤ P} [U.Full] [U.Faithful] (adj : A ⊣ U)
    (F : K ⥤ S) (s : Cocone (F ⋙ U)) (hs : IsColimit s) :
    ∃ t : Cocone F, Nonempty (IsColimit t) ∧
      ∃ e : t.pt = A.obj s.pt, ∀ k,
        U.map (t.ι.app k ≫ eqToHom e) = s.ι.app k ≫ adj.unit.app s.pt := by
  let t : Cocone F := {
    pt := A.obj s.pt
    ι := {
      app k := U.preimage (s.ι.app k ≫ adj.unit.app s.pt)
      naturality := by
        intro k l f
        apply U.map_injective
        erw [Functor.const_obj_map, Category.comp_id, Functor.map_comp,
          Functor.map_preimage, Functor.map_preimage]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj.unit.app s.pt) (s.w f))
    }
  }
  have leg (k : K) : U.map (t.ι.app k) = s.ι.app k ≫ adj.unit.app s.pt :=
    U.map_preimage _
  refine ⟨t, ⟨?_⟩, rfl, fun k => by rw [eqToHom_refl, Category.comp_id, leg]⟩
  refine {
    desc := fun r => (adj.homEquiv s.pt r.pt).symm (hs.desc (U.mapCocone r))
    fac := ?_
    uniq := ?_
  }
  · intro r k
    apply U.map_injective
    rw [Functor.map_comp, leg, Category.assoc]
    change s.ι.app k ≫ (adj.homEquiv s.pt r.pt)
      ((adj.homEquiv s.pt r.pt).symm (hs.desc (U.mapCocone r))) = _
    rw [Equiv.apply_symm_apply]
    exact hs.fac (U.mapCocone r) k
  · intro r m hm
    apply (adj.homEquiv s.pt r.pt).injective
    rw [Equiv.apply_symm_apply]
    apply hs.hom_ext
    intro k
    rw [hs.fac]
    change s.ι.app k ≫ adj.unit.app s.pt ≫ U.map m = U.map (r.ι.app k)
    rw [← Category.assoc, ← leg, ← Functor.map_comp, hm]

theorem sheafColimits : Specs.JointFoundations.FND08.SheafColimits.{i,j,u,v,w} := by
  intro K _ C _ J F h
  let U := sheafToPresheaf J (Type (max u v w))
  let ev := evaluation Cᵒᵖ (Type (max u v w))
  obtain ⟨⟨s, hs, _⟩, colim, p⟩ := pointwiseColimits (F ⋙ U)
    (fun X => colimit.cocone ((F ⋙ U) ⋙ ev.obj X)) (fun X => colimit.isColimit _)
  obtain ⟨ls⟩ := colim s hs
  obtain ⟨_, ⟨adj, unit⟩, _⟩ := doublePlusReflection.{w,v,u} J
  obtain ⟨t, ⟨lt⟩, _⟩ := reflectCocone adj F s ls
  refine ⟨HasColimit.mk ⟨s, ls⟩, p, HasColimit.mk ⟨t, lt⟩, ?_⟩
  intro r lr
  obtain ⟨q, lq, e, legs⟩ := reflectCocone adj F r lr
  exact ⟨q, lq, e, fun k => (legs k).trans (congrArg (r.ι.app k ≫ ·) (unit r.pt))⟩

theorem smallSheafColimits : Specs.JointFoundations.FND08.SmallSheafColimits.{u,v,w} := by
  intro K _ C _ J F
  exact sheafColimits.{max u v w,max u v w,u,v,w} J F (fun _ => by infer_instance)

theorem limitsAndColimitsOfSheaves :
    Specs.JointFoundations.FND08.LimitsAndColimitsOfSheaves.{i,j,u,v,w} :=
  ⟨sheafLimits, smallSheafLimits, sheafColimits, smallSheafColimits⟩

end JointFoundations.FND08
