import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Pointwise
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe i w a b u v
variable {J : Type i} [Category.{w} J] {A : Type a} [Category.{b} A]
  {C : Type u} [Category.{v} C]

-- Naturality of the universal comparison forces equality on arrows.
private theorem comparison {F G : A ⥤ C} (m : F ⟶ G)
    (h : ∀ x, F.obj x = G.obj x) (hm : ∀ x, m.app x = eqToHom (h x)) :
    ∃ e : F = G, m = eqToHom e := by
  have e : F = G := by
    refine Functor.ext h ?_
    intro X Y f
    rw [← cancel_mono (eqToHom (h Y)), ← hm Y, m.naturality f, hm X, hm Y,
      Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact ⟨e, NatTrans.ext (funext fun x => (hm x).trans (eqToHom_app e x).symm)⟩

private theorem liftEqual {K : J ⥤ C} {s t : Cone K} (h : s = t) (l : IsLimit t) :
    l.lift s = eqToHom (congrArg Cone.pt h) := by
  subst s
  apply l.hom_ext
  intro j
  rw [l.fac, eqToHom_refl, Category.id_comp]

private theorem coneEqual {K : J ⥤ C} (s t : Cone K) (l : IsLimit t)
    (h : ∃ e : s.pt = t.pt, l.lift s = eqToHom e) : s = t := by
  obtain ⟨X, p⟩ := s
  obtain ⟨Y, q⟩ := t
  obtain ⟨e, he⟩ := h
  change X = Y at e
  subst Y
  have hp : p = q := by
    ext j
    have hf := l.fac ⟨X, p⟩ j
    rw [he, eqToHom_refl, Category.id_comp] at hf
    exact hf.symm
  rw [hp]

theorem pointwiseLimits : Specs.JointFoundations.FND08.PointwiseLimits.{i,w,a,b,u,v} := by
  intro J _ A _ C _ D c hc
  let d : ∀ x, LimitCone (D.flip.obj x) := fun x => ⟨c x, hc x⟩
  let t := combineCones D d
  have ht (x : A) : ((evaluation A C).obj x).mapCone t = c x := rfl
  have l (x : A) : IsLimit (((evaluation A C).obj x).mapCone t) := hc x
  let L := evaluationJointlyReflectsLimits t l
  refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
  · intro s hs
    have e (x : A) := (hs x).trans (ht x).symm
    apply coneEqual s t L
    exact comparison (L.lift s) (fun x => congrArg Cone.pt (e x))
      (fun x => liftEqual (e x) (l x))
  · intro s hs
    exact ⟨evaluationJointlyReflectsLimits s fun x => (hs x).symm ▸ hc x⟩
  · intro x
    exact preservesLimit_of_preserves_limit_cone L (l x)

private theorem descEqual {K : J ⥤ C} {s t : Cocone K} (h : s = t) (l : IsColimit t) :
    l.desc s = eqToHom (congrArg Cocone.pt h.symm) := by
  subst s
  apply l.hom_ext
  intro j
  rw [l.fac, eqToHom_refl, Category.comp_id]

private theorem coconeEqual {K : J ⥤ C} (s t : Cocone K) (l : IsColimit t)
    (h : ∃ e : t.pt = s.pt, l.desc s = eqToHom e) : s = t := by
  obtain ⟨X, p⟩ := s
  obtain ⟨Y, q⟩ := t
  obtain ⟨e, he⟩ := h
  change Y = X at e
  subst Y
  have hp : p = q := by
    ext j
    have hf := l.fac ⟨X, p⟩ j
    rw [he, eqToHom_refl, Category.comp_id] at hf
    exact hf.symm
  rw [hp]

theorem pointwiseColimits : Specs.JointFoundations.FND08.PointwiseColimits.{i,w,a,b,u,v} := by
  intro J _ A _ C _ D c hc
  let d : ∀ x, ColimitCocone (D.flip.obj x) := fun x => ⟨c x, hc x⟩
  let t := combineCocones D d
  have ht (x : A) : ((evaluation A C).obj x).mapCocone t = c x := rfl
  have l (x : A) : IsColimit (((evaluation A C).obj x).mapCocone t) := hc x
  let L := evaluationJointlyReflectsColimits t l
  refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
  · intro s hs
    have e (x : A) := (hs x).trans (ht x).symm
    apply coconeEqual s t L
    exact comparison (L.desc s) (fun x => congrArg Cocone.pt (e x).symm)
      (fun x => descEqual (e x) (l x))
  · intro s hs
    exact ⟨evaluationJointlyReflectsColimits s fun x => (hs x).symm ▸ hc x⟩
  · intro x
    exact preservesColimit_of_preserves_colimit_cocone L (l x)

end JointFoundations.FND08
