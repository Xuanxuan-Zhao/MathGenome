import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.BiQuotient

namespace JointFoundations.FND07.C05_02
open C05_01 QuotientAddGroup
universe u v

theorem quotientCone : Specs.quotientCone.{u} := by
  intro G _ r H hr hc
  have hp := (fromOrder r hr).1
  refine ⟨⟨0, hp.zero_mem, map_zero _⟩, ?_, ?_⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, hp.add_mem hx hy, map_add _ _ _⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have hsum : x + y ∈ H := by
      apply (QuotientAddGroup.eq_zero_iff (N := H) _).mp
      change mk' H (x + y) = 0
      rw [map_add, e, add_neg_cancel]
    have hle : r x (x + y) := by
      simpa [add_comm] using hr.translate x (show r 0 y from hy)
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hc 0 x _ H.zero_mem hsum hx hle)

/-- Every ordered pair of cosets lifts to an ordered pair of representatives. -/
theorem orderedRepresentatives {G : Type u} [AddCommGroup G] {r : G → G → Prop}
    (hr : TranslationOrder r) (H : AddSubgroup G) (x y : G ⧸ H)
    (h : rel (imageCone r H) x y) :
    ∃ a b, r a b ∧ mk' H a = x ∧ mk' H b = y := by
  obtain ⟨a, ha⟩ := mk'_surjective H x
  obtain ⟨p, hp, ep⟩ := h
  refine ⟨a, p + a, ?_, ha, ?_⟩
  · simpa using hr.translate a (show r 0 p from hp)
  · rw [map_add, ha, ep, sub_add_cancel]

theorem quotientOrder : Specs.quotientOrder.{u} := by
  intro G _ r H hr ht hc t
  obtain ⟨ho, he⟩ := fromCone _ (quotientCone r H hr hc)
  have hm : ∀ a b, r a b → t (mk' H a) (mk' H b) := by
    intro a b hab
    exact ⟨b - a, (hr.difference a b).mp hab, map_sub _ _ _⟩
  have tot : ∀ x y, t x y ∨ t y x := by
    intro x y
    obtain ⟨a, rfl⟩ := mk'_surjective H x
    obtain ⟨b, rfl⟩ := mk'_surjective H y
    exact (ht a b).imp (hm a b) (hm b a)
  refine ⟨ho, he, tot, hm, ?_⟩
  intro s hs ms
  have incl : ∀ x y, t x y → s x y := by
    intro x y h
    obtain ⟨a, b, hab, rfl, rfl⟩ := orderedRepresentatives hr H x y h
    exact ms a b hab
  funext x y
  apply propext
  refine ⟨fun h => ?_, incl x y⟩
  exact (tot x y).elim id fun hyx => by
    rw [hs.antisymm h (incl y x hyx)]
    exact ho.refl _

theorem factor : Specs.factor.{u,v} := by
  intro G K _ _ r H s f hf hr hm
  have e := lift_comp_mk' H f hf
  refine ⟨?_, e, ?_⟩
  · intro x y h
    obtain ⟨a, b, hab, rfl, rfl⟩ := orderedRepresentatives hr H x y h
    exact hm a b hab
  · intro g hg
    apply QuotientAddGroup.addMonoidHom_ext H
    exact hg.trans e.symm

theorem kernelConvex : Specs.kernelConvex.{u,v} := by
  intro G K _ _ r s f ha hm a x b h₁ h₂ ax xb
  change f a = 0 at h₁
  change f b = 0 at h₂
  apply ha (f x) 0
  · rw [← h₂]
    exact hm x b xb
  · rw [← h₁]
    exact hm a x ax

theorem mulQuotientCone : Specs.mulQuotientCone.{u} := @BiQuotient.quotientCone.{u}
theorem mulQuotientOrder : Specs.mulQuotientOrder.{u} := @BiQuotient.quotientOrder.{u}
theorem mulFactor : Specs.mulFactor.{u,v} := @BiQuotient.factor.{u,v}
theorem mulKernelConvex : Specs.mulKernelConvex.{u,v} := @BiQuotient.kernelConvex.{u,v}

end JointFoundations.FND07.C05_02
