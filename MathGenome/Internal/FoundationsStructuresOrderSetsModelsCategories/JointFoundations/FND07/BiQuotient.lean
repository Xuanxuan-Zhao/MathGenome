import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BiQuotient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.GroupCones

namespace JointFoundations.FND07.BiQuotient
open GroupCones QuotientGroup
universe u v
variable {G : Type u} [Group G]

theorem quotientCone (r : G → G → Prop) (H : Subgroup G) [H.Normal]
    (hr : BiOrder r) (hc : ConvexSubgroup r H) : IsCone (imageCone r H) := by
  have hp := (fromOrder r hr).1
  refine ⟨⟨1, hp.unit_mem, map_one _⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, hp.product ha hb, map_mul _ _ _⟩
  · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have hab : a * b ∈ H := by
      apply (QuotientGroup.eq_one_iff (N := H) _).mp
      change mk' H (a * b) = 1
      rw [map_mul, e, mul_inv_cancel]
    have bounds : r a (a * b) ∧ r b (a * b) :=
      ⟨by simpa using hr.left a (show r 1 b from hb),
       by simpa using hr.right b (show r 1 a from ha)⟩
    have both : a ∈ H ∧ b ∈ H :=
      ⟨hc 1 a _ H.one_mem hab ha bounds.1, hc 1 b _ H.one_mem hab hb bounds.2⟩
    exact (QuotientGroup.eq_one_iff _).mpr both.1
  · intro g x
    obtain ⟨a, rfl⟩ := mk'_surjective H g
    constructor
    · rintro ⟨b, hb, e⟩
      refine ⟨a⁻¹ * b * (a⁻¹)⁻¹, (hp.conjugate _ _).mpr hb, ?_⟩
      rw [map_mul, map_mul, map_inv, map_inv, e]
      simp [mul_assoc]
    · rintro ⟨b, hb, rfl⟩
      refine ⟨a * b * a⁻¹, (hp.conjugate _ _).mpr hb, ?_⟩
      rw [map_mul, map_mul, map_inv]

theorem quotientOrder (r : G → G → Prop) (H : Subgroup G) [H.Normal]
    (hr : BiOrder r) (ht : ∀ x y, r x y ∨ r y x) (hc : ConvexSubgroup r H) :
    let t := rel (imageCone r H)
    BiOrder t ∧ cone t = imageCone r H ∧ (∀ x y, t x y ∨ t y x) ∧
    (∀ x y, r x y → t (mk' H x) (mk' H y)) ∧
    ∀ s : G ⧸ H → G ⧸ H → Prop, BiOrder s →
      (∀ x y, r x y → s (mk' H x) (mk' H y)) → s = t := by
  intro t
  obtain ⟨ho, he⟩ := fromCone _ (quotientCone r H hr hc)
  have hm : ∀ x y, r x y → t (mk' H x) (mk' H y) := by
    apply (mapCriterion r t hr ho (mk' H)).mpr
    intro x hx
    rw [he]
    exact ⟨x, hx, rfl⟩
  refine ⟨ho, he, ?_, hm, ?_⟩
  · intro x y
    obtain ⟨a, rfl⟩ := mk'_surjective H x
    obtain ⟨b, rfl⟩ := mk'_surjective H y
    exact (ht a b).imp (hm a b) (hm b a)
  · intro s hs ms
    funext x y
    obtain ⟨a, rfl⟩ := mk'_surjective H x
    obtain ⟨b, rfl⟩ := mk'_surjective H y
    apply propext
    rcases ht a b with h | h
    · exact iff_of_true (ms a b h) (hm a b h)
    · constructor
      · intro hxy
        rw [hs.antisymm hxy (ms b a h)]
        exact ho.refl _
      · intro hxy
        rw [ho.antisymm hxy (hm b a h)]
        exact hs.refl _

theorem factor {G : Type u} {K : Type v} [Group G] [Group K]
    (r : G → G → Prop) (H : Subgroup G) [H.Normal] (s : K → K → Prop)
    (f : G →* K) (hf : H ≤ f.ker) (hr : BiOrder r)
    (hm : ∀ x y, r x y → s (f x) (f y)) :
    (∀ x y, rel (imageCone r H) x y → s (lift H f hf x) (lift H f hf y)) ∧
    (lift H f hf).comp (mk' H) = f ∧
    ∀ g : G ⧸ H →* K, g.comp (mk' H) = f → g = lift H f hf := by
  have comp := lift_comp_mk' H f hf
  refine ⟨?_, comp, fun g hg => QuotientGroup.monoidHom_ext H (hg.trans comp.symm)⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := mk'_surjective H x
  obtain ⟨p, hp, ep⟩ := hxy
  have ey : mk' H (a * p) = y := by
    rw [map_mul, ep, mul_inv_cancel_left]
  rw [← ey]
  exact hm a (a * p) (by simpa using hr.left a (show r 1 p from hp))

theorem kernelConvex {G : Type u} {K : Type v} [Group G] [Group K]
    (r : G → G → Prop) (s : K → K → Prop) (f : G →* K)
    (ha : ∀ x y, s x y → s y x → x = y) (hm : ∀ x y, r x y → s (f x) (f y)) :
    ConvexSubgroup r f.ker := by
  intro a x b h₁ h₂ ax xb
  change f a = 1 at h₁
  change f b = 1 at h₂
  exact ha (f x) 1 (h₂ ▸ hm x b xb) (h₁ ▸ hm a x ax)

end JointFoundations.FND07.BiQuotient
