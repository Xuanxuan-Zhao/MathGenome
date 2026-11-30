import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupPresentations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FreeGroups
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedCongruences
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GroupCongruences
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel
import Batteries.Tactic.OpenPrivate

/-! The normal-closure formula for presentations of groups (B08). -/

universe s u v

namespace UniversalAlgebra.GroupPresentations

open GroupPresentationSpec

theorem least_normal_subgroup : LeastNormalSubgroup.{u} := by
  intro X R
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · intro p q hpq
    exact Subgroup.subset_normalClosure ⟨p, q, hpq, rfl⟩
  · intro N hN
    have : N.Normal := hN.1
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨p, q, hpq, rfl⟩
    exact hN.2 p q hpq

theorem generated_congruence : GeneratedCongruence.{s, u} := by
  intro X R p q
  let θ := Congruence.generated (groupAlgebra.{s, u} (FreeGroup X)) R
  let e := groupCongruenceOrderIso.{s, u} (FreeGroup X)
  let N : {K : Subgroup (FreeGroup X) // K.Normal} := ⟨normalRelatorClosure R, inferInstance⟩
  change θ p q ↔ p * q⁻¹ ∈ N.1
  have h₁ : θ ≤ e.symm N := by
    apply (Congruence.generated_le_iff _ _ _).mpr
    intro a b hab
    exact (groupCongruenceOrderIso_symm_apply.{s, u} N a b).mpr
      ((least_normal_subgroup R).1.2 a b hab)
  have h₂ : N ≤ e θ := by
    apply (least_normal_subgroup R).2
    refine ⟨(e θ).2, ?_⟩
    intro a b hab
    exact (mem_groupCongruenceOrderIso θ _).mpr
      ((group_congruence_iff_mul_inv θ a b).mp (Congruence.rel_le_generated _ _ hab))
  have hθ : θ = e.symm N := le_antisymm h₁ (by
    simpa only [OrderIso.symm_apply_apply] using e.symm.monotone h₂)
  rw [hθ]
  exact groupCongruenceOrderIso_symm_apply.{s, u} N p q

open private Hom.quotientIso from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel in
theorem canonical_iso : CanonicalIso.{s, u} := by
  intro X R
  let θ := Congruence.generated (groupAlgebra.{s, u} (FreeGroup X)) R
  let q := QuotientGroup.mk' (normalRelatorClosure R)
  change ∃! e : AlgIso θ.quotientAlgebra (groupAlgebra.{s, u} (FreeGroup X ⧸
      normalRelatorClosure R)),
    (∀ x : X, e (θ.quotientMap (FreeGroup.of x)) = q (FreeGroup.of x)) ∧
    (∀ w : List (X × Bool), e (θ.quotientMap (FreeGroup.mk w)) = q (FreeGroup.mk w))
  obtain ⟨h, hh⟩ := (group_hom_iff.{s, u, u} (⇑q)).mpr ⟨q, rfl⟩
  have hq (a : FreeGroup X) : h a = q a := congrFun hh a
  have hrel (a b : FreeGroup X) : θ a b ↔ h a = h b := by
    rw [hq, hq]
    have heq : q a = q b ↔ a * b⁻¹ ∈ normalRelatorClosure R := by
      change (a : FreeGroup X ⧸ normalRelatorClosure R) = b ↔ _
      simpa only [div_eq_mul_inv] using
        (QuotientGroup.eq_iff_div_mem (N := normalRelatorClosure R) (x := a) (y := b))
    exact (generated_congruence.{s, u} R a b).trans heq.symm
  have hs : Function.Surjective h := by
    intro b
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (normalRelatorClosure R) b
    exact ⟨a, (hq a).trans ha⟩
  let e := Hom.quotientIso θ h hrel hs
  have he (a : FreeGroup X) : e (θ.quotientMap a) = q a := hq a
  refine ⟨e, ⟨fun x => he _, fun w => he _⟩, ?_⟩
  intro e' he'
  have hEquiv : e'.toEquiv = e.toEquiv := by
    apply Equiv.ext
    intro c
    obtain ⟨a, rfl⟩ := θ.quotientMap_surjective c
    obtain ⟨w, rfl⟩ := (FreeGroups.word_quotient X).1 a
    exact (he'.2 w).trans (he _).symm
  have eq_of_toEquiv_eq {i j : AlgIso θ.quotientAlgebra
      (groupAlgebra.{s, u} (FreeGroup X ⧸ normalRelatorClosure R))}
      (hij : i.toEquiv = j.toEquiv) : i = j := by
    cases i
    cases j
    cases hij
    rfl
  exact eq_of_toEquiv_eq hEquiv

theorem marked_group_universal_property : MarkedGroupUniversalProperty.{u, v} := by
  intro X R G _ f
  rw [show (∃! h : (FreeGroup X ⧸ normalRelatorClosure R) →* G,
      ∀ x : X, h (QuotientGroup.mk' (normalRelatorClosure R) (FreeGroup.of x)) = f x) ↔
      ∀ w ∈ relators R, FreeGroup.lift f w = 1 from
    D07.Ch01.Presentations.induced_hom_unique_iff X (relators R) G f]
  constructor
  · intro h p q hpq
    have hp := h (p * q⁻¹) ⟨p, q, hpq, rfl⟩
    simpa only [map_mul, map_inv, mul_inv_eq_one] using hp
  · rintro h _ ⟨p, q, hpq, rfl⟩
    rw [map_mul, map_inv, h p q hpq, mul_inv_cancel]

theorem marked_algebra_universal_property : MarkedAlgebraUniversalProperty.{s, u, v} := by
  intro X R G _ f
  let θ := Congruence.generated (groupAlgebra.{s, u} (FreeGroup X)) R
  change (∃! h : Hom θ.quotientAlgebra (groupAlgebra.{s, v} G),
      ∀ x : X, h (θ.quotientMap (FreeGroup.of x)) = f x) ↔ SatisfiesPairs R f
  have values (h : Hom θ.quotientAlgebra (groupAlgebra.{s, v} G))
      (hm : ∀ x, h (θ.quotientMap (FreeGroup.of x)) = f x) (a : FreeGroup X) :
      h (θ.quotientMap a) = FreeGroup.lift f a := by
    let k := h.comp θ.quotientMap
    obtain ⟨g, hg⟩ := (group_hom_iff.{s, u, v} k.toFun).mp ⟨k, rfl⟩
    exact (congrFun hg a).symm.trans
      (FreeGroup.lift_unique g (fun x => (congrFun hg (FreeGroup.of x)).trans (hm x)))
  constructor
  · rintro ⟨h, hm, _⟩ p q hpq
    have heq : θ.quotientMap p = θ.quotientMap q :=
      (θ.quotientMap_eq_iff p q).mpr (Congruence.rel_le_generated _ _ hpq)
    exact (values h hm p).symm.trans ((congrArg h heq).trans (values h hm q))
  · intro hr
    obtain ⟨h, hh⟩ := (group_hom_iff.{s, u, v} (⇑(FreeGroup.lift f))).mpr
      ⟨FreeGroup.lift f, rfl⟩
    have hle : θ ≤ h.ker := (Congruence.generated_le_iff _ _ _).mpr <| by
      intro p q hpq
      change h p = h q
      exact (congrFun hh p).trans ((hr p q hpq).trans (congrFun hh q).symm)
    let lift := θ.quotientLift h (fun _ _ hrel => hle hrel)
    have hlift (x : X) : lift (θ.quotientMap (FreeGroup.of x)) = f x :=
      (congrFun hh (FreeGroup.of x)).trans FreeGroup.lift_apply_of
    refine ⟨lift, hlift, fun g hg => Hom.ext (fun c => ?_)⟩
    obtain ⟨a, rfl⟩ := θ.quotientMap_surjective c
    exact (values g hg a).trans (values lift hlift a).symm

end UniversalAlgebra.GroupPresentations
