import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ProjectiveModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StandardExactStructures
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StandardExactStructures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped ZeroObject

namespace KTheoryFoundations.FiniteProjective

noncomputable section

section SplitPairs

open CategoryTheory.Category

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

local notation "Split" => (fun S : ShortComplex C => Nonempty (ShortComplex.Splitting S))

-- The complement of the composite inclusion is the sum of the two complements.
private theorem split_firstLeg_comp {X Y Z : C} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : ExactStructureData.IsFirstLeg Split i) (hj : ExactStructureData.IsFirstLeg Split j) :
    ExactStructureData.IsFirstLeg Split (i ≫ j) := by
  obtain ⟨U, p, ip, ⟨a⟩⟩ := hi
  obtain ⟨V, q, jq, ⟨b⟩⟩ := hj
  let g : Z ⟶ U ⊞ V := biprod.lift (b.r ≫ p) q
  have w : (i ≫ j) ≫ g = 0 := by
    apply biprod.hom_ext <;> simp [g, assoc, b.f_r_assoc, ip, jq]
  refine ⟨U ⊞ V, g, w, ⟨⟨b.r ≫ a.r, biprod.desc (a.s ≫ j) b.s, ?_, ?_, ?_⟩⟩⟩
  · change (i ≫ j) ≫ (b.r ≫ a.r) = 𝟙 X
    simpa only [assoc, b.f_r_assoc] using a.f_r
  · change biprod.desc (a.s ≫ j) b.s ≫ g = 𝟙 _
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [g, assoc, b.f_r_assoc, a.s_g, jq]
    · apply biprod.hom_ext <;> simp [g, assoc, b.s_r_assoc, b.s_g]
  · change (b.r ≫ a.r) ≫ (i ≫ j) + g ≫ biprod.desc (a.s ≫ j) b.s = 𝟙 Z
    have ha : a.r ≫ i + p ≫ a.s = 𝟙 Y := a.id
    have hb : b.r ≫ j + q ≫ b.s = 𝟙 Z := b.id
    rw [show g ≫ biprod.desc (a.s ≫ j) b.s =
      (b.r ≫ p) ≫ (a.s ≫ j) + q ≫ b.s from biprod.lift_desc]
    rw [← add_assoc]
    simpa only [comp_add, add_comp, assoc] using
      (show b.r ≫ (a.r ≫ i + p ≫ a.s) ≫ j + q ≫ b.s = 𝟙 Z by rw [ha, id_comp, hb])

-- The kernel of the composite projection is the sum of the two kernels.
private theorem split_secondLeg_comp {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : ExactStructureData.IsSecondLeg Split p) (hq : ExactStructureData.IsSecondLeg Split q) :
    ExactStructureData.IsSecondLeg Split (p ≫ q) := by
  obtain ⟨U, i, ip, ⟨a⟩⟩ := hp
  obtain ⟨V, j, jq, ⟨b⟩⟩ := hq
  let f : U ⊞ V ⟶ X := biprod.desc i (j ≫ a.s)
  have w : f ≫ p ≫ q = 0 := by
    apply biprod.hom_ext' <;> simp [f, assoc, reassoc_of% ip, a.s_g_assoc, jq]
  refine ⟨U ⊞ V, f, w, ⟨⟨biprod.lift a.r (p ≫ b.r), b.s ≫ a.s, ?_, ?_, ?_⟩⟩⟩
  · change f ≫ biprod.lift a.r (p ≫ b.r) = 𝟙 _
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [f, assoc, a.f_r, reassoc_of% ip]
    · apply biprod.hom_ext <;> simp [f, assoc, a.s_r, a.s_g_assoc, b.f_r]
  · change (b.s ≫ a.s) ≫ (p ≫ q) = 𝟙 Z
    simpa only [assoc, a.s_g_assoc] using b.s_g
  · change biprod.lift a.r (p ≫ b.r) ≫ f + (p ≫ q) ≫ (b.s ≫ a.s) = 𝟙 X
    have ha : a.r ≫ i + p ≫ a.s = 𝟙 X := a.id
    have hb : b.r ≫ j + q ≫ b.s = 𝟙 Y := b.id
    rw [show biprod.lift a.r (p ≫ b.r) ≫ f =
      a.r ≫ i + (p ≫ b.r) ≫ (j ≫ a.s) from biprod.lift_desc, add_assoc]
    simpa only [comp_add, add_comp, id_comp, assoc] using
      (show a.r ≫ i + p ≫ (b.r ≫ j + q ≫ b.s) ≫ a.s = 𝟙 X by rw [hb, id_comp, ha])

private theorem split_firstLeg_pushout {X Y X' : C} {i : X ⟶ Y}
    (hi : ExactStructureData.IsFirstLeg Split i) (f : X ⟶ X') :
    ∃ (P : C) (j : Y ⟶ P) (i' : X' ⟶ P),
      IsPushout i f j i' ∧ ExactStructureData.IsFirstLeg Split i' := by
  obtain ⟨Z, p, ip, ⟨a⟩⟩ := hi
  let j : Y ⟶ X' ⊞ Z := biprod.lift (a.r ≫ f) p
  refine ⟨X' ⊞ Z, j, biprod.inl, ?_,
    ⟨Z, biprod.snd, by simp, ⟨ShortComplex.Splitting.ofHasBinaryBiproduct X' Z⟩⟩⟩
  have w : i ≫ j = f ≫ biprod.inl := by
    apply biprod.hom_ext <;> simp [j, assoc, a.f_r_assoc, ip]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun t => biprod.desc t.inr (a.s ≫ t.inl)) ?_ (by simp) ?_)
  · intro t
    have h : a.r ≫ i + p ≫ a.s = 𝟙 Y := a.id
    rw [show j ≫ biprod.desc t.inr (a.s ≫ t.inl) =
      (a.r ≫ f) ≫ t.inr + p ≫ (a.s ≫ t.inl) from biprod.lift_desc,
      assoc, ← t.condition, ← assoc, ← assoc p, ← add_comp, h, id_comp]
  · intro t m hm hn
    apply biprod.hom_ext'
    · simpa using hn
    · have hs : a.s ≫ j = biprod.inr := by
        apply biprod.hom_ext <;> simp [j, assoc, a.s_r_assoc, a.s_g]
      calc
        biprod.inr ≫ m = a.s ≫ t.inl := by rw [← hs, assoc, hm]
        _ = biprod.inr ≫ biprod.desc t.inr (a.s ≫ t.inl) := by simp

private theorem split_secondLeg_pullback {Y Z Z' : C} {p : Y ⟶ Z}
    (hp : ExactStructureData.IsSecondLeg Split p) (f : Z' ⟶ Z) :
    ∃ (P : C) (q : P ⟶ Y) (p' : P ⟶ Z'),
      IsPullback q p' p f ∧ ExactStructureData.IsSecondLeg Split p' := by
  obtain ⟨X, i, ip, ⟨a⟩⟩ := hp
  let q : X ⊞ Z' ⟶ Y := biprod.desc i (f ≫ a.s)
  refine ⟨X ⊞ Z', q, biprod.snd, ?_,
    ⟨X, biprod.inl, by simp, ⟨ShortComplex.Splitting.ofHasBinaryBiproduct X Z'⟩⟩⟩
  have w : q ≫ p = biprod.snd ≫ f := by
    apply biprod.hom_ext' <;> simp [q, assoc, ip, a.s_g]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun t => biprod.lift (t.fst ≫ a.r) t.snd) ?_ (by simp) ?_)
  · intro t
    have h : a.r ≫ i + p ≫ a.s = 𝟙 Y := a.id
    rw [show biprod.lift (t.fst ≫ a.r) t.snd ≫ q =
      (t.fst ≫ a.r) ≫ i + t.snd ≫ (f ≫ a.s) from biprod.lift_desc,
      ← assoc t.snd, ← t.condition, assoc, assoc, ← comp_add, h, comp_id]
  · intro t m hm hn
    apply biprod.hom_ext
    · have hr : q ≫ a.r = biprod.fst := by
        apply biprod.hom_ext' <;> simp [q, assoc, a.f_r, a.s_r]
      calc
        m ≫ biprod.fst = t.fst ≫ a.r := by rw [← hr, ← assoc, hm]
        _ = biprod.lift (t.fst ≫ a.r) t.snd ≫ biprod.fst := by simp
    · simpa using hn

end SplitPairs

variable {R : Type u} [Ring R]

private theorem splitting_iff_ambient_shortExact (S : ShortComplex (FiniteProjective.{u,v} R)) :
    Nonempty S.Splitting ↔ (S.map (inclusion R)).ShortExact := by
  constructor
  · rintro ⟨s⟩
    exact (s.map (inclusion R)).shortExact
  · intro h
    have : Module.Projective Rᵐᵒᵖ (S.map (inclusion R)).X₃ := S.X₃.property.2
    have : Projective (S.map (inclusion R)).X₃ := inferInstance
    let s := h.splittingOfProjective
    exact ⟨⟨ObjectProperty.homMk s.r, ObjectProperty.homMk s.s,
      ObjectProperty.hom_ext _ s.f_r, ObjectProperty.hom_ext _ s.s_g,
      ObjectProperty.hom_ext _ s.id⟩⟩

open Specs.C01 Specs.C02

/-- The split structure agrees with ambient short exactness because each quotient is projective. -/
theorem exactStructure_exists_conditional.{a, b, c, d}
    (_mapEpi : MapAdmissibleEpi.{a,b,c,d})
    (_mapMono : MapAdmissibleMono.{a,b,c,d})
    (_mapPullback : MapAdmissiblePullback.{a,b,c,d})
    (_mapPushout : MapAdmissiblePushout.{a,b,c,d})
    (_abelian : AbelianExactStructureExists.{a,b})
    (_split : SplitExactStructureExists.{a,b})
    (_splitConflation : SplitIsConflation.{a,b}) : ProjectiveExactStructureExists.{a,b} := by
  intro R _
  let C := FiniteProjective.{a,b} R
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  have h : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  refine ⟨h, ?_⟩
  let A : ExactStructureData C :=
    { IsConflation := fun S => Nonempty S.Splitting
      isKernel := fun {_} ⟨s⟩ => ⟨s.fIsKernel⟩
      isCokernel := fun {_} ⟨s⟩ => ⟨s.gIsCokernel⟩
      conflation_of_iso := fun {_ _} e ⟨s⟩ => ⟨s.ofIso e⟩
      admissibleMono_id := fun X =>
        ⟨0, 0, by simp, ⟨ShortComplex.Splitting.ofIsIsoOfIsZero _ inferInstance (isZero_zero C)⟩⟩
      admissibleEpi_id := fun X =>
        ⟨0, 0, by simp, ⟨ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) inferInstance⟩⟩
      admissibleMono_comp := fun {_ _ _ _ _} hi hj => split_firstLeg_comp hi hj
      admissibleEpi_comp := fun {_ _ _ _ _} hp hq => split_secondLeg_comp hp hq
      admissibleMono_pushout := fun {_ _ _ _} hi f => split_firstLeg_pushout hi f
      admissibleEpi_pullback := fun {_ _ _ _} hp f => split_secondLeg_pullback hp f }
  exact ⟨A, fun S => ⟨Iff.rfl, splitting_iff_ambient_shortExact S⟩⟩

end

end KTheoryFoundations.FiniteProjective

universe v8_closure_08bd842d279166ce_u0 v8_closure_08bd842d279166ce_u1
theorem _root_.«KTheoryFoundations».«FiniteProjective».«exactStructure_exists» : _root_.«KTheoryFoundations».«Specs».«C02».«ProjectiveExactStructureExists».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1} :=
  @_root_.«KTheoryFoundations».«FiniteProjective».«exactStructure_exists_conditional».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1, 0, 0} (@_root_.«KTheoryFoundations».«ExactStructure».«IsExactFunctor».«map_admissible_epi».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1, 0, 0}) (@_root_.«KTheoryFoundations».«ExactStructure».«IsExactFunctor».«map_admissible_mono».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1, 0, 0}) (@_root_.«KTheoryFoundations».«ExactStructure».«IsExactFunctor».«map_admissible_pullback».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1, 0, 0}) (@_root_.«KTheoryFoundations».«ExactStructure».«IsExactFunctor».«map_admissible_pushout».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1, 0, 0}) (@_root_.«KTheoryFoundations».«ExactStructure».«abelian_exactStructure_exists».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1}) (@_root_.«KTheoryFoundations».«ExactStructure».«split_exactStructure_exists».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1}) (@_root_.«KTheoryFoundations».«ExactStructure».«split_isConflation».{v8_closure_08bd842d279166ce_u0, v8_closure_08bd842d279166ce_u1})
