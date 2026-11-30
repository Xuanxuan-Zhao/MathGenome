import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FreeGroups
import MathGenome.AbstractAlgebra.Groups

/-! Auxiliary Result S01 for groups, on Mathlib's signed-word quotient. -/

namespace UniversalAlgebra.FreeGroups

open Specs.UniversalAlgebra.FreeGroups

universe u v

theorem word_quotient : WordQuotient.{u} := by
  intro X
  exact ⟨Quot.mk_surjective, fun _ _ => Quot.eq⟩

theorem cancellation_congruence : CancellationCongruence.{u} := by
  intro X
  dsimp only
  refine ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, ?_, ?_⟩
  · intro x s
    exact Quot.sound (FreeGroup.Red.Step.cons_not (L := []) (x := x) (b := s))
  · intro a b c d hab hcd
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hab, hcd]
  · intro r hr cancel append a b h
    let : IsEquiv (List (X × Bool)) r := hr.isEquiv
    have step_le : FreeGroup.Red.Step ≤ r := by
      intro a' b' step
      obtain @⟨before, after, x, s⟩ := step
      simpa only [List.cons_append, List.nil_append] using
        append before before ([(x, s), (x, !s)] ++ after) ([] ++ after)
          (hr.refl before)
          (append _ _ after after (cancel x s) (hr.refl after))
    exact Relation.EqvGen.eqvGen_le step_le a b (((word_quotient X).2 a b).mp h)

theorem word_operations : WordOperations.{u} := by
  intro X
  exact ⟨fun _ => ⟨rfl, rfl⟩, FreeGroup.one_eq_mk.symm,
    fun _ _ => FreeGroup.mul_mk.symm, fun _ => FreeGroup.inv_mk.symm⟩

theorem universal_property : UniversalProperty.{u, v} :=
  D07.Ch01.FreeGroupUniversalProperty.universal_property

theorem evaluation_on_words : EvaluationOnWords.{u, v} := by
  intro X G _ f φ hφ w
  rw [FreeGroup.lift_unique φ hφ (x := FreeGroup.mk w)]
  exact D07.Ch01.FreeGroupUniversalProperty.evaluation_on_words X G f w

theorem empty_generators : EmptyGenerators.{u} :=
  D07.Ch01.FreeGroupUniversalProperty.empty_generators

end UniversalAlgebra.FreeGroups
