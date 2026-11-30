import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.ArithmeticalMajority
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.Majority
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.MalcevTheorem
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Substitution
import Mathlib.Tactic.FinCases

universe s u w

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u}

/-- Substitute the inner term for the middle variable of the outer term. -/
private def substituteMiddle (outer inner : Term S (Fin 3)) : Term S (Fin 3) :=
  Term.subst ![Term.var 0, inner, Term.var 2] outer

private theorem eval_substituteMiddle (M : Algebra S A) (outer inner : Term S (Fin 3))
    (x y z : A) :
    (substituteMiddle outer inner).eval M ![x, y, z] =
      outer.eval M ![x, inner.eval M ![x, y, z], z] := by
  rw [substituteMiddle, Term.eval_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The term-condition equivalence holds for any class of nonempty algebras. -/
theorem SetAlgClass.hasPixleyTerm_iff_hasMalcevTerm_and_hasMajorityTerm
    (K : SetAlgClass.{s, w} S) :
    K.HasPixleyTerm ↔ K.HasMalcevTerm ∧ K.HasMajorityTerm := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨⟨q, ?_⟩, ⟨substituteMiddle q q, ?_⟩⟩
    · intro B hB
      have h := hq B hB
      exact ⟨fun x y => h.2.2 y x, h.2.1⟩
    · intro B hB
      obtain ⟨hxyx, hxyy, hyyx⟩ := hq B hB
      refine ⟨?_, ?_, ?_⟩
      · intro x y
        rw [eval_substituteMiddle, hyyx y x, hxyy x y]
      · intro x y
        rw [eval_substituteMiddle, hxyx x y, hxyx x x]
      · intro x y
        rw [eval_substituteMiddle, hxyy y x, hyyx x y]
  · rintro ⟨⟨p, hp⟩, ⟨t, ht⟩⟩
    refine ⟨substituteMiddle p t, ?_⟩
    intro B hB
    obtain ⟨hxxy, hxyy⟩ := hp B hB
    obtain ⟨htxxy, htxyx, htyxx⟩ := ht B hB
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [eval_substituteMiddle, htxyx x y, hxyy x x]
    · intro x y
      rw [eval_substituteMiddle, htyxx y x, hxyy x y]
    · intro x y
      rw [eval_substituteMiddle, htxxy y x, hxxy y x]

/-- Pixley's theorem for varieties of nonempty finitary algebras. -/
theorem SetAlgClass.isArithmetical_iff_hasPixleyTerm {S : Signature.{s}}
    [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) (hK : K.IsVariety) :
    K.IsArithmetical ↔ K.HasPixleyTerm := by
  have malcev := K.congruencePermutable_iff_hasMalcevTerm hK
  have pixley := K.hasPixleyTerm_iff_hasMalcevTerm_and_hasMajorityTerm
  constructor
  · intro h
    exact pixley.mpr ⟨malcev.mp h.1, SetAlgClass.IsArithmetical.hasMajorityTerm K hK h⟩
  · intro h
    obtain ⟨hp, ht⟩ := pixley.mp h
    exact ⟨malcev.mpr hp, ht.congruenceDistributive⟩

end UniversalAlgebra
