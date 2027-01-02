import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMAcaBridge
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ACA
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.RMAcaBridge
open PC2D1.FND04 TwoSort RM

private theorem codeArithmetic (a : Formula) (xs us : List Nat) :
    (a.alphaCode xs us).IsArithmetic ↔ a.IsArithmetic := by
  induction a generalizing xs us <;> simp [Formula.alphaCode, Formula.IsArithmetic, *]

theorem deltaArithmetic {a : Formula} (h : Delta0 a) : a.IsArithmetic := by
  induction h with
  | equal | mem => trivial
  | cmp d s t => exact ofArithmetic_isArithmetic (Arithmetic.comparison d s t)
  | neg _ ih => exact ih
  | imp _ _ ih ik => exact ⟨ih, ik⟩
  | all d x t _ _ ih | ex d x t _ _ ih =>
    exact ⟨ofArithmetic_isArithmetic (Arithmetic.comparison d (.var x) t), ih⟩
  | @alpha a b _ e ih =>
    apply (codeArithmetic b [] []).mp
    rw [← show a.alphaCode [] [] = b.alphaCode [] [] from e]
    exact (codeArithmetic a [] []).mpr ih

theorem sigmaArithmetic {a : Formula} (h : Sigma1 a) : a.IsArithmetic := by
  obtain ⟨xs, b, hb, rfl⟩ := h
  induction xs with
  | nil => exact deltaArithmetic hb
  | cons _ _ ih => exact ih

open private PC2D1.FND04.TwoSort.InductionProof.generalizeAll from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ACA

/-- Introduce the complement condition before generalizing, so parameters
occurring only in the second predicate are closed as well. -/
theorem deltaFromACA : provesScheme ACA deltaComprehension := by
  rintro _ ⟨x, u, p, q, hp, _, hu, _, rfl⟩
  let b := Formula.exSet u (.all x (.iff (.mem (.var x) u) p))
  let c := Formula.all x (.iff p q.neg)
  have h : Proves ACA (close b) :=
    ⟨.premise (comprehension x u p) (comprehension_mem_ACA x u p (sigmaArithmetic hp) hu)⟩
  obtain ⟨d⟩ := RMLogic.specializeClosure h
  have k : HilbertTree ACA (b.imp (c.imp b)) :=
    .taut (n := 2) (.imp (.letter 0) (.imp (.letter 1) (.letter 0))) ![b,c]
      (by intro v; simp [HilbertSyntax.Pattern.eval]; grind)
  exact ⟨PC2D1.FND04.TwoSort.InductionProof.generalizeAll (c.imp b) (.mp k d)⟩

theorem arithmeticBase : provesScheme ACA Q :=
  fun s h => ⟨.premise s (.inl (.inl h))⟩

theorem baseFromACA : provesScheme ACA RCA0 := by
  intro s hs
  rcases hs with ((hq | he) | hi) | hd
  · exact arithmeticBase s hq
  · have e : s = extensionality := he
    subst s
    exact ⟨.premise _ (.inl (.inr (by simp)))⟩
  · obtain ⟨x, a, ha, rfl⟩ := hi
    exact parameterInduction x a (sigmaArithmetic ha)
  · exact deltaFromACA s hd

theorem d03FromACA : provesScheme ACA ACA0 := by
  intro s hs
  rcases hs with h | h
  · exact baseFromACA s h
  · exact ⟨.premise s (.inr h)⟩

/-- Membership has an empty existential prefix. -/
theorem setInductionInBase : setInduction ∈ RCA0 := by
  refine Or.inl (Or.inr ⟨0, .mem (.var 0) 0, ⟨[], _, .mem _ _, rfl⟩, ?_⟩)
  rfl

theorem acaFromD03 : provesScheme ACA0 ACA := by
  intro s hs
  refine ⟨.premise s ?_⟩
  rcases hs with (hq | he) | hc
  · exact Or.inl (.inl (.inl (.inl hq)))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact Or.inl (.inl (.inl (.inr rfl)))
    · exact Or.inl setInductionInBase
  · exact Or.inr hc

theorem derivability (a : Formula) : Derives ACA0 a ↔ Derives ACA a :=
  ⟨RMLogic.compose d03FromACA, RMLogic.compose acaFromD03⟩

theorem arithmeticInduction (x : Nat) (a : Formula) (ha : a.IsArithmetic) :
    Proves ACA0 (inductionInstance x a) :=
  RMLogic.compose acaFromD03 (parameterInduction x a ha)

end PC2D1.FND05.RMAcaBridge
