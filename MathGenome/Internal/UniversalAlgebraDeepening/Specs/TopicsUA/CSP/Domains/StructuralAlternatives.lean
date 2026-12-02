import Mathlib.Data.ZMod.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent statement of DU04. -/

namespace TopicsUA.CSP.StructuralAlternativesSpec

open UniversalAlgebra
open scoped BigOperators

universe u

def structuralAlternatives : Prop :=
  ∀ {A : Type u} [Finite A] [Nontrivial A] {m : Nat} (w : (Fin m → A) → A),
    3 ≤ m → OperationIdentitiesSpec.specialWNU w →
    (∃ U : Set A, U ≠ Set.univ ∧
      CentersSpec.binaryAbsorber (OperationIdentitiesSpec.algebra w) U) ∨
    (∃ C : Set A, C ≠ Set.univ ∧ C.Nonempty ∧ CentersSpec.oneOperationCenter w C) ∨
    (∃ θ : Congruence (OperationIdentitiesSpec.algebra w),
      Nontrivial (Quotient θ.toSetoid) ∧ CentersSpec.polynomiallyComplete θ.quotientAlgebra) ∨
    (∃ θ : Congruence (OperationIdentitiesSpec.algebra w),
      Nontrivial (Quotient θ.toSetoid) ∧
      ∃ p : Nat, p.Prime ∧ p ∣ m - 1 ∧ Nonempty
        (AlgIso θ.quotientAlgebra
          (OperationIdentitiesSpec.algebra (fun x : Fin m → ZMod p => ∑ i, x i))))

end TopicsUA.CSP.StructuralAlternativesSpec
