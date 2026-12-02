import Mathlib.Data.ZMod.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! SA15, the two quotient types at a full cover. -/

namespace TopicsUA.CSP.Strong.FullCoverQuotientsSpec

open UniversalAlgebra
open scoped BigOperators

universe u

def dividingFullCoverQuotient : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (OperationIdentitiesSpec.algebra w)),
    StepsSpec.divides () σ Set.univ →
    (StepsSpec.polynomialType σ → CentersSpec.polynomiallyComplete σ.quotientAlgebra) ∧
    (StepsSpec.linear σ →
      ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
        Nonempty (AlgIso σ.quotientAlgebra
          (OperationIdentitiesSpec.algebra (fun x : Fin m → ZMod p => ∑ i, x i))))

def fullCoverOfPCQuotient : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (OperationIdentitiesSpec.algebra w)),
    OperationIdentitiesSpec.specialWNU w →
    CentersSpec.pcQuotient () σ →
    StepsSpec.leastExtension σ = Set.univ ∧ StepsSpec.polynomialType σ

def fullCoverOfPrimeSumQuotient : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (OperationIdentitiesSpec.algebra w)),
    OperationIdentitiesSpec.specialWNU w →
    (∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
      Nonempty (AlgIso σ.quotientAlgebra
        (OperationIdentitiesSpec.algebra (fun x : Fin m → ZMod p => ∑ i, x i)))) →
    StepsSpec.leastExtension σ = Set.univ ∧ StepsSpec.linear σ

end TopicsUA.CSP.Strong.FullCoverQuotientsSpec
