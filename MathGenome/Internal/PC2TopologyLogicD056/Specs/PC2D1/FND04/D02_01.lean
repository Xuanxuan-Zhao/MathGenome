import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorAdd
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorType

namespace PC2D1.FND04.Cantor
open Arithmetic PABase FiniteRecords CantorCompare Ordinal

/-- Reading the output bit at one gives the domain and strict relation
of the arithmetic presentation, with input variables 1 and 2. -/
def Spec.presentation : Prop :=
  ∀ a c : F, unary a (fun x => (Cantor.valid x).toNat) →
    binary c (fun x y => (less x y).toNat) →
    ∀ ρ : Nat → Nat,
      (TrueInNat (yes a (v 1)) ρ ↔ Term (ρ 1)) ∧
      (TrueInNat (before c (v 1) (v 2)) ρ ↔ Lt (ρ 1) (ρ 2))

def Spec.effectiveTerms : Prop :=
  Pack.Spec.packPR ∧ Pack.Spec.decodePR ∧ Pack.Spec.bounds ∧ Pack.Spec.decode ∧
  Pack.Spec.payloadPR ∧ Pack.Spec.unique ∧ Pack.Spec.projectionsPR ∧ Pack.Spec.project ∧
  Spec.effective ∧ Spec.stable ∧ Spec.zero ∧ Spec.cell ∧ Spec.reject ∧
  Spec.terms ∧ Spec.size ∧ Spec.lex ∧
  CantorAdd.expected ∧ Spec.presentation ∧
  Spec.orderType ∧ Spec.towers ∧
  ω ^ ε₀ = (ε₀ : Ordinal.{0}) ∧
  ∀ ξ : Ordinal.{0}, ω ^ ξ = ξ → ε₀ ≤ ξ

end PC2D1.FND04.Cantor
