import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_01

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_06
open EffectiveSyntax Presentation C04_01
universe u v

/-- Relations are given by characteristic functions on tuples. An isomorphism
of the expansions is a reduct isomorphism identifying the new predicates. -/
def Expected.transport : Prop :=
  ∀ {L : Language.{u,v}} (D : Signature L) (A : L.Structure ℕ), fullComputable D A →
    (computablyCategorical D A ↔
      ∀ (n : ℕ) (R : (Fin n → ℕ) → Bool), Computable R →
      ∀ B, copy B A → fullComputable D B →
        ∃ S : (Fin n → ℕ) → Bool, Computable S ∧
          ∃ f : Iso B A, ∀ x, S x = R (isoFn f ∘ x))

end PC2D1.FND05.C04_06
