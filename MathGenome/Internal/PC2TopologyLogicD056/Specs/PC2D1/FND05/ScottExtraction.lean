import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ScottFamily

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.ScottExtraction.Expected
open Presentation EffectiveSyntax ScottFamily
universe u v

def relative : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ),
    relativelyCategorical S A → ∃ (k : ℕ) (p : Fin k → ℕ), hasCEScott S A p

def uniform : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ),
    uniformlyCategorical S A → hasCEScott S A (Fin.elim0 : Fin 0 → ℕ)

end PC2D1.FND05.ScottExtraction.Expected
