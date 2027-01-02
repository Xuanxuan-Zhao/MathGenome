import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ScottFamily

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.ScottFamily.Impl
open EffectiveSyntax
universe u v

/- Expose the shared Scott family definitions with their explicit signatures. -/
abbrev Family : Language.{u,v} → ℕ → Type (max u v) :=
  @ScottFamily.Family
abbrev code : ∀ {L : Language.{u,v}} {k n : ℕ}, Signature L → L.Formula (Fin k ⊕ Fin n) → ℕ :=
  @ScottFamily.code
abbrev enumerable : ∀ {L : Language.{u,v}} {k : ℕ}, Signature L → Family L k → Prop :=
  @ScottFamily.enumerable
abbrev isScott : ∀ {L : Language.{u,v}} {k : ℕ}, L.Structure ℕ → (Fin k → ℕ) → Family L k → Prop :=
  @ScottFamily.isScott
abbrev isCEScott : ∀ {L : Language.{u,v}} {k : ℕ}, Signature L → L.Structure ℕ → (Fin k → ℕ) → Family L k → Prop :=
  @ScottFamily.isCEScott
abbrev hasCEScott : ∀ {L : Language.{u,v}} {k : ℕ}, Signature L → L.Structure ℕ → (Fin k → ℕ) → Prop :=
  @ScottFamily.hasCEScott

end PC2D1.FND05.ScottFamily.Impl
