import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CertificateSearch

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C06_01
open EffectiveSyntax Enumeration
universe u v

def cn {L : Language.{u,v}} (B : L.Theory) : L.Theory := {s | B ⊨ᵇ s}

def Spec.craig : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (T : L.Theory), T = cn T →
    (CE (sent S '' T) ↔ ∃ B : L.Theory, CE (sent S '' B) ∧ T = cn B) ∧
    (CE (sent S '' T) ↔ ∃ D : L.Theory, DecidableSet (sent S '' D) ∧ T = cn D) ∧
    ((∀ s ∈ T, s.not ∉ T) → (∀ s : L.Sentence, s ∈ T ∨ s.not ∈ T) →
      CE (sent S '' T) → DecidableSet (sent S '' T))

end PC2D1.FND05.C06_01
