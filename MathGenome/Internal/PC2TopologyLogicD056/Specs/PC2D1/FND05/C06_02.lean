import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.QSeparation
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_06

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C06_02
open FND04 Arithmetic Enumeration EffectiveSyntax C06_01
universe u v

def Spec.separation : Prop := QSeparation.Spec.separation

def Spec.extensions : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (j : lang [] →ᴸ L) (T : L.Theory),
    T = cn T → j.onTheory (FND04.Hilbert.translate (Q [])) ⊆ T →
    (∀ s ∈ T, s.not ∉ T) →
    ¬ DecidableSet (sent S '' T) ∧
    ((∃ B : L.Theory, CE (sent S '' B) ∧ T = cn B) →
      ¬ ∀ s : L.Sentence, s ∈ T ∨ s.not ∈ T)

def Spec.trueArithmetic : Prop :=
  letI := standard
  let T := (lang []).completeTheory ℕ
  Nonempty (Signature (lang [])) ∧
  FND04.Hilbert.translate (Q []) ⊆ T ∧ cn T = T ∧
  (∀ s ∈ T, s.not ∉ T) ∧ (∀ s : (lang []).Sentence, s ∈ T ∨ s.not ∈ T) ∧
  ∀ S : Signature (lang []),
    (¬ ∃ B : (lang []).Theory, CE (sent S '' B) ∧ cn B = T) ∧ ¬ CE (sent S '' T)

end PC2D1.FND05.C06_02
