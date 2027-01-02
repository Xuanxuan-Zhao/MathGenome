import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C04_02

namespace PC2D1.FND05.UniformDLO
open FirstOrder JointFoundations.FND03.StrictOrder FND04.PairData

def patterns (B A : L.Structure ℕ) : Set (List ℕ) :=
  {p | ∀ z ∈ p, ∀ w ∈ p,
    @lt ℕ B (fstT z) (fstT w) ↔ @lt ℕ A (sndT z) (sndT w)}

def diagrams (S : EffectiveSyntax.Signature L) (B A : L.Structure ℕ) :=
  Oracle.join (Presentation.fullAtomic S B) (Presentation.fullAtomic S A)

def Expected.backAndForth : Prop :=
  ∀ S : EffectiveSyntax.Signature L, ∃ e, ∀ B A : L.Structure ℕ,
    @Language.Theory.Model L ℕ B dlo → @Language.Theory.Model L ℕ A dlo →
    Oracle.enumerates e (diagrams S B A) (StringCodes.code '' patterns B A) ∧
    C04_04.system B A (patterns B A)

def Expected.uniform : Prop :=
  ∀ S : EffectiveSyntax.Signature L, ∃ e, ∀ B A : L.Structure ℕ,
    @Language.Theory.Model L ℕ B dlo → @Language.Theory.Model L ℕ A dlo →
    ∃ f : Presentation.Iso B A, Oracle.computes e (diagrams S B A)
      (fun n => (@Language.Equiv.toEquiv L ℕ ℕ B A f) n)

end PC2D1.FND05.UniformDLO
