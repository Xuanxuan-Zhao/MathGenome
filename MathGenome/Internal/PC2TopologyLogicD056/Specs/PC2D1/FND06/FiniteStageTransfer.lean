import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.FiniteStageTransfer
open SetTheory

def Good {n : ℕ} (d₁ d₂ : Form (Option (Fin n))) (c : TupleForm n)
    (T : L.Theory) : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), models E Core.ZFC →
    ∀ a : Fin n → V,
    transitiveModel E {x | Core.satisfies E d₁ (fun b => b.elim x a)} T →
    transitiveModel E {x | Core.satisfies E d₂ (fun b => b.elim x a)} T →
    Core.satisfies E c a

def Expected.transfer : Prop :=
  ∀ {n : ℕ} (d₁ d₂ : Form (Option (Fin n))) (c : TupleForm n),
    Good.{u} d₁ d₂ c Core.ZFC →
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ Core.ZFC ∧ Good.{u} d₁ d₂ c T

end PC2D1.FND06.FiniteStageTransfer
