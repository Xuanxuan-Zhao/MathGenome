import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Bernstein

universe u
namespace PC2D1.FND06.BernsteinOrder
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible PC2D1.FND06.CountableLevels

def Comparison {M : Type u} [Nonempty M] (E : M → M → Prop)
    (P : Programs) (T : Finset L.Sentence) (c : Form (Fin 3)) (o r : M) : Prop :=
  ∀ m, Core.transSet E m → ∀ (hr : E r m), E o m →
    let S := {x | E x m}
    letI : Nonempty S := ⟨⟨r,hr⟩⟩
    let J := sub E S
    let a : S := ⟨r,hr⟩
    Models J T → (∀ x, x ∈ relativeL J P a) →
      ∀ y z : S, At J true a c y z ↔ At E true r c y.val z.val

namespace Expected
def bernsteinOrder : Prop :=
  ∃ (P : Programs) (T : Finset L.Sentence) (q c : Form (Fin 3)), (T : L.Theory) ⊆ Core.ZF ∧
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P) ∧
    ∀ o, leastInductive E o → ∀ r, setIncl E r o →
      let S := relativeL E P r
      Comparison E P T c o r ∧
      Core.innerModel E Core.ZFC S ∧ Laws E P true r q c ∧
      (Core.satisfies E Core.choiceAx default → StageBounds E P o r) ∧
      ∃ (_ : Nonempty S) (w a : S), w.val = o ∧ a.val = r ∧ InClass E P q c S w a
end Expected
end PC2D1.FND06.BernsteinOrder
