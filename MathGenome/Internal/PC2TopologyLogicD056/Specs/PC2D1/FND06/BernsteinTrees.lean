import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Bernstein

namespace PC2D1.FND06.Bernstein.Expected
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Omega
universe u

def treeAgreement : Prop :=
  ∃ (T : Finset L.Sentence) (realForm goodForm : Form (Fin 1)) (pathForm : Form (Fin 2)),
    (T : L.Theory) ⊆ Core.ZF ∧
    ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∀ m, Core.transSet E m → ∀ h : E o m,
      let S : Set M := {z | E z m}
      letI : Nonempty S := ⟨⟨o,h⟩⟩
      let J := sub E S
      Models J T → leastInductive J ⟨o,h⟩ →
      (∀ z : S, Core.satisfies J realForm ![z] ↔ setIncl E z.val o) ∧
      (∀ t : S, setIncl E t.val o → (Core.satisfies J goodForm ![t] ↔ Good E o t.val)) ∧
      ∀ t z : S, setIncl E t.val o → setIncl E z.val o →
        (Core.satisfies J pathForm ![t,z] ↔ Path E o t.val z.val)

end PC2D1.FND06.Bernstein.Expected
