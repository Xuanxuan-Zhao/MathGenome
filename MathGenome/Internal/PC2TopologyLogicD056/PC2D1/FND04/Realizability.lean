import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Realizability

namespace PC2D1.FND04.Realizability

namespace Interface
def value := PC2D1.FND04.Realizability.value
def instanceAt := PC2D1.FND04.Realizability.instanceAt
def realizes := PC2D1.FND04.Realizability.realizes
def ordinary := PC2D1.FND04.Realizability.ordinary
def withProof := PC2D1.FND04.Realizability.withProof
end Interface

theorem withProof_provable {ρ : Nat → Nat} {e : Nat} {B : HA.Form []}
    (h : withProof ρ e B) : HA.HA ∅ (instanceAt ρ B) := by
  unfold withProof at h
  rw [realizes.eq_def] at h
  exact h.1 rfl

theorem withProof_imp_iff (ρ : Nat → Nat) (e : Nat) (A C : HA.Form []) :
    withProof ρ e (.imp A C) ↔
      HA.HA ∅ (instanceAt ρ (.imp A C)) ∧
      ∀ d, withProof ρ d A → ∃ v ∈ Kleene.app e d, withProof ρ v C := by
  unfold withProof
  rw [realizes]
  simp only [forall_const]

end PC2D1.FND04.Realizability
