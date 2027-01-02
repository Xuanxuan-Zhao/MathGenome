import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_01

namespace PC2D1.FND04.Realizability
open Arithmetic Deductions

/-- The input number can encode any tuple. Each numerical variable has
a computable projection. The admissible inputs may depend on the reading. -/
def Uniform (ρ : Nat → Nat → Nat) (admissible : Bool → Nat → Prop)
    (A : HA.Form []) : Prop :=
  ∃ e : Nat, ∀ p u, admissible p u →
    ∃ v ∈ Kleene.app e u, realizes p (ρ u) v A

/-- A labelled leaf may project an input or run a supplied axiom program.
One index handles both readings, even for different admissible domains. -/
def LogicalRealizersExpected : Prop :=
  ∀ {Γ : Context (lang []) true} {d : Tree (lang []) true} {A : HA.Form []},
    Typed false Γ d A →
    ∀ (ρ : Nat → Nat → Nat), (∀ x, Computable fun u => ρ u x) →
    ∀ (good : Bool → Nat → Prop),
    (∀ h ∈ Γ, Uniform ρ good h.2) → Uniform ρ good A

end PC2D1.FND04.Realizability
