import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinGraph

namespace PC2D1.FND06.ThinTrees
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open Core.Recursion Bernstein ThinArithmetic ThinGraph
universe u
variable {M : Type u} (E : M → M → Prop) (o : M)

def Input (z : M) :=
  ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧ Binary E o a ∧ Pack E d f g a z

def Bit (l : Fin 4) (z i j : M) :=
  ∃ d f g a, Pack E d f g a z ∧ graphValue E (![d,f,g,a] l) i j

def Accept (t : Bernstein.Test) (r x z : M) :=
  ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧ Binary E o a ∧
    Pack E d f g a z ∧ Matrix E o t r x d f g a

variable [Nonempty M]
structure Family (r x B : M) (s : Reader) (P : M → M → Prop) : Prop where
  defn : Reflection.D E (fun v : Bool → M => P (v true) (v false))
  unique : ∀ z S T, P z S → P z T → S = T
  domain : ∀ z, Input E o z ↔ ∃ S, P z S
  accepted : ∀ z, E z B ↔ ∃ S, P z S ∧ minimalProperty E o S
  root : ∀ z S, P z S → ∀ a, voidSet E a → ∀ i, E i o → i ≠ a → graphValue E S i a
  mark : ∀ l i j, E i o → E j o → ∃ k, E k o ∧
    ∀ z S, P z S → (Bit E l z i j ↔ ∃ m, E m o ∧ graphValue E S m k)
  openEdge : ∀ z S i j, P z S → E i o → E j o → graphValue E S i j →
    ∃ b, E b o ∧ ∀ z' T, P z' T →
      (∀ l p q, E p b → E q b → (Bit E l z p q ↔ Bit E l z' p q)) → graphValue E T i j
  edges : ∀ d f g a z S, Binary E o d → Binary E o f → Binary E o g → Binary E o a →
    Pack E d f g a z → P z S → ∀ y, setIncl E y o →
      ∀ (v : ℕ → M) w i j, v w = o → E (v i) o → E (v j) o →
        (Test.holds E o (Test.oracles E r x d f g a y) v (s w i j) ↔ graphValue E S (v i) (v j))

def Expected.trees : Prop :=
  ∀ t Q G R, Stage.{u} t Q G R → ∃ s : Reader,
    ∀ {A : Type u} [Nonempty A] (J : A → A → Prop), modelsZF J →
      Core.satisfies J Core.choiceAx default → ∀ w, leastInductive J w → Resources J w G R →
        ∀ r x, setIncl J r w → setIncl J x w → ∀ B, (∀ z, J z B ↔ Accept J w t r x z) →
          ∃ P, Family J w r x B s P
end PC2D1.FND06.ThinTrees
