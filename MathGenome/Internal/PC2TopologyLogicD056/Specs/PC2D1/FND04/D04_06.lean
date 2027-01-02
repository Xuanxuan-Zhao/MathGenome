import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalFO
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalMatch

namespace PC2D1.FND04.D04_06
open Modal

/-- The finite branch is identified by the sum of elapsed and remaining edges.
Only the second model has worlds on the infinite branch. -/
inductive World (b : Bool) where
  | root
  | finite (elapsed remaining : ℕ)
  | infinite (enabled : b = true) (elapsed : ℕ)

open World
variable {b c : Bool}

inductive Edge : World b → World b → Prop where
  | start (n : ℕ) : Edge root (finite 0 n)
  | extra (h : b = true) : Edge root (infinite h 0)
  | step (i n : ℕ) : Edge (finite i (n+1)) (finite (i+1) n)
  | next (h : b = true) (i : ℕ) : Edge (infinite h i) (infinite h (i+1))

def chains (b : Bool) : Model.{0} where
  W := World b
  inhabitedWorlds := ⟨root⟩
  R := Edge
  val _ := ∅

def Long (k : ℕ) : World b → Prop
  | root => False
  | finite _ n => k ≤ n
  | infinite _ _ => True

def rooted (b : Bool) := (chains b).generated root

def origin (b : Bool) : (rooted b).W :=
  ⟨root, Relation.ReflTransGen.refl⟩

namespace Expected
universe u v

def translation : Prop := ModalFO.Expected.truth.{u,v}
def invariant : Prop := Modal.Expected.bisimulationAgree.{u,v}
def converse : Prop := Modal.Expected.generatedAgreeBisimulation.{u,v}

def depthAgreement : Prop :=
  ∀ (b c : Bool) (k : ℕ) (x : World b) (y : World c),
    Long k x → Long k y → ∀ A : Formula, A.depth ≤ k →
      ((chains b).Sat x A ↔ (chains c).Sat y A)

def rootAgreement : Prop :=
  ∀ A : Formula, (chains false).Sat root A ↔ (chains true).Sat root A

def noMatch : Prop :=
  ∀ Z : World false → World true → Prop,
    Model.Bisimulation Set.univ (chains false) (chains true) Z → ¬ Z root root

def counterexample : Prop :=
  Model.Agree Set.univ (rooted false) (rooted true) (origin false) (origin true) ∧
  ¬ Model.Bisimulation Set.univ (rooted false) (rooted true)
    (Model.Agree Set.univ (rooted false) (rooted true))

end Expected
end PC2D1.FND04.D04_06
