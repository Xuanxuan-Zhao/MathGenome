import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SetRecursion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TransitiveClosure

universe w
namespace JointFoundations.FND02.Core.ClassRec
open Omega Recursion
abbrev Dom (k : ℕ) := Form (Option (Fin k))
abbrev Rel (k : ℕ) := Form (Option (Option (Fin k)))
variable {M : Type w} [Nonempty M] (E : M → M → Prop) {k : ℕ}
  (D : Dom k) (R : Rel k) (v : Fin k → M)

def point (x : M) := satisfies E D (fun i => i.elim x v)
def edge (y x : M) := point E D v y ∧ instanceRel E R v y x
def predSet (x b : M) := ∀ y, E y b ↔ edge E D R v y x
def setLikeRel := ∀ x, point E D v x → ∃ b, predSet E D R v x b
def inside (a : M) := ∀ x, E x a → point E D v x
def downward (a : M) := inside E D v a ∧
  ∀ x, E x a → ∀ y, edge E D R v y x → E y a
def wellFoundedSets := ∀ a, inside E D v a → (∃ x, E x a) →
  ∃ x, E x a ∧ ∀ y, E y a → ¬ edge E D R v y x
def layer (a b : M) := ∀ y, E y b ↔ ∃ x, E x a ∧ point E D v x ∧ edge E D R v y x
def layers (o x f d : M) := graphOn E f o ∧
  (∀ z, voidSet E z → ∀ a, graphValue E f z a → ∀ y, E y a ↔ y = x) ∧
  (∀ n s a b, E n o → nextSet E n s → graphValue E f n a → graphValue E f s b →
    layer E D R v a b) ∧
  (∀ y, E y d ↔ ∃ n, E n o ∧ ∃ a, graphValue E f n a ∧ E y a)
def represents (a r : M) := ∀ y, E y a → ∀ x, E x a →
  (graphValue E r y x ↔ edge E D R v y x)
variable (p : Rule k)
def classTotal := ∀ x, point E D v x → ∀ b, predSet E D R v x b →
  ∀ g, graphOn E g b → ∃! y, ruleValue E p v x g y
def localSolution (a f : M) := downward E D R v a ∧
  ∃ r, represents E D R v a r ∧ solution E p v a r a f
def solves (F : M → M → Prop) :=
  (∀ x y, F x y → point E D v x) ∧
  ∀ x, point E D v x → (∃! y, F x y) ∧
    ∃ b, predSet E D R v x b ∧ ∃ g, graphOn E g b ∧
      (∀ t, E t b → ∀ z, graphValue E g t z ↔ F t z) ∧
      ∃ y, F x y ∧ ruleValue E p v x g y
end JointFoundations.FND02.Core.ClassRec

open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.Recursion JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def closureAndSetRecursion_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → (∀ a, ∃! b, closureGraph E a b) ∧
  ∀ {k} (p : Rule k) (v : Fin k → M) (A R : M),
  minimalProperty E A R → totalRule E p v A R → ∃! F, solution E p v A R A F

def predecessorLayers_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ {k} (D : Dom k) (R : Rel k) (v : Fin k → M),
  setLikeRel E D R v → ∀ o, leastInductive E o → ∀ x, point E D v x →
  ∃ f d, layers E D R v o x f d ∧ downward E D R v d ∧ E x d ∧
    ∀ c, downward E D R v c → E x c → incl E d c

def classRecursion_type : Prop := ∀ {k} (D : Dom k) (R : Rel k) (p : Rule k),
  ∃ q : Rel k, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ v : Fin k → M, setLikeRel E D R v → wellFoundedSets E D R v →
  classTotal E D R v p →
  solves E D R v p (instanceRel E q v) ∧
  (∀ a, downward E D R v a → ∃! f, localSolution E D R v p a f) ∧
  (∀ a f, localSolution E D R v p a f → ∀ x, E x a → ∀ y,
    graphValue E f x y ↔ instanceRel E q v x y) ∧
  ∀ {l} (s : Rel l) (u : Fin l → M), solves E D R v p (instanceRel E s u) →
    ∀ x y, instanceRel E s u x y ↔ instanceRel E q v x y

end Specs.JointFoundations.FND02
