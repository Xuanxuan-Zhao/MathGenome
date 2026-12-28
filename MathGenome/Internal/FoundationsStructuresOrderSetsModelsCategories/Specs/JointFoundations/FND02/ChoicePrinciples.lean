import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Axioms
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefs

namespace JointFoundations.FND02.Core

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

def wellOrderingAx : L.Sentence := univ (exist (strictWellOrder v1 v0))

namespace Choice
variable {α : Type}

/-- r codes the non-strict order on p. -/
def partialOrder (p r : α) : Form α :=
  relationOn p r ⊓
  ball p (eval (↑₁ r) v0 v0) ⊓
  ball p (ball (↑₁ p)
    ((eval (↑₂ r) v1 v0 ⊓ eval (↑₂ r) v0 v1).imp (eq v1 v0))) ⊓
  ball p (ball (↑₁ p) (ball (↑₂ p)
    ((eval (↑₃ r) v2 v1 ⊓ eval (↑₃ r) v1 v0).imp (eval (↑₃ r) v2 v0))))

/-- No nonemptiness condition on c. -/
def chain (p r c : α) : Form α :=
  subset c p ⊓ ball c (ball (↑₁ c) (eval (↑₂ r) v1 v0 ⊔ eval (↑₂ r) v0 v1))

def boundedChains (p r : α) : Form α :=
  univ ((chain (↑₁ p) (↑₁ r) v0).imp
    (bex (↑₁ p) (ball v1 (eval (↑₃ r) v0 v1))))

def hasMaximal (p r : α) : Form α :=
  bex p (ball (↑₁ p) ((eval (↑₂ r) v1 v0).imp (eq v1 v0)))

def inductiveSet (w : α) : Form α :=
  bex w (empty v0) ⊓ ball w (bex (↑₁ w) (successor v1 v0))

def leastInductive (w : α) : Form α :=
  inductiveSet w ⊓ univ ((inductiveSet v0).imp (subset (↑₁ w) v0))

def serial (x r : α) : Form α :=
  relationOn x r ⊓ ball x (bex (↑₁ x) (eval (↑₂ r) v1 v0))

/-- For each n in w, witness m = n+1 in w and the two successive
values in x. The innermost slots are f(m), f(n), m, n. -/
def steps (w x r f : α) : Form α :=
  ball w (bex (↑₁ w) (successor v1 v0 ⊓
    bex (↑₂ x) (bex (↑₃ x)
      (eval (↑₄ f) v3 v1 ⊓ eval (↑₄ f) v2 v0 ⊓ eval (↑₄ r) v1 v0))))

def pathFrom (w x r a : α) : Form α :=
  exist (functionGraph v0 (↑₁ w) ⊓
    bex (↑₁ w) (empty v0 ⊓ eval v1 v0 (↑₂ a)) ⊓
    steps (↑₁ w) (↑₁ x) (↑₁ r) v0)

/-- The family and selector clauses of choiceAx with index set w. -/
def choiceAt (w : α) : Form α :=
  univ ((functionGraph v0 (↑₁ w) ⊓
    ball (↑₁ w) (univ ((eval v2 v1 v0).imp (empty v0).not))).imp
    (exist (functionGraph v0 (↑₂ w) ⊓
      ball (↑₂ w) (univ ((eval v3 v1 v0).imp (bex v0 (eval v3 v2 v0)))))))

end Choice

def zornAx : L.Sentence :=
  univ (univ (((empty v1).not ⊓ Choice.partialOrder v1 v0 ⊓
    Choice.boundedChains v1 v0).imp (Choice.hasMaximal v1 v0)))

/-- Quantifier order is ω, X, R, then the prescribed start a in X. -/
def dependentChoiceAx : L.Sentence :=
  univ ((Choice.leastInductive v0).imp
    (univ (univ (((empty v1).not ⊓ Choice.serial v1 v0).imp
      (ball v1 (Choice.pathFrom v3 v2 v1 v0))))))

def countableChoiceAx : L.Sentence :=
  univ ((Choice.leastInductive v0).imp (Choice.choiceAt v0))

end JointFoundations.FND02.Core
