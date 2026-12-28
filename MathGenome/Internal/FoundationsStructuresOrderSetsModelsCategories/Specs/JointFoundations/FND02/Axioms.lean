import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Membership

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.Core

-- In each context v0 is the innermost variable.
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

def extensionalityAx : L.Sentence :=
  univ (univ ((univ ((mem v0 v2).iff (mem v0 v1))).imp (eq v1 v0)))

def emptySetAx : L.Sentence := exist (empty v0)

def pairingAx : L.Sentence := univ (univ (exist (unordered v2 v1 v0)))

def unionAx : L.Sentence :=
  univ (exist (univ ((mem v0 v1).iff (bex v2 (mem v1 v0)))))

def powerSetAx : L.Sentence :=
  univ (exist (univ ((mem v0 v1).iff (subset v0 v2))))

def infinityAx : L.Sentence :=
  exist (bex v0 (empty v0) ⊓ ball v0 (bex v1 (successor v1 v0)))

def foundationAx : L.Sentence :=
  univ ((empty v0).not.imp (bex v0 (ball v0 (mem v0 v2).not)))

/-- Bind the input set at level zero and the n parameters at levels 1 through n. -/
def closeInput {n : ℕ} (p : Form (Option (Fin n))) : L.Sentence :=
  (BoundedFormula.relabel (n := n+1) (fun i => Sum.inr (i.elim 0 Fin.succ)) p).alls

/-- Context inside the biconditional is t, b, a, parameters (innermost first). -/
def separation {n : ℕ} (φ : Form (Option (Fin n))) : L.Sentence :=
  closeInput (n := n) (exist (univ ((mem v0 v1).iff (mem v0 v2 ⊓
    Formula.relabel (fun i => i.elim none (fun j => some (some (some j)))) φ))))

/-- ψ has slots none for u, some none for t, then the parameters. -/
def applyReplacement {n : ℕ} {α : Type} (ψ : Form (Option (Option (Fin n))))
    (t u : α) (params : Fin n → α) : Form α :=
  Formula.relabel (fun i => i.elim u (fun j => j.elim t params)) ψ

/-- Uniqueness compares a second, unrestricted candidate with the witness.
In the image clause the slots are t, u, b, a, parameters. -/
def replacement {n : ℕ} (ψ : Form (Option (Option (Fin n)))) : L.Sentence :=
  closeInput (n := n) (
    (ball v0 (exist (
      applyReplacement ψ v1 v0 (fun j => some (some (some j))) ⊓
      univ ((applyReplacement ψ v2 v0 (fun j => some (some (some (some j))))).imp
        (eq v0 v1))))).imp
    (exist (univ ((mem v0 v1).iff (bex v2 (
      applyReplacement ψ v0 v1 (fun j => some (some (some (some j))))))))))

/-- For domain I and family A, quantify over each index i and value y = A(i).
The conclusion asks for a graph f on I with a value in y at i. -/
def choiceAx : L.Sentence :=
  univ (univ (
    (functionGraph v0 v1 ⊓ ball v1 (univ ((eval v2 v1 v0).imp (empty v0).not))).imp
    (exist (functionGraph v0 v2 ⊓
      ball v2 (univ ((eval v3 v1 v0).imp (bex v0 (eval v3 v2 v0))))))))

def ZF : L.Theory :=
  {extensionalityAx, emptySetAx, pairingAx, unionAx, powerSetAx, infinityAx, foundationAx} ∪
  {σ | ∃ n : ℕ, ∃ φ : Form (Option (Fin n)), σ = separation φ} ∪
  {σ | ∃ n : ℕ, ∃ ψ : Form (Option (Option (Fin n))), σ = replacement ψ}

def ZFC : L.Theory := insert choiceAx ZF

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02

def sentence_type := L.Sentence
def separation_type := ∀ {n : ℕ}, Form (Option (Fin n)) → L.Sentence
def replacement_type := ∀ {n : ℕ}, Form (Option (Option (Fin n))) → L.Sentence
def theory_type := L.Theory

end Specs.JointFoundations.FND02
