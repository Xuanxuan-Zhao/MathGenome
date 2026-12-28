import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SatisfactionFormula
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClosureFormula

namespace JointFoundations.FND02.Core.Constructible
open Truth
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (some (some (some (some (x)))))

-- P throughout is the syntax family furnished by internalCodes.
def membershipEdges (m e : α) : Form α :=
  exactSet (bex (u1 m) (bex (u2 m) (mem v1 v0 ⊓ pair v1 v0 v2))) e

def slice (a m r : α) : Form α :=
  exactSet (mem v0 (u1 m) ⊓ mem v0 (u1 a)) r

-- The two components of a section code are k and c. Free slots must be < k+1.
def sectionSyntax (P : Programs) (b : Bool) (o z k c : α) : Form α :=
  mem k o ⊓ mem c o ⊓ validAt P b o z z c ⊓
    bex o (successor (u1 k) v0 ⊓
      bex (u1 o) (test P .width (u2 o) (u2 z) (u2 c) v0 ⊓ (mem v1 v0).not))

-- s(0)=x, s(i+1)=t(i) for i<k, and s(i+1)=x thereafter.
def padded (o z m k t x s : α) : Form α :=
  mapEntry o m s ⊓ eval s z x ⊓
    ball o (bex (u1 o) (successor v1 v0 ⊓
      ((mem v1 (u2 k) ⊓ bex (u2 m)
        (eval (u3 t) v2 v0 ⊓ eval (u3 s) v1 v0)) ⊔
       ((mem v1 (u2 k)).not ⊓ eval (u2 s) v0 (u2 x)))))

def sectionAt (P : Programs) (b : Bool) (o z m e r k c t y : α) : Form α :=
  exactSet (mem v0 (u1 m) ⊓ exist (
    padded (u2 o) (u2 z) (u2 m) (u2 k) (u2 t) v1 v0 ⊓
    satisfaction P b (u2 m) (u2 e) (u2 r) (u2 c) v0)) y

def definableSection (P : Programs) (b : Bool) (o z m e r y : α) : Form α :=
  bex o (bex (u1 o) (sectionSyntax P b (u2 o) (u2 z) v1 v0 ⊓
    exist (mapEntry v2 (u3 m) v0 ⊓
      sectionAt P b (u3 o) (u3 z) (u3 m) (u3 e) (u3 r) v2 v1 v0 (u3 y))))

def collect (P : Programs) (b : Bool) (m r d : α) : Form α :=
  exist (omegaForm v0 ⊓ bex v0 (empty v0 ⊓
    exist (membershipEdges (u3 m) v0 ⊓
      exactSet (definableSection P b v3 v2 (u4 m) v1 (u4 r) v0) (u3 d))))

def defGraph (P : Programs) (m d : α) : Form α :=
  (empty m ⊓ unordered m m d) ⊔ ((empty m).not ⊓ collect P false m m d)

def defUnaryGraph (P : Programs) (a m d : α) : Form α :=
  (empty m ⊓ unordered m m d) ⊔ ((empty m).not ⊓
    exist (slice (u1 a) (u1 m) v0 ⊓ collect P true (u1 m) v0 (u1 d)))

-- A present base parameter starts the recursion at tc({a}).
def initial (base : Option α) (y : α) : Form α :=
  match base with
  | none => empty y
  | some a => exist (unordered (u1 a) (u1 a) v0 ⊓ TC v0 (u1 y))

def step (P : Programs) (pred : Option α) (m y : α) : Form α :=
  match pred with
  | none => defGraph P m y
  | some a => defUnaryGraph P a m y

def stageRule (P : Programs) (base pred : Option α) (f i y : α) : Form α :=
  (ordinalZero i ⊓ initial base y) ⊔
  bex i (ordinalSucc v0 (u1 i) ⊓ exist (eval (u2 f) v1 v0 ⊓
    step P (pred.map (fun a => u2 a)) v0 (u2 y))) ⊔
  (nonzeroLimit i ⊓ ordinalSupBelow (graphRel f) i y)

-- Recursion through and including index i.
def hierarchyGraph (P : Programs) (base pred : Option α) (i f : α) : Form α :=
  ordinal i ⊓ exist (successor (u1 i) v0 ⊓ functionGraph (u1 f) v0 ⊓
    ball v0 (exist (eval (u3 f) v1 v0 ⊓
      stageRule P (base.map (fun a => u3 a)) (pred.map (fun a => u3 a)) (u3 f) v1 v0)))

def stage (P : Programs) (base pred : Option α) (i y : α) : Form α :=
  exist (hierarchyGraph P (base.map some) (pred.map some) (u1 i) v0 ⊓ eval v0 (u1 i) (u1 y))

def lStage (P : Programs) (i y : α) := stage P none none i y
def lOfStage (P : Programs) (a i y : α) := stage P (some a) none i y
def lPredicateStage (P : Programs) (a i y : α) := stage P none (some a) i y

def inL (P : Programs) (x : α) : Form α :=
  exist (exist (lStage P v1 v0 ⊓ mem (u2 x) v0))

def inLOf (P : Programs) (a x : α) : Form α :=
  exist (exist (lOfStage P (u2 a) v1 v0 ⊓ mem (u2 x) v0))

def inLPredicate (P : Programs) (a x : α) : Form α :=
  exist (exist (lPredicateStage P (u2 a) v1 v0 ⊓ mem (u2 x) v0))

def vEqualsL (P : Programs) : L.Sentence := univ (inL P v0)

end JointFoundations.FND02.Core.Constructible

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02
def binaryConstructible_type := ∀ {α : Type}, Core.Truth.Programs → α → α → Form α
def ternaryConstructible_type := ∀ {α : Type}, Core.Truth.Programs → α → α → α → Form α
def hierarchyGraph_type := ∀ {α : Type}, Core.Truth.Programs → Option α → Option α → α → α → Form α
def inL_type := ∀ {α : Type}, Core.Truth.Programs → α → Form α
def vEqualsL_type := Core.Truth.Programs → L.Sentence
end Specs.JointFoundations.FND02
