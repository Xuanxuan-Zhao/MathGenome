import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.FormulaCodes

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.Core.Truth
open Codes
variable {α : Type}

-- P is the uniform syntax program family from internalCodes, in the
-- argument order of Machine.represents. It contributes no set parameters.
abbrev Programs := Instr → TupleForm 5
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (some (some (some (some (x)))))
local notation "v0" => none
local notation "v1" => some (none)
local notation "v2" => some (some (none))
local notation "v3" => some (some (some (none)))
local notation "v4" => some (some (some (some (none))))
local notation "v5" => some (some (some (some (some (none)))))

def inductiveForm (a : α) : Form α :=
  bex a (empty v0) ⊓ ball a (bex (u1 a) (successor v1 v0))

def omegaForm (o : α) : Form α :=
  inductiveForm o ⊓ univ ((inductiveForm v0).imp (subset (u1 o) v0))

def structureForm (b : Bool) (m e a : α) : Form α :=
  (empty m).not ⊓ ball e (productEntry (u1 m) (u1 m) v0) ⊓
    (if b then subset a m else Core.eq m m)

def operation (P : Programs) (i : Instr) (o x y c r : α) : Form α :=
  Formula.relabel ![o,x,y,c,r] (P i)

def test (P : Programs) (t : Test) (o z c r : α) : Form α :=
  operation P (.test t) o z z c r

def validAt (P : Programs) (b : Bool) (o z n c : α) : Form α :=
  test P .malformed o z c z ⊓
    (exist (test P .levels (u1 o) (u1 z) (u1 c) v0 ⊓
      (mem (u1 n) v0).not) ⊓
    (if b then Core.eq z z else test P .usesUnary o z c z))

def inDepth (P : Programs) (o z d c : α) : Form α :=
  exist (test P .depth (u1 o) (u1 z) (u1 c) v0 ⊓ (mem (u1 d) v0).not)

def paired (P : Programs) (o x y r : α) : Form α :=
  operation P .pair o x y x r

-- Free i has code pair(0,i), bound i has code pair(i+1,0).
def lookupVar (P : Programs) (o z s h x a : α) : Form α :=
  bex o (
    (paired P (u1 o) (u1 z) v0 (u1 x) ⊓ eval (u1 s) v0 (u1 a)) ⊔
    bex (u1 o) (successor v1 v0 ⊓ paired P (u2 o) v0 (u2 z) (u2 x) ⊓
      eval (u2 h) v1 (u2 a)))

-- The row key is (code,(free assignment,bound assignment)).
-- At level zero the second graph is the empty set.
def key (c s h k : α) : Form α :=
  exist (pair (u1 s) (u1 h) v0 ⊓ pair (u1 c) v0 (u1 k))

def holds (r c s h : α) : Form α :=
  bex r (key (u1 c) (u1 s) (u1 h) v0)

def appendForm (h n a g : α) : Form α :=
  univ ((mem v0 (u1 g)).iff (mem v0 (u1 h) ⊔ pair (u1 n) (u1 a) v0))

def universalRow (m r n s h x : α) : Form α :=
  ball m (exist (appendForm (u2 h) (u2 n) v1 v0 ⊓
    holds (u2 r) (u2 x) (u2 s) v0))

def binaryAtom (P : Programs) (o z e s h t x y : α) : Form α :=
  exist (exist (
    lookupVar P (u2 o) (u2 z) (u2 s) (u2 h) (u2 x) v1 ⊓
    lookupVar P (u2 o) (u2 z) (u2 s) (u2 h) (u2 y) v0 ⊓
    ((numeral 0 (u2 t) ⊓ Core.eq v1 v0) ⊔
     (numeral 1 (u2 t) ⊓ eval (u2 e) v1 v0))))

def branchForm (P : Programs) (o z m e a r n s h t x y : α) : Form α :=
  binaryAtom P o z e s h t x y ⊔
  (numeral 2 t ⊓ bex a (lookupVar P (u1 o) (u1 z) (u1 s) (u1 h) (u1 x) v0)) ⊔
  (numeral 3 t ⊓ (holds r x s h).imp (holds r y s h)) ⊔
  (numeral 4 t ⊓ universalRow m r n s h x)

-- Only successors have a true branch, so code 0 (falsum) is false.
-- Witnesses in order are pred c, tag, payload, x, y.
def stepForm (P : Programs) (o z m e a r n c s h : α) : Form α :=
  bex o (successor v0 (u1 c) ⊓
    bex (u1 o) (bex (u2 o) (paired P (u3 o) v1 v0 v2 ⊓
      bex (u3 o) (bex (u4 o) (paired P (u5 o) v1 v0 v2 ⊓
        branchForm P (u5 o) (u5 z) (u5 m) (u5 e) (u5 a) (u5 r)
          (u5 n) (u5 s) (u5 h) v3 v1 v0)))))

-- Exact extension, including exclusion of junk. n is the domain of h.
def row (P : Programs) (b : Bool) (o z m e a d r k : α) : Form α :=
  bex o (bex (u1 o) (
    validAt P b (u2 o) (u2 z) v1 v0 ⊓ inDepth P (u2 o) (u2 z) (u2 d) v0 ⊓
    exist (exist (
      key v2 v1 v0 (u4 k) ⊓ mapEntry (u4 o) (u4 m) v1 ⊓ mapEntry v3 (u4 m) v0 ⊓
      stepForm P (u4 o) (u4 z) (u4 m) (u4 e) (u4 a) (u4 r) v3 v2 v1 v0))))

def table (P : Programs) (b : Bool) (o z m e a d r : α) : Form α :=
  exactSet (row P b (u1 o) (u1 z) (u1 m) (u1 e) (u1 a) (u1 d) (u1 r) v0) r

def atOmega (P : Programs) (b : Bool) (o z m e a c s : α) : Form α :=
  mem c o ⊓ validAt P b o z z c ⊓ mapEntry o m s ⊓
    bex o (test P .depth (u1 o) (u1 z) (u1 c) v0 ⊓
      exist (table P b (u2 o) (u2 z) (u2 m) (u2 e) (u2 a) v1 v0 ⊓
        holds v0 (u2 c) (u2 s) (u2 z)))

def satisfaction (P : Programs) (b : Bool) (m e a c s : α) : Form α :=
  structureForm b m e a ⊓ exist (omegaForm v0 ⊓ bex v0 (empty v0 ⊓
    atOmega P b v1 v0 (u2 m) (u2 e) (u2 a) (u2 c) (u2 s)))

def sat (P : Programs) (m e c s : α) : Form α :=
  satisfaction P false m e m c s

def satUnary (P : Programs) (m e a c s : α) : Form α :=
  satisfaction P true m e a c s

def substructureForm (b : Bool) (m e a l f u : α) : Form α :=
  structureForm b m e a ⊓ structureForm b l f u ⊓ subset m l ⊓
    ball m (
      (if b then (mem v0 (u1 a)).iff (mem v0 (u1 u)) else Core.eq v0 v0) ⊓
      ball (u1 m) ((eval (u2 e) v1 v0).iff (eval (u2 f) v1 v0)))

def agreement (P : Programs) (b : Bool) (o z m e a l f u : α) : Form α :=
  ball o ((validAt P b (u1 o) (u1 z) (u1 z) v0).imp
    (univ ((mapEntry (u2 o) (u2 m) v0).imp
      ((atOmega P b (u2 o) (u2 z) (u2 m) (u2 e) (u2 a) v1 v0).iff
       (atOmega P b (u2 o) (u2 z) (u2 l) (u2 f) (u2 u) v1 v0)))))

def inclusion (P : Programs) (b : Bool) (m e a l f u : α) : Form α :=
  substructureForm b m e a l f u ⊓ exist (omegaForm v0 ⊓ bex v0 (empty v0 ⊓
    agreement P b v1 v0 (u2 m) (u2 e) (u2 a) (u2 l) (u2 f) (u2 u)))

def elementary (P : Programs) (m e l f : α) : Form α :=
  inclusion P false m e m l f l

def elementaryUnary (P : Programs) (m e a l f u : α) : Form α :=
  inclusion P true m e a l f u

end JointFoundations.FND02.Core.Truth

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02
def truthTable_type := ∀ {α : Type}, Core.Truth.Programs → Bool → α → α → α → α → α → α → α → Form α
def sat_type := ∀ {α : Type}, Core.Truth.Programs → α → α → α → α → Form α
def satUnary_type := ∀ {α : Type}, Core.Truth.Programs → α → α → α → α → α → Form α
def elementary_type := ∀ {α : Type}, Core.Truth.Programs → α → α → α → α → Form α
def elementaryUnary_type := ∀ {α : Type}, Core.Truth.Programs → α → α → α → α → α → α → Form α
end Specs.JointFoundations.FND02
