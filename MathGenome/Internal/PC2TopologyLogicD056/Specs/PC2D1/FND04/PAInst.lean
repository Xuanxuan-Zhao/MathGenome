import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PARecCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SyntaxCodes

namespace PC2D1.FND04.PAInst
open Arithmetic HilbertSyntax PABase Graph PARecCodes SyntaxCodes

structure Rule where
  tag : Nat
  arity : Nat
  src : Nat
  dst : Nat
  deriving DecidableEq

/-- Sort 1 is term, sort 2 is formula. Variable and binder have special payloads. -/
def rules (P : List Nat) : List Rule :=
  [⟨1,0,1,1⟩,⟨2,1,1,1⟩,⟨3,2,1,1⟩,⟨4,2,1,1⟩,⟨5,2,1,2⟩,⟨6,1,2,2⟩,⟨7,2,2,2⟩] ++
  List.ofFn (fun j : Fin P.length => ⟨9+j.val,P.get j,1,2⟩)

variable {M : Type} [(lang []).Structure M]

def lit : Nat → M
  | 0 => FirstOrder.Language.Structure.funMap (L := lang []) Op.zero Fin.elim0
  | n+1 => FirstOrder.Language.Structure.funMap (L := lang []) Op.succ (fun _ => lit n)

def join (x y : M) : M := (FiniteRecords.pair (v 0) (v 1)).realize
  (fun i => if i = 0 then x else y)
def node (t : Nat) (xs : List M) := join (lit t) (xs.foldr join (lit 0))
def varCode (i : M) := join (lit 0) i
def next (k : M) := FirstOrder.Language.Structure.funMap (L := lang []) Op.succ (fun _ => k)

structure Ops (D : Type) where
  kind : D → D
  occursFree : D → D → Prop
  sub : D → D → D → D
  num : D → D

def Ops.closed (o : Ops M) (r : M) := o.kind r = lit 1 ∧ ∀ i, ¬o.occursFree i r
def Ops.U (o : Ops M) (i c n : M) := o.sub i (o.num n) c
def Ops.instances (o : Ops M) (c : M) (xs : List (M × M)) :=
  xs.foldl (fun b p => o.U p.1 b p.2) c

open Classical in
structure Laws (P : List Nat) (o : Ops M) : Prop where
  variableEq : ∀ i r j, o.kind (varCode j) = lit 1 ∧
    (o.occursFree i (varCode j) ↔ i = j) ∧
    o.sub i r (varCode j) = if i = j then r else varCode j
  branch : ∀ d ∈ rules P, ∀ xs : List M, xs.length = d.arity →
    (∀ x ∈ xs, o.kind x = lit d.src) → ∀ i r,
    o.kind (node d.tag xs) = lit d.dst ∧
    (o.occursFree i (node d.tag xs) ↔ ∃ x ∈ xs, o.occursFree i x) ∧
    o.sub i r (node d.tag xs) = node d.tag (xs.map (o.sub i r))
  binder : ∀ j a, o.kind a = lit 2 → ∀ i r,
    o.kind (node 8 [j,a]) = lit 2 ∧
    (o.occursFree i (node 8 [j,a]) ↔ i ≠ j ∧ o.occursFree i a) ∧
    o.sub i r (node 8 [j,a]) = if i = j then node 8 [j,a] else node 8 [j,o.sub i r a]
  base : o.num (lit 0) = node 1 []
  step : ∀ n, o.num (next n) = node 2 [o.num n]
  numerals : ∀ n, o.closed (o.num n)
  preservation : ∀ i r c, o.closed r → (o.kind c = lit 1 ∨ o.kind c = lit 2) →
    o.kind (o.sub i r c) = o.kind c ∧
    ∀ j, o.occursFree j (o.sub i r c) ↔ j ≠ i ∧ o.occursFree j c
  commute : ∀ i j r s c, i ≠ j → o.closed r → o.closed s →
    (o.kind c = lit 1 ∨ o.kind c = lit 2) →
    o.sub j s (o.sub i r c) = o.sub i r (o.sub j s c)
  successorInstance : ∀ (a : Fm P) xs i k,
    o.sub i (node 2 [o.num k]) (o.instances (lit (form a)) xs) =
    o.instances (lit (form a)) (xs ++ [(i,next k)])

structure Graphs where
  kind : F
  free : F
  sub : F
  num : F

def Represents [Nonempty M] (g : Graphs) (o : Ops M) :=
  (∀ ρ : Nat → M, g.kind.toFOL.Realize ρ ↔ ρ 0 = o.kind (ρ 1)) ∧
  (∀ ρ : Nat → M, g.free.toFOL.Realize ρ ↔ ρ 0 =
    (by classical exact if o.occursFree (ρ 1) (ρ 2) then lit 1 else lit 0)) ∧
  (∀ ρ : Nat → M, g.sub.toFOL.Realize ρ ↔ ρ 0 = o.sub (ρ 1) (ρ 2) (ρ 3)) ∧
  (∀ ρ : Nat → M, g.num.toFOL.Realize ρ ↔ ρ 0 = o.num (ρ 1))

open Classical in
def Standard (P : List Nat) (g : Graphs) : Prop :=
  Coded g.kind (fun x : Fin 1 → Nat => if validT P (x 0) then 1 else if validF P (x 0) then 2 else 0) ∧
  Coded g.free (fun x : Fin 2 → Nat => if free P (x 0) (x 1) then 1 else 0) ∧
  Coded g.num (fun x : Fin 1 → Nat => term (numeral (P := P) (x 0))) ∧
  ∃ f : (Fin 3 → Nat) → Nat, Coded g.sub f ∧
    ∀ x, closed P (x 1) → f x = subst P (x 0,x 1) (x 2)

namespace Graphs
open PACollect FiniteRecords
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
local infix:50 " ≐ " => Formula.equal

def constructorCode (tag : Nat) (xs : List T) : T := pair (numeral tag) (xs.foldr pair zero)
def isSort (g : Graphs) (s : Nat) (c : T) := at1 g.kind c (numeral s)
def has (g : Graphs) (i c : T) := at2 g.free i c (numeral 1)
def isClosed (g : Graphs) (c : T) :=
  let j := c.varFinset.sup id + 1
  g.isSort 1 c ⋏ .all j (g.has (v j) c).neg
def put (g : Graphs) (i r c y : T) := useAt g.sub ![i,r,c] y

/-- Relational equations. Intermediate values can be named by arbitrary terms.
In the branch equation each pair names a child and its replacement. -/
structure Internal (P : List Nat) (g : Graphs) : Prop where
  var : ∀ i j r : T, valid (
    ((i ≐ j) ⟹ g.put i r (pair zero j) r) ⋏
    ((i ≐ j).neg ⟹ g.put i r (pair zero j) (pair zero j)))
  branch : ∀ d ∈ rules P, ∀ (xs : List (T × T)), xs.length = d.arity → ∀ i r, valid (
    finiteAnd (xs.map fun p => g.isSort d.src p.1 ⋏ g.put i r p.1 p.2) ⟹
    g.put i r (constructorCode d.tag (xs.map Prod.fst)) (constructorCode d.tag (xs.map Prod.snd)))
  binder : ∀ i j r a y, valid (g.isSort 2 a ⟹
    ((i ≐ j) ⟹ g.put i r (constructorCode 8 [j,a]) (constructorCode 8 [j,a])) ⋏
    ((i ≐ j).neg ⟹ g.put i r a y ⟹ g.put i r (constructorCode 8 [j,a]) (constructorCode 8 [j,y])))
  zeroNum : valid (at1 g.num zero (constructorCode 1 []))
  nextNum : ∀ k r, valid (at1 g.num k r ⟹ at1 g.num (succ k) (constructorCode 2 [r]))
  closedNum : ∀ k r, valid (at1 g.num k r ⟹ g.isClosed r)
  preserve : ∀ s, s = 1 ∨ s = 2 → ∀ i j r c y, valid (
    g.isClosed r ⟹ g.isSort s c ⟹ g.put i r c y ⟹
    g.isSort s y ⋏ equivalent (g.has j y) ((j ≐ i).neg ⋏ g.has j c))
  commute : ∀ t, t = 1 ∨ t = 2 → ∀ i j r s c x y z, valid (
    (i ≐ j).neg ⟹ g.isClosed r ⟹ g.isClosed s ⟹ g.isSort t c ⟹
    g.put i r c x ⟹ g.put j s c y ⟹ equivalent (g.put j s x z) (g.put i r y z))
  /-- c may name the result of any previous tuple of substitutions. -/
  successorInstance : ∀ i c k r s y, valid (
    at1 g.num k r ⟹ at1 g.num (succ k) s ⟹
    equivalent (g.put i (constructorCode 2 [r]) c y) (g.put i s c y))
end Graphs

/-- PA verifies the equations in the definitional extension by the four
graphs. The second clause supplies Hilbert proofs for their eliminations. -/
def expected : Prop := ∀ P, ∃ g, Standard P g ∧ Graphs.Internal P g ∧
  (∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
    ∃ o : Ops N, Represents g o ∧ Laws P o) ∧
  (∀ b : F, (∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
    ∀ o : Ops N, Represents g o → Laws P o → ∀ ρ : Nat → N, b.toFOL.Realize ρ) → valid b)
end PC2D1.FND04.PAInst
