import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HilbertSyntax

/-! FND05 D03, internal model data. All recursively checked objects below
are numbers. Lists use zero and RM.pair for nil and cons. Set parameters
are names in the second sort. The formula builders thread the next unused
number name, with no reserved names required of the public arguments. -/
namespace PC2D1.FND05.RMModelData
open PC2D1.FND04 TwoSort RM
open Arithmetic (zero succ numeral)
local notation "Z" => (zero : Tm)
local notation "N" => (numeral (P := []))

abbrev Pred := Nat → Formula
def run (xs : List Tm) (p : Pred) : Formula :=
  p (RMRecords.fresh (xs.foldl (fun s x => s ∪ x.varFinset) ∅))
def someNum (f : Tm → Pred) : Pred := fun i => .ex i (f (.var i) (i+1))
def every (f : Tm → Pred) : Pred := fun i => .all i (f (.var i) (i+1))
def both (a b : Pred) : Pred := fun i => .conj (a i) (b i)
def either (a b : Pred) : Pred := fun i => .disj (a i) (b i)
def entails (a b : Pred) : Pred := fun i => .imp (a i) (b i)
def equiv (a b : Pred) : Pred := fun i => .iff (a i) (b i)
def no (a : Pred) : Pred := fun i => .neg (a i)
def eq (a b : Tm) : Pred := fun _ => .equal a b
def below (a b : Tm) : Pred := fun _ => lt a b
def has (u : Nat) (a : Tm) : Pred := fun _ => .mem a u
def reads (b d i x : Tm) : Pred := fun _ => RMRecords.read b d i x
local infixr:35 " ⋏ " => both
local infixr:32 " ⋎ " => either
local infixr:28 " ⟹ " => entails
local infix:26 " ⟺ " => equiv
local infix:50 " ≐ " => eq
local infixr:65 " ⋆ " => pair

/-- A finite record ending in the requested judgment. Each line may
refer only to earlier lines. The step predicate supplies the rules. -/
def trace (step : (Tm → Pred) → Tm → Pred) (goal : Tm) : Pred :=
  someNum fun b => someNum fun d => someNum fun last =>
    reads b d last goal ⋏ every fun i => below i (succ last) ⟹
      someNum fun a => reads b d i a ⋏
        step (fun x => someNum fun j => below j i ⋏ reads b d j x) a

/-- Countably many potential letters of each kind and arity.
Membership of (kind,(index,arity)) declares a letter. Equality is logical. -/
def letter (L : Nat) (kind i k : Tm) := has L (kind ⋆ i ⋆ k)
def languageP (L : Nat) :=
  every fun c => has L c ⟹ someNum fun t => someNum fun i => someNum fun k =>
    c ≐ t ⋆ i ⋆ k ⋏ (t ≐ Z ⋎ t ≐ one) ⋏
      every fun j => letter L t i j ⟹ j ≐ k

def variableCode (i : Tm) := Z ⋆ i
def appCode (f ts : Tm) := one ⋆ f ⋆ ts
def atomCode (r ts : Tm) := N 2 ⋆ r ⋆ ts
def equalityCode (s t : Tm) := N 3 ⋆ s ⋆ t
def negCode (a : Tm) := N 4 ⋆ a
def impCode (a b : Tm) := N 5 ⋆ a ⋆ b
def allCode (x a : Tm) := N 6 ⋆ x ⋆ a
def exCode (x a : Tm) := negCode (allCode x (negCode a))

/-- Read corresponding binders from the nearest end of a stack of
old/new names. With free=true require neither name to be bound. -/
def matchVar (free : Bool) (s x y : Tm) : Pred :=
  trace (fun prev q =>
    (if free then q ≐ Z else no (Z ≐ Z)) ⋎
    someNum fun i => someNum fun j => someNum fun r =>
      q ≐ (i ⋆ j) ⋆ r ⋏
        ((if free then no (Z ≐ Z) else x ≐ i ⋏ y ≐ j) ⋎
         (no (x ≐ i) ⋏ no (y ≐ j) ⋏ prev r))) s

/-- Absence from just one projection of the binder stack. -/
def absent (target : Bool) (s x : Tm) : Pred :=
  trace (fun prev q => q ≐ Z ⋎ someNum fun i => someNum fun j => someNum fun r =>
    q ≐ (i ⋆ j) ⋆ r ⋏ no (x ≐ (if target then j else i)) ⋏ prev r) s

/-- Compare two syntax trees. Modes 0,1,2 are formula, term, argument
list. Modes 3,4 check an inserted term and its lists for capture.
The extra component k counts down the arity of a list. -/
def node (m s a b k : Tm) := (m ⋆ s) ⋆ (a ⋆ b) ⋆ k

def syntaxStep (L : Nat) (allowed : Tm → Pred) (sub : Option (Tm × Tm))
    (prev : Tm → Pred) (q : Tm) : Pred :=
  someNum fun m => someNum fun s => someNum fun a => someNum fun b => someNum fun k =>
  q ≐ node m s a b k ⋏
  ((m ≐ Z ⋏ (
    (someNum fun r => someNum fun n => someNum fun u => someNum fun w =>
      letter L one r n ⋏ a ≐ atomCode r u ⋏ b ≐ atomCode r w ⋏ prev (node (N 2) s u w n)) ⋎
    (someNum fun u => someNum fun w => someNum fun c => someNum fun d =>
      a ≐ equalityCode u w ⋏ b ≐ equalityCode c d ⋏
      prev (node one s u c Z) ⋏ prev (node one s w d Z)) ⋎
    (someNum fun u => someNum fun w =>
      a ≐ negCode u ⋏ b ≐ negCode w ⋏ prev (node Z s u w Z)) ⋎
    (someNum fun u => someNum fun w => someNum fun c => someNum fun d =>
      a ≐ impCode u w ⋏ b ≐ impCode c d ⋏ prev (node Z s u c Z) ⋏ prev (node Z s w d Z)) ⋎
    (someNum fun x => someNum fun y => someNum fun u => someNum fun w =>
      a ≐ allCode x u ⋏ b ≐ allCode y w ⋏ prev (node Z ((x ⋆ y) ⋆ s) u w Z)))) ⋎
   ((m ≐ one ⋎ m ≐ N 3) ⋏ (
    (someNum fun x => a ≐ variableCode x ⋏
      ((m ≐ N 3 ⋏ a ≐ b ⋏ absent true s x) ⋎
       (m ≐ one ⋏ (
         (someNum fun y => b ≐ variableCode y ⋏ matchVar false s x y) ⋎
         (allowed x ⋏ (match sub with
          | none => a ≐ b ⋏ matchVar true s x x
          | some (z,t) =>
            (x ≐ z ⋏ absent false s x ⋏ b ≐ t ⋏ prev (node (N 3) s t t Z)) ⋎
            (no (x ≐ z) ⋏ a ≐ b ⋏ matchVar true s x x))))))) ⋎
    (someNum fun f => someNum fun n => someNum fun u => someNum fun w =>
      letter L Z f n ⋏ a ≐ appCode f u ⋏ b ≐ appCode f w ⋏
      prev (node (succ m) s u w n)))) ⋎
   ((m ≐ N 2 ⋎ m ≐ N 4) ⋏
     ((k ≐ Z ⋏ a ≐ Z ⋏ b ≐ Z) ⋎
      someNum fun n => someNum fun i => someNum fun j =>
      someNum fun u => someNum fun w => someNum fun h =>
        m ≐ succ h ⋏ k ≐ succ n ⋏ a ≐ i ⋆ u ⋏ b ≐ j ⋆ w ⋏
        prev (node h s i j Z) ⋏ prev (node m s u w n))))

def checked (L : Nat) (ok : Tm → Pred) (m a : Tm) :=
  trace (syntaxStep L ok none) (node m Z a a Z)
def anyName (_ : Tm) := Z ≐ Z
def form (L : Nat) (k a : Tm) := checked L (fun x => below x k) Z a
def inst (L : Nat) (x t a b : Tm) :=
  trace (syntaxStep L anyName (some (x,t))) (node Z Z a b Z)

/-- The letters of the Boolean skeleton are whole atomic or universally
quantified formulas. A valuation lists the letters assigned true. -/
def taut (a : Tm) : Pred :=
  every fun l => every fun b => every fun d =>
  trace (fun prev q => someNum fun u => someNum fun v =>
    q ≐ u ⋆ v ⋏ (v ≐ Z ⋎ v ≐ one) ⋏ (
      ((someNum fun i => someNum fun j =>
        u ≐ atomCode i j ⋎ u ≐ equalityCode i j ⋎ u ≐ allCode i j) ⋏
        (v ≐ one ⟺ someNum fun i => below i l ⋏ reads b d i u)) ⋎
      (someNum fun c => u ≐ negCode c ⋏
        ((v ≐ one ⋏ prev (c ⋆ Z)) ⋎ (v ≐ Z ⋏ prev (c ⋆ one)))) ⋎
      (someNum fun c => someNum fun e => u ≐ impCode c e ⋏
        ((v ≐ one ⋏ (prev (c ⋆ Z) ⋎ prev (e ⋆ one))) ⋎
         (v ≐ Z ⋏ prev (c ⋆ one) ⋏ prev (e ⋆ Z)))))) (a ⋆ one)

/-- Named Hilbert syntax as in FND04 C03. Each derivation line
is checked, including open intermediate formulas. -/
def derivesP (L T : Nat) (a : Tm) : Pred :=
  trace (fun prev q => checked L anyName Z q ⋏ (
    (has T q ⋏ form L Z q) ⋎ taut q ⋎
    (someNum fun x => someNum fun u => someNum fun t => someNum fun w =>
      checked L anyName one t ⋏ inst L x t u w ⋏ q ≐ impCode (allCode x u) w) ⋎
    (someNum fun x => someNum fun u => someNum fun w =>
      checked L (fun i => no (i ≐ x)) Z u ⋏
      q ≐ impCode (allCode x (impCode u w)) (impCode u (allCode x w))) ⋎
    (someNum fun t => q ≐ equalityCode t t) ⋎
    (someNum fun x => someNum fun u => someNum fun s => someNum fun t =>
      someNum fun c => someNum fun e =>
      inst L x s u c ⋏ inst L x t u e ⋏ q ≐ impCode (equalityCode s t) (impCode c e)) ⋎
    (someNum fun u => prev u ⋏ prev (impCode u q)) ⋎
    (someNum fun x => someNum fun u => prev u ⋏ q ≐ allCode x u))) a

def theoryP (L T : Nat) :=
  languageP L ⋏ every fun a =>
    (has T a ⟹ form L Z a) ⋏
    (form L Z a ⟹ ((derivesP L T a ⟹ has T a) ⋏
      (has T a ⟺ no (has T (negCode a)))))

/-- Bind k-1 first, leaving variable 0 outermost. -/
def closureP (existential : Bool) (k a c : Tm) :=
  trace (fun prev q => q ≐ k ⋆ a ⋎
    someNum fun i => someNum fun u =>
      prev (succ i ⋆ u) ⋏ q ≐ i ⋆ (if existential then exCode i u else allCode i u))
    (Z ⋆ c)

def belongs (T : Nat) (existential : Bool) (k a : Tm) :=
  someNum fun c => closureP existential k a c ⋏ has T c
def consistentP (L T : Nat) (k a : Tm) := form L k a ⋏ belongs T true k a
def impliesP (T : Nat) (k a b : Tm) := belongs T false k (impCode a b)
def isolatesP (L T : Nat) (k a : Tm) :=
  consistentP L T k a ⋏ every fun b => form L k b ⟹
    impliesP T k a b ⋎ impliesP T k a (negCode b)

/-- Graph of a sequence of pairs (declared arity,formula). Repetitions
are allowed, and the arity need not be minimal. -/
def coveringP (L T I : Nat) :=
  (every fun i => someNum fun k => someNum fun a =>
    has I (i ⋆ k ⋆ a) ⋏ isolatesP L T k a ⋏
    every fun y => has I (i ⋆ y) ⟹ y ≐ k ⋆ a) ⋏
  (every fun k => every fun b => consistentP L T k b ⟹
    someNum fun i => someNum fun a => has I (i ⋆ k ⋆ a) ⋏ impliesP T k a b)

/-- The domain is a nonempty subset of the number sort, functions
are graphs on domain lists, and relations are sets of such lists. -/
def tupleP (D : Nat) (k xs : Tm) :=
  trace (fun prev q => q ≐ Z ⋆ Z ⋎
    someNum fun n => someNum fun x => someNum fun r =>
      has D x ⋏ prev (n ⋆ r) ⋏ q ≐ succ n ⋆ (x ⋆ r)) (k ⋆ xs)

def structureP (L D F : Nat) :=
  languageP L ⋏ (someNum fun x => has D x) ⋏
  every fun f => every fun k => every fun xs =>
    letter L Z f k ⋏ tupleP D k xs ⟹
      someNum fun y => has D y ⋏ has F ((f ⋆ xs) ⋆ y) ⋏
        every fun z => has F ((f ⋆ xs) ⋆ z) ⟹ z ≐ y

def entry (xs i x : Tm) :=
  trace (fun prev q =>
    (someNum fun r => q ≐ Z ⋆ (x ⋆ r)) ⋎
    someNum fun n => someNum fun y => someNum fun r =>
      prev (n ⋆ r) ⋏ q ≐ succ n ⋆ (y ⋆ r)) (i ⋆ xs)

/-- Update a variable, extending the tuple as far as needed. Padding
positions outside the old context can be arbitrary domain elements. -/
def updateP (D : Nat) (k xs i x ys : Tm) :=
  ((below i k ⋏ tupleP D k ys) ⋎ (no (below i k) ⋏ tupleP D (succ i) ys)) ⋏
  entry ys i x ⋏ every fun j => below j k ⋏ no (j ≐ i) ⟹
    someNum fun y => entry xs j y ⋏ entry ys j y

/-- Simultaneous evaluation of terms and lists of terms on well-formed
inputs. The function graph includes nullary applications. -/
def evalP (F : Nat) (xs mode t y : Tm) :=
  trace (fun prev q =>
    (someNum fun i => someNum fun z => q ≐ Z ⋆ variableCode i ⋆ z ⋏ entry xs i z) ⋎
    (someNum fun f => someNum fun ts => someNum fun vs => someNum fun z =>
      q ≐ Z ⋆ appCode f ts ⋆ z ⋏ prev (one ⋆ ts ⋆ vs) ⋏ has F ((f ⋆ vs) ⋆ z)) ⋎
    q ≐ one ⋆ Z ⋆ Z ⋎
    (someNum fun u => someNum fun us => someNum fun w => someNum fun ws =>
      q ≐ one ⋆ (u ⋆ us) ⋆ (w ⋆ ws) ⋏ prev (Z ⋆ u ⋆ w) ⋏ prev (one ⋆ us ⋆ ws)))
    (mode ⋆ t ⋆ y)

def holds (S : Nat) (a xs : Tm) := has S (a ⋆ xs)
def clauses (D F R S : Nat) (k a xs : Tm) :=
  (every fun r => every fun ts => a ≐ atomCode r ts ⟹
    (holds S a xs ⟺ someNum fun vs => evalP F xs one ts vs ⋏ has R (r ⋆ vs))) ⋏
  (every fun t => every fun u => a ≐ equalityCode t u ⟹
    (holds S a xs ⟺ someNum fun z => evalP F xs Z t z ⋏ evalP F xs Z u z)) ⋏
  (every fun u => a ≐ negCode u ⟹ (holds S a xs ⟺ no (holds S u xs))) ⋏
  (every fun u => every fun w => a ≐ impCode u w ⟹
    (holds S a xs ⟺ (holds S u xs ⟹ holds S w xs))) ⋏
  (every fun i => every fun u => a ≐ allCode i u ⟹
    (holds S a xs ⟺ every fun x => has D x ⟹
      every fun ys => updateP D k xs i x ys ⟹ holds S u ys))

def fullP (L D F R S : Nat) :=
  structureP L D F ⋏ every fun k => every fun a => every fun xs =>
    form L k a ⋏ tupleP D k xs ⟹ clauses D F R S k a xs

def modelP (L T D F R S : Nat) :=
  fullP L D F R S ⋏ every fun a => has T a ⟹ form L Z a ⋏ holds S a Z

def atomicP (L T D F R S : Nat) :=
  modelP L T D F R S ⋏ every fun k => every fun xs => tupleP D k xs ⟹
    someNum fun a => isolatesP L T k a ⋏ holds S a xs

/- Public two-sorted formulas. -/
def language (L : Nat) : Formula :=
  run [] (languageP L)
def formula (L : Nat) (k a : Tm) : Formula :=
  run [k, a] (form L k a)
def derives (L T : Nat) (a : Tm) : Formula :=
  run [a] (derivesP L T a)
def theory (L T : Nat) : Formula :=
  run [] (theoryP L T)
def consistent (L T : Nat) (k a : Tm) : Formula :=
  run [k, a] (consistentP L T k a)
def isolates (L T : Nat) (k a : Tm) : Formula :=
  run [k, a] (isolatesP L T k a)
def covering (L T I : Nat) : Formula :=
  run [] (coveringP L T I)
def tuple (D : Nat) (k u : Tm) : Formula :=
  run [k, u] (tupleP D k u)
def structureData (L D F : Nat) : Formula :=
  run [] (structureP L D F)
def fullSatisfaction (L D F R S : Nat) : Formula :=
  run [] (fullP L D F R S)
def model (L T D F R S : Nat) : Formula :=
  run [] (modelP L T D F R S)
def atomic (L T D F R S : Nat) : Formula :=
  run [] (atomicP L T D F R S)

namespace Expected
def languageType := Nat → Formula
def formulaType := Nat → Tm → Tm → Formula
def derivesType := Nat → Nat → Tm → Formula
def theoryType := Nat → Nat → Formula
def consistentType := Nat → Nat → Tm → Tm → Formula
def isolatesType := Nat → Nat → Tm → Tm → Formula
def coveringType := Nat → Nat → Nat → Formula
def tupleType := Nat → Tm → Tm → Formula
def structureDataType := Nat → Nat → Nat → Formula
def fullSatisfactionType := Nat → Nat → Nat → Nat → Nat → Formula
def modelType := Nat → Nat → Nat → Nat → Nat → Nat → Formula
def atomicType := Nat → Nat → Nat → Nat → Nat → Nat → Formula
end Expected
end PC2D1.FND05.RMModelData
