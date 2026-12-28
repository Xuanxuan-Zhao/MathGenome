import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Infinitary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Inaccessible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Trees
import Batteries.Tactic.OpenPrivate

/-!
The formulas in Core.Inf describe occurrence trees using the child-to-parent relation.
Each term or formula in a tree uses the same small alphabet v, with displayed
contexts e recording which variables may be free. A block varies a simultaneous
assignment on its set of bound variables. Assignments outside the block stay fixed.

At a node the recursion stores a subset of (v → d) × d. A term stores the graph
of its value function. A formula stores the product of its satisfying assignments
with d. The domain is nonempty, so existence of an output tests truth.

The S-prefixed predicates below unpack the corresponding membership formulas.
Their realization lemmas allow Separation and Replacement in arbitrary models,
including models whose internal well-founded relations are externally ill-founded.
-/
open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Recursion
namespace Infinitary
abbrev short := @Core.Inf.short
abbrev tuple := @Core.Inf.tuple
abbrev assignments := @Core.Inf.assignments
abbrev rectangle := @Core.Inf.rectangle
abbrev wf := @Core.Inf.wf
abbrev kids := @Core.Inf.kids
abbrev joinFamily := @Core.Inf.joinFamily
abbrev tier := @Core.Inf.tier
abbrev layered := @Core.Inf.layered
abbrev arityMap := @Core.Inf.arityMap
abbrev signature := @Core.Inf.signature
abbrev part := @Core.Inf.part
abbrev structureOn := @Core.Inf.structureOn
abbrev operation := @Core.Inf.operation
abbrev predicate := @Core.Inf.predicate
abbrev extendsMap := @Core.Inf.extendsMap
abbrev tag := @Core.Inf.tag
abbrev op0 := @Core.Inf.op0
abbrev op1 := @Core.Inf.op1
abbrev op2 := @Core.Inf.op2
abbrev op3 := @Core.Inf.op3
abbrev op4 := @Core.Inf.op4
abbrev op5 := @Core.Inf.op5
abbrev op6 := @Core.Inf.op6
abbrev op7 := @Core.Inf.op7
abbrev op8 := @Core.Inf.op8
abbrev args := @Core.Inf.args
abbrev atomicNode := @Core.Inf.atomicNode
abbrev oneChild := @Core.Inf.oneChild
abbrev node := @Core.Inf.node
abbrev scopeAt := @Core.Inf.scopeAt
abbrev expression := @Core.Inf.expression
abbrev readAt := @Core.Inf.readAt
abbrev holdsAt := @Core.Inf.holdsAt
abbrev inputs := @Core.Inf.inputs
abbrev agreeOff := @Core.Inf.agreeOff
abbrev variant := @Core.Inf.variant
abbrev appCase := @Core.Inf.appCase
abbrev relCase := @Core.Inf.relCase
abbrev clause := @Core.Inf.clause
abbrev entry := @Core.Inf.entry
abbrev step := @Core.Inf.step
abbrev table := @Core.Inf.table
abbrev evaluation := @Core.Inf.evaluation
abbrev codeTree := @Core.Inf.codeTree
abbrev sentence := @Core.Inf.sentence
abbrev trueIn := @Core.Inf.trueIn
abbrev satisfiable := @Core.Inf.satisfiable
abbrev theory := @Core.Inf.theory
abbrev localModels := @Core.Inf.localModels
abbrev weaklyCompact := @Core.Inf.weaklyCompact
abbrev matched := @Core.Inf.matched
abbrev aligned := @Core.Inf.aligned
abbrev compatible := @Core.Inf.compatible
abbrev isoMap := @Core.Inf.isoMap
abbrev varMatch := @Core.Inf.varMatch
abbrev blockMatch := @Core.Inf.blockMatch
abbrev funMatch := @Core.Inf.funMatch
abbrev relMatch := @Core.Inf.relMatch
abbrev renameAt := @Core.Inf.renameAt
abbrev renameData := @Core.Inf.renameData
end Infinitary

namespace Truth
open Core.Inf
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval realGraph realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}

def Num (E : M → M → Prop) : ℕ → M → Prop
  | 0, x => Omega.voidSet E x
  | n+1, x => ∃ y, Num E n y ∧ Omega.nextSet E y x

omit [Nonempty M] in
theorem rNum (n : ℕ) (x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.numeral n x) s ↔ Num E n (s x) := by
  let _ := interpret E
  induction n generalizing α with
  | zero => simp only [Core.numeral,Core.empty,univClause,Formula.realize_not,memReal,Option.elim,Num,Omega.voidSet]
  | succ n ih =>
    simp only [Core.numeral,Core.successor,existClause,univClause,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_iff,ih,memReal,eqReal,Option.elim,Num,Omega.nextSet]

omit [Nonempty M] in
theorem rOmega (x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.omegaSet x) s ↔ Omega.leastInductive E (s x) := by
  let _ := interpret E
  simp only [Core.omegaSet,Core.inductiveSet,Core.empty,Core.successor,Core.subset,Core.ball,Core.bex,
    univClause,existClause,Formula.realize_not,Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,
    Formula.realize_iff,memReal,eqReal,Option.elim,Omega.leastInductive,Omega.inductiveSet,Omega.voidSet,
    Omega.nextSet,Omega.incl]

def Sshort (E : M → M → Prop) (k a : M) : Prop :=
  (∃ l, (isCardOf E a l ∧ E l k))

theorem rshort (k a : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.short k a) env ↔
      Sshort E (env k) (env a) := by
  let _ := interpret E
  simp only [Core.Inf.short, Sshort, existClause, Formula.realize_inf, realCard, memReal,
    Option.elim]

def Stuple (E : M → M → Prop) (v d a : M) : Prop :=
  (graphOn E a v ∧ (∀ i, (∀ y, (graphValue E a i y → E y d))))

theorem rtuple (v d a : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.tuple v d a) env ↔
      Stuple E (env v) (env d) (env a) := by
  let _ := interpret E
  simp only [Core.Inf.tuple, Stuple, univClause, Formula.realize_imp, Formula.realize_inf,
    realGraph, realEval, memReal, Option.elim]

def Sassignments (E : M → M → Prop) (v d b : M) : Prop :=
  (∀ a, (E a b ↔ Stuple E v d a))

theorem rassignments (v d b : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.assignments v d b) env ↔
      Sassignments E (env v) (env d) (env b) := by
  let _ := interpret E
  simp only [Core.Inf.assignments, Sassignments, rtuple, univClause, Formula.realize_iff, memReal,
    Option.elim]

def Srectangle (E : M → M → Prop) (b d w : M) : Prop :=
  (∀ z, (E z w ↔ (∃ a, E a b ∧ ∃ y, E y d ∧ kuratowski E a y z)))

theorem rrectangle (b d w : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.rectangle b d w) env ↔
      Srectangle E (env b) (env d) (env w) := by
  let _ := interpret E
  simp only [Core.Inf.rectangle, Srectangle, Core.productEntry, Core.bex, existClause, univClause,
    Formula.realize_iff, Formula.realize_inf, Hartogs.rp, memReal, Option.elim]

def Swf (E : M → M → Prop) (a r : M) : Prop :=
  (∀ b, ((Omega.incl E b a ∧ (∃ i, E i b)) → (∃ x, (E x b ∧ (∀ y, (E y b → (¬ graphValue E r y x)))))))

theorem rwf (a r : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.wf a r) env ↔
      Swf E (env a) (env r) := by
  let _ := interpret E
  simp only [Core.Inf.wf, Swf, Core.subset, Core.ball, existClause, univClause, Formula.realize_not,
    Formula.realize_imp, Formula.realize_inf, realEval, memReal, Option.elim, Omega.incl]

def Skids (E : M → M → Prop) (a r x s : M) : Prop :=
  (∀ y, (E y s ↔ (E y a ∧ graphValue E r y x)))

theorem rkids (a r x s : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.kids a r x s) env ↔
      Skids E (env a) (env r) (env x) (env s) := by
  let _ := interpret E
  simp only [Core.Inf.kids, Skids, univClause, Formula.realize_iff, Formula.realize_inf, realEval,
    memReal, Option.elim]

def SjoinFamily (E : M → M → Prop) (i f u : M) : Prop :=
  (graphOn E f i ∧ (∀ x, (E x u ↔ (∃ j, (∃ s, (graphValue E f j s ∧ E x s))))))

theorem rjoinFamily (i f u : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.joinFamily i f u) env ↔
      SjoinFamily E (env i) (env f) (env u) := by
  let _ := interpret E
  simp only [Core.Inf.joinFamily, SjoinFamily, existClause, univClause, Formula.realize_iff,
    Formula.realize_inf, realGraph, realEval, memReal, Option.elim]

def Stier (E : M → M → Prop) (k a r i u : M) : Prop :=
  (∃ f, (SjoinFamily E i f u ∧ (∀ j, (∀ s, (graphValue E f j s → (Skids E a r j s ∧ Sshort E k s))))))

theorem rtier (k a r i u : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.tier k a r i u) env ↔
      Stier E (env k) (env a) (env r) (env i) (env u) := by
  let _ := interpret E
  simp only [Core.Inf.tier, Stier, rshort, rkids, rjoinFamily, existClause, univClause,
    Formula.realize_imp, Formula.realize_inf, realEval, Option.elim]

def Slayered (E : M → M → Prop) (k a r t o h : M) : Prop :=
  (graphOn E h o ∧ (∀ z, (Omega.voidSet E z → (∃ i, (graphValue E h z i ∧ (∀ y, (E y i ↔ (y = t))))))) ∧ (∀
    n, (∀ m, (∀ i, (∀ u, ((E n o ∧ Omega.nextSet E n m ∧ graphValue E h n i ∧ graphValue E h m u) → Stier E
    k a r i u))))) ∧ SjoinFamily E o h a)

theorem rlayered (k a r t o h : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.layered k a r t o h) env ↔
      Slayered E (env k) (env a) (env r) (env t) (env o) (env h) := by
  let _ := interpret E
  simp only [Core.Inf.layered, Slayered, rjoinFamily, rtier, Core.empty, Core.successor,
    existClause, univClause, Formula.realize_not, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_sup, realGraph, realEval, memReal, eqReal, Option.elim,
    Omega.voidSet, Omega.nextSet, and_assoc]

def SarityMap (E : M → M → Prop) (k f : M) : Prop :=
  (∃ s, (graphOn E f s ∧ (∀ x, (∀ i, (graphValue E f x i → E i k)))))

theorem rarityMap (k f : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.arityMap k f) env ↔
      SarityMap E (env k) (env f) := by
  let _ := interpret E
  simp only [Core.Inf.arityMap, SarityMap, existClause, univClause, Formula.realize_imp,
    Formula.realize_inf, realGraph, realEval, memReal, Option.elim]

def Ssignature (E : M → M → Prop) (k f p : M) : Prop :=
  (SarityMap E k f ∧ SarityMap E k p)

theorem rsignature (k f p : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.signature k f p) env ↔
      Ssignature E (env k) (env f) (env p) := by
  let _ := interpret E
  simp only [Core.Inf.signature, Ssignature, rarityMap, Formula.realize_inf]

def Spart (E : M → M → Prop) (f i : M) : Prop :=
  (∃ s, (graphOn E i s ∧ (∀ x, (E x s → (∃ val, graphValue E f x val)))))

theorem rpart (f i : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.part f i) env ↔
      Spart E (env f) (env i) := by
  let _ := interpret E
  simp only [Core.Inf.part, Spart, Core.domainEntry, existClause, univClause, Formula.realize_imp,
    Formula.realize_inf, realGraph, realEval, memReal, Option.elim]

def SstructureOn (E : M → M → Prop) (f p d c i j : M) : Prop :=
  (E c d ∧ Spart E f i ∧ Spart E p j ∧ (∀ x, (∀ l, (∀ g, ((graphValue E f x l ∧ graphValue E i x g) → (∃ b,
    (Sassignments E l d b ∧ Stuple E b d g)))))) ∧ (∀ x, (∀ l, (∀ g, ((graphValue E p x l ∧ graphValue E j x
    g) → (∀ u, (E u g → Stuple E l d u)))))))

theorem rstructureOn (f p d c i j : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.structureOn f p d c i j) env ↔
      SstructureOn E (env f) (env p) (env d) (env c) (env i) (env j) := by
  let _ := interpret E
  simp only [Core.Inf.structureOn, SstructureOn, rtuple, rassignments, rpart, existClause,
    univClause, Formula.realize_imp, Formula.realize_inf, realEval, memReal, Option.elim, and_assoc]

def Soperation (E : M → M → Prop) (i c s u y : M) : Prop :=
  ((∃ g, (graphValue E i s g ∧ graphValue E g u y)) ∨ ((¬ (∃ val, graphValue E i s val)) ∧ (y = c)))

theorem roperation (i c s u y : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.operation i c s u y) env ↔
      Soperation E (env i) (env c) (env s) (env u) (env y) := by
  let _ := interpret E
  simp only [Core.Inf.operation, Soperation, Core.domainEntry, existClause, Formula.realize_not,
    Formula.realize_inf, Formula.realize_sup, realEval, eqReal, Option.elim]

def Spredicate (E : M → M → Prop) (j s u : M) : Prop :=
  (∃ g, (graphValue E j s g ∧ E u g))

theorem rpredicate (j s u : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.predicate j s u) env ↔
      Spredicate E (env j) (env s) (env u) := by
  let _ := interpret E
  simp only [Core.Inf.predicate, Spredicate, existClause, Formula.realize_inf, realEval, memReal,
    Option.elim]

def SextendsMap (E : M → M → Prop) (f q : M) : Prop :=
  (∀ x, (∀ l, (graphValue E f x l → graphValue E q x l)))

theorem rextendsMap (f q : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.extendsMap f q) env ↔
      SextendsMap E (env f) (env q) := by
  let _ := interpret E
  simp only [Core.Inf.extendsMap, SextendsMap, univClause, Formula.realize_imp, realEval,
    Option.elim]

def Stag (E : M → M → Prop) (o x n : M) : Prop :=
  graphValue E o x n

theorem rtag (o x n : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.tag o x n) env ↔
      Stag E (env o) (env x) (env n) := by
  let _ := interpret E
  simp only [Core.Inf.tag, Stag, realEval]

def Sop0 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 0 z ∧ Stag E o x z))

theorem rop0 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op0 o x) env ↔
      Sop0 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op0, Sop0, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop1 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 1 z ∧ Stag E o x z))

theorem rop1 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op1 o x) env ↔
      Sop1 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op1, Sop1, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop2 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 2 z ∧ Stag E o x z))

theorem rop2 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op2 o x) env ↔
      Sop2 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op2, Sop2, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop3 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 3 z ∧ Stag E o x z))

theorem rop3 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op3 o x) env ↔
      Sop3 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op3, Sop3, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop4 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 4 z ∧ Stag E o x z))

theorem rop4 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op4 o x) env ↔
      Sop4 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op4, Sop4, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop5 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 5 z ∧ Stag E o x z))

theorem rop5 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op5 o x) env ↔
      Sop5 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op5, Sop5, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop6 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 6 z ∧ Stag E o x z))

theorem rop6 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op6 o x) env ↔
      Sop6 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op6, Sop6, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop7 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 7 z ∧ Stag E o x z))

theorem rop7 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op7 o x) env ↔
      Sop7 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op7, Sop7, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sop8 (E : M → M → Prop) (o x : M) : Prop :=
  (∃ z, (Num E 8 z ∧ Stag E o x z))

theorem rop8 (o x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.op8 o x) env ↔
      Sop8 E (env o) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.op8, Sop8, rtag, existClause, Formula.realize_inf, rNum, Option.elim]

def Sargs (E : M → M → Prop) (l x h q : M) : Prop :=
  (∃ z, (graphValue E l x z ∧ kuratowski E h q z))

theorem rargs (l x h q : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.args l x h q) env ↔
      Sargs E (env l) (env x) (env h) (env q) := by
  let _ := interpret E
  simp only [Core.Inf.args, Sargs, existClause, Formula.realize_inf, Hartogs.rp, realEval,
    Option.elim]

def SreadAt (E : M → M → Prop) (g x a y : M) : Prop :=
  (∃ u, (graphValue E g x u ∧ graphValue E u a y))

theorem rreadAt (g x a y : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.readAt g x a y) env ↔
      SreadAt E (env g) (env x) (env a) (env y) := by
  let _ := interpret E
  simp only [Core.Inf.readAt, SreadAt, existClause, Formula.realize_inf, realEval, Option.elim]

def SholdsAt (E : M → M → Prop) (g x a : M) : Prop :=
  (∃ y, SreadAt E g x a y)

theorem rholdsAt (g x a : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.holdsAt g x a) env ↔
      SholdsAt E (env g) (env x) (env a) := by
  let _ := interpret E
  simp only [Core.Inf.holdsAt, SholdsAt, rreadAt, existClause, Option.elim]

def Sinputs (E : M → M → Prop) (g a h q d u : M) : Prop :=
  (Stuple E h d u ∧ (∀ z, (∀ x, (∀ y, ((graphValue E q z x ∧ graphValue E u z y) → SreadAt E g x a y)))))

theorem rinputs (g a h q d u : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.inputs g a h q d u) env ↔
      Sinputs E (env g) (env a) (env h) (env q) (env d) (env u) := by
  let _ := interpret E
  simp only [Core.Inf.inputs, Sinputs, rtuple, rreadAt, univClause, Formula.realize_imp,
    Formula.realize_inf, realEval, Option.elim]

def SagreeOff (E : M → M → Prop) (a b u : M) : Prop :=
  (∀ z, (∀ y, (((¬ E z u) ∧ graphValue E a z y) → graphValue E b z y)))

theorem ragreeOff (a b u : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.agreeOff a b u) env ↔
      SagreeOff E (env a) (env b) (env u) := by
  let _ := interpret E
  simp only [Core.Inf.agreeOff, SagreeOff, univClause, Formula.realize_not, Formula.realize_imp,
    Formula.realize_inf, realEval, memReal, Option.elim]

def Svariant (E : M → M → Prop) (n x a b : M) : Prop :=
  (∃ u, (graphValue E n x u ∧ SagreeOff E a b u))

theorem rvariant (n x a b : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.variant n x a b) env ↔
      Svariant E (env n) (env x) (env a) (env b) := by
  let _ := interpret E
  simp only [Core.Inf.variant, Svariant, ragreeOff, existClause, Formula.realize_inf, realEval,
    Option.elim]

def SappCase (E : M → M → Prop) (l n d i c g x a y : M) : Prop :=
  (∃ h, (∃ q, (∃ u, (∃ s, (Sargs E l x h q ∧ Sinputs E g a h q d u ∧ graphValue E n x s ∧ Soperation E i c s u y)))))

theorem rappCase (l n d i c g x a y : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.appCase l n d i c g x a y) env ↔
      SappCase E (env l) (env n) (env d) (env i) (env c) (env g) (env x) (env a) (env y) := by
  let _ := interpret E
  simp only [Core.Inf.appCase, SappCase, roperation, rargs, rinputs, existClause,
    Formula.realize_inf, realEval, Option.elim, and_assoc]

def SrelCase (E : M → M → Prop) (l n d j g x a : M) : Prop :=
  (∃ h, (∃ q, (∃ u, (∃ s, (Sargs E l x h q ∧ Sinputs E g a h q d u ∧ graphValue E n x s ∧ Spredicate E j s u)))))

theorem rrelCase (l n d j g x a : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.relCase l n d j g x a) env ↔
      SrelCase E (env l) (env n) (env d) (env j) (env g) (env x) (env a) := by
  let _ := interpret E
  simp only [Core.Inf.relCase, SrelCase, rpredicate, rargs, rinputs, existClause,
    Formula.realize_inf, realEval, Option.elim, and_assoc]

def Sclause (E : M → M → Prop) (o l n d c i j b x g a y : M) : Prop :=
  ((Sop0 E o x ∧ (∃ z, (graphValue E n x z ∧ graphValue E a z y))) ∨ (Sop1 E o x ∧ SappCase E l n d i c g x
    a y) ∨ (Sop2 E o x ∧ SrelCase E l n d j g x a) ∨ (Sop3 E o x ∧ (∃ u, (∃ v, (∃ z, (Sargs E l x u v ∧
    SreadAt E g u a z ∧ SreadAt E g v a z))))) ∨ (Sop4 E o x ∧ (¬ (∃ u, SholdsAt E g u a))) ∨ (Sop5 E o x ∧
    (∀ u, ((∃ val, graphValue E g u val) → SholdsAt E g u a))) ∨ (Sop6 E o x ∧ (∃ u, SholdsAt E g u a)) ∨
    (Sop7 E o x ∧ (∃ w, (E w b ∧ Svariant E n x a w ∧ (∃ u, SholdsAt E g u w)))) ∨ (Sop8 E o x ∧ (∀ w, ((E w
    b ∧ Svariant E n x a w) → (∃ u, SholdsAt E g u w)))))

theorem rclause (o l n d c i j b x g a y : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.clause o l n d c i j b x g a y) env ↔
      Sclause E (env o) (env l) (env n) (env d) (env c) (env i) (env j) (env b) (env x) (env g) (env a) (env y) := by
  let _ := interpret E
  simp only [Core.Inf.clause, Sclause, rop0, rop1, rop2, rop3, rop4, rop5, rop6, rop7, rop8, rargs,
    rreadAt, rholdsAt, rvariant, rappCase, rrelCase, Core.domainEntry, existClause, univClause,
    Formula.realize_not, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, realEval,
    memReal, Option.elim, and_assoc, or_assoc]

def Sentry (E : M → M → Prop) (o l n d c i j b x g z : M) : Prop :=
  (∃ a, (∃ y, (kuratowski E a y z ∧ Sclause E o l n d c i j b x g a y)))

theorem rentry (o l n d c i j b x g z : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.entry o l n d c i j b x g z) env ↔
      Sentry E (env o) (env l) (env n) (env d) (env c) (env i) (env j) (env b) (env x) (env g) (env z) := by
  let _ := interpret E
  simp only [Core.Inf.entry, Sentry, rclause, existClause, Formula.realize_inf, Hartogs.rp,
    Option.elim]

def Sstep (E : M → M → Prop) (o l n d c i j b w x g u : M) : Prop :=
  (∀ z, (E z u ↔ (E z w ∧ Sentry E o l n d c i j b x g z)))

theorem rstep (o l n d c i j b w x g u : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.step o l n d c i j b w x g u) env ↔
      Sstep E (env o) (env l) (env n) (env d) (env c) (env i) (env j) (env b) (env w) (env x) (env g) (env u) := by
  let _ := interpret E
  simp only [Core.Inf.step, Sstep, rentry, univClause, Formula.realize_iff, Formula.realize_inf,
    memReal, Option.elim]

def Stable (E : M → M → Prop) (a r o l n d c i j b w f : M) : Prop :=
  (graphOn E f a ∧ (∀ x, (E x a → (∃ s, (∃ g, (∃ u, (Skids E a r x s ∧ isRestriction E f s g ∧ graphValue E
    f x u ∧ Sstep E o l n d c i j b w x g u)))))))

theorem rtable (a r o l n d c i j b w f : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.table a r o l n d c i j b w f) env ↔
      Stable E (env a) (env r) (env o) (env l) (env n) (env d) (env c) (env i) (env j) (env b) (env w) (env f) := by
  let _ := interpret E
  simp only [Core.Inf.table, Stable, rkids, rstep, existClause, univClause, Formula.realize_imp,
    Formula.realize_inf, realGraph, realRestr, realEval, memReal, Option.elim, and_assoc]

def Sevaluation (E : M → M → Prop) (a r o l n v d c i j f : M) : Prop :=
  (∃ b, (∃ w, (Sassignments E v d b ∧ Srectangle E b d w ∧ Stable E a r o l n d c i j b w f)))

theorem revaluation (a r o l n v d c i j f : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.evaluation a r o l n v d c i j f) env ↔
      Sevaluation E (env a) (env r) (env o) (env l) (env n) (env v) (env d) (env c) (env i) (env j) (env f) := by
  let _ := interpret E
  simp only [Core.Inf.evaluation, Sevaluation, rassignments, rrectangle, rtable, existClause,
    Formula.realize_inf, Option.elim, and_assoc]

def Smatched (E : M → M → Prop) (m a b : M) : Prop :=
  (∀ z, (∀ y, (graphValue E a z y → (∃ u, (graphValue E b z u ∧ graphValue E m y u)))))

theorem rmatched (m a b : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.matched m a b) env ↔
      Smatched E (env m) (env a) (env b) := by
  let _ := interpret E
  simp only [Core.Inf.matched, Smatched, existClause, univClause, Formula.realize_imp,
    Formula.realize_inf, realEval, Option.elim]

def Saligned (E : M → M → Prop) (p m a b : M) : Prop :=
  (∀ z, (∀ w, (∀ y, ((graphValue E p z w ∧ graphValue E a z y) → (∃ u, (graphValue E b w u ∧ graphValue E m y u))))))

theorem raligned (p m a b : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.aligned p m a b) env ↔
      Saligned E (env p) (env m) (env a) (env b) := by
  let _ := interpret E
  simp only [Core.Inf.aligned, Saligned, existClause, univClause, Formula.realize_imp,
    Formula.realize_inf, realEval, Option.elim]

def Scompatible (E : M → M → Prop) (b B p m f F x : M) : Prop :=
  (∀ a, (∀ A, (∀ y, (∀ Y, ((E a b ∧ E A B ∧ Saligned E p m a A ∧ graphValue E m y Y) → (SreadAt E f x a y ↔
    SreadAt E F x A Y))))))

theorem rcompatible (b B p m f F x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.compatible b B p m f F x) env ↔
      Scompatible E (env b) (env B) (env p) (env m) (env f) (env F) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.compatible, Scompatible, rreadAt, raligned, univClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, realEval, memReal, Option.elim, and_assoc]

def SisoMap (E : M → M → Prop) (p v V : M) : Prop :=
  (graphOn E p v ∧ (∀ w, (E w V ↔ (∃ z, graphValue E p z w))) ∧ (∀ x, (∀ y, (∀ z, ((graphValue E p x z ∧
    graphValue E p y z) → (x = y))))))

theorem risoMap (p v V : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.isoMap p v V) env ↔
      SisoMap E (env p) (env v) (env V) := by
  let _ := interpret E
  simp only [Core.Inf.isoMap, SisoMap, existClause, univClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, realGraph, realEval, memReal, eqReal, Option.elim,
    and_assoc]

def SvarMatch (E : M → M → Prop) (p n N x : M) : Prop :=
  (∃ z, (∃ Z, (graphValue E n x z ∧ graphValue E N x Z ∧ graphValue E p z Z)))

theorem rvarMatch (p n N x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.varMatch p n N x) env ↔
      SvarMatch E (env p) (env n) (env N) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.varMatch, SvarMatch, existClause, Formula.realize_inf, realEval, Option.elim,
    and_assoc]

def SblockMatch (E : M → M → Prop) (p n N x : M) : Prop :=
  (∃ z, (∃ Z, (graphValue E n x z ∧ graphValue E N x Z ∧ (∀ u, (∀ U, (graphValue E p u U → (E u z ↔ E U Z)))))))

theorem rblockMatch (p n N x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.blockMatch p n N x) env ↔
      SblockMatch E (env p) (env n) (env N) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.blockMatch, SblockMatch, existClause, univClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, realEval, memReal, Option.elim, and_assoc]

def SfunMatch (E : M → M → Prop) (m d D i I c C s S h : M) : Prop :=
  (∀ u, (∀ U, (∀ y, (∀ Y, ((Stuple E h d u ∧ Stuple E h D U ∧ Smatched E m u U ∧ graphValue E m y Y) →
    (Soperation E i c s u y ↔ Soperation E I C S U Y))))))

theorem rfunMatch (m d D i I c C s S h : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.funMatch m d D i I c C s S h) env ↔
      SfunMatch E (env m) (env d) (env D) (env i) (env I) (env c) (env C) (env s) (env S) (env h) := by
  let _ := interpret E
  simp only [Core.Inf.funMatch, SfunMatch, rtuple, roperation, rmatched, univClause,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_inf, realEval, Option.elim, and_assoc]

def SrelMatch (E : M → M → Prop) (m d D j J s S h : M) : Prop :=
  (∀ u, (∀ U, ((Stuple E h d u ∧ Stuple E h D U ∧ Smatched E m u U) → (Spredicate E j s u ↔ Spredicate E J S U))))

theorem rrelMatch (m d D j J s S h : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.relMatch m d D j J s S h) env ↔
      SrelMatch E (env m) (env d) (env D) (env j) (env J) (env s) (env S) (env h) := by
  let _ := interpret E
  simp only [Core.Inf.relMatch, SrelMatch, rtuple, rpredicate, rmatched, univClause,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_inf, Option.elim, and_assoc]

def SrenameAt (E : M → M → Prop) (o l n N p m d D c C i I j J x : M) : Prop :=
  ((Sop0 E o x → SvarMatch E p n N x) ∧ ((Sop7 E o x ∨ Sop8 E o x) → SblockMatch E p n N x) ∧ (∀ h, (∀ q, (∀
    s, (∀ S, ((Sargs E l x h q ∧ graphValue E n x s ∧ graphValue E N x S) → ((Sop1 E o x → SfunMatch E m d D
    i I c C s S h) ∧ (Sop2 E o x → SrelMatch E m d D j J s S h))))))))

theorem rrenameAt (o l n N p m d D c C i I j J x : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.renameAt o l n N p m d D c C i I j J x) env ↔
      SrenameAt E (env o) (env l) (env n) (env N) (env p) (env m) (env d) (env D) (env c) (env C) (env i)
    (env I) (env j) (env J) (env x) := by
  let _ := interpret E
  simp only [Core.Inf.renameAt, SrenameAt, rop0, rop1, rop2, rop7, rop8, rargs, rvarMatch,
    rblockMatch, rfunMatch, rrelMatch, univClause, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_sup, realEval, Option.elim, and_assoc]

def SrenameData (E : M → M → Prop) (a o l n N v V p m d D c C i I j J : M) : Prop :=
  (SisoMap E p v V ∧ SisoMap E m d D ∧ graphOn E n a ∧ graphOn E N a ∧ (∀ x, (E x a → SrenameAt E o l n N p
    m d D c C i I j J x)))

theorem rrenameData (a o l n N v V p m d D c C i I j J : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.renameData a o l n N v V p m d D c C i I j J) env ↔
      SrenameData E (env a) (env o) (env l) (env n) (env N) (env v) (env V) (env p) (env m) (env d) (env D)
    (env c) (env C) (env i) (env I) (env j) (env J) := by
  let _ := interpret E
  simp only [Core.Inf.renameData, SrenameData, risoMap, rrenameAt, univClause, Formula.realize_imp,
    Formula.realize_inf, realGraph, memReal, Option.elim, and_assoc]


variable {a b c d f g h i j k l m n o p q r s t u v w x y z : M}

omit [Nonempty M] in
theorem dom (hf : graphOn E f a) (h : graphValue E f x y) : E x a :=
  (hf.1.1 x).mpr ⟨y,h⟩

omit [Nonempty M] in
theorem uniq (hf : graphOn E f a) (h : graphValue E f x y) (k : graphValue E f x z) : y = z :=
  (hf.1.2 x (dom hf h)).unique h k

theorem tuples (H : modelsZF E) (v d : M) : ∃! b, Sassignments E v d b := by
  obtain ⟨b,hb,_⟩ := existsMaps E H v d
  have spec : Sassignments E v d b := by
    intro a
    rw [hb]
    apply and_congr_right
    intro ha
    constructor
    · rintro into x y ⟨z,hz,hp⟩
      obtain ⟨i,_,u,hu,hq⟩ := into z hz
      exact ((pairEquality E H _ _ _ _ _ _ hq hp).mp rfl).2 ▸ hu
    · intro into z hz
      obtain ⟨x,hx,y,hy⟩ := ha.2 z hz
      exact ⟨x,hx,y,into x y ⟨z,hz,hy⟩,hy⟩
  exact ⟨b,spec,fun _ hs => extSet H fun x => (hs x).trans (spec x).symm⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private def rule : Rule 9 :=
  step (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) (↑₃ 4) (↑₃ 5) (↑₃ 6) (↑₃ 7) (↑₃ 8) v2 v1 v0

theorem tableExists (H : modelsZF E) (hw : Swf E a r) (o l n d c i j b w : M) :
    ∃! f, Stable E a r o l n d c i j b w f := by
  let env : Fin 9 → M := ![o,l,n,d,c,i,j,b,w]
  have val (x g u : M) : ruleValue E rule env x g u ↔ Sstep E o l n d c i j b w x g u :=
    by simp only [ruleValue,rule,Core.satisfies,rstep]; exact Iff.rfl
  have total : totalRule E rule env a r := by
    intro x _ _ _ g _
    obtain ⟨u,hu⟩ := cut H w (Sentry E o l n d c i j b x g) (k := 10)
      (entry (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7)
        (some 8) (some 9) none) ![o,l,n,d,c,i,j,b,x,g] (by
          intro z
          simp only [Core.satisfies, rentry]
          exact Iff.rfl)
    refine ⟨u,(val x g u).mpr hu,fun t ht => extSet H fun z => ?_⟩
    exact ((val x g t).mp ht z).trans (hu z).symm
  have wf' : minimalProperty E a r := fun s h u => hw s ⟨h,u⟩
  have spec (f) : solution E rule env a r a f ↔ Stable E a r o l n d c i j b w f := by
    constructor
    · rintro ⟨_,hf,he⟩
      refine ⟨hf,fun x hx => ?_⟩
      obtain ⟨s,hs,g,hg,u,hu,hr⟩ := he x hx
      exact ⟨s,g,u,hs,hg,hu,(val x g u).mp hr⟩
    · rintro ⟨hf,he⟩
      refine ⟨⟨fun _ h => h,fun _ _ _ h _ => h⟩,hf,fun x hx => ?_⟩
      obtain ⟨s,g,u,hs,hg,hu,hr⟩ := he x hx
      exact ⟨s,hs,g,hg,u,hu,(val x g u).mpr hr⟩
  exact (existsUnique_congr spec).mp ((closureAndSetRecursion E H).2 rule env a r wf' total)

theorem evalExists (H : modelsZF E) (hw : Swf E a r) (o l n v d c i j : M) :
    ∃! f, Sevaluation E a r o l n v d c i j f := by
  obtain ⟨b,hb,ub⟩ := tuples H v d
  obtain ⟨w,hw',uw⟩ := existsProduct E H b d
  obtain ⟨f,hf,uf⟩ := tableExists H hw o l n d c i j b w
  refine ⟨f,⟨b,w,hb,hw',hf⟩,?_⟩
  rintro g ⟨B,W,hB,hW,hg⟩
  cases ub B hB
  cases uw W hW
  exact uf g hg

end Truth
open Truth

theorem infinitaryRecursion : Specs.JointFoundations.FND02.infinitaryRecursion_type.{w} := by
  intro M _ E H α s a r o l n v d c i j
  simp only [Core.satisfies, rwf, revaluation, Option.elim]
  intro hw
  exact evalExists H hw _ _ _ _ _ _ _ _

namespace Truth
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {a b c d f g h i j k l m n o p q r s t u v w x y z : M}

omit [Nonempty M] in
private theorem extendPart (h : Spart E f i) (sub : SextendsMap E f q) : Spart E q i := by
  obtain ⟨s,hs,ht⟩ := h
  refine ⟨s,hs,fun x hx => ?_⟩
  obtain ⟨l,hl⟩ := ht x hx
  exact ⟨l,sub _ _ hl⟩

omit [Nonempty M] in
private theorem active (h : Spart E f i) (hi : graphValue E i x g) : ∃ l, graphValue E f x l := by
  obtain ⟨s,hs,ht⟩ := h
  exact ht x (dom hs hi)

omit [Nonempty M] in
private theorem old (h : Spart E f i) (sub : SextendsMap E f q) (ar : SarityMap E k q)
    (hi : graphValue E i x g) (hq : graphValue E q x l) : graphValue E f x l := by
  obtain ⟨t,ht⟩ := active h hi
  obtain ⟨_,hf,_⟩ := ar
  exact uniq hf (sub _ _ ht) hq ▸ ht

end Truth

theorem infinitaryExpansion : Specs.JointFoundations.FND02.infinitaryExpansion_type.{w} := by
  intro M _ E _ α s k f p q u d c i j
  simp only [Core.satisfies,rsignature,rextendsMap,rstructureOn,roperation,rpredicate,Option.elim]
  rintro ⟨ar,ap⟩ sf sp ⟨hc,hi,hj,op,rel⟩
  refine ⟨⟨hc,extendPart hi sf,extendPart hj sp,?_,?_⟩,?_,?_⟩
  · rintro x l g ⟨h,hg⟩
    exact op x l g ⟨old hi sf ar hg h,hg⟩
  · rintro x l g ⟨h,hg⟩
    exact rel x l g ⟨old hj sp ap hg h,hg⟩
  · intro x hx a y
    constructor
    · rintro (⟨g,hg,_⟩|⟨_,r⟩)
      · exact (hx (active hi hg)).elim
      · exact r
    · exact fun r => .inr ⟨fun ⟨_,h⟩ => hx (active hi h),r⟩
  · rintro x hx a ⟨g,hg,_⟩
    exact hx (active hj hg)
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval realGraph realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

namespace Truth
open Core.Inf
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {a b c d f g h i j k l m n o p q r s t u v w x y z : M}

private theorem countableSmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ok : E o k) (inj : injectsInto E a o) : Sshort E k a := by
  obtain ⟨l,⟨hl,il⟩,_⟩ := cardinalExists E H ac a
  refine ⟨l,hl,?_⟩
  rcases (ordinalComparison E H l o hl.1 (ordMember hk.1 ok)).1 with e|e|e
  · exact hk.1.1 o ok l e
  · exact e.symm ▸ ok
  · exact (il.2 o e (cantorBernstein E H l o
      (injectionTrans H (sizeInjections H hl.2.1).2 inj)
      (inclusionInjection H (hl.1.1 o e)))).elim

theorem depthBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : Omega.leastInductive E o) (ok : E o k)
    (reg : isCofinality E k k) (levels : Slayered E k a r t o h) : Sshort E k a := by
  have unionBound {i f u} (family : SjoinFamily E i f u) (hi : Sshort E k i)
      (each : ∀ x y, graphValue E f x y → Sshort E k y) : Sshort E k u := by
    obtain ⟨z,hz,small⟩ := (smallUnions E H ac k o hk ho (hk.1.1 o ok) reg
      i f family.1 hi each).2
    have e : z = u := extSet H fun x => (hz x).trans (family.2 x).symm
    exact e ▸ small
  refine unionBound levels.2.2.2 (countableSmall H ac hk ok
    (inclusionInjection H (fun _ h => h))) ?_
  let P (x : M) := ∀ y, graphValue E h x y → Sshort E k y
  have ind : ∀ x, E x o → P x := by
    refine indBy H ho P (k := 2)
      (univ ((Core.eval (↑₂ 0) v1 v0).imp (short (↑₂ 1) v0))) ![h,k] ?_ ?_ ?_
    · intro x
      let _ := interpret E
      simp only [Core.satisfies,univClause,Formula.realize_imp,realEval,rshort,Option.elim]
      exact Iff.rfl
    · intro z hz i hi
      obtain ⟨u,hu,one⟩ := levels.2.1 z hz
      have e := uniq levels.1 hi hu
      subst i
      obtain ⟨b,hb,_⟩ := ho.1.1
      apply countableSmall H ac hk ok
      exact (buildInjection H u o (fun _ y => y = b) (n := 1) (Core.eq v0 (↑₂ 0))
        (fun _ => b) (fun _ _ => Iff.rfl) (fun _ _ => ⟨b,rfl,fun _ h => h⟩)
        (fun _ _ _ e => e.symm ▸ hb) (fun x y _ hx hy _ _ =>
          ((one x).mp hx).trans ((one y).mp hy).symm)).1
    · intro x y hx hy ih u hu
      obtain ⟨i,hi,_⟩ := levels.1.1.2 x hx
      obtain ⟨f,fam,small⟩ := levels.2.2.1 x y i u ⟨hx,hy,hi,hu⟩
      exact unionBound fam (ih i hi) (fun j s h => (small j s h).2)
  exact fun x y hxy => ind x (dom levels.1 hxy) y hxy

end Truth

theorem infinitarySize : Specs.JointFoundations.FND02.infinitarySize_type.{w} := by
  intro M _ E H ac α s k f p a r t v o l n b e hk he
  let _ := interpret E
  simp only [Core.satisfies,Core.uncountableRegular,Core.bex,existClause,Formula.realize_inf,
    memReal,rOmega,Option.elim] at hk
  obtain ⟨reg,w,hw,ow⟩ := hk
  obtain ⟨ic,cf⟩ := (cofinalRealize E s k k).2.2.mp reg
  have init := ((sizeRealize E s k k).2.2.2.mp ic).1
  simp only [Core.satisfies,Core.Inf.expression,Formula.realize_inf,existClause,rOmega,
    rlayered,Option.elim,and_assoc] at he
  obtain ⟨_,_,_,_,_,_,⟨W,h,hW,hl⟩,_⟩ := he
  have eW : W = w := extSet H fun x => ⟨hW.2 w ow.1 x,ow.2 W hW.1 x⟩
  subst W
  exact (rshort k a s).mpr (depthBound H ac init ow hw cf hl)

namespace Truth
open Core.Inf
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {a b c d f g h i j k l m n o p q r s t u v w x y z : M}
variable {A B C D F G I J N U V W X Y Z : M}

omit [Nonempty M] in
theorem SisoMap.into (hp : SisoMap E p v V) (h : graphValue E p x y) : E y V :=
  (hp.2.1 y).mpr ⟨x,h⟩

omit [Nonempty M] in
theorem SisoMap.left (hp : SisoMap E p v V) (h : graphValue E p x y)
    (k : graphValue E p z y) : x = z := hp.2.2 x z y ⟨h,k⟩

theorem invert (H : modelsZF E) (hp : SisoMap E p v V) :
    ∃ q, SisoMap E q V v ∧ ∀ x y, graphValue E q x y ↔ graphValue E p y x := by
  obtain ⟨q,hq,h⟩ := Hartogs.inverse H hp.2.1 (fun _ _ _ a b => hp.left a b)
  refine ⟨q,⟨hq,fun w => (hp.1.1.1 w).trans (exists_congr fun z => (h z w).symm),?_⟩,h⟩
  rintro x y z ⟨a,b⟩
  exact uniq hp.1 ((h _ _).mp a) ((h _ _).mp b)

theorem chain (H : modelsZF E) (hf : Stuple E v d f) (hg : Stuple E d D g) :
    ∃ t, Stuple E v D t ∧ ∀ x y z, graphValue E f x y → graphValue E g y z → graphValue E t x z := by
  obtain ⟨t,ht,_⟩ := existsComposite E H f g
  have spec (x z) : graphValue E t x z ↔ ∃ y, graphValue E f x y ∧ graphValue E g y z := by
    constructor
    · rintro ⟨w,hw,hp⟩
      obtain ⟨a,b,c,ha,hb,hq⟩ := (ht w).mp hw
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hp hq).mp rfl
      exact ⟨b,ha,hb⟩
    · rintro ⟨b,ha,hb⟩
      obtain ⟨w,hw,_⟩ := pairExists E H x z
      exact ⟨w,(ht w).mpr ⟨x,b,z,ha,hb,hw⟩,hw⟩
  have tot (x) (hx : E x v) : ∃! z, graphValue E t x z := by
    obtain ⟨y,hy,_⟩ := hf.1.1.2 x hx
    obtain ⟨z,hz,_⟩ := hg.1.1.2 y (hf.2 x y hy)
    refine ⟨z,(spec x z).mpr ⟨y,hy,hz⟩,fun w hw => ?_⟩
    obtain ⟨u,hu,hw'⟩ := (spec _ _).mp hw
    cases uniq hf.1 hy hu
    exact uniq hg.1 hw' hz
  refine ⟨t,⟨⟨⟨fun x => ⟨fun h => (tot x h).exists,?_⟩,tot⟩,?_⟩,?_⟩,
    fun _ _ _ a b => (spec _ _).mpr ⟨_,a,b⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨_,h,_⟩ := (spec x z).mp hz
    exact dom hf.1 h
  · intro z hz
    obtain ⟨x,y,w,hx,_,hp⟩ := (ht z).mp hz
    exact ⟨x,dom hf.1 hx,w,hp⟩
  · intro x z hz
    obtain ⟨_,_,h⟩ := (spec x z).mp hz
    exact hg.2 _ _ h

theorem forward (H : modelsZF E) (hp : SisoMap E p v V) (hm : SisoMap E m d D)
    (ha : Stuple E v d a) : ∃ A, Stuple E V D A ∧ Saligned E p m a A := by
  obtain ⟨q,hq,rq⟩ := invert H hp
  obtain ⟨t,ht,rt⟩ := chain H (show Stuple E V v q from ⟨hq.1,fun _ _ => hq.into⟩) ha
  obtain ⟨A,hA,rA⟩ := chain H ht (show Stuple E d D m from ⟨hm.1,fun _ _ => hm.into⟩)
  refine ⟨A,hA,?_⟩
  rintro z Z y ⟨hz,hy⟩
  obtain ⟨Y,hY,_⟩ := hm.1.1.2 y (ha.2 z y hy)
  exact ⟨Y,rA _ _ _ (rt _ _ _ ((rq _ _).mpr hz) hy) hY,hY⟩

theorem backward (H : modelsZF E) (hp : SisoMap E p v V) (hm : SisoMap E m d D)
    (hA : Stuple E V D A) : ∃ a, Stuple E v d a ∧ Saligned E p m a A := by
  obtain ⟨q,hq,rq⟩ := invert H hm
  obtain ⟨t,ht,rt⟩ := chain H (show Stuple E v V p from ⟨hp.1,fun _ _ => hp.into⟩) hA
  obtain ⟨a,ha,ra⟩ := chain H ht (show Stuple E D d q from ⟨hq.1,fun _ _ => hq.into⟩)
  refine ⟨a,ha,?_⟩
  rintro z Z y ⟨hz,hy⟩
  obtain ⟨Y,hY,_⟩ := hA.1.1.2 Z (hp.into hz)
  obtain ⟨w,hw,_⟩ := hq.1.1.2 Y (hA.2 _ _ hY)
  cases uniq ha.1 hy (ra _ _ _ (rt _ _ _ hz hY) hw)
  exact ⟨Y,hY,(rq _ _).mp hw⟩

theorem tupleForward (H : modelsZF E) (hm : SisoMap E m d D)
    (hu : Stuple E h d u) : ∃ U, Stuple E h D U ∧ Smatched E m u U := by
  obtain ⟨U,hU,rU⟩ := chain H hu (show Stuple E d D m from ⟨hm.1,fun _ _ => hm.into⟩)
  refine ⟨U,hU,fun z y hy => ?_⟩
  obtain ⟨Y,hY,_⟩ := hm.1.1.2 y (hu.2 _ _ hy)
  exact ⟨Y,rU _ _ _ hy hY,hY⟩

theorem tupleBackward (H : modelsZF E) (hm : SisoMap E m d D)
    (hU : Stuple E h D U) : ∃ u, Stuple E h d u ∧ Smatched E m u U := by
  obtain ⟨q,hq,rq⟩ := invert H hm
  obtain ⟨u,hu,ru⟩ := chain H hU (show Stuple E D d q from ⟨hq.1,fun _ _ => hq.into⟩)
  refine ⟨u,hu,fun z y hy => ?_⟩
  obtain ⟨Y,hY,_⟩ := hU.1.1.2 z (dom hu.1 hy)
  obtain ⟨w,hw,_⟩ := hq.1.1.2 Y (hU.2 _ _ hY)
  cases uniq hu.1 hy (ru _ _ _ hY hw)
  exact ⟨Y,hY,(rq _ _).mp hw⟩

section
omit [Nonempty M]

theorem valueIff (hp : SisoMap E p v V) (hm : SisoMap E m d D)
    (ha : Stuple E v d a) (hA : Stuple E V D A) (al : Saligned E p m a A)
    (hz : graphValue E p z Z) (hy : graphValue E m y Y) :
    graphValue E a z y ↔ graphValue E A Z Y := by
  constructor
  · intro e
    obtain ⟨u,hu,he⟩ := al z Z y ⟨hz,e⟩
    exact uniq hm.1 he hy ▸ hu
  · intro e
    obtain ⟨u,hu,_⟩ := ha.1.1.2 z (dom hp.1 hz)
    obtain ⟨w,hw,he⟩ := al z Z u ⟨hz,hu⟩
    cases uniq hA.1 e hw
    exact hm.left he hy ▸ hu

theorem variantIff (hp : SisoMap E p v V) (hm : SisoMap E m d D)
    (hn : graphOn E n f) (hN : graphOn E N f) (block : SblockMatch E p n N x)
    (ha : Stuple E v d a) (hA : Stuple E V D A) (al : Saligned E p m a A)
    (hw : Stuple E v d w) (hW : Stuple E V D W) (aw : Saligned E p m w W) :
    Svariant E n x a w ↔ Svariant E N x A W := by
  obtain ⟨z,Z,hz,hZ,eq⟩ := block
  constructor
  · rintro ⟨u,hu,h⟩
    cases uniq hn hz hu
    refine ⟨Z,hZ,?_⟩
    rintro X Y ⟨hX,hY⟩
    obtain ⟨t,ht⟩ := (hp.2.1 X).mp (dom hA.1 hY)
    obtain ⟨y,hy⟩ := (hm.2.1 Y).mp (hA.2 _ _ hY)
    exact (valueIff hp hm hw hW aw ht hy).mp (h t y
      ⟨fun e => hX ((eq t X ht).mp e),(valueIff hp hm ha hA al ht hy).mpr hY⟩)
  · rintro ⟨u,hu,h⟩
    cases uniq hN hZ hu
    refine ⟨z,hz,?_⟩
    rintro t y ⟨ht,hy⟩
    obtain ⟨X,hX,_⟩ := hp.1.1.2 t (dom ha.1 hy)
    obtain ⟨Y,hY,_⟩ := hm.1.1.2 y (ha.2 _ _ hy)
    exact (valueIff hp hm hw hW aw hX hY).mpr (h X Y
      ⟨fun e => ht ((eq t X hX).mpr e),(valueIff hp hm ha hA al hX hY).mp hy⟩)

def Correspond (E : M → M → Prop) (g G a A m : M) :=
  ∀ x y Y, graphValue E m y Y → (SreadAt E g x a y ↔ SreadAt E G x A Y)

def BoundedOutputs (E : M → M → Prop) (g d : M) :=
  ∀ x a y, SreadAt E g x a y → E y d

theorem truthIff (hm : SisoMap E m d D) (bg : BoundedOutputs E g d)
    (bG : BoundedOutputs E G D) (co : Correspond E g G a A m) (x : M) :
    SholdsAt E g x a ↔ SholdsAt E G x A := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨Y,hY,_⟩ := hm.1.1.2 y (bg _ _ _ hy)
    exact ⟨Y,(co _ _ _ hY).mp hy⟩
  · rintro ⟨Y,hY⟩
    obtain ⟨y,hy⟩ := (hm.2.1 Y).mp (bG _ _ _ hY)
    exact ⟨y,(co _ _ _ hy).mpr hY⟩

theorem inputsIff (co : Correspond E g G a A m) (hu : Stuple E h d u)
    (hU : Stuple E h D U) (mu : Smatched E m u U) :
    Sinputs E g a h q d u ↔ Sinputs E G A h q D U := by
  constructor
  · intro hi
    refine ⟨hU,?_⟩
    rintro z x Y ⟨hz,hY⟩
    obtain ⟨y,hy,_⟩ := hu.1.1.2 z (dom hU.1 hY)
    obtain ⟨t,ht,mt⟩ := mu z y hy
    cases uniq hU.1 hY ht
    exact (co _ _ _ mt).mp (hi.2 z x y ⟨hz,hy⟩)
  · intro hi
    refine ⟨hu,?_⟩
    rintro z x y ⟨hz,hy⟩
    obtain ⟨Y,hY,mt⟩ := mu z y hy
    exact (co _ _ _ mt).mpr (hi.2 z x Y ⟨hz,hY⟩)
end

theorem clauseIff (H : modelsZF E) (hp : SisoMap E p v V) (hm : SisoMap E m d D)
    (hn : graphOn E n f) (hN : graphOn E N f) (hx : E x f)
    (ren : SrenameAt E o l n N p m d D c C i I j J x)
    (hb : Sassignments E v d b) (hB : Sassignments E V D B)
    (bg : BoundedOutputs E g d) (bG : BoundedOutputs E G D)
    (dg : ∀ t, (∃ u, graphValue E g t u) ↔ ∃ U, graphValue E G t U)
    (ih : ∀ w W, E w b → E W B → Saligned E p m w W → Correspond E g G w W m)
    (ha : E a b) (hA : E A B) (al : Saligned E p m a A) (my : graphValue E m y Y) :
    Sclause E o l n d c i j b x g a y ↔ Sclause E o l N D C I J B x G A Y := by
  have co := ih a A ha hA al
  have tr := truthIff hm bg bG co
  have anyChild := exists_congr tr
  have ta := (hb a).mp ha
  have tA := (hB A).mp hA
  have variants (block : SblockMatch E p n N x) := fun w W (hw : E w b) (hW : E W B)
      (aw : Saligned E p m w W) =>
    variantIff hp hm hn hN block ta tA al ((hb w).mp hw) ((hB W).mp hW) aw
  have fw (w) (hw : E w b) : ∃ W, E W B ∧ Saligned E p m w W := by
    obtain ⟨W,hW,aw⟩ := forward H hp hm ((hb w).mp hw)
    exact ⟨W,(hB W).mpr hW,aw⟩
  have bw (W) (hW : E W B) : ∃ w, E w b ∧ Saligned E p m w W := by
    obtain ⟨w,hw,aw⟩ := backward H hp hm ((hB W).mp hW)
    exact ⟨w,(hb w).mpr hw,aw⟩
  unfold Sclause
  refine or_congr (and_congr_right ?_) (or_congr (and_congr_right ?_)
    (or_congr (and_congr_right ?_) (or_congr (and_congr_right ?_)
      (or_congr (and_congr_right' (not_congr anyChild))
        (or_congr (and_congr_right' (forall_congr' fun t => imp_congr (dg t) (tr t)))
          (or_congr (and_congr_right' anyChild)
            (or_congr (and_congr_right ?_) (and_congr_right ?_))))))))
  · intro tag
    obtain ⟨z,Z,hz,hZ,pz⟩ := ren.1 tag
    have e := valueIff hp hm ta tA al pz my
    constructor
    · rintro ⟨w,hw,hw'⟩
      cases uniq hn hz hw
      exact ⟨Z,hZ,e.mp hw'⟩
    · rintro ⟨w,hw,hw'⟩
      cases uniq hN hZ hw
      exact ⟨z,hz,e.mpr hw'⟩
  · intro tag
    constructor
    · rintro ⟨h,q,u,s,args,ins,hs,op⟩
      obtain ⟨S,hS,_⟩ := hN.1.2 x hx
      obtain ⟨U,hU,mu⟩ := tupleForward H hm ins.1
      exact ⟨h,q,U,S,args,(inputsIff co ins.1 hU mu).mp ins,hS,
        ( (ren.2.2 h q s S ⟨args,hs,hS⟩).1 tag u U y Y ⟨ins.1,hU,mu,my⟩).mp op⟩
    · rintro ⟨h,q,U,S,args,ins,hS,op⟩
      obtain ⟨s,hs,_⟩ := hn.1.2 x hx
      obtain ⟨u,hu,mu⟩ := tupleBackward H hm ins.1
      exact ⟨h,q,u,s,args,(inputsIff co hu ins.1 mu).mpr ins,hs,
        ((ren.2.2 h q s S ⟨args,hs,hS⟩).1 tag u U y Y ⟨hu,ins.1,mu,my⟩).mpr op⟩
  · intro tag
    constructor
    · rintro ⟨h,q,u,s,args,ins,hs,rel⟩
      obtain ⟨S,hS,_⟩ := hN.1.2 x hx
      obtain ⟨U,hU,mu⟩ := tupleForward H hm ins.1
      exact ⟨h,q,U,S,args,(inputsIff co ins.1 hU mu).mp ins,hS,
        ((ren.2.2 h q s S ⟨args,hs,hS⟩).2 tag u U ⟨ins.1,hU,mu⟩).mp rel⟩
    · rintro ⟨h,q,U,S,args,ins,hS,rel⟩
      obtain ⟨s,hs,_⟩ := hn.1.2 x hx
      obtain ⟨u,hu,mu⟩ := tupleBackward H hm ins.1
      exact ⟨h,q,u,s,args,(inputsIff co hu ins.1 mu).mpr ins,hs,
        ((ren.2.2 h q s S ⟨args,hs,hS⟩).2 tag u U ⟨hu,ins.1,mu⟩).mpr rel⟩
  · intro _
    constructor
    · rintro ⟨u,t,z,h,hu,ht⟩
      obtain ⟨Z,hZ,_⟩ := hm.1.1.2 z (bg _ _ _ hu)
      exact ⟨u,t,Z,h,(co _ _ _ hZ).mp hu,(co _ _ _ hZ).mp ht⟩
    · rintro ⟨u,t,Z,h,hu,ht⟩
      obtain ⟨z,hz⟩ := (hm.2.1 Z).mp (bG _ _ _ hu)
      exact ⟨u,t,z,h,(co _ _ _ hz).mpr hu,(co _ _ _ hz).mpr ht⟩
  · intro tag
    have var := variants (ren.2.1 (.inl tag))
    constructor
    · rintro ⟨w,hw,hh,ht⟩
      obtain ⟨W,hW,aw⟩ := fw w hw
      exact ⟨W,hW,(var w W hw hW aw).mp hh,
        (exists_congr (truthIff hm bg bG (ih w W hw hW aw))).mp ht⟩
    · rintro ⟨W,hW,hh,ht⟩
      obtain ⟨w,hw,aw⟩ := bw W hW
      exact ⟨w,hw,(var w W hw hW aw).mpr hh,
        (exists_congr (truthIff hm bg bG (ih w W hw hW aw))).mpr ht⟩
  · intro tag
    have var := variants (ren.2.1 (.inr tag))
    constructor
    · rintro all W ⟨hW,hh⟩
      obtain ⟨w,hw,aw⟩ := bw W hW
      exact (exists_congr (truthIff hm bg bG (ih w W hw hW aw))).mp
        (all w ⟨hw,(var w W hw hW aw).mpr hh⟩)
    · rintro all w ⟨hw,hh⟩
      obtain ⟨W,hW,aw⟩ := fw w hw
      exact (exists_congr (truthIff hm bg bG (ih w W hw hW aw))).mpr
        (all W ⟨hW,(var w W hw hW aw).mp hh⟩)

theorem restrictedValue (H : modelsZF E) (hr : isRestriction E f s g) (x y : M) :
    graphValue E g x y ↔ E x s ∧ graphValue E f x y := by
  constructor
  · rintro ⟨z,hz,hp⟩
    obtain ⟨hf,u,hu,v,hq⟩ := (hr z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hp hq).mp rfl
    exact ⟨hu,z,hf,hp⟩
  · rintro ⟨hx,z,hz,hp⟩
    exact ⟨z,(hr z).mpr ⟨hz,x,hx,y,hp⟩,hp⟩

theorem restrictedRead (H : modelsZF E) (hr : isRestriction E f s g) (x a y : M) :
    SreadAt E g x a y ↔ E x s ∧ SreadAt E f x a y := by
  constructor
  · rintro ⟨u,hu,hy⟩
    obtain ⟨hx,h⟩ := (restrictedValue H hr x u).mp hu
    exact ⟨hx,u,h,hy⟩
  · rintro ⟨hx,u,hu,hy⟩
    exact ⟨u,(restrictedValue H hr x u).mpr ⟨hx,hu⟩,hy⟩

theorem bounded (H : modelsZF E) (rect : Srectangle E b d w)
    (tab : Stable E a r o l n d c i j b w f) : BoundedOutputs E f d := by
  rintro x t y ⟨u,hu,z,hz,hp⟩
  obtain ⟨s,g,v,_,_,hv,step⟩ := tab.2 x (dom tab.1 hu)
  cases uniq tab.1 hu hv
  obtain ⟨t',_,y',hy',hq⟩ := (rect z).mp ((step z).mp hz).1
  exact ((pairEquality E H _ _ _ _ _ _ hq hp).mp rfl).2 ▸ hy'

theorem computation (H : modelsZF E) (rect : Srectangle E b d w)
    (hf : graphOn E f t) (hu : graphValue E f x u)
    (hs : Sstep E o l n d c i j b w x g u) (ha : E a b) (hy : E y d) :
    SreadAt E f x a y ↔ Sclause E o l n d c i j b x g a y := by
  constructor
  · rintro ⟨v,hv,z,hz,hp⟩
    cases uniq hf hu hv
    obtain ⟨A,Y,hq,h⟩ := ((hs z).mp hz).2
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hp hq).mp rfl
    exact h
  · intro h
    obtain ⟨z,hz,_⟩ := pairExists E H a y
    exact ⟨u,hu,z,(hs z).mpr ⟨(rect z).mpr ⟨a,ha,y,hy,hz⟩,a,y,hz,h⟩,hz⟩

private theorem compareStep (H : modelsZF E)
    (ren : SrenameData E a o l n N v V p m d D c C i I j J)
    (hb : Sassignments E v d b) (hB : Sassignments E V D B)
    (rw : Srectangle E b d w) (rW : Srectangle E B D W)
    (tf : Stable E a r o l n d c i j b w f) (tF : Stable E a r o l N D C I J B W F)
    (hx : E x a) (ih : ∀ z, E z a → graphValue E r z x → Scompatible E b B p m f F z) :
    Scompatible E b B p m f F x := by
  obtain ⟨hp,hm,hn,hN,matchAt⟩ := ren
  obtain ⟨s,g,u,hs,hg,hu,step⟩ := tf.2 x hx
  obtain ⟨S,G,U,hS,hG,hU,Step⟩ := tF.2 x hx
  have e : S = s := extSet H fun z => (hS z).trans (hs z).symm
  subst S
  have bg : BoundedOutputs E g d := fun t z y h =>
    bounded H rw tf t z y ((restrictedRead H hg t z y).mp h).2
  have bG : BoundedOutputs E G D := fun t z y h =>
    bounded H rW tF t z y ((restrictedRead H hG t z y).mp h).2
  have dg (t) : (∃ z, graphValue E g t z) ↔ ∃ Z, graphValue E G t Z := by
    constructor
    · rintro ⟨z,hz⟩
      have ht := ((restrictedValue H hg t z).mp hz).1
      obtain ⟨Z,hZ,_⟩ := tF.1.1.2 t ((hs t).mp ht).1
      exact ⟨Z,(restrictedValue H hG t Z).mpr ⟨ht,hZ⟩⟩
    · rintro ⟨Z,hZ⟩
      have ht := ((restrictedValue H hG t Z).mp hZ).1
      obtain ⟨z,hz,_⟩ := tf.1.1.2 t ((hs t).mp ht).1
      exact ⟨z,(restrictedValue H hg t z).mpr ⟨ht,hz⟩⟩
  have child (t T) (ht : E t b) (hT : E T B) (al : Saligned E p m t T) :
      Correspond E g G t T m := by
    intro z y Y my
    rw [restrictedRead H hg,restrictedRead H hG]
    apply and_congr_right
    intro hz
    obtain ⟨ha,hr⟩ := (hs z).mp hz
    exact ih z ha hr t T y Y ⟨ht,hT,al,my⟩
  rintro t T y Y ⟨ht,hT,al,my⟩
  rw [computation H rw tf.1 hu step ht (dom hm.1 my),
      computation H rW tF.1 hU Step hT (hm.into my)]
  exact clauseIff H hp hm hn hN hx (matchAt x hx) hb hB bg bG dg child ht hT al my

theorem compareEvaluations (H : modelsZF E) (wf : Swf E a r)
    (ren : SrenameData E a o l n N v V p m d D c C i I j J)
    (hb : Sassignments E v d b) (hB : Sassignments E V D B)
    (tf : Sevaluation E a r o l n v d c i j f) (tF : Sevaluation E a r o l N V D C I J F) :
    ∀ x, E x a → Scompatible E b B p m f F x := by
  obtain ⟨u,w,hu,rw,tf⟩ := tf
  obtain ⟨U,W,hU,rW,tF⟩ := tF
  cases (tuples H v d).unique hb hu
  cases (tuples H V D).unique hB hU
  obtain ⟨bad,hbad⟩ := cut H a (fun x => ¬ Scompatible E b B p m f F x)
    (k := 6) (Core.Inf.compatible (some 0) (some 1) (some 2) (some 3) (some 4)
      (some 5) none).not ![b,B,p,m,f,F] (by
        intro x
        let _ := interpret E
        simp only [Core.satisfies,Formula.realize_not,rcompatible,Option.elim]
        exact Iff.rfl)
  intro x hx
  by_contra no
  obtain ⟨z,hz,minimal⟩ := wf bad ⟨fun t ht => ((hbad t).mp ht).1,
    x,(hbad x).mpr ⟨hx,no⟩⟩
  obtain ⟨za,fail⟩ := (hbad z).mp hz
  apply fail
  apply compareStep H ren hb hB rw rW tf tF za
  intro t ht edge
  by_contra hn
  exact minimal t ((hbad t).mpr ⟨ht,hn⟩) edge

end Truth

theorem infinitaryRenaming : Specs.JointFoundations.FND02.infinitaryRenaming_type.{w} := by
  intro M _ E H α s a r o l n N v V p m d D c C i I j J f F b B
  simp only [Core.satisfies,rwf,rrenameData,rassignments,revaluation,rcompatible,Option.elim]
  exact fun wf ren hb hB tf tF => compareEvaluations H wf ren hb hB tf tF

namespace Truth
open Core.Inf
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {a b c d f g h i j k l m n o p q r s t u v w x y z : M}
variable {A B C D F G I J N U V W X Y Z : M}

-- All term nodes have exactly one output for each assignment.
private theorem numUnique (H : modelsZF E) {k : ℕ} (hx : Num E k x) (hy : Num E k y) : x = y := by
  induction k generalizing x y with
  | zero =>
    rw [Num] at hx hy
    exact extSet H fun t => iff_of_false (hx t) (hy t)
  | succ k ih =>
    rw [Num] at hx hy
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hy⟩ := hy
    cases ih ha hb
    exact extSet H fun t => (hx t).trans (hy t).symm

private theorem numLess (H : modelsZF E) {k j : ℕ} (hx : Num E k x)
    (hy : Num E j y) (lt : k < j) : E x y := by
  induction j generalizing y with
  | zero => exact (Nat.not_lt_zero k lt).elim
  | succ j ih =>
    rw [Num] at hy
    obtain ⟨a,ha,hy⟩ := hy
    apply (hy x).mpr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
    · exact .inl (ih ha l)
    · exact .inr (numUnique H hx ha)

private theorem tagNe (H : modelsZF E) (ho : graphOn E o a) {k j : ℕ} (lt : k < j)
    (hx : ∃ z, Num E k z ∧ Stag E o x z) (hy : ∃ z, Num E j z ∧ Stag E o x z) : False := by
  obtain ⟨t,ht,tt⟩ := hx
  obtain ⟨u,hu,tu⟩ := hy
  cases uniq ho tt tu
  exact noLoop H t (numLess H ht hu lt)

private theorem termClause (H : modelsZF E) (ho : graphOn E o a)
    (ht : Sop0 E o x ∨ Sop1 E o x) (cl : Sclause E o l n d c i j b x g s y) :
    (Sop0 E o x ∧ ∃ z, graphValue E n x z ∧ graphValue E s z y) ∨
    (Sop1 E o x ∧ SappCase E l n d i c g x s y) := by
  have elim {k : ℕ} (hk : 1 < k) (tag : ∃ z, Num E k z ∧ Stag E o x z) : False :=
    ht.elim (fun t => tagNe H ho (Nat.lt_trans (Nat.zero_lt_succ 0) hk) t tag)
      (fun t => tagNe H ho hk t tag)
  rcases cl with h|h|h|h|h|h|h|h|h
  · exact .inl h
  · exact .inr h
  · exact (elim (k := 2) (by decide) h.1).elim
  · exact (elim (k := 3) (by decide) h.1).elim
  · exact (elim (k := 4) (by decide) h.1).elim
  · exact (elim (k := 5) (by decide) h.1).elim
  · exact (elim (k := 6) (by decide) h.1).elim
  · exact (elim (k := 7) (by decide) h.1).elim
  · exact (elim (k := 8) (by decide) h.1).elim

omit [Nonempty M] in
theorem operationTotal (hm : SstructureOn E f p d c i j) (hs : graphValue E f s h)
    (hu : Stuple E h d u) : ∃! y, E y d ∧ Soperation E i c s u y := by
  by_cases active : ∃ g, graphValue E i s g
  · obtain ⟨g,hg⟩ := active
    obtain ⟨_,hi,_⟩ := hm.2.1
    obtain ⟨b,hb,tg⟩ := hm.2.2.2.1 s h g ⟨hs,hg⟩
    obtain ⟨y,hy,_⟩ := tg.1.1.2 u ((hb u).mpr hu)
    refine ⟨y,⟨tg.2 u y hy,.inl ⟨g,hg,hy⟩⟩,?_⟩
    rintro z ⟨_,⟨G,hG,hz⟩|⟨no,_⟩⟩
    · cases uniq hi hg hG
      exact uniq tg.1 hz hy
    · exact (no ⟨g,hg⟩).elim
  · refine ⟨c,⟨hm.1,.inr ⟨active,rfl⟩⟩,?_⟩
    rintro z ⟨_,⟨g,hg,_⟩|⟨_,e⟩⟩
    · exact (active ⟨g,hg⟩).elim
    · exact e

theorem inputsTotal (H : modelsZF E) (hq : graphOn E q h)
    (bg : BoundedOutputs E g d)
    (ih : ∀ z x, graphValue E q z x → ∃! y, SreadAt E g x a y) :
    ∃! u, Sinputs E g a h q d u := by
  let φ : Form (Option (Option (Fin 3))) :=
    exist (Core.eval (↑₃ 0) v2 v0 ⊓ readAt (↑₃ 1) v0 (↑₃ 2) v1)
  let env : Fin 3 → M := ![q,g,a]
  have val (z y) : instanceRel E φ env z y ↔
      ∃ x, graphValue E q z x ∧ SreadAt E g x a y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,existClause,Formula.realize_inf,realEval,rreadAt,Option.elim]
    exact Iff.rfl
  have total (z) (hz : E z h) : ∃! y, instanceRel E φ env z y := by
    obtain ⟨x,hx,_⟩ := hq.1.2 z hz
    obtain ⟨y,hy,uy⟩ := ih z x hx
    refine ⟨y,(val z y).mpr ⟨x,hx,hy⟩,fun w hw => ?_⟩
    obtain ⟨X,hX,rX⟩ := (val z w).mp hw
    cases uniq hq hx hX
    exact uy w rX
  obtain ⟨u,⟨gu,vu⟩,_⟩ := exactGraph E H φ env h total
  have feed (z x y) (hx : graphValue E q z x) (hy : graphValue E u z y) :
      SreadAt E g x a y := by
    obtain ⟨X,hX,hY⟩ := (val z y).mp ((vu z y).mp hy).2
    cases uniq hq hx hX
    exact hY
  refine ⟨u,⟨⟨gu,?_⟩,fun z x y h => feed z x y h.1 h.2⟩,?_⟩
  · intro z y hy
    obtain ⟨x,hx,_⟩ := hq.1.2 z (dom gu hy)
    exact bg _ _ _ (feed _ _ _ hx hy)
  · intro U hU
    apply graphExt H hU.1.1 gu
    intro z y
    constructor
    · intro hy
      have hz := dom hU.1.1 hy
      obtain ⟨x,hx,_⟩ := hq.1.2 z hz
      exact (vu z y).mpr ⟨hz,(val z y).mpr ⟨x,hx,hU.2 _ _ _ ⟨hx,hy⟩⟩⟩
    · intro hy
      have hz := dom gu hy
      obtain ⟨Y,hY,_⟩ := hU.1.1.1.2 z hz
      obtain ⟨x,hx,_⟩ := hq.1.2 z hz
      have eq := (ih z x hx).unique (hU.2 _ _ _ ⟨hx,hY⟩) (feed _ _ _ hx hy)
      exact eq ▸ hY

def TermData (E : M → M → Prop) (a r o l n v f t x : M) :=
  (Sop0 E o x ∧ ∃ z, graphValue E n x z ∧ E z v) ∨
  (Sop1 E o x ∧ ∃ s h q, graphValue E n x s ∧ graphValue E f s h ∧ Sargs E l x h q ∧
    graphOn E q h ∧ ∀ z y, graphValue E q z y → E y a ∧ graphValue E r y x ∧ E y t)

private theorem termStep (H : modelsZF E) (hm : SstructureOn E f p d c i j)
    (ho : graphOn E o a) (hl : graphOn E l a) (hn : graphOn E n a)
    (hb : Sassignments E v d b) (rw : Srectangle E b d w)
    (tab : Stable E a r o l n d c i j b w F)
    (hx : E x a) (data : TermData E a r o l n v f t x) (hA : E A b)
    (ih : ∀ y, E y a → graphValue E r y x → E y t → ∃! z, SreadAt E F y A z) :
    ∃! z, SreadAt E F x A z := by
  obtain ⟨S,g,U,hS,hg,hU,step⟩ := tab.2 x hx
  have full := bounded H rw tab
  have iff (y) (hy : E y d) := computation H rw tab.1 hU step hA hy
  have ta := (hb A).mp hA
  rcases data with ⟨tag,z,hz,hv⟩|⟨tag,s,h,q,hs,hf,args,hq,kids⟩
  · obtain ⟨y,hy,_⟩ := ta.1.1.2 z hv
    refine ⟨y,(iff y (ta.2 _ _ hy)).mpr (.inl ⟨tag,z,hz,hy⟩),?_⟩
    intro Y hY
    rcases termClause H ho (.inl tag) ((iff Y (full _ _ _ hY)).mp hY) with
      ⟨_,Z,hZ,hY'⟩|⟨bad,_⟩
    · cases uniq hn hz hZ
      exact uniq ta.1 hY' hy
    · exact (tagNe H ho (k := 0) (j := 1) (by decide) tag bad).elim
  · have bg : BoundedOutputs E g d := fun u t y h =>
      full _ _ _ ((restrictedRead H hg u t y).mp h).2
    have child (z y) (hy : graphValue E q z y) : ∃! w, SreadAt E g y A w := by
      obtain ⟨ya,yr,yt⟩ := kids z y hy
      obtain ⟨W,hW,uW⟩ := ih y ya yr yt
      exact ⟨W,(restrictedRead H hg y A W).mpr ⟨(hS y).mpr ⟨ya,yr⟩,hW⟩,
        fun w hw => uW w ((restrictedRead H hg y A w).mp hw).2⟩
    obtain ⟨u,hu,uu⟩ := inputsTotal H hq bg child
    obtain ⟨y,⟨yd,hy⟩,uy⟩ := operationTotal hm hf hu.1
    refine ⟨y,(iff y yd).mpr (.inr (.inl ⟨tag,h,q,u,s,args,hu,hs,hy⟩)),?_⟩
    intro Y hY
    have Yd := full _ _ _ hY
    rcases termClause H ho (.inr tag) ((iff Y Yd).mp hY) with
      ⟨bad,_⟩|⟨_,h',q',u',s',args',hu',hs',hy'⟩
    · exact (tagNe H ho (k := 0) (j := 1) (by decide) bad tag).elim
    · cases uniq hn hs hs'
      obtain ⟨z,hz,hp⟩ := args
      obtain ⟨Z,hZ,hP⟩ := args'
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hp hP).mp (uniq hl hz hZ)
      have e : u' = u := uu u' hu'
      subst u'
      exact uy Y ⟨Yd,hy'⟩

private def oneOutput {α : Type} (F A x : α) : Form α :=
  exist (readAt (some F) (some x) (some A) none ⊓
    univ ((readAt (↑₂ F) (↑₂ x) (↑₂ A) none).imp (Core.eq none v1)))

private theorem termInduction (H : modelsZF E) (hm : SstructureOn E f p d c i j)
    (wf : Swf E a r) (ho : graphOn E o a) (hl : graphOn E l a) (hn : graphOn E n a)
    (hb : Sassignments E v d b) (rw : Srectangle E b d w)
    (tab : Stable E a r o l n d c i j b w F)
    (data : ∀ x, E x a → E x t → TermData E a r o l n v f t x) (hA : E A b)
    (hx : E x a) (ht : E x t) : ∃! z, SreadAt E F x A z := by
  obtain ⟨bad,hbad⟩ := cut H a (fun z => E z t ∧ ¬ ∃! y, SreadAt E F z A y) (k := 3)
    (Core.mem none (some 0) ⊓ (oneOutput (some 1) (some 2) none).not) ![t,F,A] (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_inf,Formula.realize_not,Formula.realize_imp,
        oneOutput,existClause,univClause,memReal,rreadAt,eqReal,Option.elim,ExistsUnique]
      exact Iff.rfl)
  by_contra no
  obtain ⟨z,hz,minimal⟩ := wf bad ⟨fun t ht => ((hbad t).mp ht).1,
    x,(hbad x).mpr ⟨hx,ht,no⟩⟩
  obtain ⟨za,zt,fail⟩ := (hbad z).mp hz
  apply fail
  apply termStep H hm ho hl hn hb rw tab za (data z za zt) hA
  intro y ya yr yt
  by_contra failed
  exact minimal y ((hbad y).mpr ⟨ya,yt,failed⟩) yr

theorem termValue {α : Type} (H : modelsZF E) (env : α → M)
    (k f p a r t v o l n b e d c i j F : α)
    (he : satisfies E (expression k f p a r t v o l n b e) env)
    (hm : satisfies E (structureOn f p d c i j) env)
    (ev : satisfies E (evaluation a r o l n v d c i j F) env)
    (hx : E x (env b)) (ha : Stuple E (env v) (env d) A) :
    ∃! y, E y (env d) ∧ SreadAt E (env F) x A y := by
  let _ := interpret E
  simp only [Core.satisfies,rstructureOn,revaluation] at hm ev
  obtain ⟨B,W,hB,rw,tab⟩ := ev
  simp only [Core.satisfies,expression,Formula.realize_inf,Formula.realize_sup,Core.Inf.node,
    atomicNode,Core.bijectionOn,Core.subset,Core.ball,Core.bex,realGraph,realEval,memReal,
    Formula.realize_not,Formula.realize_imp,Formula.realize_iff,univClause,existClause,
    rargs,rkids,rwf,rop0,rop1,Option.elim,and_assoc,or_assoc] at he
  obtain ⟨_,_,_,_,wf,_,_,ho,hl,hn,_,sub,all⟩ := he
  have data (z) (hz : E z (env a)) (ht : E z (env b)) :
      TermData E (env a) (env r) (env o) (env l) (env n) (env v) (env f) (env b) z := by
    obtain ⟨s,u,hs,nd,_⟩ := all z hz
    rcases nd with ⟨tag,_,_,label⟩|⟨tag,_,S,h,q,ns,fs,args,gq,range,_,st⟩|⟨no,_⟩
    · exact .inl ⟨tag,label⟩
    · refine .inr ⟨tag,S,h,q,ns,fs,args,gq,fun w y hy => ?_⟩
      have ys := (range y).mpr ⟨w,dom gq hy,hy⟩
      exact ⟨((hs y).mp ys).1,((hs y).mp ys).2,st y ys⟩
    · exact (no ht).elim
  obtain ⟨y,hy,uy⟩ := termInduction H hm wf ho hl hn hB rw tab data ((hB A).mpr ha) (sub x hx) hx
  exact ⟨y,⟨bounded H rw tab _ _ _ hy,hy⟩,fun z hz => uy z hz.2⟩

end Truth
end JointFoundations.FND02
