import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPlays
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SetProof
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalPlays
variable {α : Type} {M : Type u}
section
variable [Nonempty M] (E : M → M → Prop) (ρ : α → M)
  (p q : Form α) (r : Form (Option α)) (x y z : α)

private theorem satAll : Core.satisfies E (Core.univ r) ρ ↔
    ∀ t, Core.satisfies E r (fun i => i.elim t ρ) :=
  by
    let := Core.interpret E
    exact univClause ρ r

private theorem satEx : Core.satisfies E (Core.exist r) ρ ↔
    ∃ t, Core.satisfies E r (fun i => i.elim t ρ) := by
  let := Core.interpret E
  exact existClause ρ r

open FirstOrder.Language
private theorem satImp : Core.satisfies E (p.imp q) ρ ↔ (Core.satisfies E p ρ → Core.satisfies E q ρ) := by
  let := Core.interpret E
  simp only [Core.satisfies, Formula.realize_imp]
private theorem satIff : Core.satisfies E (p.iff q) ρ ↔ (Core.satisfies E p ρ ↔ Core.satisfies E q ρ) := by
  let := Core.interpret E
  simp only [Core.satisfies, Formula.realize_iff]
private theorem satAnd : Core.satisfies E (p ⊓ q) ρ ↔ Core.satisfies E p ρ ∧ Core.satisfies E q ρ := by
  let := Core.interpret E
  simp only [Core.satisfies, Formula.realize_inf]
private theorem satOr : Core.satisfies E (p ⊔ q) ρ ↔ Core.satisfies E p ρ ∨ Core.satisfies E q ρ := by
  let := Core.interpret E
  simp only [Core.satisfies, Formula.realize_sup]
private theorem satNot : Core.satisfies E p.not ρ ↔ ¬ Core.satisfies E p ρ := by
  let := Core.interpret E
  simp only [Core.satisfies, Formula.realize_not]
private theorem satMem : Core.satisfies E (Core.mem x y) ρ ↔ E (ρ x) (ρ y) := Iff.rfl
private theorem satEq : Core.satisfies E (Core.eq x y) ρ ↔ ρ x = ρ y := Iff.rfl
private theorem satEmpty : Core.satisfies E (Core.empty x) ρ ↔ Omega.voidSet E (ρ x) := by
  simp only [Core.empty, satAll, satNot, satMem, Option.elim, Omega.voidSet]
private theorem satSucc : Core.satisfies E (Core.successor x y) ρ ↔ Omega.nextSet E (ρ x) (ρ y) := by
  simp only [Core.successor, satAll, satIff, satMem, satOr, satEq, Option.elim, Omega.nextSet]
private theorem satSub : Core.satisfies E (Core.subset x y) ρ ↔ Omega.incl E (ρ x) (ρ y) := by
  simp only [Core.subset, Core.ball, satAll, satImp, satMem, Option.elim, Omega.incl]
private theorem satGraph : Core.satisfies E (Core.functionGraph x y) ρ ↔ graphOn E (ρ x) (ρ y) :=
  (graphFormulas E ρ x y x).2.2.1
private theorem satVal : Core.satisfies E (Core.eval x y z) ρ ↔ graphValue E (ρ x) (ρ y) (ρ z) :=
  (graphFormulas E ρ x y z).2.1
private theorem satPair : Core.satisfies E (Core.pair x y z) ρ ↔ kuratowski E (ρ x) (ρ y) (ρ z) :=
  (graphFormulas E ρ x y z).1
private theorem satRestr : Core.satisfies E (Core.restriction x y z) ρ ↔ isRestriction E (ρ x) (ρ y) (ρ z) := by
  simp only [Core.restriction, Core.bex, satAll, satEx, satAnd, satIff, satMem, satPair,
    Option.elim, isRestriction]
end

set_option linter.unusedSimpArgs false
def Interface.inductiveCode := @PC2D1.FND06.InternalPlays.inductiveCode
def Interface.naturals := @PC2D1.FND06.InternalPlays.naturals
def Interface.seqOn := @PC2D1.FND06.InternalPlays.seqOn
def Interface.word := @PC2D1.FND06.InternalPlays.word
def Interface.node := @PC2D1.FND06.InternalPlays.node
def Interface.child := @PC2D1.FND06.InternalPlays.child
def Interface.treeCode := @PC2D1.FND06.InternalPlays.treeCode
def Interface.branch := @PC2D1.FND06.InternalPlays.branch
def Interface.game := @PC2D1.FND06.InternalPlays.game
def Interface.alternates := @PC2D1.FND06.InternalPlays.alternates
def Interface.starts := @PC2D1.FND06.InternalPlays.starts
def Interface.opposite := @PC2D1.FND06.InternalPlays.opposite
def Interface.quasi := @PC2D1.FND06.InternalPlays.quasi
def Interface.strategy := @PC2D1.FND06.InternalPlays.strategy
def Interface.wins := @PC2D1.FND06.InternalPlays.wins
def Interface.winning := @PC2D1.FND06.InternalPlays.winning
def Interface.hasWin := @PC2D1.FND06.InternalPlays.hasWin
def Interface.determined := @PC2D1.FND06.InternalPlays.determined
def Interface.cyl := @PC2D1.FND06.InternalPlays.cyl
def Interface.openRel := @PC2D1.FND06.InternalPlays.openRel
def Interface.closedRel := @PC2D1.FND06.InternalPlays.closedRel
def Interface.tableTest := @PC2D1.FND06.InternalPlays.tableTest
def Interface.tableWinning := @PC2D1.FND06.InternalPlays.tableWinning
def Interface.commonRun := @PC2D1.FND06.InternalPlays.commonRun
def Interface.uniquePlay := @PC2D1.FND06.InternalPlays.uniquePlay
def Interface.playLaw := @PC2D1.FND06.InternalPlays.playLaw
def Interface.exclusiveLaw := @PC2D1.FND06.InternalPlays.exclusiveLaw
def Interface.fullTree := @PC2D1.FND06.InternalPlays.fullTree
def Interface.oneOne := @PC2D1.FND06.InternalPlays.oneOne
def Interface.embedding := @PC2D1.FND06.InternalPlays.embedding
def Interface.mapped := @PC2D1.FND06.InternalPlays.mapped
def Interface.imageTree := @PC2D1.FND06.InternalPlays.imageTree
def Interface.firstFault := @PC2D1.FND06.InternalPlays.firstFault
def Interface.errorWin := @PC2D1.FND06.InternalPlays.errorWin
def Interface.integerPay := @PC2D1.FND06.InternalPlays.integerPay
def Interface.neverErr := @PC2D1.FND06.InternalPlays.neverErr
def Interface.agreesOn := @PC2D1.FND06.InternalPlays.agreesOn
def Interface.transfer := @PC2D1.FND06.InternalPlays.transfer
def Interface.errorLaw := @PC2D1.FND06.InternalPlays.errorLaw
def Interface.shift := @PC2D1.FND06.InternalPlays.shift
def Interface.prepend := @PC2D1.FND06.InternalPlays.prepend
def Interface.dummyTree := @PC2D1.FND06.InternalPlays.dummyTree
def Interface.dualPay := @PC2D1.FND06.InternalPlays.dualPay
def Interface.dummyLaw := @PC2D1.FND06.InternalPlays.dummyLaw
def Interface.allStrategies := @PC2D1.FND06.InternalPlays.allStrategies
def Interface.strategyCodes := @PC2D1.FND06.InternalPlays.strategyCodes
def Interface.codingLaw := @PC2D1.FND06.InternalPlays.codingLaw
def Interface.playersLaw := @PC2D1.FND06.InternalPlays.playersLaw
def Interface.blockAlphabet := @PC2D1.FND06.InternalPlays.blockAlphabet
def Interface.blockNode := @PC2D1.FND06.InternalPlays.blockNode
def Interface.blockTree := @PC2D1.FND06.InternalPlays.blockTree
def Interface.matchingStep := @PC2D1.FND06.InternalPlays.matchingStep
def Interface.completeBlock := @PC2D1.FND06.InternalPlays.completeBlock
def Interface.blockSafe := @PC2D1.FND06.InternalPlays.blockSafe
def Interface.blockPay := @PC2D1.FND06.InternalPlays.blockPay
def Interface.groupLaw := @PC2D1.FND06.InternalPlays.groupLaw

theorem inductiveCodeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (a : α) :
    Core.satisfies E (inductiveCode a) ρ ↔ Meaning.inductiveCode E (ρ a) := by
  simp only [inductiveCode, Meaning.inductiveCode, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem naturalsReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (naturals w) ρ ↔ Meaning.naturals E (ρ w) := by
  simp only [naturals, Meaning.naturals, inductiveCodeReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem seqOnReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (a n f : α) :
    Core.satisfies E (seqOn a n f) ρ ↔ Meaning.seqOn E (ρ a) (ρ n) (ρ f) := by
  simp only [seqOn, Meaning.seqOn, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem wordReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a n f : α) :
    Core.satisfies E (word w a n f) ρ ↔ Meaning.word E (ρ w) (ρ a) (ρ n) (ρ f) := by
  simp only [word, Meaning.word, seqOnReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem nodeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a f : α) :
    Core.satisfies E (node w a f) ρ ↔ Meaning.node E (ρ w) (ρ a) (ρ f) := by
  simp only [node, Meaning.node, wordReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem childReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w n s t : α) :
    Core.satisfies E (child w n s t) ρ ↔ Meaning.child E (ρ w) (ρ n) (ρ s) (ρ t) := by
  simp only [child, Meaning.child, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem treeCodeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t : α) :
    Core.satisfies E (treeCode w a t) ρ ↔ Meaning.treeCode E (ρ w) (ρ a) (ρ t) := by
  simp only [treeCode, Meaning.treeCode, wordReal, childReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem branchReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t x : α) :
    Core.satisfies E (branch w a t x) ρ ↔ Meaning.branch E (ρ w) (ρ a) (ρ t) (ρ x) := by
  simp only [branch, Meaning.branch, seqOnReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem gameReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α) :
    Core.satisfies E (game w a t b) ρ ↔ Meaning.game E (ρ w) (ρ a) (ρ t) (ρ b) := by
  simp only [game, Meaning.game, naturalsReal, treeCodeReal, branchReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem alternatesReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w p : α) :
    Core.satisfies E (alternates w p) ρ ↔ Meaning.alternates E (ρ w) (ρ p) := by
  simp only [alternates, Meaning.alternates, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem startsReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (p : α) :
    Core.satisfies E (starts p) ρ ↔ Meaning.starts E (ρ p) := by
  simp only [starts, Meaning.starts, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem oppositeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w p q : α) :
    Core.satisfies E (opposite w p q) ρ ↔ Meaning.opposite E (ρ w) (ρ p) (ρ q) := by
  simp only [opposite, Meaning.opposite, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem quasiReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t p s : α) :
    Core.satisfies E (quasi w a t p s) ρ ↔ Meaning.quasi E (ρ w) (ρ a) (ρ t) (ρ p) (ρ s) := by
  simp only [quasi, Meaning.quasi, wordReal, childReal, treeCodeReal, alternatesReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem strategyReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t p s : α) :
    Core.satisfies E (strategy w a t p s) ρ ↔ Meaning.strategy E (ρ w) (ρ a) (ρ t) (ρ p) (ρ s) := by
  simp only [strategy, Meaning.strategy, wordReal, childReal, quasiReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem winsReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (b p x : α) :
    Core.satisfies E (wins b p x) ρ ↔ Meaning.wins E (ρ b) (ρ p) (ρ x) := by
  simp only [wins, Meaning.wins, startsReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem winningReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b p s : α) :
    Core.satisfies E (winning w a t b p s) ρ ↔ Meaning.winning E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) (ρ s) := by
  simp only [winning, Meaning.winning, branchReal, strategyReal, winsReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem hasWinReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b p : α) :
    Core.satisfies E (hasWin w a t b p) ρ ↔ Meaning.hasWin E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) := by
  simp only [hasWin, Meaning.hasWin, winningReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem determinedReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α) :
    Core.satisfies E (determined w a t b) ρ ↔ Meaning.determined E (ρ w) (ρ a) (ρ t) (ρ b) := by
  simp only [determined, Meaning.determined, hasWinReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem cylReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a x s : α) :
    Core.satisfies E (cyl w a x s) ρ ↔ Meaning.cyl E (ρ w) (ρ a) (ρ x) (ρ s) := by
  simp only [cyl, Meaning.cyl, wordReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem openRelReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α) :
    Core.satisfies E (openRel w a t b) ρ ↔ Meaning.openRel E (ρ w) (ρ a) (ρ t) (ρ b) := by
  simp only [openRel, Meaning.openRel, branchReal, cylReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem closedRelReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α) :
    Core.satisfies E (closedRel w a t b) ρ ↔ Meaning.closedRel E (ρ w) (ρ a) (ρ t) (ρ b) := by
  simp only [closedRel, Meaning.closedRel, branchReal, cylReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem tableTestReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a x d : α) :
    Core.satisfies E (tableTest w a x d) ρ ↔ Meaning.tableTest E (ρ w) (ρ a) (ρ x) (ρ d) := by
  simp only [tableTest, Meaning.tableTest, cylReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem tableWinningReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t d p s : α) :
    Core.satisfies E (tableWinning w a t d p s) ρ ↔ Meaning.tableWinning E (ρ w) (ρ a) (ρ t) (ρ d) (ρ p) (ρ s) := by
  simp only [tableWinning, Meaning.tableWinning, branchReal, startsReal, strategyReal, tableTestReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem commonRunReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a s r x : α) :
    Core.satisfies E (commonRun w a s r x) ρ ↔ Meaning.commonRun E (ρ w) (ρ a) (ρ s) (ρ r) (ρ x) := by
  simp only [commonRun, Meaning.commonRun, branchReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem uniquePlayReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a s r : α) :
    Core.satisfies E (uniquePlay w a s r) ρ ↔ Meaning.uniquePlay E (ρ w) (ρ a) (ρ s) (ρ r) := by
  simp only [uniquePlay, Meaning.uniquePlay, commonRunReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem playLawReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (playLaw w) ρ ↔ Meaning.playLaw E (ρ w) := by
  simp only [playLaw, Meaning.playLaw, treeCodeReal, oppositeReal, strategyReal, uniquePlayReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem exclusiveLawReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (exclusiveLaw w) ρ ↔ Meaning.exclusiveLaw E (ρ w) := by
  simp only [exclusiveLaw, Meaning.exclusiveLaw, gameReal, alternatesReal, oppositeReal, hasWinReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem fullTreeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t : α) :
    Core.satisfies E (fullTree w a t) ρ ↔ Meaning.fullTree E (ρ w) (ρ a) (ρ t) := by
  simp only [fullTree, Meaning.fullTree, nodeReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem oneOneReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (f : α) :
    Core.satisfies E (oneOne f) ρ ↔ Meaning.oneOne E (ρ f) := by
  simp only [oneOne, Meaning.oneOne, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem embeddingReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a f : α) :
    Core.satisfies E (embedding w a f) ρ ↔ Meaning.embedding E (ρ w) (ρ a) (ρ f) := by
  simp only [embedding, Meaning.embedding, seqOnReal, oneOneReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem mappedReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (f x y : α) :
    Core.satisfies E (mapped f x y) ρ ↔ Meaning.mapped E (ρ f) (ρ x) (ρ y) := by
  simp only [mapped, Meaning.mapped, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem imageTreeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t f c : α) :
    Core.satisfies E (imageTree w a t f c) ρ ↔ Meaning.imageTree E (ρ w) (ρ a) (ρ t) (ρ f) (ρ c) := by
  simp only [imageTree, Meaning.imageTree, wordReal, mappedReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem firstFaultReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w c y i : α) :
    Core.satisfies E (firstFault w c y i) ρ ↔ Meaning.firstFault E (ρ w) (ρ c) (ρ y) (ρ i) := by
  simp only [firstFault, Meaning.firstFault, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem errorWinReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w c e y : α) :
    Core.satisfies E (errorWin w c e y) ρ ↔ Meaning.errorWin E (ρ w) (ρ c) (ρ e) (ρ y) := by
  simp only [errorWin, Meaning.errorWin, firstFaultReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem integerPayReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w b f c e d : α) :
    Core.satisfies E (integerPay w b f c e d) ρ ↔ Meaning.integerPay E (ρ w) (ρ b) (ρ f) (ρ c) (ρ e) (ρ d) := by
  simp only [integerPay, Meaning.integerPay, seqOnReal, mappedReal, errorWinReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem neverErrReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w c p v : α) :
    Core.satisfies E (neverErr w c p v) ρ ↔ Meaning.neverErr E (ρ w) (ρ c) (ρ p) (ρ v) := by
  simp only [neverErr, Meaning.neverErr, wordReal, childReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem agreesOnReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t f s v : α) :
    Core.satisfies E (agreesOn w a t f s v) ρ ↔ Meaning.agreesOn E (ρ w) (ρ a) (ρ t) (ρ f) (ρ s) (ρ v) := by
  simp only [agreesOn, Meaning.agreesOn, wordReal, mappedReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem transferReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b f c d h p : α) :
    Core.satisfies E (transfer w a t b f c d h p) ρ ↔ Meaning.transfer E (ρ w) (ρ a) (ρ t) (ρ b) (ρ f) (ρ c) (ρ d) (ρ h) (ρ p) := by
  simp only [transfer, Meaning.transfer, winningReal, neverErrReal, agreesOnReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem errorLawReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (errorLaw w) ρ ↔ Meaning.errorLaw E (ρ w) := by
  simp only [errorLaw, Meaning.errorLaw, seqOnReal, branchReal, gameReal, alternatesReal, startsReal, determinedReal, openRelReal, closedRelReal, fullTreeReal, embeddingReal, imageTreeReal, errorWinReal, integerPayReal, transferReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem shiftReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w d x y : α) :
    Core.satisfies E (shift w d x y) ρ ↔ Meaning.shift E (ρ w) (ρ d) (ρ x) (ρ y) := by
  simp only [shift, Meaning.shift, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem prependReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a d s u : α) :
    Core.satisfies E (prepend w a d s u) ρ ↔ Meaning.prepend E (ρ w) (ρ a) (ρ d) (ρ s) (ρ u) := by
  simp only [prepend, Meaning.prepend, wordReal, shiftReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem dummyTreeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t d h : α) :
    Core.satisfies E (dummyTree w a t d h) ρ ↔ Meaning.dummyTree E (ρ w) (ρ a) (ρ t) (ρ d) (ρ h) := by
  simp only [dummyTree, Meaning.dummyTree, prependReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem dualPayReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b d c : α) :
    Core.satisfies E (dualPay w a t b d c) ρ ↔ Meaning.dualPay E (ρ w) (ρ a) (ρ t) (ρ b) (ρ d) (ρ c) := by
  simp only [dualPay, Meaning.dualPay, seqOnReal, branchReal, shiftReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem dummyLawReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (dummyLaw w) ρ ↔ Meaning.dummyLaw E (ρ w) := by
  simp only [dummyLaw, Meaning.dummyLaw, gameReal, alternatesReal, oppositeReal, hasWinReal, determinedReal, dummyTreeReal, dualPayReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem allStrategiesReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w t h : α) :
    Core.satisfies E (allStrategies w t h) ρ ↔ Meaning.allStrategies E (ρ w) (ρ t) (ρ h) := by
  simp only [allStrategies, Meaning.allStrategies, strategyReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem strategyCodesReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w t h f : α) :
    Core.satisfies E (strategyCodes w t h f) ρ ↔ Meaning.strategyCodes E (ρ w) (ρ t) (ρ h) (ρ f) := by
  simp only [strategyCodes, Meaning.strategyCodes, seqOnReal, oneOneReal, allStrategiesReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem codingLawReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (codingLaw w) ρ ↔ Meaning.codingLaw E (ρ w) := by
  simp only [codingLaw, Meaning.codingLaw, fullTreeReal, strategyCodesReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem playersLawReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (playersLaw w) ρ ↔ Meaning.playersLaw E (ρ w) := by
  simp only [playersLaw, Meaning.playersLaw, alternatesReal, startsReal, oppositeReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem blockAlphabetReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (a k b : α) :
    Core.satisfies E (blockAlphabet a k b) ρ ↔ Meaning.blockAlphabet E (ρ a) (ρ k) (ρ b) := by
  simp only [blockAlphabet, Meaning.blockAlphabet, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem blockNodeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a b e s : α) :
    Core.satisfies E (blockNode w a b e s) ρ ↔ Meaning.blockNode E (ρ w) (ρ a) (ρ b) (ρ e) (ρ s) := by
  simp only [blockNode, Meaning.blockNode, nodeReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem blockTreeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a b e h : α) :
    Core.satisfies E (blockTree w a b e h) ρ ↔ Meaning.blockTree E (ρ w) (ρ a) (ρ b) (ρ e) (ρ h) := by
  simp only [blockTree, Meaning.blockTree, blockNodeReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem matchingStepReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w e i s x y : α) :
    Core.satisfies E (matchingStep w e i s x y) ρ ↔ Meaning.matchingStep E (ρ w) (ρ e) (ρ i) (ρ s) (ρ x) (ρ y) := by
  simp only [matchingStep, Meaning.matchingStep, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem completeBlockReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a k e t n s : α) :
    Core.satisfies E (completeBlock w a k e t n s) ρ ↔ Meaning.completeBlock E (ρ w) (ρ a) (ρ k) (ρ e) (ρ t) (ρ n) (ρ s) := by
  simp only [completeBlock, Meaning.completeBlock, wordReal, matchingStepReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem blockSafeReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a k e t x : α) :
    Core.satisfies E (blockSafe w a k e t x) ρ ↔ Meaning.blockSafe E (ρ w) (ρ a) (ρ k) (ρ e) (ρ t) (ρ x) := by
  simp only [blockSafe, Meaning.blockSafe, completeBlockReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem blockPayReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a k b e t d h : α) :
    Core.satisfies E (blockPay w a k b e t d h) ρ ↔ Meaning.blockPay E (ρ w) (ρ a) (ρ k) (ρ b) (ρ e) (ρ t) (ρ d) (ρ h) := by
  simp only [blockPay, Meaning.blockPay, branchReal, blockSafeReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

theorem groupLawReal  {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α) :
    Core.satisfies E (groupLaw w) ρ ↔ Meaning.groupLaw E (ρ w) := by
  simp only [groupLaw, Meaning.groupLaw, gameReal, alternatesReal, startsReal, closedRelReal, blockAlphabetReal, blockTreeReal, blockPayReal, satAll, satEx, satImp, satIff, satAnd, satOr, satNot, satMem, satEq, satEmpty, satSucc, satSub, satGraph, satVal, satPair, satRestr, Option.elim, and_assoc, or_assoc]

open FND05.SequenceTrees (initial body cylinder)
open GameRules
universe v
namespace Coordinates
variable {A : Type v} {E : M → M → Prop} {w a : M} (C : Coordinates E w a A)
  {t s b p : M} {T S : FND05.SequenceTrees.Tree A} {P : Player} {B : Set (ℕ → A)}

theorem natMem (n : ℕ) : E (C.num n) w := (C.numbers _).mpr ⟨n,rfl⟩

theorem wordAt (l : List A) (i : M) : Meaning.word E w a i (C.finite l) ↔ i = C.num l.length := by
  refine ⟨fun h => (C.domain l i).mp h.2.1, ?_⟩
  rintro rfl
  exact ⟨C.natMem _,(C.finiteGraphs _ _).mpr ⟨l,rfl,rfl⟩⟩

theorem memWord (h : C.words t T.val) (l : List A) : E (C.finite l) t ↔ l ∈ T.val := by
  rw [h]
  constructor
  · rintro ⟨u,hu,e⟩
    exact C.finiteInj e ▸ hu
  · exact fun hl => ⟨l,hl,rfl⟩

theorem memPath (h : C.paths b B) (x : ℕ → A) : E (C.run x) b ↔ x ∈ B := by
  rw [h]
  constructor
  · rintro ⟨u,hu,e⟩
    exact C.runInj e ▸ hu
  · exact fun hx => ⟨x,hx,rfl⟩

theorem childAt (l r : List A) :
    Meaning.child E w (C.num l.length) (C.finite l) (C.finite r) ↔ ∃ x, r = l ++ [x] := by
  constructor
  · rintro ⟨k,_,hn,hg,hr⟩
    rw [(C.domain _ _).mp hg] at hn
    have len := (C.next _ _).mp hn
    have eq := C.finiteInj ((C.cut r l.length (by omega) _).mp hr)
    have h : (r.drop l.length).length = 1 := by simp [len]
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp h
    exact ⟨x,by simpa only [← eq, hx] using (List.take_append_drop l.length r).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨C.num (l ++ [x]).length,C.natMem _,(C.next _ _).mpr (by simp), (C.domain _ _).mpr rfl,
      (C.cut _ _ (by simp) _).mpr (by simp)⟩

theorem below {i : M} {n : ℕ} (hi : E i (C.num n)) : E i w := by
  induction n with
  | zero => exact False.elim (((C.zero _).mpr rfl) i hi)
  | succ n ih =>
    rcases ((C.next n (n+1)).mpr rfl i).mp hi with h | rfl
    · exact ih h
    · exact C.natMem _

theorem treeAt (h : C.words t T.val) :
    Meaning.treeCode E w a t ↔ [] ∈ T.val ∧ Pruned T := by
  constructor
  · rintro ⟨⟨z,hz,h0⟩,ht⟩
    rw [(C.zero z).mp h0, ← C.nil] at hz
    refine ⟨(C.memWord h _).mp hz, ?_⟩
    intro l hl
    obtain ⟨n,hn,_,r,hr,hc⟩ := ht _ ((C.memWord h _).mpr hl)
    obtain ⟨u,hu,rfl⟩ := (h r).mp hr
    rw [(C.wordAt _ _).mp hn] at hc
    obtain ⟨x,rfl⟩ := (C.childAt _ _).mp hc
    exact ⟨x,hu⟩
  · rintro ⟨h0,hp⟩
    refine ⟨⟨_,(C.memWord h _).mpr h0,(C.zero _).mpr C.nil⟩,?_⟩
    intro r hr
    obtain ⟨l,hl,rfl⟩ := (h r).mp hr
    refine ⟨_,(C.wordAt l _).mpr rfl,?_,?_⟩
    · intro i hi
      obtain ⟨n,rfl⟩ := (C.numbers i).mp (C.below hi)
      have le := ((C.lt _ _).mp hi).le
      exact ⟨_,(C.memWord h _).mpr (T.property (List.take_prefix n l) hl),
        (C.cut _ _ le _).mpr rfl⟩
    · obtain ⟨x,hx⟩ := hp _ hl
      exact ⟨_,(C.memWord h _).mpr hx,(C.childAt _ _).mpr ⟨x,rfl⟩⟩

theorem branchAt (h : C.words t T.val) (x : ℕ → A) :
    Meaning.branch E w a t (C.run x) ↔ x ∈ body T := by
  constructor
  · intro hx i
    obtain ⟨r,hr,he⟩ := hx.2 _ (C.natMem i)
    rw [(C.initialGraph _ _ _).mp he] at hr
    exact (C.memWord h _).mp hr
  · intro hx
    refine ⟨(C.infiniteGraphs _).mpr ⟨x,rfl⟩,?_⟩
    intro i hi
    obtain ⟨n,rfl⟩ := (C.numbers _).mp hi
    exact ⟨_,(C.memWord h _).mpr (hx n),(C.initialGraph _ _ _).mpr rfl⟩

theorem cylAt (x : ℕ → A) (l : List A) :
    Meaning.cyl E w a (C.run x) (C.finite l) ↔ x ∈ cylinder l := by
  constructor
  · rintro ⟨n,hn,h⟩
    rw [(C.wordAt _ _).mp hn] at h
    exact (C.finiteInj ((C.initialGraph _ _ _).mp h)).symm
  · intro hx
    exact ⟨_,(C.wordAt _ _).mpr rfl,(C.initialGraph _ _ _).mpr (congrArg C.finite hx.symm)⟩

theorem sideAt (hp : C.side p P) (l : List A) :
    E (C.num l.length) p ↔ turn l = P := by
  rw [hp]
  constructor
  · rintro ⟨n,hn,h⟩
    rw [← C.numInj hn] at h
    exact h
  · exact fun h => ⟨_,rfl,h⟩

theorem alternateAt (hp : C.side p P) : Meaning.alternates E w p := by
  constructor
  · intro i hi
    obtain ⟨n,rfl,_⟩ := (hp _).mp hi
    exact C.natMem _
  · rintro i j ⟨hi,hj,hn⟩
    obtain ⟨n,rfl⟩ := (C.numbers _).mp hi
    obtain ⟨m,rfl⟩ := (C.numbers _).mp hj
    rw [(C.next _ _).mp hn, hp, hp]
    simp [C.numInj.eq_iff]
    cases P <;> split_ifs <;> simp <;> omega

theorem quasiAt (G : Game A) (ht : C.words t G.tree.val) (hp : C.side p P)
    (hs : C.words s S.val) : Meaning.quasi E w a t p s ↔ Quasistrategy G P S := by
  constructor
  · rintro ⟨_,tree,sub,all⟩
    obtain ⟨root,pr⟩ := (C.treeAt hs).mp tree
    refine ⟨root,?_,pr,?_⟩
    · exact fun l hl => ⟨(C.memWord ht l).mp (sub _ ((C.memWord hs l).mpr hl)),Or.inr List.nil_prefix⟩
    · intro l hl _ hn x hx
      exact (C.memWord hs _).mp (all _ _ ⟨(C.memWord hs _).mpr hl,(C.wordAt _ _).mpr rfl,
        mt (C.sideAt hp l).mp hn⟩ _ ⟨(C.memWord ht _).mpr hx,(C.childAt _ _).mpr ⟨x,rfl⟩⟩)
  · rintro ⟨root,sub,pr,all⟩
    refine ⟨C.alternateAt hp,(C.treeAt hs).mpr ⟨root,pr⟩,?_,?_⟩
    · intro r hr
      obtain ⟨l,hl,rfl⟩ := (hs _).mp hr
      exact (C.memWord ht _).mpr (sub hl).1
    · rintro r n ⟨hr,hw,hn⟩ u ⟨hu,hc⟩
      obtain ⟨l,hl,rfl⟩ := (hs _).mp hr
      obtain ⟨m,hm,rfl⟩ := (ht _).mp hu
      rw [(C.wordAt _ _).mp hw] at hn hc
      obtain ⟨x,rfl⟩ := (C.childAt _ _).mp hc
      exact (C.memWord hs _).mpr (all l hl List.nil_prefix (mt (C.sideAt hp l).mpr hn) x hm)

theorem strategyAt (G : Game A) (ht : C.words t G.tree.val) (hp : C.side p P)
    (hs : C.words s S.val) : Meaning.strategy E w a t p s ↔ Strategy G P S := by
  constructor
  · rintro ⟨hq,unique⟩
    have q := (C.quasiAt G ht hp hs).mp hq
    refine ⟨q,?_⟩
    intro l hl _ hn
    obtain ⟨x,hx⟩ := q.2.2.1 l hl
    refine ⟨x,hx,?_⟩
    intro y hy
    have e := unique _ _ ⟨(C.memWord hs _).mpr hl,(C.wordAt _ _).mpr rfl,(C.sideAt hp _).mpr hn⟩
      _ _ ⟨(C.memWord hs _).mpr hy,(C.memWord hs _).mpr hx,
        (C.childAt _ _).mpr ⟨y,rfl⟩,(C.childAt _ _).mpr ⟨x,rfl⟩⟩
    simpa using C.finiteInj e
  · rintro ⟨hq,unique⟩
    refine ⟨(C.quasiAt G ht hp hs).mpr hq,?_⟩
    rintro r n ⟨hr,hw,hn⟩ u v ⟨hu,hv,hc,hd⟩
    obtain ⟨l,hl,rfl⟩ := (hs _).mp hr
    obtain ⟨m,hm,rfl⟩ := (hs _).mp hu
    obtain ⟨k,hk,rfl⟩ := (hs _).mp hv
    rw [(C.wordAt _ _).mp hw] at hn hc hd
    obtain ⟨x,rfl⟩ := (C.childAt _ _).mp hc
    obtain ⟨y,rfl⟩ := (C.childAt _ _).mp hd
    rw [(unique l hl List.nil_prefix ((C.sideAt hp _).mp hn)).unique hm hk]

theorem relativeAt (ht : C.words t T.val) (R : M → Prop) (D : (ℕ → A) → Prop)
    (e : ∀ x, R (C.run x) ↔ D x) :
    (∀ x, Meaning.branch E w a t x ∧ R x → ∃ r, E r t ∧ Meaning.cyl E w a x r ∧
      ∀ y, Meaning.branch E w a t y ∧ Meaning.cyl E w a y r → R y) ↔
    ∀ x ∈ body T, D x → ∃ l, x ∈ cylinder l ∧ ∀ y ∈ body T, y ∈ cylinder l → D y := by
  constructor
  · intro h x hx d
    obtain ⟨r,hr,hc,hy⟩ := h _ ⟨(C.branchAt ht _).mpr hx,(e _).mpr d⟩
    obtain ⟨l,_,rfl⟩ := (ht _).mp hr
    exact ⟨l,(C.cylAt _ _).mp hc,fun y b c => (e _).mp
      (hy _ ⟨(C.branchAt ht _).mpr b,(C.cylAt _ _).mpr c⟩)⟩
  · rintro h x ⟨hx,d⟩
    obtain ⟨u,rfl⟩ := (C.infiniteGraphs _).mp hx.1
    have hu := (C.branchAt ht _).mp hx
    obtain ⟨l,hc,hy⟩ := h _ hu ((e _).mp d)
    have hl : l ∈ T.val := (show initial u l.length = l from hc) ▸ hu l.length
    refine ⟨_,(C.memWord ht _).mpr hl,(C.cylAt _ _).mpr hc,?_⟩
    rintro y ⟨b,c⟩
    obtain ⟨v,rfl⟩ := (C.infiniteGraphs _).mp b.1
    exact (e _).mpr (hy _ ((C.branchAt ht _).mp b) ((C.cylAt _ _).mp c))

theorem winsAt (G : Game A) (hb : C.paths b G.payoff) (hp : C.side p P) (x : ℕ → A) :
    Meaning.wins E b p (C.run x) ↔ Wins G P x := by
  have e : Meaning.starts E p ↔ E (C.num 0) p := by
    constructor
    · rintro ⟨z,hz,h⟩
      rwa [(C.zero z).mp hz] at h
    · exact fun h => ⟨_,(C.zero _).mpr rfl,h⟩
  unfold Meaning.wins
  rw [e,C.memPath hb,show (E (C.num 0) p ↔ Player.I = P) from C.sideAt hp []]
  cases P <;> simp [Wins]

end Coordinates

theorem correspondence : Expected.correspondence.{u,v} := by
  intro M E w a A C G P S t b p s ht hb hp hs
  refine ⟨⟨C.natCode,(C.treeAt ht).mpr ⟨G.root,G.pruned⟩,?_⟩,C.branchAt hs,C.cylAt,
    C.quasiAt G ht hp hs,C.strategyAt G ht hp hs,?_,?_,
    C.relativeAt ht (fun x => ¬ E x b) (fun x => x ∉ G.payoff)
      (fun x => not_congr (C.memPath hb x))⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (hb _).mp hx
    exact (C.branchAt ht _).mpr (G.legal hy)
  · constructor
    · rintro ⟨st,h⟩
      exact ⟨(C.strategyAt G ht hp hs).mp st, fun x hx =>
        (C.winsAt G hb hp _).mp (h _ ((C.branchAt hs _).mpr hx))⟩
    · rintro ⟨st,h⟩
      refine ⟨(C.strategyAt G ht hp hs).mpr st,?_⟩
      intro x hx
      obtain ⟨y,rfl⟩ := (C.infiniteGraphs _).mp hx.1
      exact (C.winsAt G hb hp _).mpr (h _ ((C.branchAt hs _).mp hx))
  · exact (C.relativeAt ht (fun x => E x b) (fun x => x ∈ G.payoff) (C.memPath hb)).trans
      ⟨fun h x hx => h x (G.legal hx) hx, fun h x _ hx => h x hx⟩

open private extSet graphExt unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy voidEq nextEq closeNext valSub restrOn restrOfSub cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open Core.Omega
namespace Meaning
variable [Nonempty M] {E : M → M → Prop} {w a t p s q r : M}

theorem domEq {f n m : M} (H : modelsZF E) (h : graphOn E f n) (k : graphOn E f m) : n = m :=
  extSet H fun x => (h.1.1 x).trans (k.1.1 x).symm

theorem treeCode.atLength (H : modelsZF E) (ht : treeCode E w a t)
    {l n : M} (hl : E l t) (g : graphOn E l n) :
    word E w a n l ∧ (∀ i, E i n → ∃ u, E u t ∧ isRestriction E l i u) ∧
      ∃ u, E u t ∧ child E w n l u := by
  obtain ⟨m,h,k⟩ := ht.2 l hl
  rw [← domEq H h.2.1 g]
  exact ⟨h,k⟩

theorem meetStep (H : modelsZF E) (hs : strategy E w a t p s)
    (hr : strategy E w a t q r) (ho : opposite E w p q)
    {l n : M} (ls : E l s) (lr : E l r) (g : graphOn E l n) :
    ∃! u, E u s ∧ E u r ∧ child E w n l u := by
  obtain ⟨hn,_,u,hu,hc⟩ := hs.1.2.1.atLength H ls g
  obtain ⟨_,_,v,hv,hd⟩ := hr.1.2.1.atLength H lr g
  by_cases h : E n p
  · exact ⟨u,⟨hu,hr.1.2.2.2 l n ⟨lr,hn,(ho n hn.1).mp h⟩ u ⟨hs.1.2.2.1 u hu,hc⟩,hc⟩,
      fun y k => hs.2 l n ⟨ls,hn,h⟩ y u ⟨k.1,hu,k.2.2,hc⟩⟩
  · have k : E n q := Classical.byContradiction (fun e => h ((ho n hn.1).mpr e))
    exact ⟨v,⟨hs.1.2.2.2 l n ⟨ls,hn,h⟩ v ⟨hr.1.2.2.1 v hv,hd⟩,hv,hd⟩,
      fun y b => hr.2 l n ⟨lr,hn,k⟩ y v ⟨b.2.1,hv,b.2.2,hd⟩⟩

def joint (E : M → M → Prop) (s r n u : M) := E u s ∧ E u r ∧ graphOn E u n

private def levelF {β : Type} (s r n : β) : Form β :=
  let J := fun (x y i u : Option β) =>
    Core.mem u x ⊓ (Core.mem u y ⊓ Core.functionGraph u i)
  Core.exist (J (some s) (some r) (some n) none ⊓ Core.univ
    ((Core.mem none (some (some s)) ⊓ (Core.mem none (some (some r)) ⊓
      Core.functionGraph none (some (some n)))).imp (Core.eq none (some none))))

theorem uniqueLevel (H : modelsZF E) (hw : leastInductive E w)
    (hs : strategy E w a t p s) (hr : strategy E w a t q r) (ho : opposite E w p q) :
    ∀ i, E i w → ∃! u, joint E s r i u := by
  let v : Fin 2 → M := ![s,r]
  refine indBy H hw (fun i => ∃! u, joint E s r i u) (levelF (some 0) (some 1) none) v ?_ ?_ ?_
  · intro x
    simp only [levelF, satEx, satAll, satAnd, satImp, satEq, satMem, satGraph,
      Option.elim, v, joint, ExistsUnique]
    rfl
  · intro z hz
    obtain ⟨x,hx,ex⟩ := hs.1.2.1.1
    obtain ⟨y,hy,ey⟩ := hr.1.2.1.1
    rw [voidEq H ex hz] at hx
    rw [voidEq H ey hz] at hy
    have g : graphOn E z z :=
      ⟨⟨fun i => iff_of_false (hz i) (by rintro ⟨_,u,h,_⟩; exact hz u h),
        fun i hi => (hz i hi).elim⟩,fun i hi => (hz i hi).elim⟩
    refine ⟨z,⟨hx,hy,g⟩,?_⟩
    intro u hu
    exact voidEq H (fun b hb => by obtain ⟨i,hi,_⟩ := hu.2.2.2 b hb; exact hz i hi) hz
  · intro i j hi hn ih
    obtain ⟨l,⟨ls,lr,lg⟩,uniq⟩ := ih
    obtain ⟨u,⟨us,ur,k,hk,hik,ug,cutu⟩,one⟩ := meetStep H hs hr ho ls lr lg
    rw [nextEq H hik hn] at ug
    refine ⟨u,⟨us,ur,ug⟩,?_⟩
    rintro v ⟨vs,vr,vg⟩
    have ij := (hn i).mpr (.inr rfl)
    obtain ⟨m,ms,mc⟩ := (hs.1.2.1.atLength H vs vg).2.1 i ij
    obtain ⟨o,orr,oc⟩ := (hr.1.2.1.atLength H vr vg).2.1 i ij
    rw [(existsRestriction E H v i).unique oc mc] at orr
    have mg := restrOn H vg (fun x hx => (hn x).mpr (.inl hx)) mc
    rw [uniq m ⟨ms,orr,mg⟩] at mc
    exact one v ⟨vs,vr,j,closeNext H hw.1 hi hn,hn,vg,mc⟩

theorem jointBelow (H : modelsZF E) (hw : leastInductive E w)
    (hs : strategy E w a t p s) (hr : strategy E w a t q r) (ho : opposite E w p q)
    {i j x y : M} (hi : E i w) (ij : E i j) (hx : joint E s r i x) (hy : joint E s r j y) :
    incl E x y := by
  obtain ⟨u,us,uc⟩ := (hs.1.2.1.atLength H hy.1 hy.2.2).2.1 i ij
  obtain ⟨v,vr,vc⟩ := (hr.1.2.1.atLength H hy.2.1 hy.2.2).2.1 i ij
  rw [(existsRestriction E H y i).unique vc uc] at vr
  have hj := (hs.1.2.1.atLength H hy.1 hy.2.2).1.1
  have g := restrOn H hy.2.2 (((omegaOrder E H w hw).2 j hj).1 i ij) uc
  rw [(uniqueLevel H hw hs hr ho i hi).unique hx ⟨us,vr,g⟩]
  exact fun z hz => ((uc z).mp hz).1

theorem playIn (H : modelsZF E) (hw : leastInductive E w) : playLaw E w := by
  rintro a t p s q r ⟨_,hs,hr,ho⟩
  have lev := uniqueLevel H hw hs hr ho
  have ord := omegaOrder E H w hw
  obtain ⟨d,hd⟩ := cut H s (fun u => E u r) (Core.mem none (some 0))
    (fun _ : Fin 1 => r) (fun _ => Iff.rfl)
  obtain ⟨f,hf⟩ := unionSet H d
  have sub {n l} (hl : joint E s r n l) : incl E l f :=
    fun z hz => (hf z).mpr ⟨l,(hd l).mpr ⟨hl.1,hl.2.1⟩,hz⟩
  have entry {z} (hz : E z f) : ∃ n l, E n w ∧ joint E s r n l ∧ E z l := by
    obtain ⟨l,hl,h⟩ := (hf z).mp hz
    obtain ⟨ls,lr⟩ := (hd l).mp hl
    obtain ⟨n,hn,_⟩ := hs.1.2.1.2 l ls
    exact ⟨n,l,hn.1,⟨ls,lr,hn.2.1⟩,h⟩
  have value {i y} (h : graphValue E f i y) :
      ∃ n l, E n w ∧ joint E s r n l ∧ E i n ∧ graphValue E l i y := by
    obtain ⟨z,hz,hp⟩ := h
    obtain ⟨n,l,hn,hl,h⟩ := entry hz
    have v : graphValue E l i y := ⟨z,h,hp⟩
    exact ⟨n,l,hn,hl,(hl.2.2.1.1 i).mpr ⟨y,v⟩,v⟩
  have single {i y z} (hy : graphValue E f i y) (hz : graphValue E f i z) : y = z := by
    obtain ⟨n,l,hn,hl,hin,vy⟩ := value hy
    obtain ⟨m,k,hm,hk,him,vz⟩ := value hz
    rcases (ord.2 m hm).2.2.2.1 n hn with lt | eq | gt
    · exact (hk.2.2.1.2 i him).unique (valSub (jointBelow H hw hs hr ho hn lt hl hk) vy) vz
    · subst m
      rw [(lev n hn).unique hk hl] at vz
      exact (hl.2.2.1.2 i hin).unique vy vz
    · exact (hl.2.2.1.2 i hin).unique vy (valSub (jointBelow H hw hs hr ho hm gt hk hl) vz)
  have total (i) (hi : E i w) : ∃ y, graphValue E f i y := by
    obtain ⟨j,hj,hn⟩ := hw.1.2 i hi
    obtain ⟨l,hl,_⟩ := lev j hj
    obtain ⟨y,hy,_⟩ := hl.2.2.1.2 i ((hn i).mpr (.inr rfl))
    exact ⟨y,valSub (sub hl) hy⟩
  have gf : graphOn E f w := by
    refine ⟨⟨fun i => ⟨total i,?_⟩,?_⟩,?_⟩
    · rintro ⟨y,hy⟩
      obtain ⟨n,_,hn,_,hi,_⟩ := value hy
      exact ord.1 n hn i hi
    · intro i hi
      obtain ⟨y,hy⟩ := total i hi
      exact ⟨y,hy,fun _ hz => single hz hy⟩
    · intro z hz
      obtain ⟨n,l,hn,hl,h⟩ := entry hz
      obtain ⟨i,hi,hp⟩ := hl.2.2.2 z h
      exact ⟨i,ord.1 n hn i hi,hp⟩
  have sf : seqOn E a w f := by
    refine ⟨gf,?_⟩
    intro i y hy
    obtain ⟨n,l,_,hl,_,h⟩ := value hy
    exact (hs.1.2.1.atLength H hl.1 hl.2.2).1.2.2 i y h
  have both (i) (hi : E i w) : ∃ l, E l s ∧ E l r ∧ isRestriction E f i l := by
    obtain ⟨l,hl,_⟩ := lev i hi
    exact ⟨l,hl.1,hl.2.1,restrOfSub H gf hl.2.2 (sub hl)⟩
  refine ⟨f,⟨⟨sf,?_⟩,⟨sf,?_⟩⟩,?_⟩
  · intro i hi
    obtain ⟨l,h,_,k⟩ := both i hi
    exact ⟨l,h,k⟩
  · intro i hi
    obtain ⟨l,_,h,k⟩ := both i hi
    exact ⟨l,h,k⟩
  · intro g hg
    have gg := hg.1.1.1
    have fg : incl E f g := by
      intro z hz
      obtain ⟨n,l,hn,hl,h⟩ := entry hz
      obtain ⟨u,us,uc⟩ := hg.1.2 n hn
      obtain ⟨v,vr,vc⟩ := hg.2.2 n hn
      rw [(existsRestriction E H g n).unique vc uc] at vr
      have gu := restrOn H gg (ord.1 n hn) uc
      rw [(lev n hn).unique hl ⟨us,vr,gu⟩] at h
      exact ((uc z).mp h).1
    apply graphExt H gf gg
    intro i y
    refine ⟨valSub fg,fun h => ?_⟩
    have hi := (gg.1.1 i).mpr ⟨y,h⟩
    obtain ⟨z,hz⟩ := total i hi
    rwa [(gg.1.2 i hi).unique h (valSub fg hz)]

end Meaning

theorem proveLaw (f : Form (Option Empty))
    (h : ∀ {M : Type} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ w, leastInductive E w → Core.satisfies E f (fun i => i.elim w default)) :
    SetProof.proves Core.ZF (closeLaw f) := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M _ E H
  apply (satAll _ _ _).mpr
  intro w
  apply (satImp _ _ _ _).mpr
  intro hw
  exact h E H w ((naturalsReal _ _ _).mp hw)

theorem play : Expected.play := by
  unfold Expected.play
  refine proveLaw _ ?_
  intro M _ E H w hw
  exact (playLawReal E (fun i : Option Empty => i.elim w default) none).mpr (Meaning.playIn H hw)

theorem exclusive : Expected.exclusive := by
  unfold Expected.exclusive
  refine proveLaw _ ?_
  intro M _ E H w hw
  apply (exclusiveLawReal E (fun i : Option Empty => i.elim w default) none).mpr
  rintro a t b p q ⟨hg,_,_,ho,⟨s,hs,hx⟩⟩ ⟨r,hr,hy⟩
  obtain ⟨x,⟨xs,xr⟩,_⟩ := Meaning.playIn H hw a t p s q r ⟨hg.2.1,hs,hr,ho⟩
  obtain ⟨z,hz,e⟩ := hw.1.1
  have same := (hx x xs).symm.trans (hy x xr)
  have no : ¬ E z p := by
    intro h
    obtain ⟨v,hv,hq⟩ := same.mp ⟨z,e,h⟩
    exact (ho z hz).mp h (voidEq H hv e ▸ hq)
  have hq : E z q := Classical.byContradiction fun h => no ((ho z hz).mpr h)
  obtain ⟨v,hv,hp⟩ := same.mpr ⟨z,e,hq⟩
  exact no (voidEq H hv e ▸ hp)

namespace Meaning
variable [Nonempty M] {E : M → M → Prop} {w p q : M}

theorem samePlayer (H : modelsZF E) (hw : leastInductive E w)
    (hp : alternates E w p) (hq : alternates E w q) {z} (hz : voidSet E z)
    (e : E z p ↔ E z q) : p = q := by
  have all := indBy H hw (fun i => E i p ↔ E i q)
    ((Core.mem none (some 0)).iff (Core.mem none (some 1))) (![p,q] : Fin 2 → M)
    (fun _ => satIff _ _ _ _)
    (fun i hi => voidEq H hz hi ▸ e)
    (by
      intro i j hi hn ih
      have hj := closeNext H hw.1 hi hn
      have a := hp.2 i j ⟨hi,hj,hn⟩
      have b := hq.2 i j ⟨hi,hj,hn⟩
      exact not_iff_not.mp (a.symm.trans (ih.trans b)))
  exact extSet H fun i => ⟨fun h => (all i (hp.1 i h)).mp h,fun h => (all i (hq.1 i h)).mpr h⟩

private def prevZero {β : Type} (f z : β) : Form β :=
  Core.exist (Core.functionGraph (some f) none ⊓ Core.exist
    (Core.successor none (some none) ⊓ Core.eval (some (some f)) none (some (some z))))

private def flipStep : Form (Option (Option (Fin 2))) :=
  let test := prevZero (some none) (some (some 0))
  (test.imp (Core.eq none (some (some 1)))) ⊓ (test.not.imp (Core.eq none (some (some 0))))

private theorem flipReal (z b f y : M) :
    instanceRel E flipStep ![z,b] f y ↔
      let test := ∃ n, graphOn E f n ∧ ∃ i, nextSet E i n ∧ graphValue E f i z
      (test → y = b) ∧ (¬ test → y = z) := by
  simp only [instanceRel,flipStep,prevZero,satAnd,satImp,satEx,satGraph,satVal,satSucc,
    satNot,satEq,Option.elim]
  rfl

theorem playersIn (H : modelsZF E) (hw : leastInductive E w) : playersLaw E w := by
  classical
  obtain ⟨z,hz,h0⟩ := hw.1.1
  obtain ⟨b,_,hb⟩ := hw.1.2 z hz
  have ne : b ≠ z := fun e => h0 z (e ▸ (hb z).mpr (.inr rfl))
  have total : ∀ i, E i w → ¬ voidSet E i → ∀ r, graphOn E r i →
      ∃! y, instanceRel E flipStep ![z,b] r y := by
    intro i _ _ r _
    simp only [ExistsUnique,flipReal]
    by_cases h : ∃ n, graphOn E r n ∧ ∃ i, nextSet E i n ∧ graphValue E r i z
    · exact ⟨b,⟨fun _ => rfl,fun k => (k h).elim⟩,fun _ k => k.1 h⟩
    · exact ⟨z,⟨fun k => (h k).elim,fun _ => rfl⟩,fun _ k => k.2 h⟩
  obtain ⟨f,hf,_⟩ := (omegaRecursion E H w hw flipStep ![z,b] z total).2.1
  obtain ⟨p,hp⟩ := cut H w (fun i => graphValue E f i z)
    (Core.eval (some 0) none (some 1)) (![f,z] : Fin 2 → M) (fun _ => satVal _ _ _ _ _)
  obtain ⟨q,hq⟩ := cut H w (fun i => ¬ E i p) (Core.mem none (some 0)).not
    (fun _ : Fin 1 => p) (fun _ => satNot _ _ _)
  have zp : E z p := by
    obtain ⟨y,hy,r,_,k⟩ := hf.2 z hz
    have ey : y = z := k.elim And.right (fun h => (h.1 h0).elim)
    exact (hp z).mpr ⟨hz,ey ▸ hy⟩
  have ap : alternates E w p := by
    refine ⟨fun i h => ((hp i).mp h).1,?_⟩
    rintro i j ⟨hi,hj,hn⟩
    obtain ⟨y,hy,r,hr,k⟩ := hf.2 j hj
    have nj : ¬ voidSet E j := fun h => h i ((hn i).mpr (.inr rfl))
    have rule := (flipReal z b r y).mp (k.elim (fun h => (nj h.1).elim) And.right)
    have gr := restrOn H hf.1 ((omegaOrder E H w hw).1 j hj) hr
    constructor
    · intro h h'
      have v := ((hp i).mp h).2
      obtain ⟨t,ht,kt⟩ := v
      have e := rule.1 ⟨j,gr,i,hn,t,(hr t).mpr ⟨ht,i,(hn i).mpr (.inr rfl),z,kt⟩,kt⟩
      exact ne (e.symm.trans ((hf.1.1.2 j hj).unique hy ((hp j).mp h').2))
    · intro h
      by_contra hnip
      apply h
      refine (hp j).mpr ⟨hj,?_⟩
      have e : y = z := by
        apply rule.2
        rintro ⟨m,gm,l,hl,v⟩
        rw [domEq H gm gr] at hl
        have il := (hn l).mp ((hl l).mpr (.inr rfl))
        have li := (hl i).mp ((hn i).mpr (.inr rfl))
        have eq : l = i := by
          rcases il with lt | e
          · rcases li with gt | e
            · have ord := (omegaOrder E H w hw).2 i hi
              exact (ord.2.1 (ord.1 l lt i gt)).elim
            · exact e.symm
          · exact e
        subst l
        exact hnip ((hp i).mpr ⟨hi,valSub (fun t ht => ((hr t).mp ht).1) v⟩)
      rwa [← e]
  have aq : alternates E w q := by
    refine ⟨fun i h => ((hq i).mp h).1,?_⟩
    rintro i j ⟨hi,hj,hn⟩
    rw [hq,hq,and_iff_right hi,and_iff_right hj]
    exact not_congr (ap.2 i j ⟨hi,hj,hn⟩)
  refine ⟨p,q,ap,aq,?_,⟨z,h0,zp⟩,?_⟩
  · intro i hi
    rw [hq,and_iff_right hi,not_not]
  · intro r ar
    by_cases h : E z r
    · exact .inl (samePlayer H hw ar ap h0 (iff_of_true h zp))
    · exact .inr (samePlayer H hw ar aq h0 (iff_of_false h (fun e => ((hq z).mp e).2 zp)))

end Meaning

theorem players : Expected.players := by
  unfold Expected.players
  refine proveLaw _ ?_
  intro M _ E H w hw
  exact (playersLawReal E (fun i : Option Empty => i.elim w default) none).mpr
    (Meaning.playersIn H hw)

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
namespace Meaning
variable [Nonempty M] {E : M → M → Prop} {w a b e t d h k : M}

theorem existsJoin (H : modelsZF E) (x y : M) : ∃ u, ∀ z, E z u ↔ E z x ∨ E z y := by
  obtain ⟨p,hp⟩ := two H x y
  obtain ⟨u,hu⟩ := unionSet H p
  refine ⟨u,fun z => (hu z).trans ?_⟩
  constructor
  · rintro ⟨v,hv,hz⟩
    rcases (hp v).mp hv with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  · rintro (hz|hz)
    · exact ⟨x,(hp x).mpr (.inl rfl),hz⟩
    · exact ⟨y,(hp y).mpr (.inr rfl),hz⟩

theorem existsAlphabet (H : modelsZF E) (a k : M) : ∃ b, blockAlphabet E a k b := by
  obtain ⟨p,hp,_⟩ := existsProduct E H a k
  obtain ⟨q,hq,_⟩ := existsProduct E H k p
  obtain ⟨c,hc⟩ := existsJoin H p q
  obtain ⟨b,hb⟩ := existsJoin H a c
  refine ⟨b,fun u => ?_⟩
  rw [hb,hc,hp,hq]
  apply or_congr_right
  constructor
  · rintro (⟨x,hx,y,hy,hu⟩|⟨z,hz,v,hv,hu⟩)
    · exact ⟨x,y,hx,hy,.inl hu⟩
    · obtain ⟨x,hx,y,hy,kv⟩ := (hp v).mp hv
      exact ⟨x,y,hx,hy,.inr ⟨z,v,hz,kv,hu⟩⟩
  · rintro ⟨x,y,hx,hy,hu|⟨z,v,hz,hv,hu⟩⟩
    · exact .inl ⟨x,hx,y,hy,hu⟩
    · exact .inr ⟨z,hz,v,(hp v).mpr ⟨x,hx,y,hy,hv⟩,hu⟩

theorem blockTreeExists (H : modelsZF E) (hw : leastInductive E w) (a b e : M) :
    ∃ h, blockTree E w a b e h := by
  obtain ⟨f,hf,_⟩ := (finiteSequences E H w hw b).1
  obtain ⟨h,hh⟩ := cut H f (blockNode E w a b e)
    (InternalPlays.blockNode (some 0) (some 1) (some 2) (some 3) none)
    (![w,a,b,e] : Fin 4 → M) (fun _ => blockNodeReal _ _ _ _ _ _ _)
  exact ⟨h,fun s => (hh s).trans ⟨And.right, fun u => ⟨(hf s).mpr u.1,u⟩⟩⟩

theorem blockPruned (H : modelsZF E) (hw : leastInductive E w) (ha : ¬ voidSet E a)
    (ab : blockAlphabet E a k b) (ht : blockTree E w a b e h) : treeCode E w b h := by
  classical
  obtain ⟨x,hx⟩ := not_forall_not.mp ha
  have xb := (ab x).mpr (.inl hx)
  constructor
  · obtain ⟨z,hz,h0⟩ := hw.1.1
    have g : graphOn E z z :=
      ⟨⟨fun i => iff_of_false (h0 i) (by rintro ⟨_,u,h,_⟩; exact h0 u h),
        fun i hi => (h0 i hi).elim⟩,fun i hi => (h0 i hi).elim⟩
    have no {i j} : ¬ graphValue E z i j := by rintro ⟨u,hu,_⟩; exact h0 u hu
    exact ⟨z,(ht z).mpr ⟨⟨z,hz,g,fun _ _ v => (no v).elim⟩,
      fun _ _ v => (no v.1).elim⟩,h0⟩
  · intro s hs
    obtain ⟨⟨n,hn,gs⟩,odd⟩ := (ht s).mp hs
    have facts := ((finiteSequences E H w hw b).2 n hn).2 s gs
    refine ⟨n,⟨hn,gs⟩,?_,?_⟩
    · intro i hi
      have ord := omegaOrder E H w hw
      have iw := ord.1 n hn i hi
      obtain ⟨r,⟨hr,gr⟩,_⟩ := facts.2.1 i ((ord.2 n hn).1 i hi) iw
      refine ⟨r,(ht r).mpr ⟨⟨i,iw,gr⟩,?_⟩,hr⟩
      rintro l y ⟨v,hne⟩
      exact odd l y ⟨valSub (fun z hz => ((hr z).mp hz).1) v,hne⟩
    · obtain ⟨j,hj,succ⟩ := hw.1.2 n hn
      obtain ⟨u,⟨app,gu⟩,_⟩ := facts.2.2 x xb j succ
      have sub : incl E s u := fun z hz => (app z).mpr (.inl hz)
      refine ⟨u,(ht u).mpr ⟨⟨j,hj,gu⟩,?_⟩,j,hj,succ,gu.1,restrOfSub H gu.1 gs.1 sub⟩
      rintro l y ⟨⟨z,hz,kz⟩,hne⟩
      rcases (app z).mp hz with v|v
      · exact odd l y ⟨⟨z,v,kz⟩,hne⟩
      · rwa [((pairEquality E H l y n x z z kz v).mp rfl).2]

theorem payoffExists (H : modelsZF E) (w a k b e t h : M) : ∃ d, blockPay E w a k b e t d h := by
  obtain ⟨f,hf,_⟩ := existsMaps E H w b
  obtain ⟨d,hd⟩ := cut H f (fun x => branch E w b h x ∧ blockSafe E w a k e t x)
    (InternalPlays.branch (some 0) (some 3) (some 6) none ⊓
      InternalPlays.blockSafe (some 0) (some 1) (some 2) (some 4) (some 5) none)
    (![w,a,k,b,e,t,h] : Fin 7 → M)
    (by
      intro x
      simp only [satAnd,branchReal,blockSafeReal,Option.elim]
      rfl)
  refine ⟨d,fun x => (hd x).trans ⟨And.right,fun u => ⟨(hf x).mpr ⟨u.1.1.1,?_⟩,u⟩⟩⟩
  intro z hz
  obtain ⟨i,hi,y,hy⟩ := u.1.1.1.2 z hz
  exact ⟨i,hi,y,u.1.1.2 i y ⟨z,hz,hy⟩,hy⟩

theorem closedBlock (H : modelsZF E) (hw : leastInductive E w)
    (hd : blockPay E w a k b e t d h) : closedRel E w b h d := by
  classical
  rintro x ⟨hx,hn⟩
  have bad : ¬ blockSafe E w a k e t x := fun ok => hn ((hd x).mpr ⟨hx,ok⟩)
  unfold blockSafe at bad
  push Not at bad
  obtain ⟨n,s,⟨nw,ne,rs⟩,fail⟩ := bad
  obtain ⟨u,hu,ru⟩ := hx.2 n nw
  rw [(existsRestriction E H x n).unique ru rs] at hu
  have g := restrOn H hx.1.1 ((omegaOrder E H w hw).1 n nw) rs
  have wordS : word E w b n s :=
    ⟨nw,g,fun i y v => hx.1.2 i y (valSub (fun z hz => ((rs z).mp hz).1) v)⟩
  refine ⟨s,hu,⟨n,wordS,rs⟩,?_⟩
  rintro y ⟨_,m,hm,ry⟩ hy
  rw [domEq H hm.2.1 g] at ry
  exact fail (((hd y).mp hy).2 n s ⟨nw,ne,ry⟩)

theorem groupIn (H : modelsZF E) (hw : leastInductive E w) : groupLaw E w := by
  intro a k t ha
  obtain ⟨e,_,he,_,_,first,_⟩ := playersIn H hw
  obtain ⟨b,ab⟩ := existsAlphabet H a k
  obtain ⟨h,ht⟩ := blockTreeExists H hw a b e
  obtain ⟨d,hd⟩ := payoffExists H w a k b e t h
  exact ⟨b,e,h,d,ab,he,first,ht,hd,⟨hw,blockPruned H hw ha ab ht,
    fun x hx => ((hd x).mp hx).1⟩,closedBlock H hw hd⟩
end Meaning

theorem group : Expected.group := by
  unfold Expected.group
  refine proveLaw _ ?_
  intro M _ E H w hw
  exact (groupLawReal E (fun i : Option Empty => i.elim w default) none).mpr
    (Meaning.groupIn H hw)

open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
namespace Meaning
variable [Nonempty M] {E : M → M → Prop} {w : M}

/-- In ZF the tagged strategies can be collected without choosing any moves. -/
theorem strategyCollection (H : modelsZF E) (hw : leastInductive E w) :
    ∃ t h, fullTree E w w t ∧ allStrategies E w t h := by
  obtain ⟨t,ht,_⟩ := (finiteSequences E H w hw w).1
  obtain ⟨u,hu⟩ := power H w
  obtain ⟨v,hv⟩ := power H t
  obtain ⟨d,hd,_⟩ := existsProduct E H u v
  let pred := fun z => ∃ p s, strategy E w w t p s ∧ kuratowski E p s z
  let form : Form (Option (Fin 2)) := Core.exist (Core.exist
    (InternalPlays.strategy (some (some (some 0))) (some (some (some 0)))
      (some (some (some 1))) (some none) none ⊓ Core.pair (some none) none (some (some none))))
  obtain ⟨h,hh⟩ := cut H d pred form ![w,t] (by
    intro z
    simp only [form,pred,satEx,satAnd,strategyReal,satPair,Option.elim]
    rfl)
  refine ⟨t,h,ht,fun z => (hh z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
  obtain ⟨p,s,hs,kz⟩ := k
  exact (hd z).mpr ⟨p,(hu p).mpr hs.1.1.1,s,(hv s).mpr hs.1.2.2.1,kz⟩

end Meaning

/-- It suffices to code arbitrary tagged subsets of finite integer histories. -/
theorem codingOfSubsetCodes
    (encode : ∀ {M : Type} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ w, leastInductive E w → ∀ t h, Meaning.fullTree E w w t →
      (∀ z, E z h → ∃ p s, incl E p w ∧ incl E s t ∧ kuratowski E p s z) →
      ∃ f, graphOn E f h ∧ Meaning.oneOne E f ∧
        ∀ z x, graphValue E f z x → Meaning.seqOn E w w x) : Expected.coding := by
  unfold Expected.coding
  refine proveLaw _ ?_
  intro M _ E H w hw
  apply (codingLawReal E (fun i : Option Empty => i.elim w default) none).mpr
  obtain ⟨t,h,ht,hh⟩ := Meaning.strategyCollection H hw
  have sub : ∀ z, E z h → ∃ p s, incl E p w ∧ incl E s t ∧ kuratowski E p s z := by
    intro z hz
    obtain ⟨p,s,hs,kz⟩ := (hh z).mp hz
    exact ⟨p,s,hs.1.1.1,hs.1.2.2.1,kz⟩
  obtain ⟨f,hf⟩ := encode E H w hw t h ht sub
  exact ⟨t,h,f,ht,hh,hf⟩

theorem dummyOfTransfer
    (transfer : ∀ {M : Type} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ w, leastInductive E w → Meaning.playersLaw E w → Meaning.dummyLaw E w) :
    Expected.dummy := by
  unfold Expected.dummy
  refine proveLaw _ ?_
  intro M _ E H w hw
  exact (dummyLawReal E (fun i : Option Empty => i.elim w default) none).mpr
    (transfer E H w hw (Meaning.playersIn H hw))

theorem errorOfTransfer
    (transfer : ∀ {M : Type} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ w, leastInductive E w → Meaning.playersLaw E w → Meaning.errorLaw E w) :
    Expected.error := by
  unfold Expected.error
  refine proveLaw _ ?_
  intro M _ E H w hw
  exact (errorLawReal E (fun i : Option Empty => i.elim w default) none).mpr
    (transfer E H w hw (Meaning.playersIn H hw))


namespace Meaning
variable [Nonempty M] {E : M → M → Prop} {w a b c d i j n m t h x y s r u v p q : M}

theorem graphOfFormula (H : modelsZF E) (n : M) (R : M → M → Prop)
    {k : ℕ} (f : Form (Option (Option (Fin k)))) (params : Fin k → M)
    (real : ∀ i y, instanceRel E f params i y ↔ R i y)
    (total : ∀ i, E i n → ∃! y, R i y) :
    ∃ g, graphOn E g n ∧ ∀ i y, graphValue E g i y ↔ E i n ∧ R i y := by
  have t : ∀ i, E i n → ∃! y, instanceRel E f params i y := by
    intro i hi
    simpa only [ExistsUnique,real] using (show ∃! y, R i y from total i hi)
  obtain ⟨g,⟨hg,k⟩,_⟩ := exactGraph E H f params n t
  exact ⟨g,hg,fun i y => (k i y).trans (and_congr_right' (real i y))⟩

theorem graphIncl (H : modelsZF E) (gx : graphOn E x n)
    (h : ∀ i j, graphValue E x i j → graphValue E y i j) : incl E x y := by
  intro z hz
  obtain ⟨i,_,j,k⟩ := gx.2 z hz
  obtain ⟨u,hu,ku⟩ := h i j ⟨z,hz,k⟩
  rwa [(pairExists E H i j).unique k ku]

theorem graphSame (H : modelsZF E) (gx : graphOn E x n) (gy : graphOn E y n)
    (h : ∀ i j, graphValue E x i j → graphValue E y i j) : x = y := by
  apply graphExt H gx gy
  intro i j
  refine ⟨h i j, fun k => ?_⟩
  have hi := (gy.1.1 i).mpr ⟨j,k⟩
  obtain ⟨l,hl,_⟩ := gx.1.2 i hi
  rwa [(gy.1.2 i hi).unique k (h i l hl)]

theorem graphVoid (g : graphOn E x n) : voidSet E x ↔ voidSet E n := by
  constructor
  · intro hx i hi
    obtain ⟨_,z,hz,_⟩ := (g.1.1 i).mp hi
    exact hx z hz
  · intro hn z hz
    obtain ⟨i,hi,_⟩ := g.2 z hz
    exact hn i hi

theorem emptyGraph (hz : voidSet E x) : graphOn E x x :=
  ⟨⟨fun i => iff_of_false (hz i) (by rintro ⟨_,u,h,_⟩; exact hz u h),
    fun i hi => (hz i hi).elim⟩,fun i hi => (hz i hi).elim⟩

theorem zeroRestr (hz : voidSet E x) (y : M) : isRestriction E y x x := by
  intro t
  exact iff_of_false (hz _) (by rintro ⟨_,i,hi,_⟩; exact hz i hi)

namespace Opening

structure Context (E : M → M → Prop) [Nonempty M] (w a d : M) : Prop where
  zf : modelsZF E
  nat : leastInductive E w
  move : E d a

variable (C : Context E w a d)
include C

theorem prevEq (hi : E i w) (hj : E j w) (si : nextSet E i m) (sj : nextSet E j m) :
    i = j := by
  rcases (si j).mp ((sj j).mpr (.inr rfl)) with ji | e
  · rcases (sj i).mp ((si i).mpr (.inr rfl)) with ij | e
    · have h := (omegaOrder E C.zf w C.nat).2 i hi
      exact (h.2.1 (h.1 j ji i ij)).elim
    · exact e
  · exact e.symm

theorem succLT (hi : E i w) (hn : E n w) (si : nextSet E i j) (sn : nextSet E n m) :
    E j m ↔ E i n := by
  obtain ⟨k,_,sk,hk⟩ := ((omegaOrder E C.zf w C.nat).2 i hi).2.2.2.2
  rw [nextEq C.zf sk si] at hk
  rw [sn,hk n hn,or_comm]

omit C in
def Bound (E : M → M → Prop) (w n m : M) :=
  (E n w ∧ nextSet E n m) ∨ (n = w ∧ m = w)

theorem index (bnd : Bound E w n m) (hi : E i n) : E i w := by
  rcases bnd with ⟨hn,_⟩|⟨rfl,rfl⟩
  · exact (omegaOrder E C.zf w C.nat).1 n hn i hi
  · exact hi

theorem succIndex (bnd : Bound E w n m) (hi : E i n) (si : nextSet E i j) : E j m := by
  rcases bnd with ⟨hn,sn⟩|⟨rfl,rfl⟩
  · exact (succLT C ((omegaOrder E C.zf w C.nat).1 n hn i hi) hn si sn).mpr hi
  · exact closeNext C.zf C.nat.1 hi si

theorem casesIndex (bnd : Bound E w n m) (hj : E j m) :
    voidSet E j ∨ ∃ i, E i n ∧ nextSet E i j := by
  have ord := omegaOrder E C.zf w C.nat
  rcases bnd with ⟨hn,sn⟩|⟨rfl,rfl⟩
  · rcases (ord.2 j (ord.1 m (closeNext C.zf C.nat.1 hn sn) j hj)).2.2.1 with z|⟨i,hi,si⟩
    · exact .inl z
    · exact .inr ⟨i,(succLT C hi hn si sn).mp hj,si⟩
  · exact (ord.2 j hj).2.2.1

theorem zeroIndex (bnd : Bound E w n m) {z : M} (hz : voidSet E z) : E z m := by
  obtain ⟨l,hl,h0⟩ := C.nat.1.1
  rw [voidEq C.zf h0 hz] at hl
  rcases bnd with ⟨hn,sn⟩|⟨rfl,rfl⟩
  · rcases ((omegaOrder E C.zf w C.nat).2 n hn).2.2.2.1 z hl with lt|eq|gt
    · exact (sn _).mpr (.inl lt)
    · exact (sn _).mpr (.inr eq)
    · exact (hz _ gt).elim
  · exact hl

theorem push (bnd : Bound E w n m) (gx : seqOn E a n x) :
    ∃ y, seqOn E a m y ∧ shift E w d x y := by
  let R := fun j l => (voidSet E j ∧ l = d) ∨
    ∃ i, E i n ∧ nextSet E i j ∧ graphValue E x i l
  let f : Form (Option (Option (Fin 3))) :=
    (Core.empty (some none) ⊓ Core.eq none (some (some 0))) ⊔
    Core.exist (Core.mem none (some (some (some 1))) ⊓
      (Core.successor none (some (some none)) ⊓
        Core.eval (some (some (some 2))) none (some none)))
  have real : ∀ i y, instanceRel E f ![d,n,x] i y ↔ R i y := by
    intro i y
    simp only [instanceRel,f,R,satOr,satAnd,satEmpty,satEq,satEx,satMem,satSucc,satVal,Option.elim]
    rfl
  have total : ∀ j, E j m → ∃! l, R j l := by
    intro j hj
    rcases casesIndex C bnd hj with hz|⟨i,hi,si⟩
    · refine ⟨d,.inl ⟨hz,rfl⟩,?_⟩
      rintro l (h|⟨k,_,sk,_⟩)
      · exact h.2
      · exact (hz _ ((sk k).mpr (.inr rfl))).elim
    · obtain ⟨l,hl,uniq⟩ := gx.1.1.2 i hi
      refine ⟨l,.inr ⟨i,hi,si,hl⟩,?_⟩
      rintro u (⟨hz,_⟩|⟨k,hk,sk,hu⟩)
      · exact (hz _ ((si i).mpr (.inr rfl))).elim
      · rw [prevEq C (index C bnd hk) (index C bnd hi) sk si] at hu
        exact uniq _ hu
  obtain ⟨y,gy,hy⟩ := graphOfFormula C.zf m R f _ real total
  obtain ⟨z,_,hz⟩ := C.nat.1.1
  refine ⟨y,⟨gy,?_⟩,⟨z,hz,(hy _ _).mpr ⟨zeroIndex C bnd hz,.inl ⟨hz,rfl⟩⟩⟩,?_⟩
  · intro i l v
    rcases ((hy i l).mp v).2 with ⟨_,rfl⟩|⟨j,_,_,k⟩
    · exact C.move
    · exact gx.2 j l k
  · intro i l v
    have hi := (gx.1.1.1 i).mpr ⟨l,v⟩
    obtain ⟨j,hj,si⟩ := C.nat.1.2 i (index C bnd hi)
    exact ⟨j,hj,si,(hy _ _).mpr ⟨succIndex C bnd hi si,.inr ⟨i,hi,si,v⟩⟩⟩

theorem pushIncl (bnd : Bound E w n m) (gx : graphOn E x n) (gy : graphOn E y m)
    (hxy : shift E w d x y) (huv : shift E w d u v) (sub : incl E x u) : incl E y v := by
  apply graphIncl C.zf gy
  intro j l hl
  have hj := (gy.1.1 j).mpr ⟨l,hl⟩
  rcases casesIndex C bnd hj with z | ⟨i,hi,si⟩
  · obtain ⟨k,hk,vk⟩ := hxy.1
    obtain ⟨b,hb,vb⟩ := huv.1
    rw [voidEq C.zf hk z] at vk
    rwa [(gy.1.2 j hj).unique hl vk,← voidEq C.zf hb z]
  · obtain ⟨b,hb,_⟩ := gx.1.2 i hi
    obtain ⟨k,_,sk,vk⟩ := hxy.2 i b hb
    obtain ⟨r,_,sr,vr⟩ := huv.2 i b (valSub sub hb)
    rw [nextEq C.zf sk si] at vk
    rwa [(gy.1.2 j hj).unique hl vk,← nextEq C.zf sr si]

theorem pullIncl (gx : graphOn E x n) (gu : graphOn E u m) (gv : graphOn E v j)
    (hxy : shift E w d x y) (huv : shift E w d u v)
    (le : incl E n m) (sub : incl E y v) : incl E x u := by
  apply graphIncl C.zf gx
  intro i l hl
  obtain ⟨b,hb,_⟩ := gu.1.2 i (le i ((gx.1.1 i).mpr ⟨l,hl⟩))
  obtain ⟨k,_,sk,vk⟩ := hxy.2 i l hl
  obtain ⟨r,_,sr,vr⟩ := huv.2 i b hb
  rw [nextEq C.zf sr sk] at vr
  rwa [(gv.1.2 k ((gv.1.1 k).mpr ⟨b,vr⟩)).unique (valSub sub vk) vr]

theorem pull (gy : seqOn E a w y) (start : ∃ z, voidSet E z ∧ graphValue E y z d) :
    ∃ x, seqOn E a w x ∧ shift E w d x y := by
  let R := fun i l => ∃ j, E j w ∧ nextSet E i j ∧ graphValue E y j l
  let f : Form (Option (Option (Fin 2))) := Core.exist
    (Core.mem none (some (some (some 0))) ⊓ (Core.successor (some (some none)) none ⊓
      Core.eval (some (some (some 1))) none (some none)))
  have real : ∀ i l, instanceRel E f ![w,y] i l ↔ R i l := by
    intro i l
    simp only [instanceRel,f,R,satAnd,satEx,satMem,satSucc,satVal,Option.elim]
    rfl
  have total : ∀ i, E i w → ∃! l, R i l := by
    intro i hi
    obtain ⟨j,hj,sj⟩ := C.nat.1.2 i hi
    obtain ⟨l,hl,uniq⟩ := gy.1.1.2 j hj
    refine ⟨l,⟨j,hj,sj,hl⟩,?_⟩
    rintro b ⟨k,_,sk,hb⟩
    rw [nextEq C.zf sk sj] at hb
    exact uniq b hb
  obtain ⟨x,gx,hx⟩ := graphOfFormula C.zf w R f _ real total
  refine ⟨x,⟨gx,?_⟩,start,fun i l h => ((hx i l).mp h).2⟩
  intro i l h
  obtain ⟨j,_,_,v⟩ := ((hx i l).mp h).2
  exact gy.2 _ _ v

theorem front (hx : word E w a n x) : ∃ y, prepend E w a d x y := by
  obtain ⟨m,hm,sn⟩ := C.nat.1.2 n hx.1
  obtain ⟨y,gy,h⟩ := push C (.inl ⟨hx.1,sn⟩) hx.2
  exact ⟨y,n,m,hx,⟨hm,gy⟩,sn,h⟩

theorem nonempty (l : prepend E w a d x y) : ¬ voidSet E y := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,h,_⟩,_⟩ := l
  exact fun e => e _ h

theorem preUnique (l : prepend E w a d x y) (k : prepend E w a d x v) : y = v := by
  obtain ⟨n,m,gx,gy,sn,hl⟩ := l
  obtain ⟨i,j,gi,gj,si,hk⟩ := k
  have e := domEq C.zf gi.2.1 gx.2.1
  subst i
  have e' := nextEq C.zf si sn
  subst j
  exact graphSame C.zf gy.2.1 gj.2.1 fun _ _ =>
    valSub (pushIncl C (.inl ⟨gx.1,sn⟩) gx.2.1 gy.2.1 hl hk (fun _ h => h))

theorem preInj (l : prepend E w a d x y) (k : prepend E w a d u y) : x = u := by
  obtain ⟨n,m,gx,gy,sn,hl⟩ := l
  obtain ⟨i,j,gi,gj,si,hk⟩ := k
  have e := domEq C.zf gj.2.1 gy.2.1
  subst j
  have e' := prevEq C gi.1 gx.1 si sn
  subst i
  exact graphSame C.zf gx.2.1 gi.2.1 fun _ _ =>
    valSub (pullIncl C gx.2.1 gi.2.1 gy.2.1 hl hk (fun _ h => h) (fun _ h => h))

theorem preChild (gx : word E w a n x) (gy : word E w a m y)
    (l : prepend E w a d x y) (k : prepend E w a d u v) :
    child E w n x u ↔ child E w m y v := by
  obtain ⟨o,b,go,gb,sn,hl⟩ := l
  obtain ⟨i,j,gi,gj,si,hk⟩ := k
  have e := domEq C.zf go.2.1 gx.2.1
  have f := domEq C.zf gb.2.1 gy.2.1
  subst o b
  constructor
  · rintro ⟨r,_,sr,gr,hr⟩
    have e := domEq C.zf gr gi.2.1
    subst r
    have e := nextEq C.zf sr sn
    subst i
    exact ⟨j,gj.1,si,gj.2.1,restrOfSub C.zf gj.2.1 gy.2.1
      (pushIncl C (.inl ⟨gx.1,sn⟩) gx.2.1 gy.2.1 hl hk (fun z hz => ((hr z).mp hz).1))⟩
  · rintro ⟨r,_,sr,gr,hr⟩
    have e := domEq C.zf gr gj.2.1
    subst r
    have e := prevEq C gi.1 gy.1 si sr
    subst i
    exact ⟨m,gy.1,sn,gi.2.1,restrOfSub C.zf gi.2.1 gx.2.1
      (pullIncl C gx.2.1 gi.2.1 gj.2.1 hl hk (fun z hz => (sn z).mpr (.inl hz))
        (fun z hz => ((hr z).mp hz).1))⟩

theorem belongs (D : dummyTree E w a t d h) (l : prepend E w a d x y) :
    E y h ↔ E x t := by
  constructor
  · intro hy
    rcases (D y).mp hy with z|⟨v,hv,k⟩
    · exact (nonempty C l z).elim
    · rwa [preInj C l k]
  · exact fun hx => (D _).mpr (.inr ⟨x,hx,l⟩)

theorem prefixes (gx : seqOn E a n x) (gy : seqOn E a m y)
    (hl : shift E w d x y) (hi : E i w) (hin : incl E i n) (sj : nextSet E i j)
    (cutx : isRestriction E x i u) (cuty : isRestriction E y j v) : prepend E w a d u v := by
  have gu := restrOn C.zf gx.1 hin cutx
  have wu : word E w a i u :=
    ⟨hi,gu,fun _ _ v => gx.2 _ _ (valSub (fun z hz => ((cutx z).mp hz).1) v)⟩
  obtain ⟨v,gv,k⟩ := push C (.inl ⟨hi,sj⟩) wu.2
  have e := restrOfSub C.zf gy.1 gv.1
    (pushIncl C (.inl ⟨hi,sj⟩) gu gv.1 k hl (fun z hz => ((cutx z).mp hz).1))
  rw [(existsRestriction E C.zf y j).unique cuty e]
  exact ⟨i,j,wu,⟨closeNext C.zf C.nat.1 hi sj,gv⟩,sj,k⟩

theorem rootChild (D : dummyTree E w a t d h) (hz : voidSet E x)
    (hv : E v h) (hc : child E w x x v) : prepend E w a d x v := by
  obtain ⟨j,_,sj,gj,_⟩ := hc
  rcases (D _).mp hv with z|⟨l,_,hl⟩
  · exact ((graphVoid gj).mp z x ((sj x).mpr (.inr rfl))).elim
  · obtain ⟨i,k,gi,gk,si,_⟩ := id hl
    have e := domEq C.zf gk.2.1 gj
    subst k
    have hx := (omegaOrder E C.zf w C.nat).1 j (by
      obtain ⟨z,hz',hv'⟩ := C.nat.1.1
      rw [voidEq C.zf hv' hz] at hz'
      exact closeNext C.zf C.nat.1 hz' sj) x ((sj x).mpr (.inr rfl))
    have e := prevEq C gi.1 hx si sj
    subst i
    rwa [← voidEq C.zf ((graphVoid gi.2.1).mpr hz) hz]

theorem rootWord {z : M} (hz : voidSet E z) : word E w a z z := by
  obtain ⟨l,hl,h0⟩ := C.nat.1.1
  rw [voidEq C.zf h0 hz] at hl
  exact ⟨hl,emptyGraph hz,by rintro _ _ ⟨u,hu,_⟩; exact (hz _ hu).elim⟩

theorem rootStep {z : M} (hz : voidSet E z) (l : prepend E w a d z y) : child E w z z y := by
  obtain ⟨n,m,gn,gm,sn,_⟩ := l
  rw [domEq C.zf gn.2.1 (emptyGraph hz)] at sn
  exact ⟨m,gm.1,sn,gm.2.1,zeroRestr hz _⟩

theorem treeUp (D : dummyTree E w a t d h) (T : treeCode E w a t) : treeCode E w a h := by
  obtain ⟨z,hz,h0⟩ := T.1
  have root : E z h := (D _).mpr (.inl h0)
  refine ⟨⟨z,root,h0⟩,?_⟩
  intro y hy
  rcases (D y).mp hy with ze|⟨x,hx,L⟩
  · rw [voidEq C.zf ze h0]
    obtain ⟨v,hv⟩ := front C (rootWord C h0)
    exact ⟨z,rootWord C h0,fun i hi => (h0 i hi).elim,v,(belongs C D hv).mpr hz,rootStep C h0 hv⟩
  · obtain ⟨n,m,gn,gm,sn,k⟩ := id L
    obtain ⟨_,pre,u,hu,cu⟩ := T.atLength C.zf hx gn.2.1
    refine ⟨m,gm,?_,?_⟩
    · intro j hj
      rcases casesIndex C (.inl ⟨gn.1,sn⟩) hj with zero|⟨i,hi,si⟩
      · rw [voidEq C.zf zero h0]
        exact ⟨z,root,zeroRestr h0 y⟩
      · obtain ⟨r,hr,cr⟩ := pre i hi
        obtain ⟨v,cv,_⟩ := existsRestriction E C.zf y j
        have ord := omegaOrder E C.zf w C.nat
        have p := prefixes C gn.2 gm.2 k (ord.1 n gn.1 i hi)
          ((ord.2 n gn.1).1 i hi) si cr cv
        exact ⟨v,(belongs C D p).mpr hr,cv⟩
    · obtain ⟨i,wi,_⟩ := T.2 u hu
      obtain ⟨v,p⟩ := front C wi
      exact ⟨v,(belongs C D p).mpr hu,(preChild C gn gm L p).mp cu⟩

omit C in
theorem childPopulated (hc : child E w n x y) : ¬ voidSet E y := by
  obtain ⟨m,_,sn,gy,_⟩ := hc
  exact fun z => (graphVoid gy).mp z n ((sn n).mpr (.inr rfl))

theorem liftChild (D : dummyTree E w a t d h) (hv : E v h)
    (hc : child E w n y v) : ∃ u, E u t ∧ prepend E w a d u v :=
  ((D _).mp hv).resolve_left (childPopulated hc)

theorem treeDown (D : dummyTree E w a t d h) (T : treeCode E w a h)
    (nodes : ∀ x, E x t → node E w a x) : treeCode E w a t := by
  have ord := omegaOrder E C.zf w C.nat
  constructor
  · obtain ⟨z,hz,h0⟩ := T.1
    obtain ⟨_,_,v,hv,hc⟩ := T.atLength C.zf hz (emptyGraph h0)
    exact ⟨z,(belongs C D (rootChild C D h0 hv hc)).mp hv,h0⟩
  · intro x hx
    obtain ⟨n,gn⟩ := nodes x hx
    obtain ⟨y,L⟩ := front C gn
    obtain ⟨i,m,gi,gm,sn,k⟩ := id L
    have eq := domEq C.zf gi.2.1 gn.2.1
    subst i
    obtain ⟨_,pre,v,hv,cv⟩ := T.atLength C.zf ((belongs C D L).mpr hx) gm.2.1
    refine ⟨n,gn,?_,?_⟩
    · intro i hi
      have iw := ord.1 n gn.1 i hi
      obtain ⟨j,_,si⟩ := C.nat.1.2 i iw
      obtain ⟨r,hr,cr⟩ := pre j ((succLT C iw gn.1 si sn).mpr hi)
      obtain ⟨u,cu,_⟩ := existsRestriction E C.zf x i
      have p := prefixes C gn.2 gm.2 k iw ((ord.2 n gn.1).1 i hi) si cu cr
      exact ⟨u,(belongs C D p).mp hr,cu⟩
    · obtain ⟨u,hu,l⟩ := liftChild C D hv cv
      exact ⟨u,hu,(preChild C gn gm L l).mpr cv⟩

theorem branchIff (D : dummyTree E w a t d h) (gx : seqOn E a w x) (gy : seqOn E a w y)
    (hl : shift E w d x y) : branch E w a t x ↔ branch E w a h y := by
  have ord := omegaOrder E C.zf w C.nat
  constructor
  · intro hx
    refine ⟨gy,?_⟩
    intro j hj
    rcases (ord.2 j hj).2.2.1 with z|⟨i,hi,si⟩
    · exact ⟨j,(D j).mpr (.inl z),zeroRestr z _⟩
    obtain ⟨u,hu,cu⟩ := hx.2 i hi
    obtain ⟨v,cv,_⟩ := existsRestriction E C.zf y j
    exact ⟨v,(belongs C D (prefixes C gx gy hl hi (ord.1 i hi) si cu cv)).mpr hu,cv⟩
  · intro hy
    refine ⟨gx,?_⟩
    intro i hi
    obtain ⟨j,hj,si⟩ := C.nat.1.2 i hi
    obtain ⟨v,hv,cv⟩ := hy.2 j hj
    obtain ⟨u,cu,_⟩ := existsRestriction E C.zf x i
    exact ⟨u,(belongs C D (prefixes C gx gy hl hi (ord.1 i hi) si cu cv)).mp hv,cu⟩

theorem decodeBranch (D : dummyTree E w a t d h) (hy : branch E w a h y) :
    ∃ x, branch E w a t x ∧ shift E w d x y := by
  obtain ⟨z,hz,h0⟩ := C.nat.1.1
  obtain ⟨j,hj,sj⟩ := C.nat.1.2 z hz
  obtain ⟨v,hv,cv⟩ := hy.2 j hj
  have g := restrOn C.zf hy.1.1 ((omegaOrder E C.zf w C.nat).1 j hj) cv
  obtain ⟨_,_,_,_,_,⟨l,hl,vl⟩,_⟩ := rootChild C D h0 hv ⟨j,hj,sj,g,zeroRestr h0 _⟩
  obtain ⟨x,gx,k⟩ := pull C hy.1 ⟨l,hl,valSub (fun r hr => ((cv r).mp hr).1) vl⟩
  exact ⟨x,(branchIff C D gx hy.1 k).mpr hy,k⟩

omit C in
theorem role (ap : alternates E w p) (op : opposite E w p q)
    (hn : E n w) (hm : E m w) (sn : nextSet E n m) : E n p ↔ E m q := by
  exact (ap.2 n m ⟨hn,hm,sn⟩).trans
    ((not_congr (op m hm)).trans not_not)

theorem strategyUp (D : dummyTree E w a t d h) (F : dummyTree E w a s d r)
    (ap : alternates E w p) (aq : alternates E w q) (op : opposite E w p q)
    (S : strategy E w a t p s) : strategy E w a h q r := by
  have sub : incl E r h := by
    intro y hy
    rcases (F y).mp hy with z|⟨x,hx,l⟩
    · exact (D _).mpr (.inl z)
    · exact (belongs C D l).mpr (S.1.2.2.1 x hx)
  refine ⟨⟨aq,treeUp C F S.1.2.1,sub,?_⟩,?_⟩
  · rintro y m ⟨hy,gy,off⟩ v ⟨hv,cv⟩
    rcases (F y).mp hy with z|⟨x,hx,l⟩
    · obtain ⟨u,hu,zu⟩ := S.1.2.1.1
      rw [domEq C.zf gy.2.1 (emptyGraph z)] at cv
      rw [voidEq C.zf zu z] at hu
      exact (belongs C F (rootChild C D z hv cv)).mpr hu
    · obtain ⟨n,j,gn,gj,sn,_⟩ := id l
      rw [domEq C.zf gj.2.1 gy.2.1] at sn
      obtain ⟨u,hu,k⟩ := liftChild C D hv cv
      exact (belongs C F k).mpr (S.1.2.2.2 x n
        ⟨hx,gn,mt (role ap op gn.1 gy.1 sn).mp off⟩ u ⟨hu,(preChild C gn gy l k).mpr cv⟩)
  · rintro y m ⟨hy,gy,on⟩ u v ⟨hu,hv,cu,cv⟩
    rcases (F y).mp hy with z|⟨x,hx,l⟩
    · rw [domEq C.zf gy.2.1 (emptyGraph z)] at cu cv
      exact preUnique C (rootChild C F z hu cu) (rootChild C F z hv cv)
    · obtain ⟨n,j,gn,gj,sn,_⟩ := id l
      rw [domEq C.zf gj.2.1 gy.2.1] at sn
      obtain ⟨a₁,h₁,k₁⟩ := liftChild C F hu cu
      obtain ⟨a₂,h₂,k₂⟩ := liftChild C F hv cv
      have eq := S.2 x n ⟨hx,gn,(role ap op gn.1 gy.1 sn).mpr on⟩ a₁ a₂
        ⟨h₁,h₂,(preChild C gn gy l k₁).mpr cu,(preChild C gn gy l k₂).mpr cv⟩
      rw [eq] at k₁
      exact preUnique C k₁ k₂

theorem strategyDown (D : dummyTree E w a t d h) (F : dummyTree E w a s d r)
    (ap : alternates E w p) (op : opposite E w p q)
    (T : treeCode E w a t) (sub : incl E s t)
    (S : strategy E w a h q r) : strategy E w a t p s := by
  have nodes (x) (hx : E x t) : node E w a x := by
    obtain ⟨n,hn,_⟩ := T.2 x hx
    exact ⟨n,hn⟩
  refine ⟨⟨ap,treeDown C F S.1.2.1 (fun x hx => nodes x (sub x hx)),sub,?_⟩,?_⟩
  · rintro x n ⟨hx,gx,off⟩ u ⟨hu,cu⟩
    obtain ⟨y,l⟩ := front C gx
    obtain ⟨i,m,gi,gm,sn,_⟩ := id l
    rw [domEq C.zf gi.2.1 gx.2.1] at sn
    obtain ⟨j,gj⟩ := nodes u hu
    obtain ⟨v,k⟩ := front C gj
    exact (belongs C F k).mp (S.1.2.2.2 y m
      ⟨(belongs C F l).mpr hx,gm,mt (role ap op gx.1 gm.1 sn).mpr off⟩ v
      ⟨(belongs C D k).mpr hu,(preChild C gx gm l k).mp cu⟩)
  · rintro x n ⟨hx,gx,on⟩ u v ⟨hu,hv,cu,cv⟩
    obtain ⟨y,l⟩ := front C gx
    obtain ⟨i,m,gi,gm,sn,_⟩ := id l
    rw [domEq C.zf gi.2.1 gx.2.1] at sn
    obtain ⟨_,gu⟩ := nodes u (sub _ hu)
    obtain ⟨_,gv⟩ := nodes v (sub _ hv)
    obtain ⟨a₁,k₁⟩ := front C gu
    obtain ⟨a₂,k₂⟩ := front C gv
    have eq := S.2 y m ⟨(belongs C F l).mpr hx,gm,(role ap op gx.1 gm.1 sn).mp on⟩ a₁ a₂
      ⟨(belongs C F k₁).mpr hu,(belongs C F k₂).mpr hv,
        (preChild C gx gm l k₁).mp cu,(preChild C gx gm l k₂).mp cv⟩
    rw [eq] at k₁
    exact preInj C k₁ k₂

theorem makeTree (t : M) : ∃ h, dummyTree E w a t d h := by
  obtain ⟨f,hf,_⟩ := (finiteSequences E C.zf w C.nat a).1
  let R := fun y => voidSet E y ∨ ∃ x, E x t ∧ prepend E w a d x y
  let rule : Form (Option (Fin 4)) :=
    Core.empty none ⊔ Core.exist (Core.mem none (some (some 0)) ⊓
      InternalPlays.prepend (some (some 1)) (some (some 2)) (some (some 3)) none (some none))
  obtain ⟨h,hh⟩ := cut C.zf f R rule ![t,w,a,d] (by
    intro y
    simp only [rule,R,satOr,satEmpty,satEx,satAnd,satMem,prependReal,Option.elim]
    rfl)
  refine ⟨h,fun y => (hh y).trans ⟨And.right,fun k => ⟨(hf _).mpr ?_,k⟩⟩⟩
  rcases k with z|⟨x,_,_,m,_,gm,_⟩
  · exact ⟨y,rootWord C z⟩
  · exact ⟨m,gm⟩

theorem makeSub (D : dummyTree E w a t d h) (inclR : incl E r h) (R : treeCode E w a r) :
    ∃ s, incl E s t ∧ dummyTree E w a s d r := by
  let P := fun x => ∃ y, E y r ∧ prepend E w a d x y
  let rule : Form (Option (Fin 4)) :=
    Core.exist (Core.mem none (some (some 0)) ⊓
      InternalPlays.prepend (some (some 1)) (some (some 2)) (some (some 3)) (some none) none)
  obtain ⟨s,hs⟩ := cut C.zf t P rule ![r,w,a,d] (by
    intro x
    simp only [rule,P,satEx,satAnd,satMem,prependReal,Option.elim]
    rfl)
  refine ⟨s,fun x hx => ((hs _).mp hx).1,?_⟩
  intro y
  constructor
  · intro hy
    rcases (D _).mp (inclR y hy) with z|⟨x,hx,l⟩
    · exact .inl z
    · exact .inr ⟨x,(hs _).mpr ⟨hx,y,hy,l⟩,l⟩
  · rintro (z|⟨x,hx,l⟩)
    · obtain ⟨u,hu,zu⟩ := R.1
      rwa [voidEq C.zf z zu]
    · obtain ⟨_,v,hv,k⟩ := (hs x).mp hx
      rwa [preUnique C l k]

theorem makePay (t b : M) : ∃ c, dualPay E w a t b d c := by
  obtain ⟨f,hf,_⟩ := existsMaps E C.zf w a
  let R := fun y => seqOn E a w y ∧ ∃ x, branch E w a t x ∧ ¬ E x b ∧ shift E w d x y
  let rule : Form (Option (Fin 5)) :=
    InternalPlays.seqOn (some 1) (some 0) none ⊓ Core.exist
      (InternalPlays.branch (some (some 0)) (some (some 1)) (some (some 2)) none ⊓
        ((Core.mem none (some (some 3))).not ⊓
        InternalPlays.shift (some (some 0)) (some (some 4)) none (some none)))
  obtain ⟨c,hc⟩ := cut C.zf f R rule ![w,a,t,b,d] (by
    intro y
    simp only [rule,R,satAnd,seqOnReal,satEx,branchReal,satNot,satMem,shiftReal,Option.elim]
    rfl)
  refine ⟨c,fun y => (hc y).trans ⟨And.right,fun k => ⟨(hf _).mpr ⟨k.1.1,?_⟩,k⟩⟩⟩
  intro z hz
  obtain ⟨i,hi,l,kl⟩ := k.1.1.2 z hz
  exact ⟨i,hi,l,k.1.2 i l ⟨z,hz,kl⟩,kl⟩

omit C in
theorem branchSub (sub : incl E s t) (hx : branch E w a s x) : branch E w a t x := by
  refine ⟨hx.1,?_⟩
  intro i hi
  obtain ⟨l,hl,k⟩ := hx.2 i hi
  exact ⟨l,sub l hl,k⟩

theorem winners (B : dualPay E w a t b d c) (op : opposite E w p q)
    (hx : branch E w a t x) (gy : seqOn E a w y) (l : shift E w d x y) :
    wins E b p x ↔ wins E c q y := by
  have pay : E y c ↔ ¬ E x b := by
    constructor
    · intro h
      obtain ⟨_,u,hu,hb,k⟩ := (B _).mp h
      have e := graphSame C.zf hx.1.1 hu.1.1 (fun _ _ =>
        valSub (pullIncl C hx.1.1 hu.1.1 gy.1 l k (fun _ h => h) (fun _ h => h)))
      rwa [e]
    · exact fun h => (B _).mpr ⟨gy,x,hx,h,l⟩
  obtain ⟨z,hz,h0⟩ := C.nat.1.1
  have start (r : M) : starts E r ↔ E z r := by
    constructor
    · rintro ⟨u,hu,k⟩
      rwa [voidEq C.zf h0 hu]
    · exact fun h => ⟨z,h0,h⟩
  unfold wins
  rw [pay,start,start,op z hz]
  tauto

theorem transferWin (T : treeCode E w a t) (D : dummyTree E w a t d h)
    (B : dualPay E w a t b d c) (ap : alternates E w p) (aq : alternates E w q)
    (op : opposite E w p q) : hasWin E w a t b p ↔ hasWin E w a h c q := by
  constructor
  · rintro ⟨s,S,W⟩
    obtain ⟨r,F⟩ := makeTree C s
    refine ⟨r,strategyUp C D F ap aq op S,?_⟩
    intro y hy
    obtain ⟨x,hx,l⟩ := decodeBranch C F hy
    exact (winners C B op (branchSub S.1.2.2.1 hx) hy.1 l).mp (W x hx)
  · rintro ⟨r,S,W⟩
    obtain ⟨s,sub,F⟩ := makeSub C D S.1.2.2.1 S.1.2.1
    refine ⟨s,strategyDown C D F ap op T sub S,?_⟩
    intro x hx
    obtain ⟨y,gy,l⟩ := push C (.inr ⟨rfl,rfl⟩) hx.1
    exact (winners C B op (branchSub sub hx) gy l).mpr (W y ((branchIff C F hx.1 gy l).mp hx))

omit C in
theorem swap (op : opposite E w p q) : opposite E w q p :=
  fun i hi => (not_not.symm.trans (not_congr (op i hi).symm))

omit C in
theorem other (players : playersLaw E w) (p : M) (ap : alternates E w p) :
    ∃ q, alternates E w q ∧ opposite E w p q := by
  obtain ⟨i,j,ai,aj,op,_,all⟩ := players
  rcases all p ap with rfl|rfl
  · exact ⟨j,aj,op⟩
  · exact ⟨i,ai,swap op⟩

theorem build (T : treeCode E w a t) (players : playersLaw E w) (b : M) :
    ∃ h c, dummyTree E w a t d h ∧ dualPay E w a t b d c ∧ game E w a h c ∧
      (∀ p q, alternates E w p ∧ alternates E w q ∧ opposite E w p q →
        (hasWin E w a t b p ↔ hasWin E w a h c q)) ∧
      (determined E w a t b ↔ determined E w a h c) := by
  obtain ⟨h,D⟩ := makeTree C t
  obtain ⟨c,B⟩ := makePay C t b
  refine ⟨h,c,D,B,⟨C.nat,treeUp C D T,?_⟩,
    fun _ _ k => transferWin C T D B k.1 k.2.1 k.2.2,?_⟩
  · intro y hy
    obtain ⟨gy,x,hx,_,l⟩ := (B y).mp hy
    exact (branchIff C D hx.1 gy l).mp hx
  · constructor
    · rintro ⟨p,s,S,W⟩
      obtain ⟨q,aq,op⟩ := other players p S.1.1
      exact ⟨q,(transferWin C T D B S.1.1 aq op).mp ⟨s,S,W⟩⟩
    · rintro ⟨q,s,S,W⟩
      obtain ⟨p,ap,op⟩ := other players q S.1.1
      exact ⟨p,(transferWin C T D B ap S.1.1 (swap op)).mpr ⟨s,S,W⟩⟩

end Opening
end Meaning


theorem dummy : Expected.dummy := by
  apply dummyOfTransfer
  rintro M _ E H w hw players a t b d ⟨G,hd⟩
  exact Meaning.Opening.build ⟨H,hw,hd⟩ G.2.1 players b


namespace Meaning.Codes

variable [Nonempty M] {E : M → M → Prop} {w t h f z o s p x r : M}

def bit (E : M → M → Prop) (z o f s i b : M) :=
  let hit := ∃ u, E u s ∧ graphValue E f u i
  (hit → b = o) ∧ (¬ hit → b = z)

def bitF {β : Type} (z o f s i b : β) : Form β :=
  let hit := Core.exist (Core.mem none (some s) ⊓ Core.eval (some f) none (some i))
  (hit.imp (Core.eq b o)) ⊓ (hit.not.imp (Core.eq b z))

theorem bitReal (E : M → M → Prop) (ρ : α → M) (z o f s i b : α) :
    Core.satisfies E (bitF z o f s i b) ρ ↔ bit E (ρ z) (ρ o) (ρ f) (ρ s) (ρ i) (ρ b) := by
  simp only [bitF,bit,satEx,satAnd,satImp,satEq,satVal,satMem,satNot,Option.elim]

def bits (E : M → M → Prop) (w z o f s x : M) :=
  seqOn E w w x ∧ ∀ i b, graphValue E x i b → bit E z o f s i b

def bitsF {β : Type} (w z o f s x : β) : Form β :=
  InternalPlays.seqOn w w x ⊓ Core.univ (Core.univ
    ((Core.eval (some (some x)) (some none) none).imp
      (bitF (some (some z)) (some (some o)) (some (some f)) (some (some s)) (some none) none)))

theorem bitsReal (E : M → M → Prop) (ρ : α → M) (w z o f s x : α) :
    Core.satisfies E (bitsF w z o f s x) ρ ↔ bits E (ρ w) (ρ z) (ρ o) (ρ f) (ρ s) (ρ x) := by
  simp only [bitsF,bits,satAnd,seqOnReal,satAll,satImp,satVal,bitReal,Option.elim]

theorem bitUnique (E : M → M → Prop) (z o f s i : M) : ∃! b, bit E z o f s i b := by
  by_cases k : ∃ u, E u s ∧ graphValue E f u i
  · exact ⟨o,⟨fun _ => rfl,fun e => (e k).elim⟩,fun _ a => a.1 k⟩
  · exact ⟨z,⟨fun e => (k e).elim,fun _ => rfl⟩,fun _ a => a.2 k⟩

theorem bitsUnique (H : modelsZF E) (hz : E z w) (ho : E o w) (f s : M) :
    ∃! x, bits E w z o f s x := by
  let rule : Form (Option (Option (Fin 4))) :=
    bitF (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3)) (some none) none
  obtain ⟨x,gx,val⟩ := graphOfFormula H w (bit E z o f s) rule ![z,o,f,s]
    (fun _ _ => bitReal _ _ _ _ _ _ _ _) (fun i _ => bitUnique _ _ _ _ _ i)
  refine ⟨x,⟨⟨gx,?_⟩,fun i b h => ((val i b).mp h).2⟩,?_⟩
  · intro i b h
    have k := ((val i b).mp h).2
    by_cases e : ∃ u, E u s ∧ graphValue E f u i
    · rwa [k.1 e]
    · rwa [k.2 e]
  · intro y hy
    exact graphSame H hy.1.1 gx fun i b h =>
      (val i b).mpr ⟨(hy.1.1.1.1 i).mpr ⟨b,h⟩,hy.2 i b h⟩

theorem bitsRead (hf : embedding E w t f) (ne : o ≠ z)
    (hx : bits E w z o f s x) {u i : M} (v : graphValue E f u i) :
    E u s ↔ graphValue E x i o := by
  constructor
  · intro hu
    obtain ⟨b,hb,_⟩ := hx.1.1.1.2 i (hf.1.2 u i v)
    rwa [← (hx.2 i b hb).1 ⟨u,hu,v⟩]
  · intro h
    by_contra k
    apply ne
    apply (hx.2 i o h).2
    rintro ⟨r,hr,vr⟩
    exact k (hf.2 r u i ⟨vr,v⟩ ▸ hr)

def tagged (E : M → M → Prop) (w z o f r y : M) :=
  seqOn E w w y ∧ ∃ p s x d, kuratowski E p s r ∧ bits E w z o f s x ∧
    ((E z p → d = o) ∧ (¬ E z p → d = z)) ∧ shift E w d x y

private def taggedF : Form (Option (Option (Fin 4))) :=
  let up := fun i : Fin 4 => some (some (some (some (some (some i)))))
  InternalPlays.seqOn (some (some 0)) (some (some 0)) none ⊓
    Core.exist (Core.exist (Core.exist (Core.exist (
      let p := some (some (some none))
      let s := some (some none)
      let x := some none
      let r := some (some (some (some (some none))))
      let y := some (some (some (some none)))
      let hit := Core.mem (up 1) p
      Core.pair p s r ⊓ (bitsF (up 0) (up 1) (up 2) (up 3) s x ⊓
        (((hit.imp (Core.eq none (up 2))) ⊓ (hit.not.imp (Core.eq none (up 1)))) ⊓
          InternalPlays.shift (up 0) none x y))))))

private theorem taggedReal (E : M → M → Prop) (w z o f r y : M) :
    instanceRel E taggedF ![w,z,o,f] r y ↔ tagged E w z o f r y := by
  simp only [instanceRel,taggedF,tagged,satAnd,satEx,satPair,satImp,satEq,satNot,satMem,
    bitsReal,seqOnReal,shiftReal,Option.elim]
  rfl

end Meaning.Codes


namespace Meaning.Codes
variable [Nonempty M] {E : M → M → Prop} {w t h f z o s p x r : M}

theorem taggedUnique (H : modelsZF E) (hw : leastInductive E w)
    (hz : E z w) (ho : E o w) (f : M) (k : kuratowski E p s r) :
    ∃! y, tagged E w z o f r y := by
  obtain ⟨x,hx,ux⟩ := bitsUnique H hz ho f s
  have digit : ∃ d, E d w ∧ (E z p → d = o) ∧ (¬ E z p → d = z) := by
    by_cases b : E z p
    · exact ⟨o,ho,fun _ => rfl,fun e => (e b).elim⟩
    · exact ⟨z,hz,fun e => (b e).elim,fun _ => rfl⟩
  obtain ⟨d,hd,dd⟩ := digit
  have C : Opening.Context E w w d := ⟨H,hw,hd⟩
  obtain ⟨y,gy,l⟩ := Opening.push C (.inr ⟨rfl,rfl⟩) hx.1
  refine ⟨y,⟨gy,p,s,x,d,k,hx,dd,l⟩,?_⟩
  rintro v ⟨gv,q,u,b,i,k',hb,di,m⟩
  obtain ⟨rfl,rfl⟩ := (pairEquality E H p s q u r r k k').mp rfl
  have ei : i = d := by
    by_cases h : E z p
    · exact (di.1 h).trans (dd.1 h).symm
    · exact (di.2 h).trans (dd.2 h).symm
  rw [ei,ux _ hb] at m
  exact graphSame H gv.1 gy.1 (fun _ _ => valSub (Opening.pushIncl C
    (.inr ⟨rfl,rfl⟩) hx.1.1 gv.1 m l (fun _ h => h)))

theorem taggedInj (H : modelsZF E) (hw : leastInductive E w)
    (hz : E z w) (ho : E o w) (h0 : voidSet E z) (ne : o ≠ z) (hf : embedding E w t f)
    (hh : allStrategies E w t h) {r' y : M} (hr : E r h) (hr' : E r' h)
    (a : tagged E w z o f r y) (b : tagged E w z o f r' y) : r = r' := by
  obtain ⟨gy,p,s,x,d,k,hx,dd,l⟩ := a
  obtain ⟨_,q,u,v,i,k',hv,di,m⟩ := b
  obtain ⟨p₁,s₁,hs,k₁⟩ := (hh r).mp hr
  obtain ⟨q₁,u₁,hu,k₂⟩ := (hh r').mp hr'
  obtain ⟨rfl,rfl⟩ := (pairEquality E H p s p₁ s₁ r r k k₁).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E H q u q₁ u₁ r' r' k' k₂).mp rfl
  obtain ⟨j,hj,vj⟩ := l.1
  obtain ⟨n,hn,vn⟩ := m.1
  rw [voidEq H hj h0] at vj
  rw [voidEq H hn h0] at vn
  have e := (gy.1.1.2 z hz).unique vn vj
  subst i
  have eqp : p = q := by
    apply samePlayer H hw hs.1.1 hu.1.1 h0
    constructor
    · intro hp
      by_contra hq
      exact ne ((dd.1 hp).symm.trans (di.2 hq))
    · intro hq
      by_contra hp
      exact ne ((di.1 hq).symm.trans (dd.2 hp))
  have C : Opening.Context E w w d := ⟨H,hw,gy.2 _ _ vj⟩
  have eqx := graphSame H hx.1.1 hv.1.1 fun _ _ => valSub (Opening.pullIncl C
    hx.1.1 hv.1.1 gy.1 l m (fun _ h => h) (fun _ h => h))
  subst v
  have eqs : s = u := by
    apply extSet H
    intro b
    by_cases bt : E b t
    · obtain ⟨j,hj,_⟩ := hf.1.1.1.2 _ bt
      exact (bitsRead hf ne hx hj).trans (bitsRead hf ne hv hj).symm
    · exact iff_of_false (mt (hs.1.2.2.1 b) bt) (mt (hu.1.2.2.1 b) bt)
  exact (pairEquality E H _ _ _ _ _ _ k k').mpr ⟨eqp,eqs⟩

end Meaning.Codes


open Meaning.Codes in
theorem codingOfEnumeration
    (enumerate : ∀ {M : Type} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ w, leastInductive E w → ∀ t, (∀ s, E s t ↔ ∃ n, E n w ∧ finiteSeq E w n s) →
      ∃ f, finiteSeq E w t f ∧ ∀ x y i, graphValue E f x i → graphValue E f y i → x = y) :
    Expected.coding := by
  unfold Expected.coding
  refine proveLaw _ ?_
  intro M _ E H w hw
  apply (codingLawReal E (fun i : Option Empty => i.elim w default) none).mpr
  obtain ⟨t,h,ht,hh⟩ := Meaning.strategyCollection H hw
  obtain ⟨f,hf,inj⟩ := enumerate E H w hw t ht
  have emb : Meaning.embedding E w t f := ⟨hf,fun x y i k => inj x y i k.1 k.2⟩
  obtain ⟨z,hz,h0⟩ := hw.1.1
  obtain ⟨o,ho,so⟩ := hw.1.2 z hz
  have ne : o ≠ z := fun e => h0 z (e ▸ (so z).mpr (.inr rfl))
  have total (r) (hr : E r h) : ∃! y, tagged E w z o f r y := by
    obtain ⟨_,_,_,k⟩ := (hh r).mp hr
    exact taggedUnique H hw hz ho f k
  obtain ⟨g,gg,hg⟩ := Meaning.graphOfFormula H h _ taggedF ![w,z,o,f] (taggedReal E w z o f) total
  refine ⟨t,h,g,ht,hh,gg,?_,fun r y hy => ((hg r y).mp hy).2.1⟩
  rintro r s y ⟨hr,hs⟩
  obtain ⟨rh,a⟩ := (hg r y).mp hr
  obtain ⟨sh,b⟩ := (hg s y).mp hs
  exact taggedInj H hw hz ho h0 ne emb hh rh sh a b


namespace Meaning
variable [Nonempty M] {E : M → M → Prop} {w a b c d e f h i j n m p s t u v x y z : M}

/- Operations on coded sequences, also for a nonstandard internal length. -/
namespace Recode
structure Data (E : M → M → Prop) [Nonempty M] (w a f : M) : Prop where
  H : modelsZF E
  hw : leastInductive E w
  emb : embedding E w a f

variable (C : Data E w a f)

theorem restrictSeq (H : modelsZF E) (gx : seqOn E a m x) (le : incl E n m)
    (r : isRestriction E x n u) : seqOn E a n u :=
  ⟨restrOn H gx.1 le r,fun i j v => gx.2 i j (valSub (fun z hz => ((r z).mp hz).1) v)⟩

theorem subRestr (r : isRestriction E x n u) : incl E u x :=
  fun z hz => ((r z).mp hz).1

theorem nested (H : modelsZF E) (gx : graphOn E x m) (ri : isRestriction E x i u)
    (rj : isRestriction E x j v) (le : incl E i j) (lj : incl E j m) :
    isRestriction E v i u := by
  apply restrOfSub H (restrOn H gx lj rj) (restrOn H gx (fun x h => lj x (le x h)) ri)
  intro b hb
  obtain ⟨k,t,ht,p⟩ := (ri b).mp hb
  exact (rj _).mpr ⟨k,t,le t ht,p⟩

theorem atRestr (r : isRestriction E x n u) (hi : E i n)
    (v : graphValue E x i j) : graphValue E u i j := by
  obtain ⟨z,hz,k⟩ := v
  exact ⟨z,(r _).mpr ⟨hz,i,hi,j,k⟩,k⟩

theorem single (g : graphOn E x n) (v : graphValue E x i u) (v' : graphValue E x i j) : u = j :=
  (g.1.2 i ((g.1.1 i).mpr ⟨u,v⟩)).unique v v'

theorem mapCut (H : modelsZF E) (gx : graphOn E x m) (k : mapped E f x y)
    (le : incl E n m) (ru : isRestriction E x n u) (rv : isRestriction E y n v) :
    mapped E f u v := by
  intro i j h
  obtain ⟨l,hl,hv⟩ := k i j (valSub (subRestr ru) h)
  exact ⟨l,hl,atRestr rv (((restrOn H gx le ru).1.1 i).mpr ⟨j,h⟩) hv⟩

include C
theorem encode (gx : seqOn E a n x) :
    ∃ y, seqOn E w n y ∧ mapped E f x y := by
  let R := fun i j => ∃ l, graphValue E x i l ∧ graphValue E f l j
  let rule : Form (Option (Option (Fin 2))) := Core.exist
    (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      Core.eval (some (some (some 1))) none (some none))
  have real : ∀ i j, instanceRel E rule ![x,f] i j ↔ R i j := by
    intro i j
    simp only [instanceRel,rule,R,satEx,satAnd,satVal,Option.elim]
    rfl
  have total : ∀ i, E i n → ∃! j, R i j := by
    intro i hi
    obtain ⟨l,hl,_⟩ := gx.1.1.2 i hi
    obtain ⟨j,hj,_⟩ := C.emb.1.1.1.2 l (gx.2 _ _ hl)
    refine ⟨j,⟨l,hl,hj⟩,?_⟩
    rintro v ⟨r,hr,k⟩
    rw [single gx.1 hr hl] at k
    exact single C.emb.1.1 k hj
  obtain ⟨y,gy,hy⟩ := graphOfFormula C.H n R rule _ real total
  refine ⟨y,⟨gy,?_⟩,?_⟩
  · intro i j h
    obtain ⟨l,_,k⟩ := ((hy _ _).mp h).2
    exact C.emb.1.2 l j k
  · intro i j h
    obtain ⟨l,hl,_⟩ := C.emb.1.1.1.2 j (gx.2 _ _ h)
    exact ⟨l,hl,(hy _ _).mpr ⟨(gx.1.1.1 i).mpr ⟨j,h⟩,j,h,hl⟩⟩

theorem mapUnique (gx : graphOn E x n) (gy : graphOn E y n) (gv : graphOn E v n)
    (l : mapped E f x y) (k : mapped E f x v) : y = v := by
  apply graphSame C.H gy gv
  intro i j h
  obtain ⟨b,hb,_⟩ := gx.1.2 i ((gy.1.1 i).mpr ⟨j,h⟩)
  obtain ⟨u,hu,vy⟩ := l i b hb
  obtain ⟨r,hr,vv⟩ := k i b hb
  rwa [single gy h vy,single C.emb.1.1 hu hr]

theorem mapInj (gx : graphOn E x n) (gu : graphOn E u n) (gy : graphOn E y n)
    (l : mapped E f x y) (k : mapped E f u y) : x = u := by
  apply graphSame C.H gx gu
  intro i j h
  obtain ⟨b,hb,_⟩ := gu.1.2 i ((gx.1.1 i).mpr ⟨j,h⟩)
  obtain ⟨r,hr,vy⟩ := l i j h
  obtain ⟨p,hp,vp⟩ := k i b hb
  rw [single gy vp vy] at hp
  rwa [C.emb.2 j b r ⟨hr,hp⟩]

theorem cutIff (gx : graphOn E x n) (gy : graphOn E y n)
    (gu : graphOn E u m) (gv : graphOn E v m)
    (l : mapped E f x y) (k : mapped E f u v) (le : incl E n m) :
    isRestriction E u n x ↔ isRestriction E v n y := by
  obtain ⟨b,hb,_⟩ := existsRestriction E C.H u n
  obtain ⟨r,hr,_⟩ := existsRestriction E C.H v n
  have sub := mapCut C.H gu k le hb hr
  constructor
  · intro cut
    rw [(existsRestriction E C.H u n).unique hb cut] at sub
    rwa [mapUnique C gx gy (restrOn C.H gv le hr) l sub]
  · intro cut
    rw [(existsRestriction E C.H v n).unique hr cut] at sub
    rwa [mapInj C gx (restrOn C.H gu le hb) gy l sub]

theorem edge (gx : graphOn E x n) (gy : graphOn E y n)
    (gu : graphOn E u m) (gv : graphOn E v m)
    (l : mapped E f x y) (k : mapped E f u v) :
    child E w n x u ↔ child E w n y v := by
  constructor
  · rintro ⟨i,hi,si,gi,ri⟩
    have eq := domEq C.H gi gu
    subst i
    exact ⟨m,hi,si,gv,(cutIff C gx gy gu gv l k (fun z hz => (si z).mpr (.inl hz))).mp ri⟩
  · rintro ⟨i,hi,si,gi,ri⟩
    have eq := domEq C.H gi gv
    subst i
    exact ⟨m,hi,si,gu,(cutIff C gx gy gu gv l k (fun z hz => (si z).mpr (.inl hz))).mpr ri⟩

theorem imageMem (I : imageTree E w a t f c) (gx : word E w a n x)
    (gy : word E w w n y) (k : mapped E f x y) : E y c ↔ E x t := by
  constructor
  · intro hy
    obtain ⟨u,m,hu,gu,gv,l⟩ := (I y).mp hy
    have eq := domEq C.H gv.2.1 gy.2.1
    subst m
    rwa [mapInj C gx.2.1 gu.2.1 gy.2.1 k l]
  · exact fun h => (I y).mpr ⟨x,n,h,gx,gy,k⟩

theorem makeImage (t : M) : ∃ c, imageTree E w a t f c := by
  obtain ⟨F,hF,_⟩ := (finiteSequences E C.H w C.hw w).1
  let P := fun y => ∃ x n, E x t ∧ word E w a n x ∧ word E w w n y ∧ mapped E f x y
  let rule : Form (Option (Fin 4)) :=
    let b := fun i : Fin 4 => some (some (some i))
    Core.exist (Core.exist (Core.mem (some none) (b 2) ⊓
      (InternalPlays.word (b 0) (b 1) none (some none) ⊓
        (InternalPlays.word (b 0) (b 0) none (some (some none)) ⊓
          InternalPlays.mapped (b 3) (some none) (some (some none))))))
  obtain ⟨c,hc⟩ := cut C.H F P rule ![w,a,t,f] (by
    intro y
    simp only [P,rule,satEx,satAnd,satMem,wordReal,mappedReal,Option.elim]
    rfl)
  refine ⟨c,fun y => (hc y).trans ⟨And.right,fun k => ⟨(hF y).mpr ?_,k⟩⟩⟩
  obtain ⟨_,n,_,_,gy,_⟩ := k
  exact ⟨n,gy⟩

theorem imageTreeValid (I : imageTree E w a t f c) (T : treeCode E w a t) :
    treeCode E w w c := by
  have ord := omegaOrder E C.H w C.hw
  constructor
  · obtain ⟨z,hz,h0⟩ := T.1
    have gz := (T.atLength C.H hz (emptyGraph h0)).1
    obtain ⟨y,gy,k⟩ := encode C gz.2
    exact ⟨y,(I _).mpr ⟨z,z,hz,gz,⟨gz.1,gy⟩,k⟩,(graphVoid gy.1).mpr h0⟩
  · intro y hy
    obtain ⟨x,n,hx,gx,gy,k⟩ := (I y).mp hy
    obtain ⟨_,pre,u,hu,cu⟩ := T.atLength C.H hx gx.2.1
    refine ⟨n,gy,?_,?_⟩
    · intro i hi
      obtain ⟨r,hr,cr⟩ := pre i hi
      obtain ⟨v,cv,_⟩ := existsRestriction E C.H y i
      have le := (ord.2 n gx.1).1 i hi
      have iw := ord.1 n gx.1 i hi
      exact ⟨v,(I v).mpr ⟨r,i,hr,⟨iw,restrictSeq C.H gx.2 le cr⟩,
        ⟨iw,restrictSeq C.H gy.2 le cv⟩,mapCut C.H gx.2.1 k le cr cv⟩,cv⟩
    · obtain ⟨m,gu,_⟩ := T.2 u hu
      obtain ⟨v,gv,l⟩ := encode C gu.2
      exact ⟨v,(I v).mpr ⟨u,m,hu,gu,⟨gu.1,gv⟩,l⟩,(edge C gx.2.1 gy.2.1 gu.2.1 gv.1 k l).mp cu⟩

theorem branchIff (I : imageTree E w a t f c) (gx : seqOn E a w x)
    (gy : seqOn E w w y) (k : mapped E f x y) : branch E w a t x ↔ branch E w w c y := by
  have small := (omegaOrder E C.H w C.hw).1
  constructor
  · intro hx
    refine ⟨gy,?_⟩
    intro i hi
    obtain ⟨u,hu,ru⟩ := hx.2 i hi
    obtain ⟨v,rv,_⟩ := existsRestriction E C.H y i
    have le := small i hi
    exact ⟨v,(I v).mpr ⟨u,i,hu,⟨hi,restrictSeq C.H gx le ru⟩,
      ⟨hi,restrictSeq C.H gy le rv⟩,mapCut C.H gx.1 k le ru rv⟩,rv⟩
  · intro hy
    refine ⟨gx,?_⟩
    intro i hi
    obtain ⟨v,hv,rv⟩ := hy.2 i hi
    obtain ⟨u,ru,_⟩ := existsRestriction E C.H x i
    have le := small i hi
    exact ⟨u,(imageMem C I ⟨hi,restrictSeq C.H gx le ru⟩
      ⟨hi,restrictSeq C.H gy le rv⟩ (mapCut C.H gx.1 k le ru rv)).mp hv,ru⟩

theorem decode (I : imageTree E w a t f c) (hy : branch E w w c y) :
    ∃ x, branch E w a t x ∧ mapped E f x y := by
  let R := fun i j => ∃ l, graphValue E y i l ∧ graphValue E f j l
  let rule : Form (Option (Option (Fin 2))) := Core.exist
    (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      Core.eval (some (some (some 1))) (some none) none)
  have real : ∀ i j, instanceRel E rule ![y,f] i j ↔ R i j := by
    intro i j
    simp only [instanceRel,rule,R,satEx,satAnd,satVal,Option.elim]
    rfl
  have total : ∀ i, E i w → ∃! j, R i j := by
    intro i hi
    obtain ⟨n,hn,sn⟩ := C.hw.1.2 i hi
    obtain ⟨v,hv,rv⟩ := hy.2 n hn
    obtain ⟨u,m,_,gu,gv,k⟩ := (I v).mp hv
    have eq := domEq C.H gv.2.1 (restrOn C.H hy.1.1 ((omegaOrder E C.H w C.hw).1 n hn) rv)
    subst m
    obtain ⟨j,hj,_⟩ := gu.2.1.1.2 i ((sn _).mpr (.inr rfl))
    obtain ⟨l,hl,vl⟩ := k i j hj
    have ly := valSub (subRestr rv) vl
    refine ⟨j,⟨l,ly,hl⟩,?_⟩
    rintro b ⟨r,hr,br⟩
    rw [single hy.1.1 hr ly] at br
    exact C.emb.2 b j l ⟨br,hl⟩
  obtain ⟨x,gx,hx⟩ := graphOfFormula C.H w R rule _ real total
  have sx : seqOn E a w x := by
    refine ⟨gx,?_⟩
    intro i j v
    obtain ⟨l,_,k⟩ := ((hx _ _).mp v).2
    exact (C.emb.1.1.1.1 j).mpr ⟨l,k⟩
  have k : mapped E f x y := by
    intro i j v
    obtain ⟨l,hl,r⟩ := ((hx _ _).mp v).2
    exact ⟨l,r,hl⟩
  exact ⟨x,(branchIff C I sx hy.1 k).mpr hy,k⟩

theorem pullTree (I : imageTree E w a t f c) (T : treeCode E w a t) (sub : incl E v c) :
    ∃ s, incl E s t ∧ imageTree E w a s f v := by
  let P := fun x => ∃ y n, E y v ∧ word E w a n x ∧ word E w w n y ∧ mapped E f x y
  let rule : Form (Option (Fin 4)) :=
    let b := fun i : Fin 4 => some (some (some i))
    Core.exist (Core.exist (Core.mem (some none) (b 2) ⊓
      (InternalPlays.word (b 0) (b 1) none (some (some none)) ⊓
        (InternalPlays.word (b 0) (b 0) none (some none) ⊓
          InternalPlays.mapped (b 3) (some (some none)) (some none)))))
  obtain ⟨s,hs⟩ := cut C.H t P rule ![w,a,v,f] (by
    intro x
    simp only [P,rule,satEx,satAnd,satMem,wordReal,mappedReal,Option.elim]
    rfl)
  refine ⟨s,fun x hx => ((hs x).mp hx).1,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,n,hx,gx,gy,k⟩ := (I y).mp (sub y hy)
    exact ⟨x,n,(hs x).mpr ⟨hx,y,n,hy,gx,gy,k⟩,gx,gy,k⟩
  · rintro ⟨x,n,hx,gx,gy,k⟩
    obtain ⟨_,u,m,hu,gu,gv,l⟩ := (hs x).mp hx
    have e := domEq C.H gu.2.1 gx.2.1
    subst m
    rwa [mapUnique C gx.2.1 gy.2.1 gv.2.1 k l]

theorem subImage (I : imageTree E w a t f c) (J : imageTree E w a s f v)
    (sub : incl E s t) : incl E v c := by
  intro y hy
  obtain ⟨x,n,hx,k⟩ := (J y).mp hy
  exact (I y).mpr ⟨x,n,sub x hx,k⟩

theorem reflectTree (T : treeCode E w a t) (J : imageTree E w a s f v)
    (sub : incl E s t) (V : treeCode E w w v) : treeCode E w a s := by
  constructor
  · obtain ⟨z,hz,h0⟩ := V.1
    obtain ⟨x,n,hx,gx,gz,_⟩ := (J _).mp hz
    exact ⟨x,hx,(graphVoid gx.2.1).mpr ((graphVoid gz.2.1).mp h0)⟩
  · intro x hx
    obtain ⟨n,gx,pre,_⟩ := T.2 x (sub x hx)
    obtain ⟨y,gy,k⟩ := encode C gx.2
    obtain ⟨_,cutY,r,hr,cr⟩ := V.atLength C.H
      ((J _).mpr ⟨x,n,hx,gx,⟨gx.1,gy⟩,k⟩) gy.1
    refine ⟨n,gx,?_,?_⟩
    · intro i hi
      obtain ⟨u,_,ru⟩ := pre i hi
      obtain ⟨b,hb,rb⟩ := cutY i hi
      have ord := omegaOrder E C.H w C.hw
      have le := (ord.2 n gx.1).1 i hi
      have iw := ord.1 n gx.1 i hi
      exact ⟨u,(imageMem C J ⟨iw,restrictSeq C.H gx.2 le ru⟩
        ⟨iw,restrictSeq C.H gy le rb⟩ (mapCut C.H gx.2.1 k le ru rb)).mp hb,ru⟩
    · obtain ⟨u,m,hu,gu,gr,l⟩ := (J r).mp hr
      exact ⟨u,hu,(edge C gx.2.1 gy.1 gu.2.1 gr.2.1 k l).mpr cr⟩

theorem strategyIff (I : imageTree E w a t f c) (J : imageTree E w a s f v)
    (T : treeCode E w a t) (sub : incl E s t) (p : M) :
    strategy E w a t p s ↔ strategy E w w c p v := by
  constructor
  · intro S
    refine ⟨⟨S.1.1,imageTreeValid C J S.1.2.1,subImage C I J sub,?_⟩,?_⟩
    · rintro y n ⟨hy,gy,off⟩ r ⟨hr,cr⟩
      obtain ⟨x,i,hx,gx,gi,k⟩ := (J y).mp hy
      have e := domEq C.H gi.2.1 gy.2.1
      subst i
      obtain ⟨u,m,hu,gu,gr,l⟩ := (I r).mp hr
      exact (imageMem C J gu gr l).mpr (S.1.2.2.2 x n ⟨hx,gx,off⟩ u
        ⟨hu,(edge C gx.2.1 gy.2.1 gu.2.1 gr.2.1 k l).mpr cr⟩)
    · rintro y n ⟨hy,gy,on⟩ r b ⟨hr,hb,cr,cb⟩
      obtain ⟨x,i,hx,gx,gi,k⟩ := (J y).mp hy
      have e := domEq C.H gi.2.1 gy.2.1
      subst i
      obtain ⟨u,m,hu,gu,gr,l⟩ := (J r).mp hr
      obtain ⟨a',j,ha,ga,gb,d'⟩ := (J b).mp hb
      have e := S.2 x n ⟨hx,gx,on⟩ u a' ⟨hu,ha,
        (edge C gx.2.1 gy.2.1 gu.2.1 gr.2.1 k l).mpr cr,
        (edge C gx.2.1 gy.2.1 ga.2.1 gb.2.1 k d').mpr cb⟩
      subst a'
      have e := domEq C.H ga.2.1 gu.2.1
      subst j
      exact mapUnique C gu.2.1 gr.2.1 gb.2.1 l d'
  · intro V
    refine ⟨⟨V.1.1,reflectTree C T J sub V.1.2.1,sub,?_⟩,?_⟩
    · rintro x n ⟨hx,gx,off⟩ u ⟨hu,cu⟩
      obtain ⟨m,gu,_⟩ := T.2 u hu
      obtain ⟨y,gy,k⟩ := encode C gx.2
      obtain ⟨r,gr,l⟩ := encode C gu.2
      exact (imageMem C J gu ⟨gu.1,gr⟩ l).mp (V.1.2.2.2 y n
        ⟨(J y).mpr ⟨x,n,hx,gx,⟨gx.1,gy⟩,k⟩,⟨gx.1,gy⟩,off⟩ r
        ⟨(I r).mpr ⟨u,m,hu,gu,⟨gu.1,gr⟩,l⟩,(edge C gx.2.1 gy.1 gu.2.1 gr.1 k l).mp cu⟩)
    · rintro x n ⟨hx,gx,on⟩ u b ⟨hu,hb,cu,cb⟩
      obtain ⟨m,gu,_⟩ := T.2 u (sub _ hu)
      obtain ⟨j,gb,_⟩ := T.2 b (sub _ hb)
      obtain ⟨y,gy,k⟩ := encode C gx.2
      obtain ⟨r,gr,l⟩ := encode C gu.2
      obtain ⟨z,gz,d'⟩ := encode C gb.2
      have e := V.2 y n ⟨(J y).mpr ⟨x,n,hx,gx,⟨gx.1,gy⟩,k⟩,⟨gx.1,gy⟩,on⟩ r z
        ⟨(J r).mpr ⟨u,m,hu,gu,⟨gu.1,gr⟩,l⟩,(J z).mpr ⟨b,j,hb,gb,⟨gb.1,gz⟩,d'⟩,
          (edge C gx.2.1 gy.1 gu.2.1 gr.1 k l).mp cu,
          (edge C gx.2.1 gy.1 gb.2.1 gz.1 k d').mp cb⟩
      subst z
      have e := domEq C.H gz.1 gr.1
      subst j
      exact mapInj C gu.2.1 gb.2.1 gr.1 l d'

omit C in
theorem legalNoFault (H : modelsZF E) (hy : branch E w w c y) :
    ¬ firstFault E w c y i := by
  rintro ⟨j,r,s,_,hj,_,_,_,rs,bad⟩
  obtain ⟨v,hv,rv⟩ := hy.2 _ hj
  exact bad ((existsRestriction E H y j).unique rv rs ▸ hv)

theorem payoffIff (G : game E w a t b) (I : imageTree E w a t f c)
    (D : integerPay E w b f c e d) (hx : branch E w a t x) (gy : seqOn E w w y)
    (k : mapped E f x y) : E y d ↔ E x b := by
  constructor
  · intro hy
    rcases ((D y).mp hy).2 with ⟨u,hu,l⟩|⟨i,fault,_⟩
    · rwa [mapInj C hx.1.1 (G.2.2 u hu).1.1 gy.1 k l]
    · exact (legalNoFault C.H ((branchIff C I hx.1 gy k).mp hx) fault).elim
  · exact fun h => (D y).mpr ⟨gy,.inl ⟨x,h,k⟩⟩

theorem winIff (G : game E w a t b) (I : imageTree E w a t f c)
    (D : integerPay E w b f c e d) (J : imageTree E w a s f v)
    (sub : incl E s t) (p : M) :
    winning E w a t b p s ↔ winning E w w c d p v := by
  constructor
  · rintro ⟨S,W⟩
    refine ⟨(strategyIff C I J G.2.1 sub p).mp S,?_⟩
    intro y hy
    obtain ⟨x,hx,k⟩ := decode C J hy
    exact (payoffIff C G I D (Opening.branchSub sub hx) hy.1 k).trans (W _ hx)
  · rintro ⟨V,W⟩
    refine ⟨(strategyIff C I J G.2.1 sub p).mpr V,?_⟩
    intro x hx
    obtain ⟨y,gy,k⟩ := encode C hx.1
    exact (payoffIff C G I D (Opening.branchSub sub hx) gy k).symm.trans
      (W y ((branchIff C J hx.1 gy k).mp hx))

omit C in
def intTransfer (E : M → M → Prop) (w c d h p : M) : Prop :=
  (∀ v, winning E w w h d p v → neverErr E w c p v ∧
    ∃ s, winning E w w c d p s ∧ ∀ r, E r c → (E r s ↔ E r v)) ∧
  (∀ s, winning E w w c d p s →
    ∃ v, winning E w w h d p v ∧ ∀ r, E r c → (E r s ↔ E r v))

theorem transferFromInt (G : game E w a t b) (I : imageTree E w a t f c)
    (D : integerPay E w b f c e d) (tr : intTransfer E w c d h p) :
    transfer E w a t b f c d h p := by
  constructor
  · intro v V
    obtain ⟨safe,r,R,eq⟩ := tr.1 v V
    obtain ⟨s,sub,J⟩ := pullTree C I G.2.1 R.1.1.2.2.1
    refine ⟨safe,s,(winIff C G I D J sub p).mpr R,?_⟩
    rintro x y n ⟨hx,gx,gy,l⟩
    exact (imageMem C J gx gy l).symm.trans (eq y ((imageMem C I gx gy l).mpr hx))
  · intro s S
    obtain ⟨r,J⟩ := makeImage C s
    obtain ⟨v,V,eq⟩ := tr.2 r ((winIff C G I D J S.1.1.2.2.1 p).mp S)
    refine ⟨v,V,?_⟩
    rintro x y n ⟨hx,gx,gy,l⟩
    exact (imageMem C J gx gy l).symm.trans (eq y ((imageMem C I gx gy l).mpr hx))

end Recode

namespace Fault
open Recode
variable (H : modelsZF E) (hw : leastInductive E w)
include H hw

theorem first (T : treeCode E w w c) (gy : seqOn E w w y)
    (bad : ¬ branch E w w c y) : ∃ i, firstFault E w c y i := by
  classical
  let ok := fun i => ∃ u, E u c ∧ isRestriction E y i u
  let rule : Form (Option (Fin 2)) := (Core.exist
    (Core.mem none (some (some 0)) ⊓ Core.restriction (some (some 1)) (some none) none)).not
  obtain ⟨b,hb⟩ := cut H w (fun i => ¬ ok i) rule ![c,y] (by
    intro i
    simp only [rule,ok,satNot,satEx,satAnd,satMem,satRestr,Option.elim]
    rfl)
  have ne : ∃ i, E i b := by
    by_contra h
    exact bad ⟨gy,fun i hi => Classical.byContradiction fun e => h ⟨i,(hb i).mpr ⟨hi,e⟩⟩⟩
  obtain ⟨j,hj,minimal⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) b ne
  obtain ⟨jw,fail⟩ := (hb j).mp hj
  rcases ((omegaOrder E H w hw).2 j jw).2.2.1 with z|⟨i,iw,si⟩
  · obtain ⟨l,hl,h0⟩ := T.1
    rw [voidEq H h0 z] at hl
    exact (fail ⟨j,hl,zeroRestr z y⟩).elim
  have good : ok i := Classical.byContradiction fun h =>
    minimal i ((si i).mpr (.inr rfl)) ((hb i).mpr ⟨iw,h⟩)
  obtain ⟨r,hr,rr⟩ := good
  obtain ⟨s,rs,_⟩ := existsRestriction E H y j
  exact ⟨i,j,r,s,iw,jw,si,rr,hr,rs,fun h => fail ⟨s,h,rs⟩⟩

theorem earlier (T : treeCode E w w c) (gy : seqOn E w w y)
    (ri : isRestriction E y i u) (rj : isRestriction E y j v)
    (ij : E i j) (jw : E j w) (hv : E v c) : E u c := by
  have ord := omegaOrder E H w hw
  have g := restrOn H gy.1 (ord.1 j jw) rj
  obtain ⟨b,hb,rb⟩ := (T.atLength H hv g).2.1 i ij
  have r := nested H gy.1 ri rj ((ord.2 j jw).1 i ij) (ord.1 j jw)
  rwa [(existsRestriction E H v i).unique r rb]

theorem noLater (T : treeCode E w w c) (gy : seqOn E w w y)
    (fi : firstFault E w c y i) (fj : firstFault E w c y j) : ¬ E i j := by
  rintro lt
  obtain ⟨k,r,s,iw,_,si,_,_,rs,ns⟩ := fi
  obtain ⟨_,u,_,jw,_,_,ru,hu,_⟩ := fj
  obtain ⟨l,_,sl,gap⟩ := ((omegaOrder E H w hw).2 i iw).2.2.2.2
  rw [nextEq H sl si] at gap
  rcases (gap j jw).mp lt with rfl|kj
  · exact ns ((existsRestriction E H y _).unique ru rs ▸ hu)
  · exact ns (earlier H hw T gy rs ru kj jw hu)

theorem firstUnique (T : treeCode E w w c) (gy : seqOn E w w y)
    (fi : firstFault E w c y i) (fj : firstFault E w c y j) : i = j := by
  obtain ⟨_,_,_,iw,_⟩ := id fi
  obtain ⟨_,_,_,jw,_⟩ := id fj
  rcases ((omegaOrder E H w hw).2 j jw).2.2.2.1 i iw with h|h|h
  · exact (noLater H hw T gy fi fj h).elim
  · exact h
  · exact (noLater H hw T gy fj fi h).elim

theorem fullValid (F : fullTree E w w h) : treeCode E w w h := by
  obtain ⟨z,hz,h0⟩ := hw.1.1
  have wz := Opening.rootWord (show Opening.Context E w w z from ⟨H,hw,hz⟩) h0
  refine ⟨⟨z,(F _).mpr ⟨z,wz⟩,h0⟩,?_⟩
  intro x hx
  obtain ⟨n,gx⟩ := (F x).mp hx
  have facts := ((finiteSequences E H w hw w).2 n gx.1).2 x gx.2
  refine ⟨n,gx,?_,?_⟩
  · intro i hi
    have ord := omegaOrder E H w hw
    have iw := ord.1 n gx.1 i hi
    obtain ⟨u,⟨ru,gu⟩,_⟩ := facts.2.1 i ((ord.2 n gx.1).1 i hi) iw
    exact ⟨u,(F _).mpr ⟨i,iw,gu⟩,ru⟩
  · obtain ⟨m,hm,sn⟩ := hw.1.2 n gx.1
    obtain ⟨u,⟨app,gu⟩,_⟩ := facts.2.2 z hz m sn
    exact ⟨u,(F _).mpr ⟨m,hm,gu⟩,m,hm,sn,gu.1,restrOfSub H gu.1 gx.2.1
      (fun b hb => (app b).mpr (.inl hb))⟩

theorem fullBranch (F : fullTree E w w h) (gy : seqOn E w w y) : branch E w w h y := by
  refine ⟨gy,?_⟩
  intro i hi
  obtain ⟨u,ru,_⟩ := existsRestriction E H y i
  exact ⟨u,(F u).mpr ⟨i,hi,restrictSeq H gy ((omegaOrder E H w hw).1 i hi) ru⟩,ru⟩

theorem badCylinder (F : fullTree E w w h) (gy : seqOn E w w y)
    (fi : firstFault E w c y i) :
    ∃ s, E s h ∧ cyl E w w y s ∧ ∀ x, branch E w w h x ∧ cyl E w w x s →
      firstFault E w c x i := by
  obtain ⟨j,r,s,iw,jw,si,rr,hr,rs,hs⟩ := fi
  have ord := omegaOrder E H w hw
  have gs := restrictSeq H gy (ord.1 j jw) rs
  have ij : incl E i j := fun b hb => (si b).mpr (.inl hb)
  have cr := nested H gy.1 rr rs ij (ord.1 j jw)
  refine ⟨s,(F _).mpr ⟨j,jw,gs⟩,⟨j,⟨jw,gs⟩,rs⟩,?_⟩
  rintro x ⟨gx,n,gn,rx⟩
  rw [domEq H gn.2.1 gs.1] at rx
  have gr := restrOn H gs.1 ij cr
  exact ⟨j,r,s,iw,jw,si,restrOfSub H gx.1.1 gr
    (fun z hz => subRestr rx z (subRestr cr z hz)),hr,rx,hs⟩

theorem topTests (F : fullTree E w w h) (T : treeCode E w w c)
    (e : M) : ∃ l o, (∀ x, E x l ↔ branch E w w c x) ∧ closedRel E w w h l ∧
      (∀ x, E x o ↔ seqOn E w w x ∧ errorWin E w c e x) ∧ openRel E w w h o := by
  obtain ⟨R,hR,_⟩ := existsMaps E H w w
  have mem (x) (gx : seqOn E w w x) : E x R := by
    refine (hR x).mpr ⟨gx.1,?_⟩
    intro b hb
    obtain ⟨i,hi,j,k⟩ := gx.1.2 b hb
    exact ⟨i,hi,j,gx.2 i j ⟨b,hb,k⟩,k⟩
  obtain ⟨l,hl⟩ := cut H R (branch E w w c)
    (InternalPlays.branch (some 0) (some 0) (some 1) none)
    (![w,c] : Fin 2 → M) (fun _ => branchReal _ _ _ _ _ _)
  obtain ⟨o,ho⟩ := cut H R (fun x => seqOn E w w x ∧ errorWin E w c e x)
    (InternalPlays.seqOn (some 0) (some 0) none ⊓
      InternalPlays.errorWin (some 0) (some 1) (some 2) none)
    (![w,c,e] : Fin 3 → M) (by
      intro x
      simp only [satAnd,seqOnReal,errorWinReal,Option.elim]
      rfl)
  have L (x) := (hl x).trans (show (E x R ∧ branch E w w c x) ↔ branch E w w c x from
    ⟨And.right,fun k => ⟨mem x k.1,k⟩⟩)
  have O (x) : E x o ↔ seqOn E w w x ∧ errorWin E w c e x :=
    (ho x).trans ⟨And.right,fun k => ⟨mem x k.1,k⟩⟩
  refine ⟨l,o,L,?_,O,?_⟩
  · rintro y ⟨hy,bad⟩
    obtain ⟨i,fi⟩ := first H hw T hy.1 (mt (L y).mpr bad)
    obtain ⟨s,hs,cs,all⟩ := badCylinder H hw F hy.1 fi
    exact ⟨s,hs,cs,fun x hx k => legalNoFault H ((L x).mp k) (all x hx)⟩
  · rintro y ⟨hy,h⟩
    obtain ⟨_,i,fi,ne⟩ := (O y).mp h
    obtain ⟨s,hs,cs,all⟩ := badCylinder H hw F hy.1 fi
    exact ⟨s,hs,cs,fun x hx => (O x).mpr ⟨hx.1.1,i,all x hx,ne⟩⟩

theorem firstWinner (T : treeCode E w w c) (players : playersLaw E w)
    (ae : alternates E w e) (se : starts E e) (ap : alternates E w p)
    (fi : firstFault E w c y i) (gy : seqOn E w w y)
    (pay : E y d ↔ errorWin E w c e y) : wins E d p y ↔ ¬ E i p := by
  obtain ⟨_,_,_,hi,_⟩ := id fi
  have win : E y d ↔ ¬ E i e := by
    rw [pay]
    constructor
    · rintro ⟨j,fj,hj⟩
      rwa [firstUnique H hw T gy fi fj]
    · exact fun h => ⟨i,fi,h⟩
  obtain ⟨z,h0,ze⟩ := se
  have st (r : M) : starts E r ↔ E z r := by
    constructor
    · rintro ⟨b,hb,hr⟩
      rwa [voidEq H h0 hb]
    · exact fun h => ⟨z,h0,h⟩
  unfold wins
  rw [win,st]
  obtain ⟨q,aq,op⟩ := Opening.other players e ae
  by_cases zp : E z p
  · rw [samePlayer H hw ap ae h0 (iff_of_true zp ze)]
    simp only [ze,iff_true]
  · have zw : E z w := ae.1 z ze
    have zq : ¬ E z q := (op z zw).mp ze
    rw [samePlayer H hw ap aq h0 (iff_of_false zp zq),op i hi]
    simp only [zq,iff_false,not_not]

theorem noError
    (runs : ∀ v, treeCode E w w v → ∀ u n, E u v → word E w w n u →
      ∃ y, branch E w w v y ∧ isRestriction E y n u)
    (T : treeCode E w w c) (players : playersLaw E w)
    (ae : alternates E w e) (se : starts E e)
    (pay : ∀ y i, seqOn E w w y → firstFault E w c y i → (E y d ↔ errorWin E w c e y))
    (V : winning E w w h d p v) : neverErr E w c p v := by
  rintro r n s ⟨rv,rc,gr,on,sv,j,jw,sn,gs,rs⟩
  by_contra bad
  have tr := V.1.1.2.1
  obtain ⟨y,hy,ry⟩ := runs v tr s j sv (tr.atLength H sv gs).1
  have rn := restrOfSub H hy.1.1 gr.2.1 (fun b hb => subRestr ry b (subRestr rs b hb))
  have fi : firstFault E w c y n := ⟨j,r,s,gr.1,jw,sn,rn,rc,ry,bad⟩
  exact ((firstWinner H hw T players ae se V.1.1.1 fi hy.1 (pay y n hy.1 fi)).mp
    (V.2 y hy)) on

theorem restrictWin (T : treeCode E w w c) (F : fullTree E w w h)
    (V : winning E w w h d p v) (safe : neverErr E w c p v) :
    ∃ s, winning E w w c d p s ∧ ∀ r, E r c → (E r s ↔ E r v) := by
  obtain ⟨s,hs⟩ := cut H c (fun u => E u v) (Core.mem none (some 0))
    (fun _ : Fin 1 => v) (fun _ => Iff.rfl)
  have tr := V.1.1.2.1
  have sub : incl E s v := fun u hu => ((hs u).mp hu).2
  have all : incl E c h := by
    intro u hu
    obtain ⟨i,wi,_⟩ := T.2 u hu
    exact (F _).mpr ⟨i,wi⟩
  have qs : treeCode E w w s := by
    obtain ⟨z,hz,h0⟩ := T.1
    obtain ⟨b,hb,b0⟩ := tr.1
    rw [voidEq H b0 h0] at hb
    refine ⟨⟨z,(hs z).mpr ⟨hz,hb⟩,h0⟩,?_⟩
    intro r hr
    obtain ⟨rc,rv⟩ := (hs r).mp hr
    obtain ⟨n,gn,pre,u,hu,cu⟩ := T.2 r rc
    obtain ⟨_,p',u',hu',cu'⟩ := tr.atLength H rv gn.2.1
    refine ⟨n,gn,?_,?_⟩
    · intro i hi
      obtain ⟨l,hl,rl⟩ := pre i hi
      obtain ⟨k,hk,rk⟩ := p' i hi
      rw [(existsRestriction E H r i).unique rk rl] at hk
      exact ⟨l,(hs _).mpr ⟨hl,hk⟩,rl⟩
    · by_cases on : E n p
      · exact ⟨u',(hs _).mpr ⟨safe _ _ _ ⟨rv,rc,gn,on,hu',cu'⟩,hu'⟩,cu'⟩
      · exact ⟨u,(hs _).mpr ⟨hu,V.1.1.2.2.2 r n ⟨rv,gn,on⟩ u ⟨all u hu,cu⟩⟩,cu⟩
  refine ⟨s,⟨⟨⟨V.1.1.1,qs,fun u k => ((hs u).mp k).1,?_⟩,?_⟩,
    fun y hy => V.2 y (Opening.branchSub sub hy)⟩,fun r hr => (hs _).trans (and_iff_right hr)⟩
  · rintro r n ⟨hr,gn,off⟩ u ⟨hu,cu⟩
    exact (hs _).mpr ⟨hu,V.1.1.2.2.2 r n ⟨sub _ hr,gn,off⟩ u ⟨all u hu,cu⟩⟩
  · rintro r n ⟨hr,gn,on⟩ u b ⟨hu,hb,k⟩
    exact V.1.2 r n ⟨sub _ hr,gn,on⟩ u b ⟨sub _ hu,sub _ hb,k⟩


omit H hw in
def allowed (E : M → M → Prop) (c s p z i r u : M) :=
  (E u c → E u s) ∧ (E i p → (E r c → E u c) ∧ (¬ E r c → graphValue E u i z))

omit H hw in
def follows (E : M → M → Prop) (c s p z n x : M) :=
  ∀ i j r u, (E i n ∧ nextSet E i j ∧ isRestriction E x i r ∧ isRestriction E x j u) →
    allowed E c s p z i r u

private def allowedF {β : Type} (c s p z i r u : β) : Form β :=
  ((Core.mem u c).imp (Core.mem u s)) ⊓
    ((Core.mem i p).imp (((Core.mem r c).imp (Core.mem u c)) ⊓
      ((Core.mem r c).not.imp (Core.eval u i z))))

private def followsF {β : Type} (c s p z n x : β) : Form β :=
  let b := fun i : β => some (some (some (some i)))
  let i := some (some (some none))
  let j := some (some none)
  let r := some none
  Core.univ (Core.univ (Core.univ (Core.univ (
    (Core.mem i (b n) ⊓ (Core.successor i j ⊓
      (Core.restriction (b x) i r ⊓ Core.restriction (b x) j none))).imp
        (allowedF (b c) (b s) (b p) (b z) i r none)))))

omit H hw in
private theorem followsReal (E : M → M → Prop) (ρ : α → M) (c s p z n x : α) :
    Core.satisfies E (followsF c s p z n x) ρ ↔ follows E (ρ c) (ρ s) (ρ p) (ρ z) (ρ n) (ρ x) := by
  simp only [followsF,allowedF,follows,allowed,satAll,satImp,satAnd,satSucc,satMem,
    satRestr,satVal,satNot,Option.elim]

omit hw in
theorem extensionSet (F : fullTree E w w h) (c s p z : M) :
    ∃ v, incl E v h ∧ ∀ n x, word E w w n x → (E x v ↔ follows E c s p z n x) := by
  let R := fun x => ∃ n, graphOn E x n ∧ follows E c s p z n x
  let rule : Form (Option (Fin 4)) :=
    let b := fun i : Fin 4 => some (some i)
    Core.exist (Core.functionGraph (some none) none ⊓
      followsF (b 0) (b 1) (b 2) (b 3) none (some none))
  obtain ⟨v,hv⟩ := cut H h R rule ![c,s,p,z] (by
    intro x
    simp only [R,rule,satEx,satAnd,satGraph,followsReal,Option.elim]
    rfl)
  refine ⟨v,fun x hx => ((hv x).mp hx).1,?_⟩
  intro n x gx
  refine ⟨?_,fun good => (hv x).mpr ⟨(F x).mpr ⟨n,gx⟩,n,gx.2.1,good⟩⟩
  intro hx
  obtain ⟨_,m,gm,good⟩ := (hv x).mp hx
  rwa [domEq H gx.2.1 gm]

theorem limitIncl (hn : E n w) (hi : E i n) (si : nextSet E i j) : incl E j n := by
  intro b hb
  rcases (si b).mp hb with h|rfl
  · exact ((omegaOrder E H w hw).2 n hn).1 i hi b h
  · exact hi

theorem preserve {r : M} (gx : word E w w n x) (le : incl E m n) (ru : isRestriction E x m r)
    (good : follows E c s p z n x) (mw : E m w) : follows E c s p z m r := by
  rintro i j b y ⟨hi,si,rb,ry⟩
  have gi := restrOn H gx.2.1 le ru
  exact good i j b y ⟨le i hi,si,
    restrOfSub H gx.2.1 (restrOn H gi (((omegaOrder E H w hw).2 m mw).1 i hi) rb)
      (fun t ht => subRestr ru t (subRestr rb t ht)),
    restrOfSub H gx.2.1 (restrOn H gi (limitIncl H hw mw hi si) ry)
      (fun t ht => subRestr ru t (subRestr ry t ht))⟩

theorem stepIff (gx : word E w w n x) (gy : word E w w m y)
    (sn : nextSet E n m) (ru : isRestriction E y n x) (good : follows E c s p z n x) :
    follows E c s p z m y ↔ allowed E c s p z n x y := by
  constructor
  · exact fun h => h n m x y ⟨(sn n).mpr (.inr rfl),sn,ru,
      restrOfSub H gy.2.1 gy.2.1 (fun _ a => a)⟩
  · rintro h i j b r ⟨hi,si,rb,rr⟩
    rcases (sn i).mp hi with lt|rfl
    · have le : incl E n m := fun t ht => (sn t).mpr (.inl ht)
      exact good i j b r ⟨lt,si,nested H gy.2.1 rb ru
        (((omegaOrder E H w hw).2 n gx.1).1 i lt) le,
        nested H gy.2.1 rr ru (limitIncl H hw gx.1 lt si) le⟩
    · rw [nextEq H si sn] at rr
      rw [(existsRestriction E H y _).unique rb ru,
        (existsRestriction E H y m).unique rr (restrOfSub H gy.2.1 gy.2.1 (fun _ a => a))]
      exact h


theorem agree (T : treeCode E w w c) (S : strategy E w w c p s)
    (gx : word E w w n x) (hx : E x c) :
    follows E c s p z n x ↔ E x s := by
  have ord := omegaOrder E H w hw
  constructor
  · intro good
    rcases (ord.2 n gx.1).2.2.1 with hn|⟨i,hi,si⟩
    · obtain ⟨b,hb,h0⟩ := S.1.2.1.1
      rwa [voidEq H ((graphVoid gx.2.1).mpr hn) h0]
    · obtain ⟨r,rr,_⟩ := existsRestriction E H x i
      exact (good i n r x ⟨(si i).mpr (.inr rfl),si,rr,
        restrOfSub H gx.2.1 gx.2.1 (fun _ a => a)⟩).1 hx
  · rintro hs i j r u ⟨hi,si,rr,ru⟩
    have pre := (S.1.2.1.atLength H hs gx.2.1).2.1
    have mem {b l} (hl : E l n) (rb : isRestriction E x l b) : E b s := by
      obtain ⟨v,hv,rv⟩ := pre l hl
      rwa [(existsRestriction E H x l).unique rb rv]
    have rc := S.1.2.2.1 r (mem hi rr)
    have us : E u s := by
      obtain ⟨k,_,sk,gap⟩ := (ord.2 i (ord.1 n gx.1 i hi)).2.2.2.2
      rw [nextEq H sk si] at gap
      rcases (gap n gx.1).mp hi with eq|lt
      · subst j
        rwa [(existsRestriction E H x n).unique ru
          (restrOfSub H gx.2.1 gx.2.1 (fun _ a => a))]
      · exact mem lt ru
    exact ⟨fun _ => us,fun _ => ⟨fun _ => S.1.2.2.1 u us,fun k => (k rc).elim⟩⟩

omit hw in
theorem sameDigit (gx : graphOn E x n) (cu : child E w n x u) (cv : child E w n x v)
    (vu : graphValue E u n z) (vv : graphValue E v n z) : u = v := by
  obtain ⟨m,_,sn,gu,ru⟩ := cu
  obtain ⟨j,_,sj,gv,rv⟩ := cv
  rw [nextEq H sj sn] at gv
  apply graphSame H gu gv
  intro i b h
  rcases (sn i).mp ((gu.1.1 i).mpr ⟨b,h⟩) with hi|eq
  · exact valSub (subRestr rv) (atRestr ru hi h)
  · subst i
    rwa [single gu h vu]

theorem prior (T : treeCode E w w c) (hc : E y c) (ch : child E w n x y) : E x c := by
  obtain ⟨m,_,sn,gy,r⟩ := ch
  obtain ⟨u,hu,ru⟩ := (T.atLength H hc gy).2.1 n ((sn n).mpr (.inr rfl))
  rwa [(existsRestriction E H y n).unique r ru]

theorem followEdge (gx : word E w w n x) (gy : word E w w m y)
    (ch : child E w n x y) (good : follows E c s p z n x) :
    follows E c s p z m y ↔ allowed E c s p z n x y := by
  obtain ⟨i,_,si,gi,ri⟩ := ch
  rw [domEq H gi gy.2.1] at si
  exact stepIff H hw gx gy si ri good


theorem extendStrategy (F : fullTree E w w h) (T : treeCode E w w c)
    (S : strategy E w w c p s) (hz : E z w) (sub : incl E v h)
    (V : ∀ n x, word E w w n x → (E x v ↔ follows E c s p z n x)) :
    strategy E w w h p v ∧ neverErr E w c p v := by
  have ord := omegaOrder E H w hw
  have moves {x n y} (hx : E x v) (gx : word E w w n x) (hy : E y h) (ch : child E w n x y) :
      E y v ↔ allowed E c s p z n x y := by
    obtain ⟨m,gy⟩ := (F y).mp hy
    exact (V m y gy).trans (followEdge H hw gx gy ch ((V n x gx).mp hx))
  have forced {x n y} (hx : E x v) (gx : word E w w n x) (on : E n p)
      (hy : E y v) (ch : child E w n x y) :
      (E x c → E y s) ∧ (¬ E x c → graphValue E y n z) := by
    have a := (moves hx gx (sub y hy) ch).mp hy
    exact ⟨fun k => a.1 ((a.2 on).1 k),(a.2 on).2⟩
  have tree : treeCode E w w v := by
    obtain ⟨b,hb,h0⟩ := S.1.2.1.1
    have gb := (S.1.2.1.atLength H hb (emptyGraph h0)).1
    refine ⟨⟨b,(V _ _ gb).mpr (fun i _ _ _ k => (h0 i k.1).elim),h0⟩,?_⟩
    intro x hx
    obtain ⟨n,gx⟩ := (F x).mp (sub x hx)
    have good := (V _ _ gx).mp hx
    refine ⟨n,gx,?_,?_⟩
    · intro i hi
      obtain ⟨r,rr,_⟩ := existsRestriction E H x i
      have iw := ord.1 n gx.1 i hi
      have le := (ord.2 n gx.1).1 i hi
      exact ⟨r,(V i r ⟨iw,restrictSeq H gx.2 le rr⟩).mpr (preserve H hw gx le rr good iw),rr⟩
    · by_cases xc : E x c
      · have xs := (agree H hw T S gx xc).mp good
        obtain ⟨_,_,y,ys,ch⟩ := S.1.2.1.atLength H xs gx.2.1
        obtain ⟨m,gy,_⟩ := S.1.2.1.2 y ys
        exact ⟨y,(V _ _ gy).mpr ((agree H hw T S gy (S.1.2.2.1 y ys)).mpr ys),ch⟩
      · obtain ⟨m,hm,sn⟩ := hw.1.2 n gx.1
        obtain ⟨y,⟨app,gy⟩,_⟩ := ((finiteSequences E H w hw w).2 n gx.1).2 x gx.2
          |>.2.2 z hz m sn
        have ch : child E w n x y := ⟨m,hm,sn,gy.1,restrOfSub H gy.1 gx.2.1
          (fun l hl => (app l).mpr (.inl hl))⟩
        obtain ⟨k,hk,_⟩ := pairExists E H n z
        have digit : graphValue E y n z := ⟨k,(app k).mpr (.inr hk),hk⟩
        exact ⟨y,(moves hx gx ((F y).mpr ⟨m,hm,gy⟩) ch).mpr
          ⟨fun yc => (xc (prior H hw T yc ch)).elim,
            fun _ => ⟨fun a => (xc a).elim,fun _ => digit⟩⟩,ch⟩
  refine ⟨⟨⟨S.1.1,tree,sub,?_⟩,?_⟩,?_⟩
  · rintro x n ⟨hx,gx,off⟩ y ⟨hy,ch⟩
    refine (moves hx gx hy ch).mpr ⟨?_,fun on => (off on).elim⟩
    intro yc
    have xc := prior H hw T yc ch
    exact S.1.2.2.2 x n ⟨(agree H hw T S gx xc).mp ((V _ _ gx).mp hx),gx,off⟩ y ⟨yc,ch⟩
  · rintro x n ⟨hx,gx,on⟩ y r ⟨hy,hr,cy,cr⟩
    have a := forced hx gx on hy cy
    have b := forced hx gx on hr cr
    by_cases xc : E x c
    · exact S.2 x n ⟨(agree H hw T S gx xc).mp ((V _ _ gx).mp hx),gx,on⟩ y r
        ⟨a.1 xc,b.1 xc,cy,cr⟩
    · exact sameDigit H gx.2.1 cy cr (a.2 xc) (b.2 xc)
  · rintro x n y ⟨hx,xc,gx,on,hy,ch⟩
    exact S.1.2.2.1 y ((forced hx gx on hy ch).1 xc)

theorem extendWin (T : treeCode E w w c) (F : fullTree E w w h)
    (players : playersLaw E w) (ae : alternates E w e) (se : starts E e)
    (pay : ∀ y i, seqOn E w w y → firstFault E w c y i → (E y d ↔ errorWin E w c e y))
    (S : winning E w w c d p s) :
    ∃ v, winning E w w h d p v ∧ ∀ r, E r c → (E r s ↔ E r v) := by
  obtain ⟨z,hz,_⟩ := hw.1.1
  obtain ⟨v,sub,V⟩ := extensionSet H F c s p z
  obtain ⟨st,safe⟩ := extendStrategy H hw F T S.1 hz sub V
  have eq (r) (hr : E r c) : E r s ↔ E r v := by
    obtain ⟨n,gr,_⟩ := T.2 r hr
    exact (agree H hw T S.1 gr hr).symm.trans (V n r gr).symm
  refine ⟨v,⟨st,?_⟩,eq⟩
  intro y hy
  by_cases ok : branch E w w c y
  · apply S.2 y
    refine ⟨hy.1,?_⟩
    intro i hi
    obtain ⟨r,hr,rr⟩ := ok.2 i hi
    obtain ⟨u,hu,ru⟩ := hy.2 i hi
    rw [(existsRestriction E H y i).unique ru rr] at hu
    exact ⟨r,(eq r hr).mpr hu,rr⟩
  obtain ⟨i,fi⟩ := first H hw T hy.1 ok
  apply (firstWinner H hw T players ae se S.1.1.1 fi hy.1 (pay y i hy.1 fi)).mpr
  intro on
  obtain ⟨j,r,u,iw,jw,si,rr,hr,ru,nu⟩ := fi
  obtain ⟨b,hb,rb⟩ := hy.2 i iw
  obtain ⟨l,hl,rl⟩ := hy.2 j jw
  rw [(existsRestriction E H y i).unique rb rr] at hb
  rw [(existsRestriction E H y j).unique rl ru] at hl
  have le := (omegaOrder E H w hw).1
  exact nu (safe r i u ⟨hb,hr,⟨iw,restrictSeq H hy.1 (le i iw) rr⟩,on,hl,
    j,jw,si,restrOn H hy.1.1 (le j jw) ru,
    nested H hy.1.1 rr ru (fun a ha => (si a).mpr (.inl ha)) (le j jw)⟩)


omit hw in
theorem payoffExists (w b f c e : M) : ∃ d, integerPay E w b f c e d := by
  obtain ⟨R,hR,_⟩ := existsMaps E H w w
  let P := fun y => seqOn E w w y ∧ ((∃ x, E x b ∧ mapped E f x y) ∨ errorWin E w c e y)
  let rule : Form (Option (Fin 5)) :=
    InternalPlays.seqOn (some 0) (some 0) none ⊓
      (Core.exist (Core.mem none (some (some 1)) ⊓
        InternalPlays.mapped (some (some 2)) none (some none)) ⊔
        InternalPlays.errorWin (some 0) (some 3) (some 4) none)
  obtain ⟨d,hd⟩ := cut H R P rule ![w,b,f,c,e] (by
    intro y
    simp only [P,rule,satAnd,satOr,satEx,satMem,seqOnReal,mappedReal,errorWinReal,Option.elim]
    rfl)
  refine ⟨d,fun y => (hd y).trans ⟨And.right,fun k => ⟨(hR _).mpr ⟨k.1.1,?_⟩,k⟩⟩⟩
  intro z hz
  obtain ⟨i,hi,l,kl⟩ := k.1.1.2 z hz
  exact ⟨i,hi,l,k.1.2 i l ⟨z,hz,kl⟩,kl⟩

theorem errorIn (players : playersLaw E w)
    (runs : ∀ v, treeCode E w w v → ∀ u n, E u v → word E w w n u →
      ∃ y, branch E w w v y ∧ isRestriction E y n u) : errorLaw E w := by
  rintro a t b f ⟨G,emb⟩
  have C : Data E w a f := ⟨H,hw,emb⟩
  obtain ⟨c,I⟩ := makeImage C t
  have T := imageTreeValid C I G.2.1
  obtain ⟨e,_,ae,_,_,se,_⟩ := id players
  obtain ⟨h,hF,_⟩ := (finiteSequences E H w hw w).1
  have F : fullTree E w w h := hF
  obtain ⟨d,D⟩ := payoffExists H w b f c e
  obtain ⟨l,o,L,cl,O,opn⟩ := topTests H hw F T e
  have pay (y i) (gy : seqOn E w w y) (fi : firstFault E w c y i) :
      E y d ↔ errorWin E w c e y := by
    rw [D,and_iff_right gy]
    refine ⟨?_,Or.inr⟩
    rintro (⟨x,hx,k⟩|win)
    · have bx := G.2.2 x hx
      exact (legalNoFault H ((branchIff C I bx.1 gy k).mp bx) fi).elim
    · exact win
  have tr (p) : transfer E w a t b f c d h p := by
    apply transferFromInt C G I D
    refine ⟨?_,fun _ => extendWin H hw T F players ae se pay⟩
    intro v V
    have safe := noError H hw runs T players ae se pay V
    exact ⟨safe,restrictWin H hw T F V safe⟩
  refine ⟨c,e,h,d,l,o,ae,se,I,F,D,⟨hw,fullValid H hw F,
    fun y hy => fullBranch H hw F ((D y).mp hy).1⟩,L,cl,O,opn,fun p _ => tr p,?_⟩
  constructor
  · rintro ⟨p,s,S⟩
    obtain ⟨v,V,_⟩ := (tr p).2 s S
    exact ⟨p,v,V⟩
  · rintro ⟨p,v,V⟩
    obtain ⟨_,s,S,_⟩ := (tr p).1 v V
    exact ⟨p,s,S⟩


end Fault
end Meaning


namespace Meaning.RunExtension
open Recode
variable [Nonempty M] {E : M → M → Prop} {w t u n z x y r i j b : M}

/-- Before the prescribed length use the specified digit. Later take a legal digit. -/
def candidate (E : M → M → Prop) (w t u n r b : M) :=
  E b w ∧ ∃ i, graphOn E r i ∧ ((E i n ∧ graphValue E u i b) ∨
    (¬ E i n ∧ ∃ s, E s t ∧ child E w i r s ∧ graphValue E s i b))

def candidateF {β : Type} (w t u n r b : β) : Form β :=
  let a := fun l : β => some (some l)
  Core.mem b w ⊓ Core.exist (Core.functionGraph (some r) none ⊓
    ((Core.mem none (some n) ⊓ Core.eval (some u) none (some b)) ⊔
      ((Core.mem none (some n)).not ⊓ Core.exist (Core.mem none (a t) ⊓
        (InternalPlays.child (a w) (some none) (a r) none ⊓ Core.eval none (some none) (a b))))))

theorem candidateReal (E : M → M → Prop) (ρ : α → M) (w t u n r b : α) :
    Core.satisfies E (candidateF w t u n r b) ρ ↔
      candidate E (ρ w) (ρ t) (ρ u) (ρ n) (ρ r) (ρ b) := by
  simp only [candidateF,candidate,satMem,satAnd,satOr,satEx,satGraph,satVal,satNot,childReal,
    Option.elim]

def selection (E : M → M → Prop) (w t u n z r b : M) :=
  let P := candidate E w t u n r
  (P b ∧ ∀ a, E a b → ¬ P a) ∨ (¬ (∃ a, P a) ∧ b = z)

private def rule : Form (Option (Option (Fin 5))) :=
  let a := fun l : Fin 5 => some (some l)
  let P := candidateF (a 0) (a 1) (a 2) (a 3) (some none) none
  let Q := candidateF (some (a 0)) (some (a 1)) (some (a 2)) (some (a 3)) (some (some none)) none
  (P ⊓ Core.univ ((Core.mem none (some none)).imp Q.not)) ⊔
    ((Core.exist Q).not ⊓ Core.eq none (a 4))

private theorem ruleReal (E : M → M → Prop) (w t u n z r b : M) :
    instanceRel E rule ![w,t,u,n,z] r b ↔ selection E w t u n z r b := by
  simp only [rule,instanceRel,selection,satOr,satAnd,satAll,satEx,satNot,satImp,satMem,
    satEq,candidateReal,Option.elim]
  rfl

variable (H : modelsZF E) (hw : leastInductive E w)
include H hw

theorem selectUnique (t u n z r : M) : ∃! b, selection E w t u n z r b := by
  obtain ⟨a,ha⟩ := cut H w (candidate E w t u n r)
    (candidateF (some 0) (some 1) (some 2) (some 3) (some 4) none)
    (![w,t,u,n,r] : Fin 5 → M) (fun _ => candidateReal _ _ _ _ _ _ _ _)
  by_cases ne : ∃ b, candidate E w t u n r b
  · obtain ⟨l,hl⟩ := id ne
    obtain ⟨b,hb,min⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) a
      ⟨l,(ha l).mpr ⟨hl.1,hl⟩⟩
    have good := ((ha _).mp hb).2
    have first : ∀ x, E x b → ¬ candidate E w t u n r x :=
      fun x hx k => min x hx ((ha x).mpr ⟨k.1,k⟩)
    refine ⟨b,.inl ⟨good,first⟩,?_⟩
    rintro x (⟨g,m⟩|⟨bad,_⟩)
    · rcases ((omegaOrder E H w hw).2 b good.1).2.2.2.1 x g.1 with lt|eq|gt
      · exact (first x lt g).elim
      · exact eq
      · exact (m b gt good).elim
    · exact (bad ne).elim
  · refine ⟨z,.inr ⟨ne,rfl⟩,?_⟩
    rintro x (⟨g,_⟩|⟨_,e⟩)
    · exact (ne ⟨x,g⟩).elim
    · exact e

theorem recurse (t u n : M) (hz : E z w) (h0 : voidSet E z) :
    ∃ y, seqOn E w w y ∧ ∀ i, E i w → ∃ b r, graphValue E y i b ∧ isRestriction E y i r ∧
      selection E w t u n z r b := by
  obtain ⟨b,hb,_⟩ := selectUnique H hw t u n z z
  have total : ∀ i, E i w → ¬ voidSet E i → ∀ r, graphOn E r i →
      ∃! y, instanceRel E rule ![w,t,u,n,z] r y := by
    intro i _ _ r _
    simp only [ExistsUnique,ruleReal]
    exact selectUnique H hw t u n z r
  obtain ⟨y,hy,_⟩ := (omegaRecursion E H w hw rule ![w,t,u,n,z] b total).2.1
  have all (i) (hi : E i w) :
      ∃ a r, graphValue E y i a ∧ isRestriction E y i r ∧ selection E w t u n z r a := by
    obtain ⟨a,va,r,rr,k⟩ := hy.2 i hi
    refine ⟨a,r,va,rr,?_⟩
    rcases k with ⟨zero,rfl⟩|⟨_,v⟩
    · rw [voidEq H zero h0] at rr
      rwa [(existsRestriction E H y z).unique rr (zeroRestr h0 y)]
    · exact (ruleReal _ _ _ _ _ _ _ _).mp v
  refine ⟨y,⟨hy.1,?_⟩,all⟩
  intro i l vl
  obtain ⟨a,r,va,_,sel⟩ := all i ((hy.1.1.1 i).mpr ⟨l,vl⟩)
  rw [single hy.1 vl va]
  rcases sel with ⟨h,_⟩|⟨_,e⟩
  · exact h.1
  · rwa [e]

theorem runThrough (T : treeCode E w w t) (hu : E u t) (gu : word E w w n u) :
    ∃ y, branch E w w t y ∧ isRestriction E y n u := by
  obtain ⟨z,hz,h0⟩ := hw.1.1
  obtain ⟨y,gy,all⟩ := recurse H hw t u n hz h0
  have ord := omegaOrder E H w hw
  have forced : incl E u y := by
    apply graphIncl H gu.2.1
    intro i l vl
    have hi := (gu.2.1.1.1 i).mpr ⟨l,vl⟩
    have iw := ord.1 n gu.1 i hi
    obtain ⟨a,r,va,rr,sel⟩ := all i iw
    have gr := restrOn H gy.1 (ord.1 i iw) rr
    have good : candidate E w t u n r l := ⟨gu.2.2 i l vl,i,gr,.inl ⟨hi,vl⟩⟩
    have win := (Or.resolve_right sel (fun h => h.1 ⟨l,good⟩)).1
    obtain ⟨_,j,gj,k⟩ := win
    have e := domEq H gj gr
    subst j
    rcases k with ⟨_,v⟩|⟨ne,_⟩
    · rwa [single gu.2.1 vl v]
    · exact (ne hi).elim
  have ry := restrOfSub H gy.1 gu.2.1 forced
  refine ⟨y,⟨gy,?_⟩,ry⟩
  let P := fun i => ∃ r, E r t ∧ isRestriction E y i r
  let rule' : Form (Option (Fin 2)) := Core.exist
    (Core.mem none (some (some 0)) ⊓ Core.restriction (some (some 1)) (some none) none)
  refine indBy H hw P rule' ![t,y] ?_ ?_ ?_
  · intro i
    simp only [rule',P,satEx,satAnd,satMem,satRestr,Option.elim]
    rfl
  · intro b hb
    obtain ⟨v,hv,hv0⟩ := T.1
    rw [voidEq H hv0 hb] at hv
    exact ⟨b,hv,zeroRestr hb y⟩
  · rintro i j iw si ⟨r,hr,rr⟩
    have jw := closeNext H hw.1 iw si
    by_cases hi : E i n
    · obtain ⟨k,_,sk,gap⟩ := (ord.2 i iw).2.2.2.2
      rw [nextEq H sk si] at gap
      rcases (gap n gu.1).mp hi with e|lt
      · subst j
        exact ⟨u,hu,ry⟩
      · obtain ⟨v,hv,rv⟩ := (T.atLength H hu gu.2.1).2.1 j lt
        have gv := restrOn H gu.2.1 ((ord.2 n gu.1).1 j lt) rv
        exact ⟨v,hv,restrOfSub H gy.1 gv (fun b hb => forced b (subRestr rv b hb))⟩
    obtain ⟨a,q,va,rq,sel⟩ := all i iw
    rw [(existsRestriction E H y i).unique rq rr] at sel
    have gr := restrOn H gy.1 (ord.1 i iw) rr
    obtain ⟨_,_,l,hl,ch⟩ := T.atLength H hr gr
    obtain ⟨k,_,sk,gk,_⟩ := id ch
    rw [nextEq H sk si] at gk
    have ij := (si i).mpr (.inr rfl)
    obtain ⟨b,vb,_⟩ := gk.1.2 i ij
    have good : candidate E w t u n r b :=
      ⟨(T.atLength H hl gk).1.2.2 i b vb,i,gr,.inr ⟨hi,l,hl,ch,vb⟩⟩
    have win := (Or.resolve_right sel (fun h => h.1 ⟨b,good⟩)).1
    obtain ⟨_,m,gm,choice⟩ := win
    have eq := domEq H gm gr
    subst m
    obtain ⟨_,s,hs,cs,vs⟩ := choice.resolve_left (fun k => hi k.1)
    obtain ⟨v,rv,_⟩ := existsRestriction E H y j
    have cv : child E w i r v := ⟨j,jw,si,restrOn H gy.1 (ord.1 j jw) rv,
      nested H gy.1 rr rv (fun t ht => (si t).mpr (.inl ht)) (ord.1 j jw)⟩
    exact ⟨s,hs,(Fault.sameDigit H gr cv cs (atRestr rv ij va) vs) ▸ rv⟩

end Meaning.RunExtension

theorem error : Expected.error := by
  apply errorOfTransfer
  intro M _ E H w hw players
  exact Meaning.Fault.errorIn H hw players fun _ T _ _ hu gu =>
    Meaning.RunExtension.runThrough H hw T hu gu


namespace Meaning.History
open Recode
abbrev Programs := JointFoundations.FND02.Codes.Instr → TupleForm 5
variable [Nonempty M] {E : M → M → Prop} {w z t x y i j n m u v a b g : M}
  {P : Programs}

def pack (E : M → M → Prop) (P : Programs) (w a b y : M) :=
  Core.satisfies E (P .pair) ![w,a,b,a,y]

structure Setup (E : M → M → Prop) [Nonempty M] (P : Programs) (w z : M) : Prop where
  H : modelsZF E
  hw : leastInductive E w
  hz : E z w
  h0 : voidSet E z
  total : ∀ a b, E a w → E b w → ∃ y, E y w ∧ pack E P w a b y
  bij : ∀ a b c d y v, E a w → E b w → E c w → E d w →
    pack E P w a b y → pack E P w c d v → (y = v ↔ a = c ∧ b = d)

theorem setupExists (H : modelsZF E) (hw : leastInductive E w) : ∃ P z, Setup E P w z := by
  obtain ⟨P,ok⟩ := internalCodes.{u}
  obtain ⟨D,laws,rep,_⟩ := ok E H w hw
  refine ⟨P,D.ops.zero.val,H,hw,D.ops.zero.property,laws.empty,?_,?_⟩
  · intro a b ha hb
    let i : JointFoundations.FND02.Codes.Num E w := ⟨a,ha⟩
    let j : JointFoundations.FND02.Codes.Num E w := ⟨b,hb⟩
    exact ⟨_,(D.ops.pair i j).property,(rep .pair i j i _).mpr rfl⟩
  · intro a b c d y v ha hb hc hd py pv
    let i : JointFoundations.FND02.Codes.Num E w := ⟨a,ha⟩
    let j : JointFoundations.FND02.Codes.Num E w := ⟨b,hb⟩
    let r : JointFoundations.FND02.Codes.Num E w := ⟨c,hc⟩
    let s : JointFoundations.FND02.Codes.Num E w := ⟨d,hd⟩
    rw [(rep .pair i j i _).mp py,(rep .pair r s r _).mp pv]
    change (D.ops.pair i j).val = (D.ops.pair r s).val ↔ _
    constructor
    · intro h
      have e : D.ops.pair i j = D.ops.pair r s := Subtype.ext h
      have hi := (laws.fst i j).symm.trans ((congrArg D.ops.left e).trans (laws.fst r s))
      have hj := (laws.snd i j).symm.trans ((congrArg D.ops.right e).trans (laws.snd r s))
      exact ⟨congrArg Subtype.val hi,congrArg Subtype.val hj⟩
    · rintro ⟨h,k⟩
      rw [show i = r from Subtype.ext h,show j = s from Subtype.ext k]

/-- Scan the word from the empty prefix, storing a code at every length. -/
def scan (E : M → M → Prop) (P : Programs) (w z n x y : M) :=
  ∃ m g, E m w ∧ nextSet E n m ∧ seqOn E w m g ∧
    graphValue E g z z ∧ graphValue E g n y ∧
    ∀ i j, E i n ∧ nextSet E i j → ∃ a b c, graphValue E g i a ∧ graphValue E x i b ∧
      graphValue E g j c ∧ pack E P w a b c

def stepF (P : Programs) (w g x i j : α) : Form α :=
  let l := fun q : α => some (some (some q))
  let a := some (some none)
  let b := some none
  Core.exist (Core.exist (Core.exist (Core.eval (l g) (l i) a ⊓
    (Core.eval (l x) (l i) b ⊓ (Core.eval (l g) (l j) none ⊓
      JointFoundations.FND02.Codes.call P .pair (l w) a b a none)))))

def scanF (P : Programs) (w z n x y : α) : Form α :=
  let l := fun q : α => some (some q)
  let m := some none
  Core.exist (Core.exist (Core.mem m (l w) ⊓ (Core.successor (l n) m ⊓
    (InternalPlays.seqOn (l w) m none ⊓ (Core.eval none (l z) (l z) ⊓
    (Core.eval none (l n) (l y) ⊓ Core.univ (Core.univ
      ((Core.mem (some none) (some (some (l n))) ⊓ Core.successor (some none) none).imp
        (stepF P (some (some (l w))) (some (some none)) (some (some (l x))) (some none) none)))))))))

theorem scanReal (E : M → M → Prop) (P : Programs) (ρ : α → M) (w z n x y : α) :
    Core.satisfies E (scanF P w z n x y) ρ ↔ scan E P (ρ w) (ρ z) (ρ n) (ρ x) (ρ y) := by
  simp only [scanF,stepF,scan,pack,satEx,satAnd,satAll,satImp,satMem,satSucc,seqOnReal,
    satVal,JointFoundations.FND02.Codes.call_clause,Option.elim]

variable (C : Setup E P w z)
include C

theorem scanBound (k : scan E P w z n x y) : E y w := by
  obtain ⟨_,_,_,_,g,_,v,_⟩ := k
  exact g.2 _ _ v

theorem scanZero (x : M) : scan E P w z z x z := by
  obtain ⟨m,hm,sz⟩ := C.hw.1.2 z C.hz
  have empty : finiteSeq E w z z :=
    ⟨emptyGraph C.h0,by rintro _ _ ⟨u,hu,_⟩; exact (C.h0 _ hu).elim⟩
  obtain ⟨g,⟨app,gg⟩,_⟩ := ((finiteSequences E C.H w C.hw w).2 z C.hz).2 z empty
    |>.2.2 z C.hz m sz
  obtain ⟨k,hk,_⟩ := pairExists E C.H z z
  have v : graphValue E g z z := ⟨k,(app k).mpr (.inr hk),hk⟩
  exact ⟨m,g,hm,sz,gg,v,v,fun i _ h => (C.h0 i h.1).elim⟩

theorem scanStep (hn : E n w) (sn : nextSet E n m) (gx : seqOn E w m x)
    (ru : isRestriction E x n u) (vb : graphValue E x n b)
    (k : scan E P w z n u a) (py : pack E P w a b y) (yw : E y w) :
    scan E P w z m x y := by
  obtain ⟨j,g,hwj,sj,gg,vz,va,steps⟩ := k
  have eq := nextEq C.H sj sn
  subst j
  obtain ⟨l,hl,sl⟩ := C.hw.1.2 m hwj
  obtain ⟨r,⟨app,gr⟩,_⟩ := ((finiteSequences E C.H w C.hw w).2 m hwj).2 g gg
    |>.2.2 y yw l sl
  have sub : incl E g r := fun t ht => (app t).mpr (.inl ht)
  obtain ⟨q,hq,_⟩ := pairExists E C.H m y
  have vy : graphValue E r m y := ⟨q,(app q).mpr (.inr hq),hq⟩
  refine ⟨l,r,hl,sl,gr,valSub sub vz,vy,?_⟩
  rintro i j ⟨hi,si⟩
  rcases (sn i).mp hi with lt|rfl
  · obtain ⟨d,e,f,vd,ve,vf,hf⟩ := steps i j ⟨lt,si⟩
    exact ⟨d,e,f,valSub sub vd,valSub (subRestr ru) ve,valSub sub vf,hf⟩
  · rw [nextEq C.H si sn]
    exact ⟨a,b,y,valSub sub va,vb,vy,py⟩

theorem scanBack (hn : E n w) (sn : nextSet E n m)
    (gx : seqOn E w m x) (ru : isRestriction E x n u) (vb : graphValue E x n b)
    (k : scan E P w z m x y) : ∃ a, scan E P w z n u a ∧ pack E P w a b y := by
  obtain ⟨l,g,_,sl,gg,vz,vy,steps⟩ := k
  have mw := closeNext C.H C.hw.1 hn sn
  have nm := (sn n).mpr (.inr rfl)
  obtain ⟨a,d,c,va,vd,vc,hp⟩ := steps n m ⟨nm,sn⟩
  rw [single gg.1 vc vy,single gx.1 vd vb] at hp
  obtain ⟨r,rr,_⟩ := existsRestriction E C.H g m
  have le : incl E m l := fun t ht => (sl t).mpr (.inl ht)
  have zw := Opening.zeroIndex (show Opening.Context E w w z from ⟨C.H,C.hw,C.hz⟩)
    (.inl ⟨hn,sn⟩) C.h0
  refine ⟨a,⟨m,r,mw,sn,restrictSeq C.H gg le rr,atRestr rr zw vz,atRestr rr nm va,?_⟩,?_⟩
  · rintro i j ⟨hi,si⟩
    have im := (sn _).mpr (.inl hi)
    have jm := (Opening.succLT (show Opening.Context E w w z from ⟨C.H,C.hw,C.hz⟩)
      ((omegaOrder E C.H w C.hw).1 n hn i hi) hn si sn).mpr hi
    obtain ⟨a',b',c',ga,xb,gc,p⟩ := steps i j ⟨im,si⟩
    exact ⟨a',b',c',atRestr rr im ga,atRestr ru hi xb,atRestr rr jm gc,p⟩
  · exact hp


omit C in
def level (E : M → M → Prop) (P : Programs) (w z n : M) :=
  ∀ x, seqOn E w n x → ∃ y, scan E P w z n x y ∧
    ∀ u v, seqOn E w n u ∧ scan E P w z n u v → (x = u ↔ y = v)

private def levelF (P : Programs) (w z n : α) : Form α :=
  let l := fun i : α => some (some i)
  let a := fun i : α => some (some (l i))
  Core.univ ((InternalPlays.seqOn (some w) (some n) none).imp
    (Core.exist (scanF P (l w) (l z) (l n) (some none) none ⊓
      Core.univ (Core.univ
        ((InternalPlays.seqOn (a w) (a n) (some none) ⊓
          scanF P (a w) (a z) (a n) (some none) none).imp
            ((Core.eq (some (some (some none))) (some none)).iff
              (Core.eq (some (some none)) none)))))))

omit C in
theorem levelReal (E : M → M → Prop) (P : Programs) (ρ : α → M) (w z n : α) :
    Core.satisfies E (levelF P w z n) ρ ↔ level E P (ρ w) (ρ z) (ρ n) := by
  simp only [levelF,level,satAll,satEx,satAnd,satImp,satIff,satEq,seqOnReal,scanReal,Option.elim]

theorem stepLevel (hn : E n w) (sn : nextSet E n m) (ih : level E P w z n) :
    level E P w z m := by
  intro x gx
  have nm := (sn n).mpr (.inr rfl)
  have le : incl E n m := fun i hi => (sn i).mpr (.inl hi)
  have mw := closeNext C.H C.hw.1 hn sn
  obtain ⟨r,rr,_⟩ := existsRestriction E C.H x n
  have gr := restrictSeq C.H gx le rr
  obtain ⟨b,vb,_⟩ := gx.1.1.2 n nm
  obtain ⟨a,ka,unique⟩ := ih r gr
  have aw := scanBound C ka
  have bw := gx.2 n b vb
  obtain ⟨y,yw,py⟩ := C.total a b aw bw
  refine ⟨y,scanStep C hn sn gx rr vb ka py yw,?_⟩
  rintro u v ⟨gu,kv⟩
  obtain ⟨l,rl,_⟩ := existsRestriction E C.H u n
  have gl := restrictSeq C.H gu le rl
  obtain ⟨d,vd,_⟩ := gu.1.1.2 n nm
  obtain ⟨c,kc,pv⟩ := scanBack C hn sn gu rl vd kv
  have pair := C.bij a b c d y v aw bw (scanBound C kc) (gu.2 n d vd) py pv
  rw [pair,← unique l c ⟨gl,kc⟩]
  constructor
  · rintro rfl
    exact ⟨(existsRestriction E C.H x n).unique rr rl,single gx.1 vb vd⟩
  · rintro ⟨eq,bd⟩
    subst l d
    exact Fault.sameDigit C.H gr.1 ⟨m,mw,sn,gx.1,rr⟩ ⟨m,mw,sn,gu.1,rl⟩ vb vd

theorem allLevels : ∀ n, E n w → level E P w z n := by
  refine indBy C.H C.hw (level E P w z) (levelF P (some 0) (some 1) none)
    ![w,z] (fun _ => levelReal _ _ _ _ _ _) ?_ (fun _ _ => stepLevel C)
  intro i hi
  rw [voidEq C.H hi C.h0]
  intro x gx
  refine ⟨z,scanZero C x,?_⟩
  rintro u v ⟨gu,_,_,_,_,gg,vz,vv,_⟩
  exact iff_of_true (voidEq C.H ((graphVoid gx.1).mpr C.h0) ((graphVoid gu.1).mpr C.h0))
    (single gg.1 vz vv)

omit C in
def number (E : M → M → Prop) (P : Programs) (w z x y : M) :=
  ∃ n a, word E w w n x ∧ scan E P w z n x a ∧ pack E P w n a y

private def numberF (P : Programs) : Form (Option (Option (Fin 2))) :=
  let w := some (some (some (some 0)))
  let z := some (some (some (some 1)))
  let x := some (some (some none))
  let y := some (some none)
  let n := some none
  Core.exist (Core.exist (InternalPlays.word w w n x ⊓
    (scanF P w z n x none ⊓ JointFoundations.FND02.Codes.call P .pair w n none n y)))

omit C in
private theorem numberReal (E : M → M → Prop) (P : Programs) (w z x y : M) :
    instanceRel E (numberF P) ![w,z] x y ↔ number E P w z x y := by
  simp only [instanceRel,numberF,number,satEx,satAnd,wordReal,scanReal,pack,
    JointFoundations.FND02.Codes.call_clause,Option.elim]
  rfl


theorem numberIff (hx : number E P w z x y) (hu : number E P w z u v) :
    x = u ↔ y = v := by
  obtain ⟨n,a,gx,ka,py⟩ := hx
  obtain ⟨m,b,gu,kb,pv⟩ := hu
  rw [C.bij n a m b y v gx.1 (scanBound C ka) gu.1 (scanBound C kb) py pv]
  have same : n = m → (x = u ↔ a = b) := by
    intro eq
    subst m
    obtain ⟨k,_,uniq⟩ := allLevels C n gx.1 x gx.2
    rw [← (uniq x a ⟨gx.2,ka⟩).mp rfl]
    exact uniq u b ⟨gu.2,kb⟩
  constructor
  · intro e
    have eq := domEq C.H (e ▸ gx.2.1 : graphOn E u n) gu.2.1
    exact ⟨eq,(same eq).mp e⟩
  · exact fun h => (same h.1).mpr h.2

theorem enumerate (ht : fullTree E w w t) :
    ∃ f, finiteSeq E w t f ∧ ∀ x y i, graphValue E f x i → graphValue E f y i → x = y := by
  have total (x) (hx : E x t) : ∃! y, number E P w z x y := by
    obtain ⟨n,gx⟩ := (ht x).mp hx
    obtain ⟨a,ka,_⟩ := allLevels C n gx.1 x gx.2
    obtain ⟨y,_,py⟩ := C.total n a gx.1 (scanBound C ka)
    have good : number E P w z x y := ⟨n,a,gx,ka,py⟩
    exact ⟨y,good,fun v hv => (numberIff C hv good).mp rfl⟩
  obtain ⟨f,gf,hf⟩ := graphOfFormula C.H t _ (numberF P) ![w,z] (numberReal E P w z) total
  refine ⟨f,⟨gf,?_⟩,?_⟩
  · intro x y h
    obtain ⟨n,a,gx,ka,py⟩ := ((hf _ _).mp h).2
    have aw := scanBound C ka
    obtain ⟨v,hv,pv⟩ := C.total n a gx.1 aw
    rwa [(C.bij n a n a y v gx.1 aw gx.1 aw py pv).mpr ⟨rfl,rfl⟩]
  · intro x y i hx hy
    exact (numberIff C ((hf _ _).mp hx).2 ((hf _ _).mp hy).2).mpr rfl


end Meaning.History


theorem coding : Expected.coding := by
  apply codingOfEnumeration
  intro M _ E H w hw t ht
  obtain ⟨P,z,C⟩ := Meaning.History.setupExists H hw
  exact Meaning.History.enumerate C ht

end PC2D1.FND06.InternalPlays
