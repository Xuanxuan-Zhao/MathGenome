import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09d2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import Batteries.Tactic.OpenPrivate

/-!
FND06-D01-09d2. We apply the marking argument of C06-02 directly to
synchronized positions (s,t) in the product of the two full word sets D,L.
The player whose turns form q is II. On those turns II chooses the letter
before I supplies the label. Elsewhere I chooses both. All ranks, tests,
private histories and strategies are sets in the given interpretation.
The F suffix denotes a membership formula and Real proves its semantics.
-/

universe u
namespace PC2D1.FND06.ProjectionGame
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open InternalPlays.Meaning Recode OpenGame
open private satAll satEx satImp satIff satAnd satOr satNot satMem satEq satEmpty satSucc satSub satGraph satVal satRestr satPair from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
open private extSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut restrOn valSub voidEq nextEq closeNext restrOfSub indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private smaller decideSide realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {w X G T D L A q p h f d i j s r n m k x y c z t a b v l U P μ η B : M}

def sl (E : M → M → Prop) (x n s : M) :=
  Homogeneity.cut E x n s
def slF {α : Type} (x n s : α) : Form α :=
  ((Core.functionGraph s n) ⊓ (Core.subset s x))
theorem slReal {α : Type} (E : M → M → Prop) (ρ : α → M) (x n s : α) :
    Core.satisfies E (slF x n s) ρ ↔ sl E (ρ x) (ρ n) (ρ s) := by
  simp only [sl, slF, Option.elim, satAnd, satGraph, satSub]
  <;> rfl

def atNode (E : M → M → Prop) (s t p i : M) :=
  (∃ a, (∃ b, (∃ c, ((graphValue E s i a) ∧ ((graphValue E t i b) ∧ ((graphValue E p i c) ∧ (kuratowski E a b c)))))))
def atNodeF {α : Type} (s t p i : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.eval (some (some (some s))) (some (some (some i))) (some (some none))) ⊓ ((Core.eval (some (some (some t))) (some (some (some i))) (some none)) ⊓ ((Core.eval (some (some (some p))) (some (some (some i))) none) ⊓ (Core.pair (some (some none)) (some none) none)))))))
theorem atNodeReal {α : Type} (E : M → M → Prop) (ρ : α → M) (s t p i : α) :
    Core.satisfies E (atNodeF s t p i) ρ ↔ atNode E (ρ s) (ρ t) (ρ p) (ρ i) := by
  simp only [atNode, atNodeF, Option.elim, satAnd, satEx, satPair, satVal]
  <;> rfl

def hit (E : M → M → Prop) (T n s t : M) :=
  Homogeneity.node E T n s t
def hitF {α : Type} (T n s t : α) : Form α :=
  (Core.exist ((Core.mem none (some T)) ⊓ ((Core.functionGraph none (some n)) ⊓ (Core.univ ((Core.mem none (some (some n))).imp (atNodeF (some (some s)) (some (some t)) (some none) none))))))
theorem hitReal {α : Type} (E : M → M → Prop) (ρ : α → M) (T n s t : α) :
    Core.satisfies E (hitF T n s t) ρ ↔ hit E (ρ T) (ρ n) (ρ s) (ρ t) := by
  simp only [hit, hitF, Option.elim, atNodeReal, satAll, satAnd, satEx, satGraph, satImp, satMem]
  <;> rfl

def proj (E : M → M → Prop) (w X G T x : M) :=
  Homogeneity.projects E w X G T x
def projF {α : Type} (w X G T x : α) : Form α :=
  ((InternalPlays.seqOn X w x) ⊓ (Core.exist ((InternalPlays.seqOn (some G) (some w) none) ⊓ (Core.univ ((Core.mem none (some (some w))).imp (Core.exist (Core.exist ((slF (some (some (some (some x)))) (some (some none)) (some none)) ⊓ ((slF (some (some (some none))) (some (some none)) none) ⊓ (hitF (some (some (some (some T)))) (some (some none)) (some none) none))))))))))
theorem projReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w X G T x : α) :
    Core.satisfies E (projF w X G T x) ρ ↔ proj E (ρ w) (ρ X) (ρ G) (ρ T) (ρ x) := by
  simp only [proj, projF, Option.elim, InternalPlays.seqOnReal, hitReal, satAll, satAnd, satEx, satImp, satMem, slReal]
  <;> rfl

def early (E : M → M → Prop) (f j s t : M) :=
  (∃ i, (∃ y, ((E i j) ∧ ((graphValue E f i y) ∧ (graphValue E y s t)))))
def earlyF {α : Type} (f j s t : α) : Form α :=
  (Core.exist (Core.exist ((Core.mem (some none) (some (some j))) ⊓ ((Core.eval (some (some f)) (some none) none) ⊓ (Core.eval none (some (some s)) (some (some t)))))))
theorem earlyReal {α : Type} (E : M → M → Prop) (ρ : α → M) (f j s t : α) :
    Core.satisfies E (earlyF f j s t) ρ ↔ early E (ρ f) (ρ j) (ρ s) (ρ t) := by
  simp only [early, earlyF, Option.elim, satAnd, satEx, satMem, satVal]
  <;> rfl

/-- II can force every matching continuation into an earlier stage. A missing label makes the universal test vacuous. -/
def trap (E : M → M → Prop) (w D L q f j n s t a : M) :=
  (∀ r, ((E r D) → ((child E w n s r) → (((E n q) → (graphValue E r n a)) → (∀ v, ((E v L) → ((child E w n t v) → (early E f j r v))))))))
def trapF {α : Type} (w D L q f j n s t a : α) : Form α :=
  (Core.univ ((Core.mem none (some D)).imp ((InternalPlays.child (some w) (some n) (some s) none).imp (((Core.mem (some n) (some q)).imp (Core.eval none (some n) (some a))).imp (Core.univ ((Core.mem none (some (some L))).imp ((InternalPlays.child (some (some w)) (some (some n)) (some (some t)) none).imp (earlyF (some (some f)) (some (some j)) (some none) none))))))))
theorem trapReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w D L q f j n s t a : α) :
    Core.satisfies E (trapF w D L q f j n s t a) ρ ↔ trap E (ρ w) (ρ D) (ρ L) (ρ q) (ρ f) (ρ j) (ρ n) (ρ s) (ρ t) (ρ a) := by
  simp only [trap, trapF, Option.elim, InternalPlays.childReal, earlyReal, satAll, satImp, satMem, satVal]
  <;> rfl

/-- Retain previous marks, mark violations of T, and add positions where II can force progress. -/
def mark (E : M → M → Prop) (w X T D L q f j s t : M) :=
  ((early E f j s t) ∨ (∃ n, ((word E w X n s) ∧ ((¬ (hit E T n s t)) ∨ (∃ a, ((E a X) ∧ (trap E w D L q f j n s t a)))))))
def markF {α : Type} (w X T D L q f j s t : α) : Form α :=
  ((earlyF f j s t) ⊔ (Core.exist ((InternalPlays.word (some w) (some X) none (some s)) ⊓ (((hitF (some T) none (some s) (some t)).not) ⊔ (Core.exist ((Core.mem none (some (some X))) ⊓ (trapF (some (some w)) (some (some D)) (some (some L)) (some (some q)) (some (some f)) (some (some j)) (some none) (some (some s)) (some (some t)) none)))))))
theorem markReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w X T D L q f j s t : α) :
    Core.satisfies E (markF w X T D L q f j s t) ρ ↔ mark E (ρ w) (ρ X) (ρ T) (ρ D) (ρ L) (ρ q) (ρ f) (ρ j) (ρ s) (ρ t) := by
  simp only [mark, markF, Option.elim, InternalPlays.wordReal, earlyReal, hitReal, satAnd, satEx, satMem, satNot, satOr, trapReal]
  <;> rfl

def entry (E : M → M → Prop) (w X T D L q f j e : M) :=
  (∃ s, (∃ t, ((kuratowski E s t e) ∧ ((E s D) ∧ ((E t L) ∧ (mark E w X T D L q f j s t))))))
def entryF {α : Type} (w X T D L q f j e : α) : Form α :=
  (Core.exist (Core.exist ((Core.pair (some none) none (some (some e))) ⊓ ((Core.mem (some none) (some (some D))) ⊓ ((Core.mem none (some (some L))) ⊓ (markF (some (some w)) (some (some X)) (some (some T)) (some (some D)) (some (some L)) (some (some q)) (some (some f)) (some (some j)) (some none) none))))))
theorem entryReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w X T D L q f j e : α) :
    Core.satisfies E (entryF w X T D L q f j e) ρ ↔ entry E (ρ w) (ρ X) (ρ T) (ρ D) (ρ L) (ρ q) (ρ f) (ρ j) (ρ e) := by
  simp only [entry, entryF, Option.elim, markReal, satAnd, satEx, satMem, satPair]
  <;> rfl

def stageLaw (E : M → M → Prop) (w X T D L q f j y : M) :=
  (∀ e, ((E e y) ↔ (entry E w X T D L q f j e)))
def stageLawF {α : Type} (w X T D L q f j y : α) : Form α :=
  (Core.univ ((Core.mem none (some y)).iff (entryF (some w) (some X) (some T) (some D) (some L) (some q) (some f) (some j) none)))
theorem stageLawReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w X T D L q f j y : α) :
    Core.satisfies E (stageLawF w X T D L q f j y) ρ ↔ stageLaw E (ρ w) (ρ X) (ρ T) (ρ D) (ρ L) (ρ q) (ρ f) (ρ j) (ρ y) := by
  simp only [stageLaw, stageLawF, Option.elim, entryReal, satAll, satIff, satMem]
  <;> rfl

def seenAt (E : M → M → Prop) (f s t i : M) :=
  (∃ y, ((graphValue E f i y) ∧ (graphValue E y s t)))
def seenAtF {α : Type} (f s t i : α) : Form α :=
  (Core.exist ((Core.eval (some f) (some i) none) ⊓ (Core.eval none (some s) (some t))))
theorem seenAtReal {α : Type} (E : M → M → Prop) (ρ : α → M) (f s t i : α) :
    Core.satisfies E (seenAtF f s t i) ρ ↔ seenAt E (ρ f) (ρ s) (ρ t) (ρ i) := by
  simp only [seenAt, seenAtF, Option.elim, satAnd, satEx, satVal]
  <;> rfl

/-- The reply works at every stage at which this position is marked. -/
def drops (E : M → M → Prop) (w D L q h f n s a t : M) :=
  (∀ i, ((E i h) → ((seenAt E f s t i) → (trap E w D L q f i n s t a))))
def dropsF {α : Type} (w D L q h f n s a t : α) : Form α :=
  (Core.univ ((Core.mem none (some h)).imp ((seenAtF (some f) (some s) (some t) none).imp (trapF (some w) (some D) (some L) (some q) (some f) none (some n) (some s) (some t) (some a)))))
theorem dropsReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w D L q h f n s a t : α) :
    Core.satisfies E (dropsF w D L q h f n s a t) ρ ↔ drops E (ρ w) (ρ D) (ρ L) (ρ q) (ρ h) (ρ f) (ρ n) (ρ s) (ρ a) (ρ t) := by
  simp only [drops, dropsF, Option.elim, satAll, satImp, satMem, seenAtReal, trapReal]
  <;> rfl

def negative (E : M → M → Prop) (w D L q h f n s P a b : M) :=
  (∀ t, ((E t b) ↔ ((E t P) ∧ (¬ (drops E w D L q h f n s a t)))))
def negativeF {α : Type} (w D L q h f n s P a b : α) : Form α :=
  (Core.univ ((Core.mem none (some b)).iff ((Core.mem none (some P)) ⊓ ((dropsF (some w) (some D) (some L) (some q) (some h) (some f) (some n) (some s) (some a) none).not))))
theorem negativeReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w D L q h f n s P a b : α) :
    Core.satisfies E (negativeF w D L q h f n s P a b) ρ ↔ negative E (ρ w) (ρ D) (ρ L) (ρ q) (ρ h) (ρ f) (ρ n) (ρ s) (ρ P) (ρ a) (ρ b) := by
  simp only [negative, negativeF, Option.elim, dropsReal, satAll, satAnd, satIff, satMem, satNot]
  <;> rfl

def indexed (E : M → M → Prop) (w D L q h f n s P g i b : M) :=
  (∃ a, ((graphValue E g a i) ∧ (negative E w D L q h f n s P a b)))
def indexedF {α : Type} (w D L q h f n s P g i b : α) : Form α :=
  (Core.exist ((Core.eval (some g) none (some i)) ⊓ (negativeF (some w) (some D) (some L) (some q) (some h) (some f) (some n) (some s) (some P) none (some b))))
theorem indexedReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w D L q h f n s P g i b : α) :
    Core.satisfies E (indexedF w D L q h f n s P g i b) ρ ↔ indexed E (ρ w) (ρ D) (ρ L) (ρ q) (ρ h) (ρ f) (ρ n) (ρ s) (ρ P) (ρ g) (ρ i) (ρ b) := by
  simp only [indexed, indexedF, Option.elim, negativeReal, satAnd, satEx, satVal]
  <;> rfl

def demand (E : M → M → Prop) (w G T D L q h f n s a b : M) :=
  (∀ t, ((E t b) ↔ ((seqOn E G n t) ∧ ((hit E T n s t) ∧ (drops E w D L q h f n s a t)))))
def demandF {α : Type} (w G T D L q h f n s a b : α) : Form α :=
  (Core.univ ((Core.mem none (some b)).iff ((InternalPlays.seqOn (some G) (some n) none) ⊓ ((hitF (some T) (some n) (some s) none) ⊓ (dropsF (some w) (some D) (some L) (some q) (some h) (some f) (some n) (some s) (some a) none)))))
theorem demandReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w G T D L q h f n s a b : α) :
    Core.satisfies E (demandF w G T D L q h f n s a b) ρ ↔ demand E (ρ w) (ρ G) (ρ T) (ρ D) (ρ L) (ρ q) (ρ h) (ρ f) (ρ n) (ρ s) (ρ a) (ρ b) := by
  simp only [demand, demandF, Option.elim, InternalPlays.seqOnReal, dropsReal, hitReal, satAll, satAnd, satIff, satMem]
  <;> rfl

def large (E : M → M → Prop) (w G T D L q h f μ n s a : M) :=
  (∃ U, (∃ b, ((graphValue E μ s U) ∧ ((E b U) ∧ (demand E w G T D L q h f n s a b)))))
def largeF {α : Type} (w G T D L q h f μ n s a : α) : Form α :=
  (Core.exist (Core.exist ((Core.eval (some (some μ)) (some (some s)) (some none)) ⊓ ((Core.mem none (some none)) ⊓ (demandF (some (some w)) (some (some G)) (some (some T)) (some (some D)) (some (some L)) (some (some q)) (some (some h)) (some (some f)) (some (some n)) (some (some s)) (some (some a)) none)))))
theorem largeReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w G T D L q h f μ n s a : α) :
    Core.satisfies E (largeF w G T D L q h f μ n s a) ρ ↔ large E (ρ w) (ρ G) (ρ T) (ρ D) (ρ L) (ρ q) (ρ h) (ρ f) (ρ μ) (ρ n) (ρ s) (ρ a) := by
  simp only [large, largeF, Option.elim, demandReal, satAnd, satEx, satMem, satVal]
  <;> rfl

def allowed (E : M → M → Prop) (w G T D L q h f μ r : M) :=
  (∀ n, (∀ s, ((E n w) → ((child E w n s r) → (∃ a, ((graphValue E r n a) ∧ (large E w G T D L q h f μ n s a)))))))
def allowedF {α : Type} (w G T D L q h f μ r : α) : Form α :=
  (Core.univ (Core.univ ((Core.mem (some none) (some (some w))).imp ((InternalPlays.child (some (some w)) (some none) none (some (some r))).imp (Core.exist ((Core.eval (some (some (some r))) (some (some none)) none) ⊓ (largeF (some (some (some w))) (some (some (some G))) (some (some (some T))) (some (some (some D))) (some (some (some L))) (some (some (some q))) (some (some (some h))) (some (some (some f))) (some (some (some μ))) (some (some none)) (some none) none)))))))
theorem allowedReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w G T D L q h f μ r : α) :
    Core.satisfies E (allowedF w G T D L q h f μ r) ρ ↔ allowed E (ρ w) (ρ G) (ρ T) (ρ D) (ρ L) (ρ q) (ρ h) (ρ f) (ρ μ) (ρ r) := by
  simp only [allowed, allowedF, Option.elim, InternalPlays.childReal, largeReal, satAll, satAnd, satEx, satImp, satMem, satVal]
  <;> rfl

def ask (E : M → M → Prop) (w G T D L q h f x n b : M) :=
  (∃ s, (∃ a, ((isRestriction E x n s) ∧ ((graphValue E x n a) ∧ (demand E w G T D L q h f n s a b)))))
def askF {α : Type} (w G T D L q h f x n b : α) : Form α :=
  (Core.exist (Core.exist ((Core.restriction (some (some x)) (some (some n)) (some none)) ⊓ ((Core.eval (some (some x)) (some (some n)) none) ⊓ (demandF (some (some w)) (some (some G)) (some (some T)) (some (some D)) (some (some L)) (some (some q)) (some (some h)) (some (some f)) (some (some n)) (some none) none (some (some b)))))))
theorem askReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w G T D L q h f x n b : α) :
    Core.satisfies E (askF w G T D L q h f x n b) ρ ↔ ask E (ρ w) (ρ G) (ρ T) (ρ D) (ρ L) (ρ q) (ρ h) (ρ f) (ρ x) (ρ n) (ρ b) := by
  simp only [ask, askF, Option.elim, demandReal, satAnd, satEx, satRestr, satVal]
  <;> rfl

def along (E : M → M → Prop) (w f x z i : M) :=
  (∃ n, (∃ s, (∃ t, ((E n w) ∧ ((isRestriction E x n s) ∧ ((isRestriction E z n t) ∧ (seenAt E f s t i)))))))
def alongF {α : Type} (w f x z i : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.mem (some (some none)) (some (some (some w)))) ⊓ ((Core.restriction (some (some (some x))) (some (some none)) (some none)) ⊓ ((Core.restriction (some (some (some z))) (some (some none)) none) ⊓ (seenAtF (some (some (some f))) (some none) none (some (some (some i))))))))))
theorem alongReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w f x z i : α) :
    Core.satisfies E (alongF w f x z i) ρ ↔ along E (ρ w) (ρ f) (ρ x) (ρ z) (ρ i) := by
  simp only [along, alongF, Option.elim, satAnd, satEx, satMem, satRestr, seenAtReal]
  <;> rfl

def safe (E : M → M → Prop) (L w f j n r t v : M) :=
  ((E v L) ∧ ((child E w n t v) ∧ (¬ (early E f j r v))))
def safeF {α : Type} (L w f j n r t v : α) : Form α :=
  ((Core.mem v L) ⊓ ((InternalPlays.child w n t v) ⊓ ((earlyF f j r v).not)))
theorem safeReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w f j n r t v : α) :
    Core.satisfies E (safeF L w f j n r t v) ρ ↔ safe E (ρ L) (ρ w) (ρ f) (ρ j) (ρ n) (ρ r) (ρ t) (ρ v) := by
  simp only [safe, safeF, Option.elim, InternalPlays.childReal, earlyReal, satAnd, satMem, satNot]
  <;> rfl

def pick (E : M → M → Prop) (L w f j c n r t v : M) :=
  ((safe E L w f j n r t v) ∧ (∃ Y, ((∀ u, ((E u Y) ↔ (safe E L w f j n r t u))) ∧ (graphValue E c Y v))))
def pickF {α : Type} (L w f j c n r t v : α) : Form α :=
  ((safeF L w f j n r t v) ⊓ (Core.exist ((Core.univ ((Core.mem none (some none)).iff (safeF (some (some L)) (some (some w)) (some (some f)) (some (some j)) (some (some n)) (some (some r)) (some (some t)) none))) ⊓ (Core.eval (some c) none (some v)))))
theorem pickReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w f j c n r t v : α) :
    Core.satisfies E (pickF L w f j c n r t v) ρ ↔ pick E (ρ L) (ρ w) (ρ f) (ρ j) (ρ c) (ρ n) (ρ r) (ρ t) (ρ v) := by
  simp only [pick, pickF, Option.elim, safeReal, satAll, satAnd, satEx, satIff, satMem, satVal]
  <;> rfl

/-- Each private prefix is selected by c from the safe extensions of the preceding one, given the new visible prefix. -/
def path (E : M → M → Prop) (L w G f j c n s t : M) :=
  ((seqOn E G n t) ∧ (∀ i, ((E i n) → (∀ k, ((nextSet E i k) → (∀ r, (∀ u, (∀ v, ((isRestriction E s k r) → ((isRestriction E t i u) → ((isRestriction E t k v) → (pick E L w f j c i r u v))))))))))))
def pathF {α : Type} (L w G f j c n s t : α) : Form α :=
  ((InternalPlays.seqOn G n t) ⊓ (Core.univ ((Core.mem none (some n)).imp (Core.univ ((Core.successor (some none) none).imp (Core.univ (Core.univ (Core.univ ((Core.restriction (some (some (some (some (some s))))) (some (some (some none))) (some (some none))).imp ((Core.restriction (some (some (some (some (some t))))) (some (some (some (some none)))) (some none)).imp ((Core.restriction (some (some (some (some (some t))))) (some (some (some none))) none).imp (pickF (some (some (some (some (some L))))) (some (some (some (some (some w))))) (some (some (some (some (some f))))) (some (some (some (some (some j))))) (some (some (some (some (some c))))) (some (some (some (some none)))) (some (some none)) (some none) none))))))))))))
theorem pathReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w G f j c n s t : α) :
    Core.satisfies E (pathF L w G f j c n s t) ρ ↔ path E (ρ L) (ρ w) (ρ G) (ρ f) (ρ j) (ρ c) (ρ n) (ρ s) (ρ t) := by
  simp only [path, pathF, Option.elim, InternalPlays.seqOnReal, pickReal, satAll, satAnd, satImp, satMem, satRestr, satSucc]
  <;> rfl

def onlyPath (E : M → M → Prop) (L w X G f j c n : M) :=
  (∀ s, ((seqOn E X n s) → (∀ t, (∀ v, ((path E L w G f j c n s t) → ((path E L w G f j c n s v) → (t = v)))))))
def onlyPathF {α : Type} (L w X G f j c n : α) : Form α :=
  (Core.univ ((InternalPlays.seqOn (some X) (some n) none).imp (Core.univ (Core.univ ((pathF (some (some (some L))) (some (some (some w))) (some (some (some G))) (some (some (some f))) (some (some (some j))) (some (some (some c))) (some (some (some n))) (some (some none)) (some none)).imp ((pathF (some (some (some L))) (some (some (some w))) (some (some (some G))) (some (some (some f))) (some (some (some j))) (some (some (some c))) (some (some (some n))) (some (some none)) none).imp (Core.eq (some none) none)))))))
theorem onlyPathReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w X G f j c n : α) :
    Core.satisfies E (onlyPathF L w X G f j c n) ρ ↔ onlyPath E (ρ L) (ρ w) (ρ X) (ρ G) (ρ f) (ρ j) (ρ c) (ρ n) := by
  simp only [onlyPath, onlyPathF, Option.elim, InternalPlays.seqOnReal, pathReal, satAll, satEq, satImp]
  <;> rfl

def live (E : M → M → Prop) (L w G f j c n s : M) :=
  (∃ t, (path E L w G f j c n s t))
def liveF {α : Type} (L w G f j c n s : α) : Form α :=
  (Core.exist (pathF (some L) (some w) (some G) (some f) (some j) (some c) (some n) (some s) none))
theorem liveReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w G f j c n s : α) :
    Core.satisfies E (liveF L w G f j c n s) ρ ↔ live E (ρ L) (ρ w) (ρ G) (ρ f) (ρ j) (ρ c) (ρ n) (ρ s) := by
  simp only [live, liveF, Option.elim, pathReal, satEx]
  <;> rfl

def permit (E : M → M → Prop) (L w G f j c r : M) :=
  (∀ n, (∀ s, ((E n w) → ((child E w n s r) → ((live E L w G f j c n s) → (∃ k, ((nextSet E n k) ∧ (live E L w G f j c k r))))))))
def permitF {α : Type} (L w G f j c r : α) : Form α :=
  (Core.univ (Core.univ ((Core.mem (some none) (some (some w))).imp ((InternalPlays.child (some (some w)) (some none) none (some (some r))).imp ((liveF (some (some L)) (some (some w)) (some (some G)) (some (some f)) (some (some j)) (some (some c)) (some none) none).imp (Core.exist ((Core.successor (some (some none)) none) ⊓ (liveF (some (some (some L))) (some (some (some w))) (some (some (some G))) (some (some (some f))) (some (some (some j))) (some (some (some c))) none (some (some (some r)))))))))))
theorem permitReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w G f j c r : α) :
    Core.satisfies E (permitF L w G f j c r) ρ ↔ permit E (ρ L) (ρ w) (ρ G) (ρ f) (ρ j) (ρ c) (ρ r) := by
  simp only [permit, permitF, Option.elim, InternalPlays.childReal, liveReal, satAll, satAnd, satEx, satImp, satMem, satSucc]
  <;> rfl

def kept (E : M → M → Prop) (L w G f j c x n : M) :=
  (∀ s, ((isRestriction E x n s) → (live E L w G f j c n s)))
def keptF {α : Type} (L w G f j c x n : α) : Form α :=
  (Core.univ ((Core.restriction (some x) (some n) none).imp (liveF (some L) (some w) (some G) (some f) (some j) (some c) (some n) none)))
theorem keptReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w G f j c x n : α) :
    Core.satisfies E (keptF L w G f j c x n) ρ ↔ kept E (ρ L) (ρ w) (ρ G) (ρ f) (ρ j) (ρ c) (ρ x) (ρ n) := by
  simp only [kept, keptF, Option.elim, liveReal, satAll, satImp, satRestr]
  <;> rfl

def annotation (E : M → M → Prop) (L w G f j c x i b : M) :=
  (∃ k, (∃ s, (∃ t, ((nextSet E i k) ∧ ((isRestriction E x k s) ∧ ((path E L w G f j c k s t) ∧ (graphValue E t i b)))))))
def annotationF {α : Type} (L w G f j c x i b : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.successor (some (some (some i))) (some (some none))) ⊓ ((Core.restriction (some (some (some x))) (some (some none)) (some none)) ⊓ ((pathF (some (some (some L))) (some (some (some w))) (some (some (some G))) (some (some (some f))) (some (some (some j))) (some (some (some c))) (some (some none)) (some none) none) ⊓ (Core.eval none (some (some (some i))) (some (some (some b))))))))))
theorem annotationReal {α : Type} (E : M → M → Prop) (ρ : α → M) (L w G f j c x i b : α) :
    Core.satisfies E (annotationF L w G f j c x i b) ρ ↔ annotation E (ρ L) (ρ w) (ρ G) (ρ f) (ρ j) (ρ c) (ρ x) (ρ i) (ρ b) := by
  simp only [annotation, annotationF, Option.elim, pathReal, satAnd, satEx, satRestr, satSucc, satVal]
  <;> rfl

private def rule : Core.Recursion.Rule 6 :=
  stageLawF (some (some (some 0))) (some (some (some 1))) (some (some (some 2)))
    (some (some (some 3))) (some (some (some 4))) (some (some (some 5)))
    (some none) (some (some none)) none

private theorem ruleReal (w X T D L q j f y : M) :
    Core.Recursion.ruleValue E rule ![w,X,T,D,L,q] j f y ↔ stageLaw E w X T D L q f j y :=
  stageLawReal _ _ _ _ _ _ _ _ _ _ _

structure Ranks (E : M → M → Prop) (w X T D L q h f j : M) : Prop where
  ord : isOrdSet E h
  graph : graphOn E f h
  law : ∀ i y, E i h → graphValue E f i y → ∀ s t, E s D → E t L →
    (graphValue E y s t ↔ mark E w X T D L q f i s t)
  bound : E j h
  closed : ∀ s t, E s D → E t L → mark E w X T D L q f j s t → early E f j s t

/-- Hartogs gives two equal stages. At the later one all new marks already occurred strictly earlier. -/
theorem ranksExist (H : modelsZF E) (w X T D L q : M) :
    ∃ h f j, Ranks E w X T D L q h f j := by
  classical
  obtain ⟨A,prod,_⟩ := existsProduct E H D L
  obtain ⟨P,pow⟩ := power H A
  obtain ⟨h,ord,no,_⟩ := hartogs E H P
  have tot : OrdinalRec.total E rule ![w,X,T,D,L,q] := by
    intro i _ g _
    obtain ⟨y,v⟩ := cut H A (entry E w X T D L q g i)
      (entryF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) none)
      (![w,X,T,D,L,q,g,i] : Fin 8 → M) (fun _ => entryReal _ _ _ _ _ _ _ _ _ _ _)
    have law : stageLaw E w X T D L q g i y := by
      intro e
      refine (v e).trans ⟨And.right,fun u => ⟨?_,u⟩⟩
      obtain ⟨s,t,l,hs,ht,_⟩ := u
      exact (prod e).mpr ⟨s,hs,t,ht,l⟩
    exact ⟨y,(ruleReal ..).mpr law,fun z hz =>
      extSet H fun e => (((ruleReal ..).mp hz) e).trans (law e).symm⟩
  obtain ⟨_,recurs⟩ := transfiniteRecursion.{u} rule
  obtain ⟨f,⟨gf,sol⟩,_⟩ := (recurs E H _ tot).2.1 h ord
  have eqn (i y) (hi : E i h) (hy : graphValue E f i y) : stageLaw E w X T D L q f i y := by
    obtain ⟨g,rg,z,hz,v⟩ := sol i hi
    have e : early E g i = early E f i := by
      funext s t
      exact propext ⟨fun ⟨k,u,hk,c,l⟩ => ⟨k,u,hk,valSub (subRestr rg) c,l⟩,
        fun ⟨k,u,hk,c,l⟩ => ⟨k,u,hk,atRestr rg hk c,l⟩⟩
    rw [single gf hy hz]
    have l := (ruleReal ..).mp v
    unfold stageLaw entry mark trap at l ⊢
    rw [e] at l
    exact l
  have law (i y) (hi : E i h) (hy : graphValue E f i y) (s t) (hs : E s D) (ht : E t L) :
      graphValue E y s t ↔ mark E w X T D L q f i s t := by
    constructor
    · rintro ⟨e,he,pe⟩
      obtain ⟨r,v,pv,_,_,k⟩ := (eqn i y hi hy e).mp he
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ pe pv).mp rfl
      exact k
    intro l
    obtain ⟨e,pe,_⟩ := pairExists E H s t
    exact ⟨e,(eqn i y hi hy e).mpr ⟨s,t,pe,hs,ht,l⟩,pe⟩
  have clash : ∃ i j d, E i h ∧ E j h ∧ E i j ∧ graphValue E f i d ∧ graphValue E f j d := by
    by_contra bad
    apply no
    refine ⟨f,gf,?_,?_⟩
    · intro i y hy
      apply (pow y).mpr
      intro e he
      obtain ⟨s,t,l,hs,ht,_⟩ := (eqn i y ((gf.1.1 i).mpr ⟨y,hy⟩) hy e).mp he
      exact (prod e).mpr ⟨s,hs,t,ht,l⟩
    intro i j d v u
    have hi := (gf.1.1 i).mpr ⟨d,v⟩
    have hj := (gf.1.1 j).mpr ⟨d,u⟩
    rcases ord.2.2.2.1 i hi j hj with e|l|l
    · exact e
    · exact (bad ⟨i,j,d,hi,hj,l,v,u⟩).elim
    · exact (bad ⟨j,i,d,hj,hi,l,u,v⟩).elim
  obtain ⟨i,j,d,_,hj,l,v,u⟩ := clash
  exact ⟨h,f,j,ord,gf,law,hj,fun s t hs ht k => ⟨i,d,l,v,(law j d hj u s t hs ht).mpr k⟩⟩

structure Board (E : M → M → Prop) (w X G T D L q h f j : M) : Prop where
  zf : modelsZF E
  ac : Core.satisfies E Core.choiceAx default
  omega : leastInductive E w
  letter : ∃ a, E a X
  letters : fullTree E w X D
  labels : fullTree E w G L
  ranks : Ranks E w X T D L q h f j

variable (C : Board E w X G T D L q h f j)
include C

/-- At a marked legal position take a reply at the first marking stage. At unmarked positions any reply suffices. -/
theorem response (gs : word E w X n s) (gt : word E w G n t)
    (ok : hit E T n s t) :
    ∃ a, E a X ∧ drops E w D L q h f n s a t := by
  classical
  obtain ⟨d,hd⟩ := cut C.zf h (seenAt E f s t)
    (seenAtF (some 0) (some 1) (some 2) none) (![f,s,t] : Fin 3 → M)
    (fun _ => seenAtReal _ _ _ _ _ _)
  by_cases ne : ∃ i, E i d
  · obtain ⟨i,hi,mi⟩ := C.ranks.ord.2.1 d (fun _ k => ((hd _).mp k).1) ne
    obtain ⟨ih,y,fy,st⟩ := (hd i).mp hi
    rcases (C.ranks.law i y ih fy s t ((C.letters s).mpr ⟨n,gs⟩)
      ((C.labels t).mpr ⟨n,gt⟩)).mp st with ⟨k,b,ki,fk,sb⟩|⟨m,gm,u⟩
    · exact (mi k ((hd k).mpr ⟨C.ranks.ord.1 i ih k ki,b,fk,sb⟩) ki).elim
    rw [domEq C.zf gm.2.1 gs.2.1] at u
    obtain ⟨a,ha,step⟩ := u.resolve_left (fun no => no ok)
    refine ⟨a,ha,?_⟩
    intro k kh sk r hr cr va v hv cv
    obtain ⟨l,b,li,fl,rv⟩ := step r hr cr va v hv cv
    refine ⟨l,b,?_,fl,rv⟩
    rcases C.ranks.ord.2.2.2.1 i ih k kh with rfl|ik|ki
    · exact li
    · exact C.ranks.ord.2.2.2.2 l (C.ranks.ord.1 i ih l li) i ih k kh ⟨li,ik⟩
    exact (mi k ((hd k).mpr ⟨kh,sk⟩) ki).elim
  obtain ⟨a,ha⟩ := C.letter
  exact ⟨a,ha,fun k kh sk => (ne ⟨k,(hd k).mpr ⟨kh,sk⟩⟩).elim⟩

/-- If no reply worked on a large set, the complements indexed by the cardinal of X would have large intersection, contradicting response on the section. -/
theorem typical (sys : Homogeneity.filterSystem E w X G T η μ) (gs : word E w X n s) :
    ∃ a, E a X ∧ large E w G T D L q h f μ n s a := by
  classical
  obtain ⟨params,⟨⟨W,fw,gm⟩,data⟩,_⟩ := sys
  obtain ⟨U,mu⟩ := (gm.1.1 s).mp ((fw s).mpr ⟨n,gs⟩)
  obtain ⟨⟨P,fp,ul,comp⟩,⟨S,fs,su⟩,_⟩ := data n gs.1 s gs.2 U mu
  by_contra no
  have neg (a) (ha : E a X) : ∃ b, E b U ∧ negative E w D L q h f n s P a b := by
    obtain ⟨Y,fy⟩ := cut C.zf P (drops E w D L q h f n s a)
      (dropsF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) (some 8) none)
      (![w,D,L,q,h,f,n,s,a] : Fin 9 → M) (fun _ => dropsReal _ _ _ _ _ _ _ _ _ _ _ _)
    have ny : ¬ E Y U := by
      intro yu
      obtain ⟨b,bu,hb⟩ := ul.1.1.2.2.2 S Y su yu
      refine no ⟨a,ha,U,b,mu,bu,?_⟩
      intro t
      rw [hb,fs,fy,fp]
      exact ⟨fun ⟨⟨g,k⟩,_,r⟩ => ⟨g,k,r⟩,fun ⟨g,k,r⟩ => ⟨⟨g,k⟩,g,r⟩⟩
    obtain ⟨b,bu,hb⟩ := decideSide C.zf ul (fun t ht => ((fy t).mp ht).1) ny
    refine ⟨b,bu,fun t => ?_⟩
    rw [hb,fy]
    exact and_congr_right fun l => not_congr (and_iff_right l)
  obtain ⟨_,_,_,cnt,_,_,init,ω',ho,lt⟩ := params
  have hw : leastInductive E ω' := (realOmegaSet (E := E) () (fun _ => ω')).mp ho
  have e := extSet C.zf (fun i => Iff.intro (hw.2 w C.omega.1 i) (C.omega.2 ω' hw.1 i))
  subst ω'
  have hi : isInitial E η := (sizeRealize E (fun _ : Unit => η) () ()).2.2.1.mp init
  obtain ⟨k,hk,ck⟩ : ∃ k, E k η ∧ Core.measureCardinality E X k := by
    rcases cnt with ⟨k,l,ck⟩|ck
    · exact ⟨k,hi.1.1 w lt k l,ck⟩
    exact ⟨w,lt,ck⟩
  have card : isCardOf E X k := (sizeRealize E (fun b : Bool => if b then k else X) false true).2.1.mp ck
  obtain ⟨g,gg,rg,inj⟩ := card.2.1
  have tot (i) (ik : E i k) : ∃! b, indexed E w D L q h f n s P g i b := by
    obtain ⟨a,ga⟩ := (rg i).mp ik
    obtain ⟨b,_,hb⟩ := neg a ((gg.1.1 a).mpr ⟨i,ga⟩)
    refine ⟨b,⟨a,ga,hb⟩,?_⟩
    rintro c ⟨r,gr,hc⟩
    rw [inj r a i gr ga] at hc
    exact extSet C.zf fun t => (hc t).trans (hb t).symm
  obtain ⟨F,gF,vF⟩ := graphOfFormula C.zf k _
    (indexedF (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3))
      (some (some 4)) (some (some 5)) (some (some 6)) (some (some 7))
      (some (some 8)) (some (some 9)) (some none) none)
    (![w,D,L,q,h,f,n,s,P,g] : Fin 10 → M) (fun _ _ => indexedReal _ _ _ _ _ _ _ _ _ _ _ _ _ _) tot
  obtain ⟨R,hr,_⟩ := existsRange E C.zf F
  have sub : Core.boolSubset E R U := by
    intro b hb
    obtain ⟨i,fi⟩ := (hr b).mp hb
    obtain ⟨_,a,ga,hb⟩ := (vF i b).mp fi
    obtain ⟨c,cu,hc⟩ := neg a ((gg.1.1 a).mpr ⟨i,ga⟩)
    have e : b = c := extSet C.zf fun t => (hb t).trans (hc t).symm
    rwa [e]
  obtain ⟨b,bu,hb⟩ := comp R sub (smaller C.zf C.ac hi hk (rangeInj C.zf card.1 gF hr))
  obtain ⟨e,eu,he⟩ := ul.1.1.2.2.2 S b su bu
  obtain ⟨t,te⟩ := ul.1.2 e eu
  obtain ⟨ts,tb⟩ := (he t).mp te
  obtain ⟨gt,ok⟩ := (fs t).mp ts
  obtain ⟨a,ha,da⟩ := response C gs ⟨gs.1,gt⟩ ok
  obtain ⟨i,ga⟩ := (gg.1.1 a).mp ha
  obtain ⟨c,_,hc⟩ := neg a ha
  exact ((hc t).mp (((hb t).mp tb).2 c ((hr c).mpr
    ⟨i,(vF i c).mpr ⟨(rg i).mpr ⟨a,ga⟩,a,ga,hc⟩⟩))).2 da

/-- A projected play would give simultaneous labels. Minimize the marking stage along that play inside the model. The next pair contradicts minimality. -/
theorem second (sys : Homogeneity.filterSystem E w X G T η μ)
    (pay : ∀ x, E x B ↔ proj E w X G T x) (aq : alternates E w q)
    (sq : ¬ starts E q) (ez : voidSet E z) (bad : early E f j z z) :
    hasWin E w X D B q := by
  classical
  have H := C.zf
  have hw := C.omega
  have le := (omegaOrder E H w hw).1
  obtain ⟨a,ha⟩ := C.letter
  have tree := fullValid H hw C.letters ha
  obtain ⟨V,hV⟩ := cut H D (allowed E w G T D L q h f μ)
    (allowedF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) (some 8) none)
    (![w,G,T,D,L,q,h,f,μ] : Fin 9 → M) (fun _ => allowedReal _ _ _ _ _ _ _ _ _ _ _ _)
  have tot (s n) (_ : E s D) (gs : word E w X n s) (_ : E n q) :
      ∃ r, E r V ∧ child E w n s r := by
    obtain ⟨b,hb,k⟩ := typical C sys gs
    obtain ⟨r,hr,cr,vr⟩ := appendMove H hw C.letters gs hb
    refine ⟨r,(hV r).mpr ⟨hr,?_⟩,cr⟩
    intro m l hm cl
    obtain ⟨rfl,rfl⟩ := parentEq H hw gs.1 hm cr cl
    exact ⟨b,vr,k⟩
  obtain ⟨c,pol,sub⟩ := selectPolicy H hw tree (.inr C.ac) (fun r hr => ((hV r).mp hr).1) tot
  obtain ⟨S,st,follow⟩ := policyTree H hw tree aq pol
  refine ⟨S,st,fun x hx => iff_of_false ?_ sq⟩
  intro xb
  have xp := (pay x).mp xb
  have gx := hx.1.1
  have largeAt (n) (hn : E n w) (s) (rs : isRestriction E x n s) (b) (vb : graphValue E x n b) :
      large E w G T D L q h f μ n s b := by
    by_cases nq : E n q
    · obtain ⟨k,hk,sk⟩ := hw.1.2 n hn
      obtain ⟨r,_,rr⟩ := hx.2 k hk
      have cr : child E w n s r := ⟨k,hk,sk,restrOn H gx (le k hk) rr,
        nested H gx rs rr (fun i hi => (sk i).mpr (.inl hi)) (le k hk)⟩
      obtain ⟨d,vd,l⟩ := ((hV r).mp (sub r (follow x hx n k r hn nq sk rr))).2 n s hn cr
      rwa [single gx vb (valSub (subRestr rr) vd)]
    obtain ⟨d,_,U,Y,mu,yu,hy⟩ := typical C sys (show word E w X n s from
      ⟨hn,restrictSeq H hx.1 (le n hn) rs⟩)
    refine ⟨U,Y,mu,yu,fun t => (hy t).trans (and_congr_right' (and_congr_right' ?_))⟩
    exact ⟨fun l i hi si r hr cr _ => l i hi si r hr cr (fun e => (nq e).elim),
      fun l i hi si r hr cr _ => l i hi si r hr cr (fun e => (nq e).elim)⟩
  have asks (n) (hn : E n w) : ∃! Y, ask E w G T D L q h f x n Y := by
    obtain ⟨s,_,rs⟩ := hx.2 n hn
    obtain ⟨b,vb⟩ := (gx.1.1 n).mp hn
    obtain ⟨_,Y,_,_,dy⟩ := largeAt n hn s rs b vb
    refine ⟨Y,⟨s,b,rs,vb,dy⟩,?_⟩
    rintro Z ⟨r,d,rr,vd,dz⟩
    rw [(existsRestriction E H x n).unique rr rs,single gx vd vb] at dz
    exact extSet H fun t => (dz t).trans (dy t).symm
  obtain ⟨Z,gZ,hZ⟩ := graphOfFormula H w _
    (askF (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3))
      (some (some 4)) (some (some 5)) (some (some 6)) (some (some 7)) (some (some 8)) (some none) none)
    (![w,G,T,D,L,q,h,f,x] : Fin 9 → M) (fun _ _ => askReal _ _ _ _ _ _ _ _ _ _ _ _ _) asks
  obtain ⟨y,gy,hy⟩ := sys.2.2 x xp Z gZ (by
    intro n hn
    obtain ⟨s,_,rs⟩ := hx.2 n hn
    obtain ⟨b,vb⟩ := (gx.1.1 n).mp hn
    obtain ⟨U,Y,mu,yu,dy⟩ := largeAt n hn s rs b vb
    exact ⟨s,U,Y,⟨restrOn H gx (le n hn) rs,subRestr rs⟩,mu,
      (hZ n Y).mpr ⟨hn,s,b,rs,vb,dy⟩,yu⟩)
  obtain ⟨R,hR⟩ := cut H h (along E w f x y)
    (alongF (some 0) (some 1) (some 2) (some 3) none)
    (![w,f,x,y] : Fin 4 → M) (fun _ => alongReal _ _ _ _ _ _ _)
  obtain ⟨i,b,ij,fi,zz⟩ := bad
  have hz : E z w := by
    obtain ⟨e,ew,ee⟩ := hw.1.1
    rwa [voidEq H ez ee]
  have rz (u) (gu : graphOn E u w) : isRestriction E u z z :=
    restrOfSub H gu (emptyGraph ez) (fun i hi => (ez i hi).elim)
  obtain ⟨k,hk,mn⟩ := C.ranks.ord.2.1 R (fun _ l => ((hR _).mp l).1)
    ⟨i,(hR i).mpr ⟨C.ranks.ord.1 j C.ranks.bound i ij,z,z,z,hz,rz x gx,rz y gy.1,b,fi,zz⟩⟩
  obtain ⟨kh,n,s,t,hn,rs,rt,sk⟩ := (hR k).mp hk
  obtain ⟨Y,u,zy,cu,uy⟩ := hy n hn
  obtain ⟨_,r,d,rr,vd,dy⟩ := (hZ n Y).mp zy
  rw [(existsRestriction E H x n).unique rr rs] at dy
  rw [(existsRestriction E H y n).unique (restrOfSub H gy.1 cu.1 cu.2) rt] at uy
  obtain ⟨m,hm,sm⟩ := hw.1.2 n hn
  obtain ⟨l,_,rl⟩ := hx.2 m hm
  obtain ⟨v,rv,_⟩ := existsRestriction E H y m
  have gl := restrictSeq H hx.1 (le m hm) rl
  have gv := restrictSeq H gy (le m hm) rv
  have inc : incl E n m := fun i hi => (sm i).mpr (.inl hi)
  obtain ⟨o,e,ok,fo,lv⟩ := ((dy t).mp uy).2.2 k kh sk l ((C.letters l).mpr ⟨m,hm,gl⟩)
    ⟨m,hm,sm,gl.1,nested H gx rs rl inc (le m hm)⟩ (fun _ => atRestr rl ((sm n).mpr (.inr rfl)) vd)
    v ((C.labels v).mpr ⟨m,hm,gv⟩) ⟨m,hm,sm,gv.1,nested H gy.1 rt rv inc (le m hm)⟩
  exact mn o ((hR o).mpr ⟨C.ranks.ord.1 k kh o ok,m,l,v,hm,rl,rv,e,fo,lv⟩) ok

omit C in
theorem reflR (H : modelsZF E) (g : graphOn E s n) : isRestriction E s n s :=
  restrOfSub H g g (fun _ l => l)

omit C in
theorem pathSub (H : modelsZF E) (hw : leastInductive E w)
    (gs : seqOn E X m s) (pt : path E L w G f j c m s t) (hn : E n w)
    (inc : incl E n m) (rs : isRestriction E s n r) (rt : isRestriction E t n v) :
    path E L w G f j c n r v := by
  refine ⟨restrictSeq H pt.1 inc rt,?_⟩
  intro i hi k sk b u y rb ru ry
  have kn := Fault.limitIncl H hw hn hi sk
  have up {a d l e : M} (ga : graphOn E a m) (ra : isRestriction E a n d)
      (ln : incl E l n) (re : isRestriction E d l e) : isRestriction E a l e :=
    restrOfSub H ga (restrOn H (restrOn H ga inc ra) ln re) fun z hz =>
      subRestr ra z (subRestr re z hz)
  exact pt.2 i (inc i hi) k sk b u y (up gs.1 rs kn rb)
    (up pt.1.1 rt ((omegaOrder E H w hw).2 n hn |>.1 i hi) ru) (up pt.1.1 rt kn ry)

omit C in
theorem pathUnique (H : modelsZF E) (hw : leastInductive E w) (L X G f j c : M) (gc : graphOn E c A) :
    ∀ n, E n w → onlyPath E L w X G f j c n := by
  apply indBy H hw _ (onlyPathF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none)
    (![L,w,X,G,f,j,c] : Fin 7 → M) (fun _ => onlyPathReal _ _ _ _ _ _ _ _ _ _)
  · intro z ez s _ t v pt pv
    exact voidEq H ((graphVoid pt.1.1).mpr ez) ((graphVoid pv.1.1).mpr ez)
  intro n m hn sm ih s gs t v pt pv
  obtain ⟨r,rr,_⟩ := existsRestriction E H s n
  obtain ⟨a,ra,_⟩ := existsRestriction E H t n
  obtain ⟨b,rb,_⟩ := existsRestriction E H v n
  have inc : incl E n m := fun i hi => (sm i).mpr (.inl hi)
  have ab := ih r (restrictSeq H gs inc rr) a b (pathSub H hw gs pt hn inc rr ra)
    (pathSub H hw gs pv hn inc rr rb)
  subst b
  have nm := (sm n).mpr (.inr rfl)
  obtain ⟨_,Y,hy,cy⟩ := pt.2 n nm m sm s a t (reflR H gs.1) ra (reflR H pt.1.1)
  obtain ⟨_,Z,hz,cz⟩ := pv.2 n nm m sm s a v (reflR H gs.1) rb (reflR H pv.1.1)
  rw [extSet H fun y => (hz y).trans (hy y).symm] at cz
  exact single gc cy cz

theorem outside (ez : voidSet E z) (root : ¬ early E f j z z)
    (gs : word E w X n s) (pt : path E L w G f j c n s t) : ¬ early E f j s t := by
  have H := C.zf
  rcases ((omegaOrder E H w C.omega).2 n gs.1).2.2.1 with en|⟨i,_,si⟩
  · rwa [voidEq H ((graphVoid gs.2.1).mpr en) ez, voidEq H ((graphVoid pt.1.1).mpr en) ez]
  obtain ⟨a,ra,_⟩ := existsRestriction E H t i
  exact (pt.2 i ((si i).mpr (.inr rfl)) n si s a t
    (reflR H gs.2.1) ra (reflR H pt.1.1)).1.2.2

def Selects (E : M → M → Prop) (L c : M) :=
  ∀ Y, incl E Y L → (∃ u, E u Y) → ∃ v, E v Y ∧ graphValue E c Y v

theorem extendPath (sel : Selects E L c) (gs : word E w X n s)
    (pt : path E L w G f j c n s t) (hr : E r D) (cr : child E w n s r)
    (ne : ∃ v, safe E L w f j n r t v) :
    ∃ m, nextSet E n m ∧ live E L w G f j c m r := by
  have H := C.zf
  obtain ⟨Y,hY⟩ := cut H L (safe E L w f j n r t)
    (safeF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none)
    (![L,w,f,j,n,r,t] : Fin 7 → M) (fun _ => safeReal _ _ _ _ _ _ _ _ _ _)
  have fy (v) : E v Y ↔ safe E L w f j n r t v :=
    (hY v).trans ⟨And.right,fun k => ⟨k.1,k⟩⟩
  obtain ⟨v,hv,cv⟩ := sel Y (fun u hu => ((fy u).mp hu).1) (ne.imp fun u hu => (fy u).mpr hu)
  have pickV : pick E L w f j c n r t v := ⟨(fy v).mp hv,Y,fy,cv⟩
  obtain ⟨vl,⟨m,hm,sm,gv,rv⟩,_⟩ := (fy v).mp hv
  obtain ⟨l,_,sl,gr,rr⟩ := cr
  rw [nextEq H sl sm] at gr
  obtain ⟨k,_,g⟩ := (C.labels v).mp vl
  rw [domEq H g.1 gv] at g
  refine ⟨m,sm,v,g,?_⟩
  intro i hi k sk b u y rb ru ry
  rcases (sm i).mp hi with lt|rfl
  · have inc : incl E n m := fun l hl => (sm l).mpr (.inl hl)
    have kn := Fault.limitIncl H C.omega gs.1 lt sk
    exact pt.2 i lt k sk b u y (nested H gr rb rr kn inc)
      (nested H gv ru rv (((omegaOrder E H w C.omega).2 n gs.1).1 i lt) inc)
      (nested H gv ry rv kn inc)
  rw [nextEq H sk sm] at rb ry
  rwa [(existsRestriction E H r m).unique rb (reflR H gr),
    (existsRestriction E H v i).unique ru rv,(existsRestriction E H v m).unique ry (reflR H gv)]

theorem escape (ez : voidSet E z) (root : ¬ early E f j z z) (sel : Selects E L c)
    (gs : word E w X n s) (ls : live E L w G f j c n s) (a) (ha : E a X) :
    ∃ r, E r D ∧ child E w n s r ∧ (E n q → graphValue E r n a) ∧
      ∃ m, nextSet E n m ∧ live E L w G f j c m r := by
  classical
  obtain ⟨t,pt⟩ := ls
  have nt : ¬ trap E w D L q f j n s t a := fun u =>
    outside C ez root gs pt (C.ranks.closed s t ((C.letters s).mpr ⟨n,gs⟩)
      ((C.labels t).mpr ⟨n,gs.1,pt.1⟩) (.inr ⟨n,gs,.inr ⟨a,ha,u⟩⟩))
  by_contra no
  apply nt
  intro r hr cr va v hv cv
  by_contra nv
  exact no ⟨r,hr,cr,va,extendPath C sel gs pt hr cr ⟨v,hv,cv,nv⟩⟩

/-- The unique finite annotations agree by restriction, so replacement collects their last digits into a certificate. -/
theorem liftPlay (ez : voidSet E z) (root : ¬ early E f j z z) (gc : graphOn E c A)
    (gx : seqOn E X w x) (all : ∀ n, E n w → kept E L w G f j c x n) :
    proj E w X G T x := by
  have H := C.zf
  have hw := C.omega
  have le := (omegaOrder E H w hw).1
  have total (i) (hi : E i w) : ∃! b, annotation E L w G f j c x i b := by
    obtain ⟨k,hk,sk⟩ := hw.1.2 i hi
    obtain ⟨s,rs,_⟩ := existsRestriction E H x k
    obtain ⟨t,pt⟩ := all k hk s rs
    obtain ⟨b,vb⟩ := (pt.1.1.1.1 i).mp ((sk i).mpr (.inr rfl))
    refine ⟨b,⟨k,s,t,sk,rs,pt,vb⟩,?_⟩
    rintro a ⟨l,r,v,sl,rr,pv,va⟩
    rw [nextEq H sl sk] at rr pv
    rw [(existsRestriction E H x k).unique rr rs] at pv
    rw [pathUnique H hw L X G f j c gc k hk s (restrictSeq H gx (le k hk) rs) v t pv pt] at va
    exact single pt.1.1 va vb
  obtain ⟨y,gy,vy⟩ := graphOfFormula H w _
    (annotationF (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3))
      (some (some 4)) (some (some 5)) (some (some 6)) (some none) none)
    (![L,w,G,f,j,c,x] : Fin 7 → M) (fun _ _ => annotationReal _ _ _ _ _ _ _ _ _ _ _) total
  refine ⟨gx,y,⟨gy,?_⟩,?_⟩
  · intro i b vb
    obtain ⟨_,k,s,t,_,_,pt,vt⟩ := (vy i b).mp vb
    exact pt.1.2 i b vt
  intro n hn
  obtain ⟨s,rs,_⟩ := existsRestriction E H x n
  have gs := restrictSeq H gx (le n hn) rs
  obtain ⟨t,pt⟩ := all n hn s rs
  refine ⟨s,t,⟨gs.1,subRestr rs⟩,⟨pt.1.1,?_⟩,?_⟩
  · apply graphIncl H pt.1.1
    intro i b vb
    have hi := (pt.1.1.1.1 i).mpr ⟨b,vb⟩
    obtain ⟨k,hk,sk⟩ := hw.1.2 i (le n hn i hi)
    have kn := Fault.limitIncl H hw hn hi sk
    obtain ⟨r,rr,_⟩ := existsRestriction E H x k
    obtain ⟨v,rv,_⟩ := existsRestriction E H t k
    exact (vy i b).mpr ⟨le n hn i hi,k,r,v,sk,rr,
      pathSub H hw gs pt hk kn (nested H gx.1 rr rs kn (le n hn)) rv,
      atRestr rv ((sk i).mpr (.inr rfl)) vb⟩
  by_contra no
  exact outside C ez root ⟨hn,gs⟩ pt (C.ranks.closed s t ((C.letters s).mpr ⟨n,hn,gs⟩)
    ((C.labels t).mpr ⟨n,hn,pt.1⟩) (.inr ⟨n,⟨hn,gs⟩,.inl no⟩))

/-- Choose moves preserving a private path whenever one exists. All children are allowed at unreachable histories without a path. -/
theorem first (pay : ∀ x, E x B ↔ proj E w X G T x) (ap : alternates E w p)
    (sp : starts E p) (op : opposite E w p q) (ez : voidSet E z)
    (root : ¬ early E f j z z) : hasWin E w X D B p := by
  classical
  have H := C.zf
  have hw := C.omega
  obtain ⟨a,ha⟩ := C.letter
  have tree := fullValid H hw C.letters ha
  obtain ⟨c,A,gc,choice⟩ := selector (a := L) H (.inr C.ac)
  have sel : Selects E L c := by
    intro Y sub ne
    obtain ⟨k,u⟩ := choice Y sub ne
    obtain ⟨v,hv⟩ := (gc.1.1 Y).mp k
    exact ⟨v,u v hv,hv⟩
  obtain ⟨V,hV⟩ := cut H D (permit E L w G f j c)
    (permitF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) none)
    (![L,w,G,f,j,c] : Fin 6 → M) (fun _ => permitReal _ _ _ _ _ _ _ _ _)
  have tot (s n) (_ : E s D) (gs : word E w X n s) (_ : E n p) :
      ∃ r, E r V ∧ child E w n s r := by
    have ex : ∃ r, E r D ∧ child E w n s r ∧
        (live E L w G f j c n s → ∃ k, nextSet E n k ∧ live E L w G f j c k r) := by
      by_cases ls : live E L w G f j c n s
      · obtain ⟨r,hr,cr,_,u⟩ := escape C ez root sel gs ls a ha
        exact ⟨r,hr,cr,fun _ => u⟩
      obtain ⟨r,hr,cr,_⟩ := appendMove H hw C.letters gs ha
      exact ⟨r,hr,cr,fun l => (ls l).elim⟩
    obtain ⟨r,hr,cr,u⟩ := ex
    refine ⟨r,(hV r).mpr ⟨hr,?_⟩,cr⟩
    intro m v hm cv
    obtain ⟨rfl,rfl⟩ := parentEq H hw gs.1 hm cr cv
    exact u
  obtain ⟨b,pol,sub⟩ := selectPolicy H hw tree (.inr C.ac) (fun r hr => ((hV r).mp hr).1) tot
  obtain ⟨S,st,follow⟩ := policyTree H hw tree ap pol
  refine ⟨S,st,fun x hx => iff_of_true ((pay x).mpr (liftPlay C ez root gc hx.1 ?_)) sp⟩
  apply indBy H hw _ (keptF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none)
    (![L,w,G,f,j,c,x] : Fin 7 → M) (fun _ => keptReal _ _ _ _ _ _ _ _ _ _)
  · intro e ee s _
    exact ⟨e,⟨emptyGraph ee,by rintro _ _ ⟨u,hu,_⟩; exact (ee u hu).elim⟩,
      fun i hi => (ee i hi).elim⟩
  intro n m hn sm ih r rr
  have hm := closeNext H hw.1 hn sm
  have le := (omegaOrder E H w hw).1
  obtain ⟨s,rs,_⟩ := existsRestriction E H x n
  have gs : word E w X n s := ⟨hn,restrictSeq H hx.1 (le n hn) rs⟩
  have cr : child E w n s r := ⟨m,hm,sm,restrOn H hx.1.1 (le m hm) rr,
    nested H hx.1.1 rs rr (fun i hi => (sm i).mpr (.inl hi)) (le m hm)⟩
  by_cases np : E n p
  · obtain ⟨k,sk,lk⟩ := ((hV r).mp (sub r (follow x hx n m r hn np sm rr))).2 n s hn cr (ih s rs)
    rwa [nextEq H sm sk]
  have nq := Classical.byContradiction fun h => np ((op n hn).mpr h)
  obtain ⟨d,vd⟩ := (hx.1.1.1.1 n).mp hn
  obtain ⟨l,_,cl,vl,k,sk,lk⟩ := escape C ez root sel gs (ih s rs) d (hx.1.2 n d vd)
  rwa [nextEq H sm sk,Fault.sameDigit H gs.2.1 cr cl (atRestr rr ((sm n).mpr (.inr rfl)) vd) (vl nq)]

omit C in
theorem determined : Expected.determined.{u} := by
  classical
  intro M _ E w X G T η hom
  obtain ⟨μ,sys⟩ := hom
  have zfc := sys.1.1
  have H : modelsZF E := fun σ h => zfc σ (Set.mem_insert_of_mem _ h)
  have ac : Core.satisfies E Core.choiceAx default := zfc _ (Set.mem_insert _ _)
  have hw := sys.1.2.1
  obtain ⟨a,ha⟩ := sys.1.2.2.1
  obtain ⟨D,full,_⟩ := (finiteSequences E H w hw X).1
  obtain ⟨L,labels,_⟩ := (finiteSequences E H w hw G).1
  obtain ⟨F,hF,_⟩ := existsMaps E H w X
  obtain ⟨B,hB⟩ := cut H F (proj E w X G T)
    (projF (some 0) (some 1) (some 2) (some 3) none)
    (![w,X,G,T] : Fin 4 → M) (fun _ => projReal _ _ _ _ _ _ _)
  have pay (x) : E x B ↔ proj E w X G T x := by
    refine (hB x).trans ⟨And.right,fun u => ⟨(hF x).mpr ⟨u.1.1,?_⟩,u⟩⟩
    intro z hz
    obtain ⟨i,hi,y,hy⟩ := u.1.1.2 z hz
    exact ⟨i,hi,y,u.1.2 i y ⟨z,hz,hy⟩,hy⟩
  refine ⟨D,B,full,pay,⟨hw,fullValid H hw full ha,?_⟩,?_⟩
  · intro x hx
    have gx := ((pay x).mp hx).1
    refine ⟨gx,?_⟩
    intro n hn
    obtain ⟨s,rs,_⟩ := existsRestriction E H x n
    exact ⟨s,(full s).mpr ⟨n,hn,restrictSeq H gx ((omegaOrder E H w hw).1 n hn) rs⟩,rs⟩
  obtain ⟨p,q,ap,aq,op,sp,_⟩ := playersIn H hw
  obtain ⟨h,f,j,ranks⟩ := ranksExist H w X T D L q
  have board : Board E w X G T D L q h f j := ⟨H,ac,hw,⟨a,ha⟩,full,labels,ranks⟩
  obtain ⟨z,_,ez⟩ := hw.1.1
  by_cases bad : early E f j z z
  · exact ⟨q,second board sys pay aq ((startOpp H hw op).mp sp) ez bad⟩
  exact ⟨p,first board pay ap sp op ez bad⟩

end PC2D1.FND06.ProjectionGame
