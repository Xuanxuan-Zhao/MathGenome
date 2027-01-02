import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetProof
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalPlays
variable {α : Type} {M : Type u}

def inductiveCode (a : α) : Form α :=
  (Core.exist ((Core.mem none (some a)) ⊓ (Core.empty none))) ⊓ (Core.univ ((Core.mem none (some a)).imp (Core.exist ((Core.mem none (some (some a))) ⊓ (Core.successor (some none) none)))))

def naturals (w : α) : Form α :=
  (inductiveCode w) ⊓ (Core.univ ((inductiveCode none).imp (Core.subset (some w) none)))

def seqOn (a n f : α) : Form α :=
  (Core.functionGraph f n) ⊓ (Core.univ (Core.univ ((Core.eval (some (some f)) (some none) none).imp (Core.mem none (some (some a))))))

def word (w a n f : α) : Form α :=
  (Core.mem n w) ⊓ (seqOn a n f)

def node (w a f : α) : Form α :=
  Core.exist (word (some w) (some a) none (some f))

def child (w n s t : α) : Form α :=
  Core.exist ((Core.mem none (some w)) ⊓ (Core.successor (some n) none) ⊓ (Core.functionGraph (some t) none) ⊓ (Core.restriction (some t) (some n) (some s)))

def treeCode (w a t : α) : Form α :=
  (Core.exist ((Core.mem none (some t)) ⊓ (Core.empty none))) ⊓ (Core.univ ((Core.mem none (some t)).imp (Core.exist ((word (some (some w)) (some (some a)) none (some none)) ⊓ (Core.univ ((Core.mem none (some none)).imp (Core.exist ((Core.mem none (some (some (some (some t))))) ⊓ (Core.restriction (some (some (some none))) (some none) none))))) ⊓ (Core.exist ((Core.mem none (some (some (some t)))) ⊓ (child (some (some (some w))) (some none) (some (some none)) none)))))))

def branch (w a t x : α) : Form α :=
  (seqOn a w x) ⊓ (Core.univ ((Core.mem none (some w)).imp (Core.exist ((Core.mem none (some (some t))) ⊓ (Core.restriction (some (some x)) (some none) none)))))

def game (w a t b : α) : Form α :=
  (naturals w) ⊓ (treeCode w a t) ⊓ (Core.univ ((Core.mem none (some b)).imp (branch (some w) (some a) (some t) none)))

def alternates (w p : α) : Form α :=
  (Core.subset p w) ⊓ (Core.univ (Core.univ (((Core.mem (some none) (some (some w))) ⊓ (Core.mem none (some (some w))) ⊓ (Core.successor (some none) none)).imp ((Core.mem (some none) (some (some p))).iff ((Core.mem none (some (some p))).not)))))

def starts (p : α) : Form α :=
  Core.exist ((Core.empty none) ⊓ (Core.mem none (some p)))

def opposite (w p q : α) : Form α :=
  Core.univ ((Core.mem none (some w)).imp ((Core.mem none (some p)).iff ((Core.mem none (some q)).not)))

def quasi (w a t p s : α) : Form α :=
  (alternates w p) ⊓ (treeCode w a s) ⊓ (Core.subset s t) ⊓ (Core.univ (Core.univ (((Core.mem (some none) (some (some s))) ⊓ (word (some (some w)) (some (some a)) none (some none)) ⊓ ((Core.mem none (some (some p))).not)).imp (Core.univ (((Core.mem none (some (some (some t)))) ⊓ (child (some (some (some w))) (some none) (some (some none)) none)).imp (Core.mem none (some (some (some s)))))))))

def strategy (w a t p s : α) : Form α :=
  (quasi w a t p s) ⊓ (Core.univ (Core.univ (((Core.mem (some none) (some (some s))) ⊓ (word (some (some w)) (some (some a)) none (some none)) ⊓ (Core.mem none (some (some p)))).imp (Core.univ (Core.univ (((Core.mem (some none) (some (some (some (some s))))) ⊓ (Core.mem none (some (some (some (some s))))) ⊓ (child (some (some (some (some w)))) (some (some none)) (some (some (some none))) (some none)) ⊓ (child (some (some (some (some w)))) (some (some none)) (some (some (some none))) none)).imp (Core.eq (some none) none)))))))

def wins (b p x : α) : Form α :=
  (Core.mem x b).iff (starts p)

def winning (w a t b p s : α) : Form α :=
  (strategy w a t p s) ⊓ (Core.univ ((branch (some w) (some a) (some s) none).imp (wins (some b) (some p) none)))

def hasWin (w a t b p : α) : Form α :=
  Core.exist (winning (some w) (some a) (some t) (some b) (some p) none)

def determined (w a t b : α) : Form α :=
  Core.exist (hasWin (some w) (some a) (some t) (some b) none)

def cyl (w a x s : α) : Form α :=
  Core.exist ((word (some w) (some a) none (some s)) ⊓ (Core.restriction (some x) none (some s)))

def openRel (w a t b : α) : Form α :=
  Core.univ (((branch (some w) (some a) (some t) none) ⊓ (Core.mem none (some b))).imp (Core.exist ((Core.mem none (some (some t))) ⊓ (cyl (some (some w)) (some (some a)) (some none) none) ⊓ (Core.univ (((branch (some (some (some w))) (some (some (some a))) (some (some (some t))) none) ⊓ (cyl (some (some (some w))) (some (some (some a))) none (some none))).imp (Core.mem none (some (some (some b)))))))))

def closedRel (w a t b : α) : Form α :=
  Core.univ (((branch (some w) (some a) (some t) none) ⊓ ((Core.mem none (some b)).not)).imp (Core.exist ((Core.mem none (some (some t))) ⊓ (cyl (some (some w)) (some (some a)) (some none) none) ⊓ (Core.univ (((branch (some (some (some w))) (some (some (some a))) (some (some (some t))) none) ⊓ (cyl (some (some (some w))) (some (some (some a))) none (some none))).imp ((Core.mem none (some (some (some b)))).not))))))

def tableTest (w a x d : α) : Form α :=
  Core.exist ((Core.mem none (some w)) ⊓ (Core.univ ((Core.mem none (some (some w))).imp (Core.exist (Core.exist (Core.exist ((Core.eval (some (some (some (some (some d))))) (some (some (some (some none)))) (some (some none))) ⊓ (Core.eval (some (some none)) (some (some (some none))) (some none)) ⊓ (Core.mem none (some none)) ⊓ (cyl (some (some (some (some (some w))))) (some (some (some (some (some a))))) (some (some (some (some (some x))))) none))))))))

def tableWinning (w a t d p s : α) : Form α :=
  (strategy w a t p s) ⊓ (Core.univ ((branch (some w) (some a) (some s) none).imp ((tableTest (some w) (some a) none (some d)).iff (starts (some p)))))

def commonRun (w a s r x : α) : Form α :=
  (branch w a s x) ⊓ (branch w a r x)

def uniquePlay (w a s r : α) : Form α :=
  Core.exist ((commonRun (some w) (some a) (some s) (some r) none) ⊓ (Core.univ ((commonRun (some (some w)) (some (some a)) (some (some s)) (some (some r)) none).imp (Core.eq (some none) none))))

def playLaw (w : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (((treeCode (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some (some (some (some none))))) ⊓ (strategy (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some (some none))) (some (some none))) ⊓ (strategy (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some none) none) ⊓ (opposite (some (some (some (some (some (some w)))))) (some (some (some none))) (some none))).imp (uniquePlay (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some (some none)) none)))))))

def exclusiveLaw (w : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (((game (some (some (some (some (some w))))) (some (some (some (some none)))) (some (some (some none))) (some (some none))) ⊓ (alternates (some (some (some (some (some w))))) (some none)) ⊓ (alternates (some (some (some (some (some w))))) none) ⊓ (opposite (some (some (some (some (some w))))) (some none) none) ⊓ (hasWin (some (some (some (some (some w))))) (some (some (some (some none)))) (some (some (some none))) (some (some none)) (some none))).imp ((hasWin (some (some (some (some (some w))))) (some (some (some (some none)))) (some (some (some none))) (some (some none)) none).not))))))

def fullTree (w a t : α) : Form α :=
  Core.univ ((Core.mem none (some t)).iff (node (some w) (some a) none))

def oneOne (f : α) : Form α :=
  Core.univ (Core.univ (Core.univ (((Core.eval (some (some (some f))) (some (some none)) none) ⊓ (Core.eval (some (some (some f))) (some none) none)).imp (Core.eq (some (some none)) (some none)))))

def embedding (w a f : α) : Form α :=
  (seqOn w a f) ⊓ (oneOne f)

def mapped (f x y : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (some (some x)) (some none) none).imp (Core.exist ((Core.eval (some (some (some f))) (some none) none) ⊓ (Core.eval (some (some (some y))) (some (some none)) none)))))

def imageTree (w a t f c : α) : Form α :=
  Core.univ ((Core.mem none (some c)).iff (Core.exist (Core.exist ((Core.mem (some none) (some (some (some t)))) ⊓ (word (some (some (some w))) (some (some (some a))) none (some none)) ⊓ (word (some (some (some w))) (some (some (some w))) none (some (some none))) ⊓ (mapped (some (some (some f))) (some none) (some (some none)))))))

def firstFault (w c y i : α) : Form α :=
  Core.exist (Core.exist (Core.exist ((Core.mem (some (some (some i))) (some (some (some w)))) ⊓ (Core.mem (some (some none)) (some (some (some w)))) ⊓ (Core.successor (some (some (some i))) (some (some none))) ⊓ (Core.restriction (some (some (some y))) (some (some (some i))) (some none)) ⊓ (Core.mem (some none) (some (some (some c)))) ⊓ (Core.restriction (some (some (some y))) (some (some none)) none) ⊓ ((Core.mem none (some (some (some c)))).not))))

def errorWin (w c e y : α) : Form α :=
  Core.exist ((firstFault (some w) (some c) (some y) none) ⊓ ((Core.mem none (some e)).not))

def integerPay (w b f c e d : α) : Form α :=
  Core.univ ((Core.mem none (some d)).iff ((seqOn (some w) (some w) none) ⊓ ((Core.exist ((Core.mem none (some (some b))) ⊓ (mapped (some (some f)) none (some none)))) ⊔ (errorWin (some w) (some c) (some e) none))))

def neverErr (w c p v : α) : Form α :=
  Core.univ (Core.univ (Core.univ (((Core.mem (some (some none)) (some (some (some v)))) ⊓ (Core.mem (some (some none)) (some (some (some c)))) ⊓ (word (some (some (some w))) (some (some (some w))) (some none) (some (some none))) ⊓ (Core.mem (some none) (some (some (some p)))) ⊓ (Core.mem none (some (some (some v)))) ⊓ (child (some (some (some w))) (some none) (some (some none)) none)).imp (Core.mem none (some (some (some c)))))))

def agreesOn (w a t f s v : α) : Form α :=
  Core.univ (Core.univ (Core.univ (((Core.mem (some (some none)) (some (some (some t)))) ⊓ (word (some (some (some w))) (some (some (some a))) none (some (some none))) ⊓ (word (some (some (some w))) (some (some (some w))) none (some none)) ⊓ (mapped (some (some (some f))) (some (some none)) (some none))).imp ((Core.mem (some (some none)) (some (some (some s)))).iff (Core.mem (some none) (some (some (some v))))))))

def transfer (w a t b f c d h p : α) : Form α :=
  (Core.univ ((winning (some w) (some w) (some h) (some d) (some p) none).imp ((neverErr (some w) (some c) (some p) none) ⊓ (Core.exist ((winning (some (some w)) (some (some a)) (some (some t)) (some (some b)) (some (some p)) none) ⊓ (agreesOn (some (some w)) (some (some a)) (some (some t)) (some (some f)) none (some none))))))) ⊓ (Core.univ ((winning (some w) (some a) (some t) (some b) (some p) none).imp (Core.exist ((winning (some (some w)) (some (some w)) (some (some h)) (some (some d)) (some (some p)) none) ⊓ (agreesOn (some (some w)) (some (some a)) (some (some t)) (some (some f)) (some none) none)))))

def errorLaw (w : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ (((game (some (some (some (some w)))) (some (some (some none))) (some (some none)) (some none)) ⊓ (embedding (some (some (some (some w)))) (some (some (some none))) none)).imp (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist ((alternates (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some none))))) ⊓ (starts (some (some (some (some none))))) ⊓ (imageTree (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some (some (some none))))))))) (some (some (some (some (some (some (some (some none)))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none)))))) ⊓ (fullTree (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some none)))) ⊓ (integerPay (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some none))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some none))) ⊓ (game (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some none))) (some (some none))) ⊓ (Core.univ ((Core.mem none (some (some none))).iff (branch (some (some (some (some (some (some (some (some (some (some (some w))))))))))) (some (some (some (some (some (some (some (some (some (some (some w))))))))))) (some (some (some (some (some (some none)))))) none))) ⊓ (closedRel (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some none))) (some none)) ⊓ (Core.univ ((Core.mem none (some none)).iff ((seqOn (some (some (some (some (some (some (some (some (some (some (some w))))))))))) (some (some (some (some (some (some (some (some (some (some (some w))))))))))) none) ⊓ (errorWin (some (some (some (some (some (some (some (some (some (some (some w))))))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) none)))) ⊓ (openRel (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some none))) none) ⊓ (Core.univ ((alternates (some (some (some (some (some (some (some (some (some (some (some w))))))))))) none).imp (transfer (some (some (some (some (some (some (some (some (some (some (some w))))))))))) (some (some (some (some (some (some (some (some (some (some none)))))))))) (some (some (some (some (some (some (some (some (some none))))))))) (some (some (some (some (some (some (some (some none)))))))) (some (some (some (some (some (some (some none))))))) (some (some (some (some (some (some none)))))) (some (some (some none))) (some (some (some (some none)))) none))) ⊓ ((determined (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some (some (some none))))))))) (some (some (some (some (some (some (some (some none)))))))) (some (some (some (some (some (some (some none)))))))).iff (determined (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some (some (some (some (some (some (some (some w)))))))))) (some (some (some none))) (some (some none)))))))))))))))

def shift (w d x y : α) : Form α :=
  (Core.exist ((Core.empty none) ⊓ (Core.eval (some y) none (some d)))) ⊓ (Core.univ (Core.univ ((Core.eval (some (some x)) (some none) none).imp (Core.exist ((Core.mem none (some (some (some w)))) ⊓ (Core.successor (some (some none)) none) ⊓ (Core.eval (some (some (some y))) none (some none)))))))

def prepend (w a d s u : α) : Form α :=
  Core.exist (Core.exist ((word (some (some w)) (some (some a)) (some none) (some (some s))) ⊓ (word (some (some w)) (some (some a)) none (some (some u))) ⊓ (Core.successor (some none) none) ⊓ (shift (some (some w)) (some (some d)) (some (some s)) (some (some u)))))

def dummyTree (w a t d h : α) : Form α :=
  Core.univ ((Core.mem none (some h)).iff ((Core.empty none) ⊔ (Core.exist ((Core.mem none (some (some t))) ⊓ (prepend (some (some w)) (some (some a)) (some (some d)) none (some none))))))

def dualPay (w a t b d c : α) : Form α :=
  Core.univ ((Core.mem none (some c)).iff ((seqOn (some a) (some w) none) ⊓ (Core.exist ((branch (some (some w)) (some (some a)) (some (some t)) none) ⊓ ((Core.mem none (some (some b))).not) ⊓ (shift (some (some w)) (some (some d)) none (some none))))))

def dummyLaw (w : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ (((game (some (some (some (some w)))) (some (some (some none))) (some (some none)) (some none)) ⊓ (Core.mem none (some (some (some none))))).imp (Core.exist (Core.exist ((dummyTree (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some none)) (some none)) ⊓ (dualPay (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some (some none))) (some (some none)) none) ⊓ (game (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some none) none) ⊓ (Core.univ (Core.univ (((alternates (some (some (some (some (some (some (some (some w)))))))) (some none)) ⊓ (alternates (some (some (some (some (some (some (some (some w)))))))) none) ⊓ (opposite (some (some (some (some (some (some (some (some w)))))))) (some none) none)).imp ((hasWin (some (some (some (some (some (some (some (some w)))))))) (some (some (some (some (some (some (some none))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some none)).iff (hasWin (some (some (some (some (some (some (some (some w)))))))) (some (some (some (some (some (some (some none))))))) (some (some (some none))) (some (some none)) none))))) ⊓ ((determined (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some (some none)))).iff (determined (some (some (some (some (some (some w)))))) (some (some (some (some (some none))))) (some none) none)))))))))

def allStrategies (w t h : α) : Form α :=
  Core.univ ((Core.mem none (some h)).iff (Core.exist (Core.exist ((strategy (some (some (some w))) (some (some (some w))) (some (some (some t))) (some none) none) ⊓ (Core.pair (some none) none (some (some none)))))))

def strategyCodes (w t h f : α) : Form α :=
  (allStrategies w t h) ⊓ (Core.functionGraph f h) ⊓ (oneOne f) ⊓ (Core.univ (Core.univ ((Core.eval (some (some f)) (some none) none).imp (seqOn (some (some w)) (some (some w)) none))))

def codingLaw (w : α) : Form α :=
  Core.exist (Core.exist (Core.exist ((fullTree (some (some (some w))) (some (some (some w))) (some (some none))) ⊓ (strategyCodes (some (some (some w))) (some (some none)) (some none) none))))

def playersLaw (w : α) : Form α :=
  Core.exist (Core.exist ((alternates (some (some w)) (some none)) ⊓ (alternates (some (some w)) none) ⊓ (opposite (some (some w)) (some none) none) ⊓ (starts (some none)) ⊓ (Core.univ ((alternates (some (some (some w))) none).imp ((Core.eq none (some (some none))) ⊔ (Core.eq none (some none)))))))

def blockAlphabet (a k b : α) : Form α :=
  Core.univ ((Core.mem none (some b)).iff ((Core.mem none (some a)) ⊔ (Core.exist (Core.exist ((Core.mem (some none) (some (some (some a)))) ⊓ (Core.mem none (some (some (some k)))) ⊓ ((Core.pair (some none) none (some (some none))) ⊔ (Core.exist (Core.exist ((Core.mem (some none) (some (some (some (some (some k)))))) ⊓ (Core.pair (some (some (some none))) (some (some none)) none) ⊓ (Core.pair (some none) none (some (some (some (some none))))))))))))))

def blockNode (w a b e s : α) : Form α :=
  (node w b s) ⊓ (Core.univ (Core.univ (((Core.eval (some (some s)) (some none) none) ⊓ ((Core.mem (some none) (some (some e))).not)).imp (Core.mem none (some (some a))))))

def blockTree (w a b e h : α) : Form α :=
  Core.univ ((Core.mem none (some h)).iff (blockNode (some w) (some a) (some b) (some e) none))

def matchingStep (w e i s x y : α) : Form α :=
  Core.exist (Core.exist (Core.exist ((Core.eval (some (some (some s))) (some (some (some i))) (some (some none))) ⊓ (Core.eval (some (some (some x))) (some (some (some i))) (some none)) ⊓ (Core.eval (some (some (some y))) (some (some (some i))) none) ⊓ ((((Core.mem (some (some (some i))) (some (some (some e)))).not) ⊓ (Core.eq (some (some none)) (some none))) ⊔ ((Core.mem (some (some (some i))) (some (some (some e)))) ⊓ (((Core.empty (some (some (some i)))) ⊓ (Core.pair (some none) none (some (some none)))) ⊔ (Core.exist (Core.exist (Core.exist ((Core.mem (some (some none)) (some (some (some (some (some (some w))))))) ⊓ (Core.successor (some (some none)) (some (some (some (some (some (some i))))))) ⊓ (Core.eval (some (some (some (some (some (some y)))))) (some (some none)) (some none)) ⊓ (Core.pair (some (some (some (some none)))) (some (some (some none))) none) ⊓ (Core.pair (some none) none (some (some (some (some (some none))))))))))))))))

def completeBlock (w a k e t n s : α) : Form α :=
  Core.exist (Core.exist (Core.exist ((word (some (some (some w))) (some (some (some a))) (some (some (some n))) (some (some none))) ⊓ (word (some (some (some w))) (some (some (some k))) (some (some (some n))) (some none)) ⊓ (Core.pair (some (some none)) (some none) none) ⊓ (Core.mem none (some (some (some t)))) ⊓ (Core.univ ((Core.mem none (some (some (some (some n))))).imp (matchingStep (some (some (some (some w)))) (some (some (some (some e)))) none (some (some (some (some s)))) (some (some (some none))) (some (some none))))))))

def blockSafe (w a k e t x : α) : Form α :=
  Core.univ (Core.univ (((Core.mem (some none) (some (some w))) ⊓ ((Core.mem (some none) (some (some e))).not) ⊓ (Core.restriction (some (some x)) (some none) none)).imp (completeBlock (some (some w)) (some (some a)) (some (some k)) (some (some e)) (some (some t)) (some none) none)))

def blockPay (w a k b e t d h : α) : Form α :=
  Core.univ ((Core.mem none (some d)).iff ((branch (some w) (some b) (some h) none) ⊓ (blockSafe (some w) (some a) (some k) (some e) (some t) none)))

def groupLaw (w : α) : Form α :=
  Core.univ (Core.univ (Core.univ (((Core.empty (some (some none))).not).imp (Core.exist (Core.exist (Core.exist (Core.exist ((blockAlphabet (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some (some (some none)))) ⊓ (alternates (some (some (some (some (some (some (some w))))))) (some (some none))) ⊓ (starts (some (some none))) ⊓ (blockTree (some (some (some (some (some (some (some w))))))) (some (some (some (some (some (some none)))))) (some (some (some none))) (some (some none)) (some none)) ⊓ (blockPay (some (some (some (some (some (some (some w))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some (some (some none))) (some (some none)) (some (some (some (some none)))) none (some none)) ⊓ (game (some (some (some (some (some (some (some w))))))) (some (some (some none))) (some none) none) ⊓ (closedRel (some (some (some (some (some (some (some w))))))) (some (some (some none))) (some none) none)))))))))

namespace Meaning
variable (E : M → M → Prop)

def inductiveCode (a : M) : Prop :=
  (∃ z, (E z a) ∧ (Omega.voidSet E z)) ∧ (∀ x, (E x a) → (∃ y, (E y a) ∧ (Omega.nextSet E x y)))

def naturals (w : M) : Prop :=
  (Meaning.inductiveCode E w) ∧ (∀ a, (Meaning.inductiveCode E a) → (Omega.incl E w a))

def seqOn (a n f : M) : Prop :=
  (graphOn E f n) ∧ (∀ i, ∀ y, (graphValue E f i y) → (E y a))

def word (w a n f : M) : Prop :=
  (E n w) ∧ (Meaning.seqOn E a n f)

def node (w a f : M) : Prop :=
  ∃ n, Meaning.word E w a n f

def child (w n s t : M) : Prop :=
  ∃ k, (E k w) ∧ (Omega.nextSet E n k) ∧ (graphOn E t k) ∧ (isRestriction E t n s)

def treeCode (w a t : M) : Prop :=
  (∃ z, (E z t) ∧ (Omega.voidSet E z)) ∧ (∀ s, (E s t) → (∃ n, (Meaning.word E w a n s) ∧ (∀ i, (E i n) → (∃ r, (E r t) ∧ (isRestriction E s i r))) ∧ (∃ r, (E r t) ∧ (Meaning.child E w n s r))))

def branch (w a t x : M) : Prop :=
  (Meaning.seqOn E a w x) ∧ (∀ n, (E n w) → (∃ r, (E r t) ∧ (isRestriction E x n r)))

def game (w a t b : M) : Prop :=
  (Meaning.naturals E w) ∧ (Meaning.treeCode E w a t) ∧ (∀ x, (E x b) → (Meaning.branch E w a t x))

def alternates (w p : M) : Prop :=
  (Omega.incl E p w) ∧ (∀ i, ∀ j, ((E i w) ∧ (E j w) ∧ (Omega.nextSet E i j)) → ((E i p) ↔ (¬ (E j p))))

def starts (p : M) : Prop :=
  ∃ z, (Omega.voidSet E z) ∧ (E z p)

def opposite (w p q : M) : Prop :=
  ∀ i, (E i w) → ((E i p) ↔ (¬ (E i q)))

def quasi (w a t p s : M) : Prop :=
  (Meaning.alternates E w p) ∧ (Meaning.treeCode E w a s) ∧ (Omega.incl E s t) ∧ (∀ r, ∀ n, ((E r s) ∧ (Meaning.word E w a n r) ∧ (¬ (E n p))) → (∀ u, ((E u t) ∧ (Meaning.child E w n r u)) → (E u s)))

def strategy (w a t p s : M) : Prop :=
  (Meaning.quasi E w a t p s) ∧ (∀ r, ∀ n, ((E r s) ∧ (Meaning.word E w a n r) ∧ (E n p)) → (∀ u, ∀ v, ((E u s) ∧ (E v s) ∧ (Meaning.child E w n r u) ∧ (Meaning.child E w n r v)) → (Eq u v)))

def wins (b p x : M) : Prop :=
  (E x b) ↔ (Meaning.starts E p)

def winning (w a t b p s : M) : Prop :=
  (Meaning.strategy E w a t p s) ∧ (∀ x, (Meaning.branch E w a s x) → (Meaning.wins E b p x))

def hasWin (w a t b p : M) : Prop :=
  ∃ s, Meaning.winning E w a t b p s

def determined (w a t b : M) : Prop :=
  ∃ p, Meaning.hasWin E w a t b p

def cyl (w a x s : M) : Prop :=
  ∃ n, (Meaning.word E w a n s) ∧ (isRestriction E x n s)

def openRel (w a t b : M) : Prop :=
  ∀ x, ((Meaning.branch E w a t x) ∧ (E x b)) → (∃ s, (E s t) ∧ (Meaning.cyl E w a x s) ∧ (∀ y, ((Meaning.branch E w a t y) ∧ (Meaning.cyl E w a y s)) → (E y b)))

def closedRel (w a t b : M) : Prop :=
  ∀ x, ((Meaning.branch E w a t x) ∧ (¬ (E x b))) → (∃ s, (E s t) ∧ (Meaning.cyl E w a x s) ∧ (∀ y, ((Meaning.branch E w a t y) ∧ (Meaning.cyl E w a y s)) → (¬ (E y b))))

def tableTest (w a x d : M) : Prop :=
  ∃ i, (E i w) ∧ (∀ j, (E j w) → (∃ r, ∃ b, ∃ s, (graphValue E d i r) ∧ (graphValue E r j b) ∧ (E s b) ∧ (Meaning.cyl E w a x s)))

def tableWinning (w a t d p s : M) : Prop :=
  (Meaning.strategy E w a t p s) ∧ (∀ x, (Meaning.branch E w a s x) → ((Meaning.tableTest E w a x d) ↔ (Meaning.starts E p)))

def commonRun (w a s r x : M) : Prop :=
  (Meaning.branch E w a s x) ∧ (Meaning.branch E w a r x)

def uniquePlay (w a s r : M) : Prop :=
  ∃ x, (Meaning.commonRun E w a s r x) ∧ (∀ y, (Meaning.commonRun E w a s r y) → (Eq x y))

def playLaw (w : M) : Prop :=
  ∀ a, ∀ t, ∀ p, ∀ s, ∀ q, ∀ r, ((Meaning.treeCode E w a t) ∧ (Meaning.strategy E w a t p s) ∧ (Meaning.strategy E w a t q r) ∧ (Meaning.opposite E w p q)) → (Meaning.uniquePlay E w a s r)

def exclusiveLaw (w : M) : Prop :=
  ∀ a, ∀ t, ∀ b, ∀ p, ∀ q, ((Meaning.game E w a t b) ∧ (Meaning.alternates E w p) ∧ (Meaning.alternates E w q) ∧ (Meaning.opposite E w p q) ∧ (Meaning.hasWin E w a t b p)) → (¬ (Meaning.hasWin E w a t b q))

def fullTree (w a t : M) : Prop :=
  ∀ s, (E s t) ↔ (Meaning.node E w a s)

def oneOne (f : M) : Prop :=
  ∀ x, ∀ y, ∀ z, ((graphValue E f x z) ∧ (graphValue E f y z)) → (Eq x y)

def embedding (w a f : M) : Prop :=
  (Meaning.seqOn E w a f) ∧ (Meaning.oneOne E f)

def mapped (f x y : M) : Prop :=
  ∀ i, ∀ j, (graphValue E x i j) → (∃ k, (graphValue E f j k) ∧ (graphValue E y i k))

def imageTree (w a t f c : M) : Prop :=
  ∀ u, (E u c) ↔ (∃ s, ∃ n, (E s t) ∧ (Meaning.word E w a n s) ∧ (Meaning.word E w w n u) ∧ (Meaning.mapped E f s u))

def firstFault (w c y i : M) : Prop :=
  ∃ j, ∃ r, ∃ s, (E i w) ∧ (E j w) ∧ (Omega.nextSet E i j) ∧ (isRestriction E y i r) ∧ (E r c) ∧ (isRestriction E y j s) ∧ (¬ (E s c))

def errorWin (w c e y : M) : Prop :=
  ∃ i, (Meaning.firstFault E w c y i) ∧ (¬ (E i e))

def integerPay (w b f c e d : M) : Prop :=
  ∀ y, (E y d) ↔ ((Meaning.seqOn E w w y) ∧ ((∃ x, (E x b) ∧ (Meaning.mapped E f x y)) ∨ (Meaning.errorWin E w c e y)))

def neverErr (w c p v : M) : Prop :=
  ∀ r, ∀ n, ∀ s, ((E r v) ∧ (E r c) ∧ (Meaning.word E w w n r) ∧ (E n p) ∧ (E s v) ∧ (Meaning.child E w n r s)) → (E s c)

def agreesOn (w a t f s v : M) : Prop :=
  ∀ r, ∀ u, ∀ n, ((E r t) ∧ (Meaning.word E w a n r) ∧ (Meaning.word E w w n u) ∧ (Meaning.mapped E f r u)) → ((E r s) ↔ (E u v))

def transfer (w a t b f c d h p : M) : Prop :=
  (∀ v, (Meaning.winning E w w h d p v) → ((Meaning.neverErr E w c p v) ∧ (∃ s, (Meaning.winning E w a t b p s) ∧ (Meaning.agreesOn E w a t f s v)))) ∧ (∀ s, (Meaning.winning E w a t b p s) → (∃ v, (Meaning.winning E w w h d p v) ∧ (Meaning.agreesOn E w a t f s v)))

def errorLaw (w : M) : Prop :=
  ∀ a, ∀ t, ∀ b, ∀ f, ((Meaning.game E w a t b) ∧ (Meaning.embedding E w a f)) → (∃ c, ∃ e, ∃ h, ∃ d, ∃ l, ∃ o, (Meaning.alternates E w e) ∧ (Meaning.starts E e) ∧ (Meaning.imageTree E w a t f c) ∧ (Meaning.fullTree E w w h) ∧ (Meaning.integerPay E w b f c e d) ∧ (Meaning.game E w w h d) ∧ (∀ x, (E x l) ↔ (Meaning.branch E w w c x)) ∧ (Meaning.closedRel E w w h l) ∧ (∀ x, (E x o) ↔ ((Meaning.seqOn E w w x) ∧ (Meaning.errorWin E w c e x))) ∧ (Meaning.openRel E w w h o) ∧ (∀ p, (Meaning.alternates E w p) → (Meaning.transfer E w a t b f c d h p)) ∧ ((Meaning.determined E w a t b) ↔ (Meaning.determined E w w h d)))

def shift (w d x y : M) : Prop :=
  (∃ z, (Omega.voidSet E z) ∧ (graphValue E y z d)) ∧ (∀ i, ∀ j, (graphValue E x i j) → (∃ k, (E k w) ∧ (Omega.nextSet E i k) ∧ (graphValue E y k j)))

def prepend (w a d s u : M) : Prop :=
  ∃ n, ∃ m, (Meaning.word E w a n s) ∧ (Meaning.word E w a m u) ∧ (Omega.nextSet E n m) ∧ (Meaning.shift E w d s u)

def dummyTree (w a t d h : M) : Prop :=
  ∀ u, (E u h) ↔ ((Omega.voidSet E u) ∨ (∃ s, (E s t) ∧ (Meaning.prepend E w a d s u)))

def dualPay (w a t b d c : M) : Prop :=
  ∀ y, (E y c) ↔ ((Meaning.seqOn E a w y) ∧ (∃ x, (Meaning.branch E w a t x) ∧ (¬ (E x b)) ∧ (Meaning.shift E w d x y)))

def dummyLaw (w : M) : Prop :=
  ∀ a, ∀ t, ∀ b, ∀ d, ((Meaning.game E w a t b) ∧ (E d a)) → (∃ h, ∃ c, (Meaning.dummyTree E w a t d h) ∧ (Meaning.dualPay E w a t b d c) ∧ (Meaning.game E w a h c) ∧ (∀ p, ∀ q, ((Meaning.alternates E w p) ∧ (Meaning.alternates E w q) ∧ (Meaning.opposite E w p q)) → ((Meaning.hasWin E w a t b p) ↔ (Meaning.hasWin E w a h c q))) ∧ ((Meaning.determined E w a t b) ↔ (Meaning.determined E w a h c)))

def allStrategies (w t h : M) : Prop :=
  ∀ z, (E z h) ↔ (∃ p, ∃ s, (Meaning.strategy E w w t p s) ∧ (kuratowski E p s z))

def strategyCodes (w t h f : M) : Prop :=
  (Meaning.allStrategies E w t h) ∧ (graphOn E f h) ∧ (Meaning.oneOne E f) ∧ (∀ z, ∀ x, (graphValue E f z x) → (Meaning.seqOn E w w x))

def codingLaw (w : M) : Prop :=
  ∃ t, ∃ h, ∃ f, (Meaning.fullTree E w w t) ∧ (Meaning.strategyCodes E w t h f)

def playersLaw (w : M) : Prop :=
  ∃ p, ∃ q, (Meaning.alternates E w p) ∧ (Meaning.alternates E w q) ∧ (Meaning.opposite E w p q) ∧ (Meaning.starts E p) ∧ (∀ r, (Meaning.alternates E w r) → ((Eq r p) ∨ (Eq r q)))

def blockAlphabet (a k b : M) : Prop :=
  ∀ u, (E u b) ↔ ((E u a) ∨ (∃ x, ∃ y, (E x a) ∧ (E y k) ∧ ((kuratowski E x y u) ∨ (∃ z, ∃ v, (E z k) ∧ (kuratowski E x y v) ∧ (kuratowski E z v u)))))

def blockNode (w a b e s : M) : Prop :=
  (Meaning.node E w b s) ∧ (∀ i, ∀ j, ((graphValue E s i j) ∧ (¬ (E i e))) → (E j a))

def blockTree (w a b e h : M) : Prop :=
  ∀ s, (E s h) ↔ (Meaning.blockNode E w a b e s)

def matchingStep (w e i s x y : M) : Prop :=
  ∃ u, ∃ v, ∃ j, (graphValue E s i u) ∧ (graphValue E x i v) ∧ (graphValue E y i j) ∧ (((¬ (E i e)) ∧ (Eq u v)) ∨ ((E i e) ∧ (((Omega.voidSet E i) ∧ (kuratowski E v j u)) ∨ (∃ r, ∃ z, ∃ l, (E r w) ∧ (Omega.nextSet E r i) ∧ (graphValue E y r z) ∧ (kuratowski E v j l) ∧ (kuratowski E z l u)))))

def completeBlock (w a k e t n s : M) : Prop :=
  ∃ x, ∃ y, ∃ z, (Meaning.word E w a n x) ∧ (Meaning.word E w k n y) ∧ (kuratowski E x y z) ∧ (E z t) ∧ (∀ i, (E i n) → (Meaning.matchingStep E w e i s x y))

def blockSafe (w a k e t x : M) : Prop :=
  ∀ n, ∀ s, ((E n w) ∧ (¬ (E n e)) ∧ (isRestriction E x n s)) → (Meaning.completeBlock E w a k e t n s)

def blockPay (w a k b e t d h : M) : Prop :=
  ∀ x, (E x d) ↔ ((Meaning.branch E w b h x) ∧ (Meaning.blockSafe E w a k e t x))

def groupLaw (w : M) : Prop :=
  ∀ a, ∀ k, ∀ t, (¬ (Omega.voidSet E a)) → (∃ b, ∃ e, ∃ h, ∃ d, (Meaning.blockAlphabet E a k b) ∧ (Meaning.alternates E w e) ∧ (Meaning.starts E e) ∧ (Meaning.blockTree E w a b e h) ∧ (Meaning.blockPay E w a k b e t d h) ∧ (Meaning.game E w b h d) ∧ (Meaning.closedRel E w b h d))
end Meaning

namespace Expected
def inductiveCodeType := ∀ {α : Type}, α → Form α
def naturalsType := ∀ {α : Type}, α → Form α
def seqOnType := ∀ {α : Type}, α → α → α → Form α
def wordType := ∀ {α : Type}, α → α → α → α → Form α
def nodeType := ∀ {α : Type}, α → α → α → Form α
def childType := ∀ {α : Type}, α → α → α → α → Form α
def treeCodeType := ∀ {α : Type}, α → α → α → Form α
def branchType := ∀ {α : Type}, α → α → α → α → Form α
def gameType := ∀ {α : Type}, α → α → α → α → Form α
def alternatesType := ∀ {α : Type}, α → α → Form α
def startsType := ∀ {α : Type}, α → Form α
def oppositeType := ∀ {α : Type}, α → α → α → Form α
def quasiType := ∀ {α : Type}, α → α → α → α → α → Form α
def strategyType := ∀ {α : Type}, α → α → α → α → α → Form α
def winsType := ∀ {α : Type}, α → α → α → Form α
def winningType := ∀ {α : Type}, α → α → α → α → α → α → Form α
def hasWinType := ∀ {α : Type}, α → α → α → α → α → Form α
def determinedType := ∀ {α : Type}, α → α → α → α → Form α
def cylType := ∀ {α : Type}, α → α → α → α → Form α
def openRelType := ∀ {α : Type}, α → α → α → α → Form α
def closedRelType := ∀ {α : Type}, α → α → α → α → Form α
def tableTestType := ∀ {α : Type}, α → α → α → α → Form α
def tableWinningType := ∀ {α : Type}, α → α → α → α → α → α → Form α
def commonRunType := ∀ {α : Type}, α → α → α → α → α → Form α
def uniquePlayType := ∀ {α : Type}, α → α → α → α → Form α
def playLawType := ∀ {α : Type}, α → Form α
def exclusiveLawType := ∀ {α : Type}, α → Form α
def fullTreeType := ∀ {α : Type}, α → α → α → Form α
def oneOneType := ∀ {α : Type}, α → Form α
def embeddingType := ∀ {α : Type}, α → α → α → Form α
def mappedType := ∀ {α : Type}, α → α → α → Form α
def imageTreeType := ∀ {α : Type}, α → α → α → α → α → Form α
def firstFaultType := ∀ {α : Type}, α → α → α → α → Form α
def errorWinType := ∀ {α : Type}, α → α → α → α → Form α
def integerPayType := ∀ {α : Type}, α → α → α → α → α → α → Form α
def neverErrType := ∀ {α : Type}, α → α → α → α → Form α
def agreesOnType := ∀ {α : Type}, α → α → α → α → α → α → Form α
def transferType := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → Form α
def errorLawType := ∀ {α : Type}, α → Form α
def shiftType := ∀ {α : Type}, α → α → α → α → Form α
def prependType := ∀ {α : Type}, α → α → α → α → α → Form α
def dummyTreeType := ∀ {α : Type}, α → α → α → α → α → Form α
def dualPayType := ∀ {α : Type}, α → α → α → α → α → α → Form α
def dummyLawType := ∀ {α : Type}, α → Form α
def allStrategiesType := ∀ {α : Type}, α → α → α → Form α
def strategyCodesType := ∀ {α : Type}, α → α → α → α → Form α
def codingLawType := ∀ {α : Type}, α → Form α
def playersLawType := ∀ {α : Type}, α → Form α
def blockAlphabetType := ∀ {α : Type}, α → α → α → Form α
def blockNodeType := ∀ {α : Type}, α → α → α → α → α → Form α
def blockTreeType := ∀ {α : Type}, α → α → α → α → α → Form α
def matchingStepType := ∀ {α : Type}, α → α → α → α → α → α → Form α
def completeBlockType := ∀ {α : Type}, α → α → α → α → α → α → α → Form α
def blockSafeType := ∀ {α : Type}, α → α → α → α → α → α → Form α
def blockPayType := ∀ {α : Type}, α → α → α → α → α → α → α → α → Form α
def groupLawType := ∀ {α : Type}, α → Form α
def inductiveCodeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (a : α),
    Core.satisfies E (inductiveCode a) ρ ↔ Meaning.inductiveCode E (ρ a)
def naturalsReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (naturals w) ρ ↔ Meaning.naturals E (ρ w)
def seqOnReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (a n f : α),
    Core.satisfies E (seqOn a n f) ρ ↔ Meaning.seqOn E (ρ a) (ρ n) (ρ f)
def wordReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a n f : α),
    Core.satisfies E (word w a n f) ρ ↔ Meaning.word E (ρ w) (ρ a) (ρ n) (ρ f)
def nodeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a f : α),
    Core.satisfies E (node w a f) ρ ↔ Meaning.node E (ρ w) (ρ a) (ρ f)
def childReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w n s t : α),
    Core.satisfies E (child w n s t) ρ ↔ Meaning.child E (ρ w) (ρ n) (ρ s) (ρ t)
def treeCodeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t : α),
    Core.satisfies E (treeCode w a t) ρ ↔ Meaning.treeCode E (ρ w) (ρ a) (ρ t)
def branchReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t x : α),
    Core.satisfies E (branch w a t x) ρ ↔ Meaning.branch E (ρ w) (ρ a) (ρ t) (ρ x)
def gameReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α),
    Core.satisfies E (game w a t b) ρ ↔ Meaning.game E (ρ w) (ρ a) (ρ t) (ρ b)
def alternatesReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w p : α),
    Core.satisfies E (alternates w p) ρ ↔ Meaning.alternates E (ρ w) (ρ p)
def startsReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (p : α),
    Core.satisfies E (starts p) ρ ↔ Meaning.starts E (ρ p)
def oppositeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w p q : α),
    Core.satisfies E (opposite w p q) ρ ↔ Meaning.opposite E (ρ w) (ρ p) (ρ q)
def quasiReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t p s : α),
    Core.satisfies E (quasi w a t p s) ρ ↔ Meaning.quasi E (ρ w) (ρ a) (ρ t) (ρ p) (ρ s)
def strategyReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t p s : α),
    Core.satisfies E (strategy w a t p s) ρ ↔ Meaning.strategy E (ρ w) (ρ a) (ρ t) (ρ p) (ρ s)
def winsReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (b p x : α),
    Core.satisfies E (wins b p x) ρ ↔ Meaning.wins E (ρ b) (ρ p) (ρ x)
def winningReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b p s : α),
    Core.satisfies E (winning w a t b p s) ρ ↔ Meaning.winning E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) (ρ s)
def hasWinReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b p : α),
    Core.satisfies E (hasWin w a t b p) ρ ↔ Meaning.hasWin E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p)
def determinedReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α),
    Core.satisfies E (determined w a t b) ρ ↔ Meaning.determined E (ρ w) (ρ a) (ρ t) (ρ b)
def cylReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a x s : α),
    Core.satisfies E (cyl w a x s) ρ ↔ Meaning.cyl E (ρ w) (ρ a) (ρ x) (ρ s)
def openRelReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α),
    Core.satisfies E (openRel w a t b) ρ ↔ Meaning.openRel E (ρ w) (ρ a) (ρ t) (ρ b)
def closedRelReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b : α),
    Core.satisfies E (closedRel w a t b) ρ ↔ Meaning.closedRel E (ρ w) (ρ a) (ρ t) (ρ b)
def tableTestReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a x d : α),
    Core.satisfies E (tableTest w a x d) ρ ↔ Meaning.tableTest E (ρ w) (ρ a) (ρ x) (ρ d)
def tableWinningReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t d p s : α),
    Core.satisfies E (tableWinning w a t d p s) ρ ↔ Meaning.tableWinning E (ρ w) (ρ a) (ρ t) (ρ d) (ρ p) (ρ s)
def commonRunReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a s r x : α),
    Core.satisfies E (commonRun w a s r x) ρ ↔ Meaning.commonRun E (ρ w) (ρ a) (ρ s) (ρ r) (ρ x)
def uniquePlayReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a s r : α),
    Core.satisfies E (uniquePlay w a s r) ρ ↔ Meaning.uniquePlay E (ρ w) (ρ a) (ρ s) (ρ r)
def playLawReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (playLaw w) ρ ↔ Meaning.playLaw E (ρ w)
def exclusiveLawReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (exclusiveLaw w) ρ ↔ Meaning.exclusiveLaw E (ρ w)
def fullTreeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t : α),
    Core.satisfies E (fullTree w a t) ρ ↔ Meaning.fullTree E (ρ w) (ρ a) (ρ t)
def oneOneReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (f : α),
    Core.satisfies E (oneOne f) ρ ↔ Meaning.oneOne E (ρ f)
def embeddingReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a f : α),
    Core.satisfies E (embedding w a f) ρ ↔ Meaning.embedding E (ρ w) (ρ a) (ρ f)
def mappedReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (f x y : α),
    Core.satisfies E (mapped f x y) ρ ↔ Meaning.mapped E (ρ f) (ρ x) (ρ y)
def imageTreeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t f c : α),
    Core.satisfies E (imageTree w a t f c) ρ ↔ Meaning.imageTree E (ρ w) (ρ a) (ρ t) (ρ f) (ρ c)
def firstFaultReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w c y i : α),
    Core.satisfies E (firstFault w c y i) ρ ↔ Meaning.firstFault E (ρ w) (ρ c) (ρ y) (ρ i)
def errorWinReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w c e y : α),
    Core.satisfies E (errorWin w c e y) ρ ↔ Meaning.errorWin E (ρ w) (ρ c) (ρ e) (ρ y)
def integerPayReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w b f c e d : α),
    Core.satisfies E (integerPay w b f c e d) ρ ↔ Meaning.integerPay E (ρ w) (ρ b) (ρ f) (ρ c) (ρ e) (ρ d)
def neverErrReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w c p v : α),
    Core.satisfies E (neverErr w c p v) ρ ↔ Meaning.neverErr E (ρ w) (ρ c) (ρ p) (ρ v)
def agreesOnReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t f s v : α),
    Core.satisfies E (agreesOn w a t f s v) ρ ↔ Meaning.agreesOn E (ρ w) (ρ a) (ρ t) (ρ f) (ρ s) (ρ v)
def transferReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b f c d h p : α),
    Core.satisfies E (transfer w a t b f c d h p) ρ ↔ Meaning.transfer E (ρ w) (ρ a) (ρ t) (ρ b) (ρ f) (ρ c) (ρ d) (ρ h) (ρ p)
def errorLawReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (errorLaw w) ρ ↔ Meaning.errorLaw E (ρ w)
def shiftReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w d x y : α),
    Core.satisfies E (shift w d x y) ρ ↔ Meaning.shift E (ρ w) (ρ d) (ρ x) (ρ y)
def prependReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a d s u : α),
    Core.satisfies E (prepend w a d s u) ρ ↔ Meaning.prepend E (ρ w) (ρ a) (ρ d) (ρ s) (ρ u)
def dummyTreeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t d h : α),
    Core.satisfies E (dummyTree w a t d h) ρ ↔ Meaning.dummyTree E (ρ w) (ρ a) (ρ t) (ρ d) (ρ h)
def dualPayReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a t b d c : α),
    Core.satisfies E (dualPay w a t b d c) ρ ↔ Meaning.dualPay E (ρ w) (ρ a) (ρ t) (ρ b) (ρ d) (ρ c)
def dummyLawReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (dummyLaw w) ρ ↔ Meaning.dummyLaw E (ρ w)
def allStrategiesReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w t h : α),
    Core.satisfies E (allStrategies w t h) ρ ↔ Meaning.allStrategies E (ρ w) (ρ t) (ρ h)
def strategyCodesReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w t h f : α),
    Core.satisfies E (strategyCodes w t h f) ρ ↔ Meaning.strategyCodes E (ρ w) (ρ t) (ρ h) (ρ f)
def codingLawReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (codingLaw w) ρ ↔ Meaning.codingLaw E (ρ w)
def playersLawReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (playersLaw w) ρ ↔ Meaning.playersLaw E (ρ w)
def blockAlphabetReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (a k b : α),
    Core.satisfies E (blockAlphabet a k b) ρ ↔ Meaning.blockAlphabet E (ρ a) (ρ k) (ρ b)
def blockNodeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a b e s : α),
    Core.satisfies E (blockNode w a b e s) ρ ↔ Meaning.blockNode E (ρ w) (ρ a) (ρ b) (ρ e) (ρ s)
def blockTreeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a b e h : α),
    Core.satisfies E (blockTree w a b e h) ρ ↔ Meaning.blockTree E (ρ w) (ρ a) (ρ b) (ρ e) (ρ h)
def matchingStepReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w e i s x y : α),
    Core.satisfies E (matchingStep w e i s x y) ρ ↔ Meaning.matchingStep E (ρ w) (ρ e) (ρ i) (ρ s) (ρ x) (ρ y)
def completeBlockReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a k e t n s : α),
    Core.satisfies E (completeBlock w a k e t n s) ρ ↔ Meaning.completeBlock E (ρ w) (ρ a) (ρ k) (ρ e) (ρ t) (ρ n) (ρ s)
def blockSafeReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a k e t x : α),
    Core.satisfies E (blockSafe w a k e t x) ρ ↔ Meaning.blockSafe E (ρ w) (ρ a) (ρ k) (ρ e) (ρ t) (ρ x)
def blockPayReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w a k b e t d h : α),
    Core.satisfies E (blockPay w a k b e t d h) ρ ↔ Meaning.blockPay E (ρ w) (ρ a) (ρ k) (ρ b) (ρ e) (ρ t) (ρ d) (ρ h)
def groupLawReal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type} (ρ : α → M) (w : α),
    Core.satisfies E (groupLaw w) ρ ↔ Meaning.groupLaw E (ρ w)
end Expected

/-- Universal closure with the least inductive set as the only distinguished parameter. -/
def closeLaw (p : Form (Option Empty)) : L.Sentence :=
  Core.univ ((naturals none).imp p)

open FND05.SequenceTrees (initial body cylinder)
open GameRules
universe v

/-- Coordinates for standard finite words and runs in a set presentation.
These assumptions concern only numbers, graphs and restriction. In particular
no assumption about winning, strategies, or trees occurs here. -/
structure Coordinates (E : M → M → Prop) (w a : M) (A : Type v) where
  num : ℕ → M
  finite : List A → M
  run : (ℕ → A) → M
  natCode : Meaning.naturals E w
  numbers : ∀ i, E i w ↔ ∃ n, i = num n
  numInj : Function.Injective num
  next : ∀ n m, Omega.nextSet E (num n) (num m) ↔ m = n + 1
  lt : ∀ n m, E (num n) (num m) ↔ n < m
  zero : ∀ z, Omega.voidSet E z ↔ z = num 0
  nil : finite [] = num 0
  finiteInj : Function.Injective finite
  runInj : Function.Injective run
  domain : ∀ s i, graphOn E (finite s) i ↔ i = num s.length
  finiteGraphs : ∀ i s, Meaning.seqOn E a (num i) s ↔ ∃ l, s = finite l ∧ l.length = i
  infiniteGraphs : ∀ x, Meaning.seqOn E a w x ↔ ∃ y, x = run y
  cut : ∀ (l : List A) i, i ≤ l.length → ∀ r, isRestriction E (finite l) (num i) r ↔ r = finite (l.take i)
  initialGraph : ∀ y i r, isRestriction E (run y) (num i) r ↔ r = finite (initial y i)

namespace Coordinates
variable {A : Type v} {E : M → M → Prop} {w a : M} (C : Coordinates E w a A)
def words (t : M) (S : Set (List A)) := ∀ r, E r t ↔ ∃ s ∈ S, r = C.finite s
def paths (b : M) (B : Set (ℕ → A)) := ∀ x, E x b ↔ ∃ y ∈ B, x = C.run y
def side (p : M) (P : Player) := ∀ i, E i p ↔ ∃ n, i = C.num n ∧
  (if n % 2 = 0 then Player.I else Player.II) = P
end Coordinates

namespace Expected
def correspondence : Prop :=
  ∀ {M : Type u} {E : M → M → Prop} {w a : M} {A : Type v} (C : Coordinates E w a A)
    (G : Game A) (P : Player) (S : FND05.SequenceTrees.Tree A) (t b p s : M),
    C.words t G.tree.val → C.paths b G.payoff → C.side p P → C.words s S.val →
    Meaning.game E w a t b ∧
    (∀ x, Meaning.branch E w a s (C.run x) ↔ x ∈ body S) ∧
    (∀ x l, Meaning.cyl E w a (C.run x) (C.finite l) ↔ x ∈ cylinder l) ∧
    (Meaning.quasi E w a t p s ↔ Quasistrategy G P S) ∧
    (Meaning.strategy E w a t p s ↔ Strategy G P S) ∧
    (Meaning.winning E w a t b p s ↔ Winning G P S) ∧
    (Meaning.openRel E w a t b ↔ ∀ x ∈ G.payoff, ∃ l, x ∈ cylinder l ∧
      ∀ y ∈ body G.tree, y ∈ cylinder l → y ∈ G.payoff) ∧
    (Meaning.closedRel E w a t b ↔ ∀ x ∈ body G.tree, x ∉ G.payoff → ∃ l, x ∈ cylinder l ∧
      ∀ y ∈ body G.tree, y ∈ cylinder l → y ∉ G.payoff)
end Expected

def Expected.players : Prop := SetProof.proves Core.ZF (closeLaw (playersLaw none))

def Expected.play : Prop := SetProof.proves Core.ZF (closeLaw (playLaw none))

def Expected.exclusive : Prop := SetProof.proves Core.ZF (closeLaw (exclusiveLaw none))

def Expected.error : Prop := SetProof.proves Core.ZF (closeLaw (errorLaw none))

def Expected.dummy : Prop := SetProof.proves Core.ZF (closeLaw (dummyLaw none))

def Expected.coding : Prop := SetProof.proves Core.ZF (closeLaw (codingLaw none))

def Expected.group : Prop := SetProof.proves Core.ZF (closeLaw (groupLaw none))

end PC2D1.FND06.InternalPlays
