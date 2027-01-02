import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakRanks

namespace PC2D1.FND06.WeakCodes
open JointFoundations.FND02 FirstOrder.Language WeakTheory
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))
local notation "v7" => some (some (some (some (some (some (some none))))))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
local notation "u6" x:max => some (some (some (some (some (some x)))))

def injects (d w f : α) : Form α :=
  sequence w d f ⊓ Core.ball d (Core.ball (u1 d) (Core.ball (u2 w)
    ((Core.eval (u3 f) v2 v0 ⊓ Core.eval (u3 f) v1 v0).imp (Core.eq v2 v1))))

def countable (w d : α) : Form α := Core.exist (injects (u1 d) (u1 w) v0)

/-- Pᵢ consists of the tokens and all subsets of some strictly earlier level.
This cumulative recursion includes level zero, successors and unions at limits. -/
def iteration (T d f : α) : Form α :=
  Core.functionGraph f d ⊓ Core.ball d (Core.exist (Core.eval (u2 f) v1 v0 ⊓
    Core.exactSet (Core.mem v0 (u3 T) ⊔ Core.bex v2 (Core.exist
      (Core.eval (u5 f) v1 v0 ⊓ Core.subset v2 v0))) v0))

def supply (w T : α) : Form α :=
  Core.univ ((Core.ordinal v0 ⊓ countable (u1 w) v0).imp
    (Core.exist (Core.successor v1 v0 ⊓ Core.exist (iteration (u3 T) v1 v0))))

def settings (w M T : α) : Form α := omega w ⊓ pruned w M T ⊓ supply w T

def traceOf (T x p : α) : Form α :=
  Core.exactSet (Core.mem v0 (u1 T) ⊓ Core.subset v0 (u1 x)) p

def path (w M T p : α) : Form α :=
  Core.exist (play (u1 w) (u1 M) (u1 T) v0 ⊓ traceOf (u1 T) v0 (u1 p))

def body (w M T B : α) : Form α :=
  Core.exactSet (path (u1 w) (u1 M) (u1 T) v0) B

def pathsSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ ((settings v2 v1 v0).imp
    (Core.exist (body v3 v2 v1 v0) ⊓
    Core.univ ((play v3 v2 v1 v0).imp (Core.exist (traceOf v2 v1 v0 ⊓
      Core.univ ((play v5 v4 v3 v0 ⊓ traceOf v3 v0 v1).imp (Core.eq v0 v2)))))))))

def meets (p U : α) : Form α := Core.bex p (Core.mem v0 (u1 U))

def opened (B U A : α) : Form α :=
  Core.exactSet (Core.mem v0 (u1 B) ⊓ meets v0 (u1 U)) A

def complement (B A D : α) : Form α :=
  Core.exactSet (Core.mem v0 (u1 B) ⊓ (Core.mem v0 (u1 A)).not) D

def joined (w f D : α) : Form α :=
  Core.exactSet (Core.bex (u1 w) (Core.exist
    (Core.eval (u3 f) v1 v0 ⊓ Core.mem v2 v0))) D

/-- Closure on the path space, with arbitrary unions of cylinders as generators. -/
def sigma (w T B F : α) : Form α :=
  Core.ball F (Core.subset v0 (u1 B)) ⊓
  Core.univ ((Core.subset v0 (u1 T)).imp (Core.bex (u1 F) (opened (u2 B) v1 v0))) ⊓
  Core.ball F (Core.bex (u1 F) (complement (u2 B) v1 v0)) ⊓
  Core.univ ((sequence (u1 F) (u1 w) v0).imp (Core.bex (u1 F) (joined (u2 w) v1 v0)))

def borel (w T B A : α) : Form α :=
  Core.subset A B ⊓ Core.univ ((sigma (u1 w) (u1 T) (u1 B) v0).imp (Core.mem (u1 A) v0))

/-- r x y means y comes strictly before x. -/
def wellOrder (d r : α) : Form α :=
  Core.ball d (Core.ball (u1 d)
    ((Core.eq v1 v0 ⊔ Core.eval (u2 r) v1 v0 ⊔ Core.eval (u2 r) v0 v1) ⊓
    Core.ball (u2 d) ((Core.eval (u3 r) v2 v1 ⊓ Core.eval (u3 r) v1 v0).imp
      (Core.eval (u3 r) v2 v0)))) ⊓
  Core.univ ((Core.subset v0 (u1 d) ⊓ (Core.empty v0).not).imp
    (Core.bex v0 (Core.ball v1 (Core.eval (u3 r) v1 v0).not)))

def collapse (d r a f : α) : Form α :=
  Core.ordinal a ⊓ injects d a f ⊓
  Core.ball a (Core.bex (u1 d) (Core.eval (u2 f) v0 v1)) ⊓
  Core.ball d (Core.ball (u1 d) (Core.ball (u2 a) (Core.ball (u3 a)
    ((Core.eval (u4 f) v3 v1 ⊓ Core.eval (u4 f) v2 v0).imp
      ((Core.eval (u4 r) v3 v2).iff (Core.mem v0 v1))))))

def collapseSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ ((countable v2 v1 ⊓ wellOrder v1 v0).imp
    (Core.exist (countable v3 v0 ⊓ Core.exist (collapse v3 v2 v1 v0))))))

def before (w y x : α) : Form α :=
  (Core.subset x y ⊓ (Core.eq x y).not) ⊔
  Core.bex w (Core.bex (u1 w) (Core.bex (u2 w)
    (Core.eval (u3 y) v2 v1 ⊓ Core.eval (u3 x) v2 v0 ⊓ Core.mem v1 v0 ⊓
    Core.ball v2 (Core.ball (u4 w) ((Core.eval (u5 y) v1 v0).imp (Core.eval (u5 x) v1 v0))))))

def dictionary (w d r : α) : Form α :=
  Core.ball d (Core.ball (u1 d) ((Core.eval (u2 r) v1 v0).iff (before (u2 w) v0 v1)))

def syntaxTree (w d : α) : Form α :=
  tree w w d ⊓ Core.bex d (Core.empty v0) ⊓
    (Core.exist (play (u1 w) (u1 w) (u1 d) v0)).not

def dictionarySentence : L.Sentence :=
  Core.univ (Core.univ ((omega v1 ⊓ syntaxTree v1 v0).imp
    (countable v1 v0 ⊓ Core.exist (dictionary v2 v1 v0 ⊓ wellOrder v1 v0))))

/-- c marks unary complement nodes. All other internal nodes take unions.
At leaves the row of l lists the cylinders to accept. -/
def code (w T d c l : α) : Form α :=
  syntaxTree w d ⊓ Core.subset c d ⊓
  Core.ball c (Core.bex (u1 d) (step v1 v0 ⊓
    Core.ball (u2 d) ((step v2 v0).imp (Core.eq v0 v1)))) ⊓
  Core.ball l (Core.bex (u1 d) (Core.bex (u2 T) (Core.pair v1 v0 v2)))

def test (d c l p h s : α) : Form α :=
  (Core.mem s c ⊓ Core.bex d (step (u1 s) v0 ⊓ (Core.mem v0 (u1 h)).not)) ⊔
  ((Core.mem s c).not ⊓
    (Core.bex d (step (u1 s) v0 ⊓ Core.mem v0 (u1 h)) ⊔
    ((Core.bex d (step (u1 s) v0)).not ⊓ Core.bex p (Core.eval (u1 l) (u1 s) v0))))

def truth (d c l p h : α) : Form α :=
  Core.subset h d ⊓ Core.ball d ((Core.mem v0 (u1 h)).iff
    (test (u1 d) (u1 c) (u1 l) (u1 p) (u1 h) v0))

def truthSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ
    ((omega v5 ⊓ code v5 v4 v3 v2 v1).imp (Core.exist (truth v4 v3 v2 v1 v0 ⊓
      Core.univ ((truth v5 v4 v3 v2 v0).imp (Core.eq v0 v1))))))))))

def represents (B A d c l : α) : Form α :=
  Core.exactSet (Core.mem v0 (u1 B) ⊓ Core.exist
    (truth (u2 d) (u2 c) (u2 l) v1 v0 ⊓ Core.bex v0 (Core.empty v0))) A

def coded (w T B A : α) : Form α :=
  Core.exist (Core.exist (Core.exist (code (u3 w) (u3 T) v2 v1 v0 ⊓
    represents (u3 B) (u3 A) v2 v1 v0)))

def codesSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ (Core.univ
    ((settings v3 v2 v1 ⊓ body v3 v2 v1 v0).imp
      (Core.exist (Core.exactSet (coded v5 v3 v2 v0) v0 ⊓ sigma v4 v2 v1 v0) ⊓
       Core.univ ((borel v4 v2 v1 v0).imp (coded v4 v2 v1 v0)))))))

namespace Expected
def paths : Prop := provable pathsSentence
def ordinalCollapse : Prop := provable collapseSentence
def dictionaryOrder : Prop := provable dictionarySentence
def evaluation : Prop := provable truthSentence
def borelCodes : Prop := provable codesSentence
end Expected
end PC2D1.FND06.WeakCodes
