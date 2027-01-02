import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakRanks

namespace PC2D1.FND06.WeakWins
open JointFoundations.FND02 WeakTheory FirstOrder.Language
variable {α : Type} {n : ℕ}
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

/-- Keep the past as a forced initial segment. The table is always
interpreted on the original alphabet, with absolute parity. -/
def cone (T p D : α) : Form α :=
  Core.exactSet (Core.mem v0 (u1 T) ⊓
    (Core.subset v0 (u1 p) ⊔ Core.subset (u1 p) v0)) D

def winsAt (w M T C p S : α) : Form α :=
  Core.exist (cone (u1 T) (u1 p) v0 ⊓
    winning .I (u1 w) (u1 M) v0 (u1 S) (payoff (u2 w) (u2 C) v0))

def canWin (w M T C p : α) : Form α :=
  Core.exist (winsAt (u1 w) (u1 M) (u1 T) (u1 C) (u1 p) v0)

def specifies (φ : BinaryForm (Fin n)) (v : Fin n → α) (i y : α) : Form α :=
  Core.applyReplacement φ i y v ⊓ Core.univ
    ((Core.applyReplacement φ (u1 i) v0 (some ∘ v)).imp (Core.eq v0 (u1 y)))

/-- R codes membership in strategy trees by (case,node) pairs.
Only winning cases require a row. -/
def selected (w M T C p R i : α) : Form α :=
  (canWin w M T C p).imp (Core.exist
    (winsAt (u1 w) (u1 M) (u1 T) (u1 C) (u1 p) v0 ⊓
      Core.exactSet (Core.eval (u2 R) (u2 i) v0) v0))

def chooseSentence (trees codes starts : BinaryForm (Fin n)) : L.Sentence :=
  Core.closeInput (n := n) (Core.univ (Core.univ (Core.univ
    ((omega v2 ⊓ pruned v2 v1 v0).imp (Core.exist (Core.ball v4
      (Core.univ (Core.univ (Core.univ (
        let v : Fin n → _ := fun j => some (some (some (some (some (some (some (some (some j))))))))
        (specifies trees v v3 v2 ⊓ specifies codes v v3 v1 ⊓ specifies starts v v3 v0 ⊓
          pruned v7 v6 v2 ⊓ Core.subset v2 v5 ⊓ table v7 v5 v1 ⊓ Core.mem v0 v2).imp
          (selected v7 v6 v2 v1 v0 v4 v3)))))))))))

/-- A partial I strategy can stop at winning positions. All infinite
branches that never stop must already win. -/
def partialWin (w M T C K : α) : Form α :=
  tree w M K ⊓ Core.bex K (Core.empty v0) ⊓ Core.subset K T ⊓
  Core.univ ((play (u1 w) (u1 M) (u1 K) v0).imp (payoff (u1 w) (u1 C) v0)) ⊓
  Core.ball K (
    (Core.bex (u1 K) (step v1 v0) ⊓
      ((turn .I (u1 w) v0).imp (Core.ball (u1 K) (Core.ball (u2 K)
        ((step v2 v1 ⊓ step v2 v0).imp (Core.eq v1 v0))))) ⊓
      ((turn .II (u1 w) v0).imp (Core.ball (u1 T)
        ((step v1 v0).imp (Core.mem v0 (u2 K)))))) ⊔
    ((Core.bex (u1 K) (step v1 v0)).not ⊓ canWin (u1 w) (u1 M) (u1 T) (u1 C) v0))

def paste (w M T C K : α) : Form α :=
  Core.exist (winning .I (u1 w) (u1 M) (u1 T) v0 (payoff (u2 w) (u2 C) v0) ⊓
    Core.subset (u1 K) v0)

def full (w M T C D : α) : Form α :=
  Core.exactSet (Core.mem v0 (u1 T) ⊓ Core.ball (u1 T)
    ((Core.subset v0 v1).imp (canWin (u2 w) (u2 M) (u2 T) (u2 C) v0).not)) D

/-- T may itself be a cone, and C may contain nodes outside T. -/
def onSubtrees (P : ∀ {β : Type}, β → β → β → β → Form β) : L.Sentence :=
  Core.univ (Core.univ (Core.univ (Core.univ (Core.univ
    ((game v4 v3 v2 v1 ⊓ pruned v4 v3 v0 ⊓ Core.subset v0 v2).imp (P v4 v3 v0 v1))))))

def pasteSentence : L.Sentence :=
  onSubtrees fun w M T C => Core.univ
    ((partialWin (u1 w) (u1 M) (u1 T) (u1 C) v0).imp
      (paste (u1 w) (u1 M) (u1 T) (u1 C) v0))

def nonlosingSentence : L.Sentence :=
  onSubtrees fun w M T C =>
    (hasWin .I w M T (payoff (u1 w) (u1 C) v0)).not.imp
      (Core.exist (full (u1 w) (u1 M) (u1 T) (u1 C) v0 ⊓
        quasi .II (u1 w) (u1 M) (u1 T) v0 ⊓
        Core.ball v0 (canWin (u2 w) (u2 M) v1 (u2 C) v0).not))

namespace Expected
def simultaneous : Prop := ∀ {n : ℕ} (trees codes starts : BinaryForm (Fin n)),
  provable (chooseSentence trees codes starts)
def pasting : Prop := provable pasteSentence
def nonlosing : Prop := provable nonlosingSentence
end Expected
end PC2D1.FND06.WeakWins
