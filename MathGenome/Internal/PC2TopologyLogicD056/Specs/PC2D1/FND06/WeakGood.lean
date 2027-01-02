import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakWins

namespace PC2D1.FND06.WeakGood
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

def entered (r i x : α) : Form α :=
  Core.exist (Core.eval (u1 r) (u1 i) v0 ⊓ hit v0 (u1 x))

def avoids (w M r s : α) : Form α :=
  Core.univ ((play (u1 w) (u1 M) (u1 s) v0).imp
    (Core.ball (u1 w) (entered (u2 r) v0 v1)).not)

def witness (w M T C r p s : α) : Form α :=
  Core.exist (WeakWins.cone (u1 T) (u1 p) v0 ⊓ quasi .II (u1 w) (u1 M) v0 (u1 s)) ⊓
  avoids w M r s ⊓ (hasWin .I w M s (payoff (u1 w) (u1 C) v0)).not

def good (w M T C r p : α) : Form α :=
  Core.exist (witness (u1 w) (u1 M) (u1 T) (u1 C) (u1 r) (u1 p) v0)

/-- The same membership formula works for every input, even without B ⊆ A.
The code row and table refer to the ambient tree. -/
def selection (φ : Form (Fin 7)) (w M T C r p : α) : Form α :=
  (good w M T C r p).imp (Core.exist
    (witness (u1 w) (u1 M) (u1 T) (u1 C) (u1 r) (u1 p) v0 ⊓
      Core.exactSet (Formula.relabel ![u2 w,u2 M,u2 T,u2 C,u2 r,u2 p,v0] φ) v0))

def uniformSentence (φ : Form (Fin 7)) : L.Sentence :=
  Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ
    ((game v5 v4 v3 v2 ⊓ pruned v5 v4 v1 ⊓ Core.subset v1 v3 ⊓ row v5 v3 v0).imp
      (Core.ball v1 (selection φ v6 v5 v2 v3 v1 v0))))))))

def Expected.uniform : Prop := ∃ φ, provable (uniformSentence φ)
end PC2D1.FND06.WeakGood
