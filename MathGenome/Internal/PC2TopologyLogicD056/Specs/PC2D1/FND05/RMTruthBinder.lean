import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruthRename

namespace PC2D1.FND05.RMTruthBinder
open PC2D1.FND04 TwoSort RM RMModelData RMTruthRename
open Arithmetic (succ)
local infixr:35 " ⋏ " => both
local infixr:28 " ⟹ " => entails

def opening (L : Nat) (k i a b d m : Tm) :=
  form L m a ⋏ someNum fun s => someNum fun u =>
    below b s ⋏ form L (succ s) u ⋏ renameP L (slots k b d) (allCode i a) (allCode s u) ⋏
    renameP L (opened k i b d s) a u

def Expected.openRename : Prop := ∀ L : Nat, Derives RCA0 ((languageP L ⟹
  every fun k => every fun i => every fun a => every fun b => every fun d =>
    form L k (allCode i a) ⟹
    (below i k ⟹ opening L k i a b d k) ⋏
    (no (below i k) ⟹ opening L k i a b d (succ i))) 0)

end PC2D1.FND05.RMTruthBinder
