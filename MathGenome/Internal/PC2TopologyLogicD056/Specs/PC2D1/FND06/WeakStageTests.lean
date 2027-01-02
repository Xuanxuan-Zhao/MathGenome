import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakLimits

namespace PC2D1.FND06.WeakStageTests
open JointFoundations.FND02 FirstOrder.Language WeakOpen WeakBounds WeakLimits
open JointFoundations.FND02.Core (graphOn graphValue setIncl)
variable {α M : Type} [Nonempty M] (E : M → M → Prop)
local notation "Sat" => Core.satisfies
local notation "G" => graphValue

def Correct (pos : Bool) (w a t D C L b s p i u : M) :=
  ∀ x y v h, Branch E w b s x → Branch E w a t y → Projects E s p x y →
    Sat E (WeakCodes.traceOf t y v) id → Sat E (WeakCodes.truth D C L v h) id →
    (Hits E u x ↔ if pos then E i h else ¬ E i h)

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u4" x:max => some (some (some (some x)))

def projectForm (s p x y : α) : Form α :=
  Core.ball s ((Core.subset v0 (u1 x)).imp (Core.exist
    (Core.eval (u2 p) v1 v0 ⊓ Core.subset v0 (u2 y))))

def correctForm (pos : Bool) (w a t D C L b s p i u : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ (
    (WeakTheory.play (u4 w) (u4 b) (u4 s) v3).imp (
    (WeakTheory.play (u4 w) (u4 a) (u4 t) v2).imp (
    (projectForm (u4 s) (u4 p) v3 v2).imp (
    (WeakCodes.traceOf (u4 t) v2 v1).imp (
    (WeakCodes.truth (u4 D) (u4 C) (u4 L) v1 v0).imp (
    (WeakTheory.hit (u4 u) v3).iff
      (if pos then Core.mem (u4 i) v0 else (Core.mem (u4 i) v0).not))))))))))

def Tests (pos : Bool) (w a t D C L b s p J Y : M) :=
  graphOn E Y J ∧ ∀ j u, G E Y j u →
    setIncl E u s ∧ Correct E pos w a t D C L b s p j u

namespace Expected
def satCorrect : Prop :=
  ∀ {α M : Type} [Nonempty M] {E : M → M → Prop} (pos : Bool)
    (w a t D C L b s p i u : α) (e : α → M),
    Sat E (correctForm pos w a t D C L b s p i u) e ↔
    Correct E pos (e w) (e a) (e t) (e D) (e C) (e L) (e b) (e s) (e p) (e i) (e u)

def stage : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w a t D C L i b s p m f g J Y N, Sat E (WeakTheory.omega w) id →
    Sat E (WeakTheory.pruned w a t) id → Sat E (WeakCodes.code w t D C L) id →
    E i D → Cover E w a t b s p m f g →
    (∀ j, E j J ↔ E j D ∧ Child E i j) →
    Tests E true w a t D C L b s p J Y → Tests E false w a t D C L b s p J N →
    ∃ u, setIncl E u s ∧ Correct E true w a t D C L b s p i u

def pullbacks : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w b s J T P U d r, Sat E (WeakTheory.omega w) id →
    Block E d r → setIncl E s d → setIncl E J d →
    graphOn E T J → graphOn E P J → graphOn E U J →
    (∀ j t p u, G E T j t → G E P j p → G E U j u → setIncl E u t ∧
      ∃ a m f g, Sat E (WeakTheory.tree w a t) id ∧ Cover E w a t b s p m f g) →
    ∃ V, Family E J r V ∧ ∀ j t p u v, G E T j t → G E P j p → G E U j u → G E V j v →
      setIncl E v s ∧ ∀ a x y, Sat E (WeakTheory.tree w a t) id →
        Branch E w b s x → Branch E w a t y → Projects E s p x y →
        (Hits E v x ↔ Hits E u y)
end Expected
end PC2D1.FND06.WeakStageTests
