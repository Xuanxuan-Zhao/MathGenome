import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a3
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a1
import Mathlib.SetTheory.Cardinal.Continuum

open JointFoundations.FND02
open PC2D1.FND06.Iteration PC2D1.FND06.PreExtender
open Cardinal
universe u
namespace PC2D1.FND06.FiniteClosure
noncomputable section

def Ext (S : Stage) := ∀ x y, (∀ z, S.r z x ↔ S.r z y) → x = y

/-- External ω-lists on the actual von Neumann naturals. -/
def CountablyClosed (S : Stage) :=
  ∀ w, Core.satisfies S.r (Core.Choice.leastInductive ()) (fun _ => w) →
    ∃ e : ℕ → S.X, (∀ x, S.r x w ↔ ∃ n, x = e n) ∧
      (∀ x, ¬ S.r x (e 0)) ∧
      (∀ n x, S.r x (e (n+1)) ↔ S.r x (e n) ∨ x = e n) ∧
      ∀ f : ℕ → S.X, ∃ g, Core.graphOn S.r g w ∧
        ∀ n, Core.graphValue S.r g (e n) (f n)

/-- For every ordinal up to and including the initial ordinal of the
continuum, every external assignment is represented by an internal graph. -/
def ThroughContinuum (S : Stage.{u}) :=
  ∀ c : S.X → ZFSet.{u}, Mostowski.Images S.r c →
    ∀ α : Ordinal.{u}, α ≤ (𝔠 : Cardinal.{u}).ord →
      ∃ a, c a = α.toZFSet ∧ ∀ f : Below S.r a → S.X,
        ∃ g, Core.graphOn S.r g a ∧ ∀ i, Core.graphValue S.r g i.val (f i)

def Common (S T : Stage.{u}) (a : S.X) (extra : Ordinal.{u}) :=
  ∀ (c : S.X → ZFSet.{u}) (d : T.X → ZFSet.{u}),
    Mostowski.Images S.r c → Mostowski.Images T.r d →
    ∀ z : ZFSet.{u}, z.rank < (c a).rank + extra →
      ((∃ x, c x = z) ↔ ∃ y, d y = z)

/-- Zermelo with choice and local Collection and Choice on the indicated
index set. In particular no assumption of unrestricted Replacement. -/
def LocalTheory (S : Stage) (a : S.X) :=
  SetTheory.models S.r ({Core.extensionalityAx, Core.emptySetAx, Core.pairingAx,
    Core.unionAx, Core.powerSetAx, Core.infinityAx, Core.foundationAx, Core.choiceAx} ∪
    {σ | ∃ n : ℕ, ∃ p : Form (Option (Fin n)), σ = Core.separation p}) ∧
  ∀ n (p : BinaryForm (Fin n)) v,
    SetTheory.collectsAt S.r p v a ∧ SetTheory.choosesAt S.r p v a

def Good (S : Stage) := WellFounded S.r ∧ Ext S ∧ CountablyClosed S

namespace Expected
def complete : Prop :=
  ∀ {S P T : Stage.{u}} (A : Active S P T), Ext S → CountablyClosed S →
    ExternalComplete A.F

def founded : Prop :=
  ∀ {S P T : Stage.{u}} (A : Active S P T), Ext S → CountablyClosed S →
    WellFounded P.r → WellFounded T.r

def step : Prop :=
  ∀ {S P T : Stage.{u}} (A : Active S P T), A.Nice →
    Good S → Good P → LocalTheory S A.B.support → LocalTheory P A.B.cut →
    Common S P A.B.κ Ordinal.omega0 →
    Good T ∧ Common S T A.B.support 0 ∧
      (ThroughContinuum S → ThroughContinuum P → ThroughContinuum T)

def stages : Prop :=
  ∀ {D : ℕ → Prop} (t : Tree.{u} D), t.Nice → t.Marked →
    SetTheory.models (t.M 0).r Core.ZFC → Good (t.M 0) → ThroughContinuum (t.M 0) →
    ∀ n, (∀ i, i < n → D i) →
      SetTheory.models (t.M n).r Core.ZFC ∧ Good (t.M n) ∧ ThroughContinuum (t.M n)
end Expected
end
end PC2D1.FND06.FiniteClosure
