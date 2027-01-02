import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PadCompression
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hulls
import Mathlib.SetTheory.ZFC.VonNeumann

open JointFoundations.FND02
namespace PC2D1.FND06.DescentDiagram
open Iteration FiniteClosure Mostowski PadCompression
universe u
noncomputable section

/-- A small presentation with actual transitive values. -/
structure Model where
  S : Stage.{u}
  val : S.X → ZFSet.{u}
  images : Images S.r val
  inj : Function.Injective val

def Model.set (M : Model.{u}) := ZFSet.range M.val

def graph {X : Type u} (f g : X → ZFSet.{u}) :=
  ZFSet.range fun x => ZFSet.pair (f x) (g x)

structure Hull where
  V : Model.{u}
  θ : Ordinal.{u}
  level : V.set = ZFSet.vonNeumann θ
  H : Model.{u}
  small : Countable H.S.X
  j : H.S.X → V.S.X
  elem : SetTheory.elementary H.S.r V.S.r j

def Hull.Lifts (h : Hull.{u}) (x y : ZFSet.{u}) :=
  ∃ a, h.H.val a = x ∧ h.V.val (h.j a) = y

def Regular (S : Stage.{u}) (a : S.X) :=
  Core.isInitial S.r a ∧ (∃ w, Core.Omega.leastInductive S.r w ∧ S.r w a) ∧
  ∀ d, S.r d a → ∀ f, Core.graphOn S.r f d →
    (∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y a) →
    ∃ b, S.r b a ∧ ∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y b

/-- U is the full set ultrapower before cutting to the next level. -/
structure Diagram (p : ℕ → ℕ) where
  B : ℕ → Model.{u}
  U : ℕ → Model.{u}
  a : ∀ n, Active (B n).S (B (p n)).S (U n).S
  d : ∀ n, (U n).S.X
  regular : ∀ n, Regular (U n).S (d n)
  above : ∀ n, (B n).val (a n).B.support ∈ (U n).val (d n)
  cut : ∀ n z, z ∈ (B (n+1)).set ↔ z ∈ (U n).set ∧ z.rank < ((U n).val (d n)).rank
  nice : ∀ n, Inaccessible (B n).S (a n).B.support
  supply : ∀ n, LocalTheory (B n).S (a n).B.support
  parent : ∀ n, LocalTheory (B (p n)).S (a n).B.cut
  target : ∀ n, LocalTheory (U n).S (d n)

namespace Diagram
variable {p : ℕ → ℕ} (D : Diagram.{u} p)
def E (n : ℕ) := (D.B n).val (D.a n).E.graph
def κ (n : ℕ) := (D.B n).val (D.a n).B.κ
def ρ (n : ℕ) := (D.B n).val (D.a n).B.support
def δ (n : ℕ) := (D.U n).val (D.d n)
def mapCode (n : ℕ) := graph (D.B (p n)).val ((D.U n).val ∘ (D.a n).map)

def Lifts (C : Diagram.{u} p) (h : Hull.{u}) :=
  ∀ n, h.Lifts (C.B n).set (D.B n).set ∧ h.Lifts (C.U n).set (D.U n).set ∧
    h.Lifts (C.E n) (D.E n) ∧ h.Lifts (C.κ n) (D.κ n) ∧ h.Lifts (C.ρ n) (D.ρ n) ∧
    h.Lifts (C.δ n) (D.δ n) ∧ h.Lifts (C.mapCode n) (D.mapCode n)
end Diagram

structure Truncation (t : OmegaTree.{u}) (a : ∀ n, t.Act n) where
  c : ∀ n, (t.M n).X → ZFSet.{u}
  images : ∀ n, Images (t.M n).r (c n)
  inj : ∀ n, Function.Injective (c n)
  β : ∀ n, (t.M n).X
  regular : ∀ n, Regular (t.M n) (β n)
  room : ∀ n, ∃ s, Core.isSuccessorCardinal (t.M n).r (a n).B.support s ∧
    (t.M n).r s (β n) ∧ (c n (a n).E.graph).rank < (c n (β n)).rank
  decrease : ∀ n, (t.M (n+1)).r (β (n+1)) ((a n).map (β (t.parent n)))
  D : Diagram.{u} t.parent
  base : ∀ n z, z ∈ (D.B n).set ↔ ∃ x, c n x = z ∧ z.rank < (c n (β n)).rank
  full : ∀ n z, z ∈ (D.U n).set ↔ ∃ x, c (n+1) x = z ∧
    z.rank < (c (n+1) ((a n).map (β (t.parent n)))).rank
  data : ∀ n, D.E n = c n (a n).E.graph ∧ D.κ n = c n (a n).B.κ ∧
    D.ρ n = c n (a n).B.support ∧ D.δ n = c (n+1) (β (n+1))
  restrict : ∀ n x y, (D.B (t.parent n)).val x = c (t.parent n) y →
    (D.U n).val ((D.a n).map x) = c (n+1) ((a n).map y)
  closed : ∀ n, CountablyClosed (D.B n).S ∧ CountablyClosed (D.U n).S

def Initial (A P : Model.{u}) (h : Hull.{u}) :=
  ∃ σ : A.S.X → P.S.X, SetTheory.elementary A.S.r P.S.r σ ∧
    (∀ x, h.Lifts (A.val x) (P.val (σ x))) ∧
    ∃ g w e, P.val g = graph A.val (P.val ∘ σ) ∧ Core.Omega.leastInductive P.S.r w ∧
      Core.graphOn P.S.r e w ∧
      ∀ z, P.S.r z g ↔ ∃ i, P.S.r i w ∧ Core.graphValue P.S.r e i z

def expected : Prop :=
  ∀ (t : OmegaTree.{u}), t.Nice → t.Marked → SetTheory.models (t.M 0).r Core.ZFC →
  WellFounded (t.M 0).r → D01_09b1.SmallSets (t.M 0) →
  ∀ a : ∀ n, t.Act n, (∀ n, t.At n (a n)) →
  ∀ ξ, Descends t ξ →
  ∃ (T : Truncation t a) (h : Hull.{u}) (C : Diagram.{u} t.parent),
    T.D.Lifts C h ∧ Initial (C.B 0) (T.D.B 0) h

end
end PC2D1.FND06.DescentDiagram
