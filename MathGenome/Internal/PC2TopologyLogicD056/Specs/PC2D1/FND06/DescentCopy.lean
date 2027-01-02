import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentDiagram

open JointFoundations.FND02
namespace PC2D1.FND06.DescentCopy
open Iteration FiniteClosure DescentDiagram ExtenderTruth
universe u
noncomputable section

def Counted (A P : Model.{u}) (σ : A.S.X → P.S.X) :=
  ∃ g w e, P.val g = graph A.val (P.val ∘ σ) ∧ Core.Omega.leastInductive P.S.r w ∧
    Core.graphOn P.S.r e w ∧
    ∀ z, P.S.r z g ↔ ∃ i, P.S.r i w ∧ Core.graphValue P.S.r e i z

def SameBelow (M N : Model.{u}) (a : ZFSet.{u}) :=
  ∀ z : ZFSet.{u}, z.rank < a.rank → (z ∈ M.set ↔ z ∈ N.set)

variable {p : ℕ → ℕ}
structure Prefix (C : Diagram.{u} p) (n : ℕ) where
  P : ℕ → Model.{u}
  σ : ∀ i, (C.B i).S.X → (P i).S.X
  closed : ∀ i, i ≤ n → CountablyClosed (P i).S
  elem : ∀ i, i ≤ n → SetTheory.elementary (C.B i).S.r (P i).S.r (σ i)
  counted : ∀ i, i ≤ n → Counted (C.B i) (P i) (σ i)
  same : ∀ i j, i < j → j ≤ n →
    SameBelow (P i) (P j) ((P i).val (σ i (C.a i).B.support))
  agree : ∀ i j, i < j → j ≤ n → ∀ x,
    ((C.B i).val x).rank < (C.ρ i).rank ∨ (C.B i).val x = C.ρ i →
    ∃ y, (C.B j).val y = (C.B i).val x ∧ (P j).val (σ j y) = (P i).val (σ i x)

variable {C : Diagram.{u} p} {n : ℕ}
def Prefix.φ (H : Prefix C n) := (H.P n).val (H.σ n (C.a n).B.support)

structure Copy (H : Prefix C n) where
  S : Model.{u}
  F : Active (H.P n).S (H.P (p n)).S S.S
  extender : F.E.graph = H.σ n (C.a n).E.graph
  critical : F.B.κ = H.σ n (C.a n).B.κ
  support : F.B.support = H.σ n (C.a n).B.support
  founded : WellFounded S.S.r
  closed : CountablyClosed S.S
  same : SameBelow (H.P n) S H.φ
  k : (C.U n).S.X → S.S.X
  elem : SetTheory.elementary (C.U n).S.r S.S.r k
  names : ∀ f a, ∃ g b, g.val = H.σ (p n) f.val ∧ b.val = H.σ n a.val ∧
    k ((C.a n).repr (name (C.a n).F (C.a n).rank (f,a))) =
      F.repr (name F.F F.rank (g,b))
  regular : Regular S.S (k (C.d n))
  above : H.φ ∈ S.val (k (C.d n))
  R : Model.{u}
  inside : R.set ∈ S.set
  cut : ∀ z, z ∈ R.set ↔ z ∈ S.set ∧ z.rank < (S.val (k (C.d n))).rank
  uMap : (C.B (n+1)).S.X → R.S.X
  restrict : ∀ x y, (C.B (n+1)).val x = (C.U n).val y → R.val (uMap x) = S.val (k y)
  elementary : SetTheory.elementary (C.B (n+1)).S.r R.S.r uMap
  counted : Counted (C.B (n+1)) R uMap
  agree : ∀ x, ((C.B n).val x).rank < (C.ρ n).rank ∨ (C.B n).val x = C.ρ n →
    ∃ y, (C.B (n+1)).val y = (C.B n).val x ∧ R.val (uMap y) = (H.P n).val (H.σ n x)
  subsets : ∀ z, z ∈ S.set → z ⊆ H.φ → z ∈ (H.P n).set
  inaccessible : ∃ a, S.val a = H.φ ∧ Inaccessible S.S a

def expected : Prop :=
  ∀ (t : OmegaTree.{u}), t.Nice → t.Marked → SetTheory.models (t.M 0).r Core.ZFC →
  WellFounded (t.M 0).r → D01_09b1.SmallSets (t.M 0) →
  ∀ a : ∀ i, t.Act i, (∀ i, t.At i (a i)) →
  ∀ (T : Truncation t a) (h : Hull.{u}) (D : Diagram.{u} t.parent),
    T.D.Lifts D h → ∀ m (H : Prefix D m), Nonempty (Copy H)
end
end PC2D1.FND06.DescentCopy
