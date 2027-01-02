import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentCopy

open JointFoundations.FND02
namespace PC2D1.FND06.DescentHull
open Iteration FiniteClosure DescentDiagram DescentCopy
universe u
noncomputable section

variable {p : ℕ → ℕ} {D : Diagram.{u} p} {n : ℕ} {H : Prefix D n}

/-- Present the internal hull by its transitive collapse P and the inverse
collapse j. Its range, including the bijection witnessing its size, is in S. -/
structure Reduced (C : Copy H) where
  P : Model.{u}
  j : P.S.X → C.R.S.X
  inj : Function.Injective j
  elem : SetTheory.elementary P.S.r C.R.S.r j
  inside : ZFSet.range (C.R.val ∘ j) ∈ C.S.set
  size : ∃ b : P.S.X ≃ {x // x ∈ H.φ},
    graph (C.R.val ∘ j) (fun i => (b i).val) ∈ C.S.set
  small : ∀ z ∈ C.S.set, z.rank < H.φ.rank ∨ z = H.φ →
    ∃ i, C.R.val (j i) = z
  parameters : ∃ g w e, C.R.val (j g) = graph (D.B (n+1)).val (C.R.val ∘ C.uMap) ∧
    Core.Omega.leastInductive C.R.S.r w ∧ Core.graphOn C.R.S.r (j e) w ∧
    ∀ z, C.R.S.r z (j g) ↔ ∃ i, C.R.S.r i w ∧ Core.graphValue C.R.S.r (j e) i z
  sequences : ∀ f : ℕ → P.S.X, ∃ i, C.R.val (j i) =
    graph (fun m : ULift.{u} ℕ => (m.down : Ordinal.{u}).toZFSet) (C.R.val ∘ j ∘ f ∘ ULift.down)
  closed : CountablyClosed P.S
  σ : (D.B (n+1)).S.X → P.S.X
  commutes : ∀ x, j (σ x) = C.uMap x
  counted : Counted (D.B (n+1)) P σ
  descends : P.set ∈ (H.P n).set

/-- The entire prefix is retained, including agreement at earlier supports. -/
def Extends {C : Copy H} (L : Reduced C) (K : Prefix D (n+1)) :=
  (∀ i, i ≤ n → (K.P i).set = (H.P i).set ∧
    ∀ x, (K.P i).val (K.σ i x) = (H.P i).val (H.σ i x)) ∧
  (K.P (n+1)).set = L.P.set ∧
  ∀ x, (K.P (n+1)).val (K.σ (n+1) x) = L.P.val (L.σ x)

def expected : Prop :=
  ∀ (t : OmegaTree.{u}), t.Nice → t.Marked → SetTheory.models (t.M 0).r Core.ZFC →
  WellFounded (t.M 0).r → D01_09b1.SmallSets (t.M 0) →
  ∀ a : ∀ i, t.Act i, (∀ i, t.At i (a i)) →
  ∀ (T : Truncation t a) (h : DescentDiagram.Hull.{u}) (D : Diagram.{u} t.parent),
    T.D.Lifts D h → ∀ m (H : Prefix D m),
    ∃ (C : Copy H) (L : Reduced C) (K : Prefix D (m+1)), Extends L K

end
end PC2D1.FND06.DescentHull
