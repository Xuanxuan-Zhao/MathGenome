import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c1

open JointFoundations.FND02
namespace PC2D1.FND06.FixedDelta
open Iteration
universe u

/-- The external special case measures cardinality in Lean. Only the supplier needs the
extender. Low-rank fixation applies to every predecessor set, hence also
to the root sets retained by the preceding embeddings. -/
def expected : Prop :=
  ∀ {D : ℕ → Prop} (t : Tree.{u} D), t.Nice → t.Marked →
    SetTheory.models (t.M 0).r Core.ZFC → WellFounded (t.M 0).r →
    D01_09b1.SmallSets (t.M 0) →
    ∀ n, (∀ i, i < n → D i) → ∀ A : t.Act n, t.At n A →
    ∀ (s : (t.M n).X → ZFSet.{u}) (p : (t.M (t.parent n)).X → ZFSet.{u})
      (q : (t.M (n+1)).X → ZFSet.{u}),
    Mostowski.Images (t.M n).r s → Mostowski.Images (t.M (t.parent n)).r p →
    Mostowski.Images (t.M (n+1)).r q →
    ∀ (δ : Cardinal.{u}) (d : (t.M (t.parent n)).X),
    p d = δ.ord.toZFSet → Woodin.IsWoodin (t.M (t.parent n)).r d →
    (s A.B.support).rank < δ.ord →
    q (A.map d) = p d ∧
      ∀ θ : Ordinal.{u}, θ < (s A.B.κ).rank →
        ∀ x, (p x).rank ≤ θ → q (A.map x) = p x

end PC2D1.FND06.FixedDelta

namespace PC2D1.FND06.FixedDelta
open Iteration PreExtender ExtenderTruth Core
universe u

/-- A stage presented as a transitive class of the root universe. -/
structure View (V P : Iteration.Stage.{u}) (p : P.X → V.X) : Prop where
  inj : Function.Injective p
  members : ∀ x z, V.r z (p x) ↔ ∃ y, P.r y x ∧ p y = z

/-- Set restrictions in the ambient universe, including for maps between iterates. -/
def Restrictions (V P : Iteration.Stage.{u}) (p f : P.X → V.X) :=
  ∀ a, ∃ g, graphOn V.r g (p a) ∧
    ∀ x, P.r x a → graphValue V.r g (p x) (f x)

/-- The transitive presentation uses the actual ordinals for the common
coordinates and for the identity seeds, as in D01-09a1. -/
structure RealStep {V S P T : Iteration.Stage.{u}} (A : Active S P T)
    (s : S.X → V.X) (p : P.X → V.X) (q : T.X → V.X) : Prop where
  supplier : View V S s
  parent : View V P p
  target : View V T q
  cut : p A.B.cut = s A.B.κ
  coord : ∀ i : A.B.K, p (ground i) = s i.val
  seeds : ∀ I : Fn A.B, (∀ i, value I i = ground i) →
    ∀ b : A.B.Lg, q (A.repr (name A.F A.rank (I,b))) = s b.val
  codes : Restrictions V P p (q ∘ A.map)

/-- One active step. All ordinal comparisons, rank tests and graph codes
outside the individual stages are in V. The ordinal invariant of the
earlier path suffices for pointwise fixation on the full root rank segment. -/
def ambientExpected : Prop :=
  ∀ {V S P T : Iteration.Stage.{u}} (A : Active S P T)
    (s : S.X → V.X) (p : P.X → V.X) (q : T.X → V.X),
    RealStep (V := V) A s p q →
    SetTheory.models V.r Core.ZFC → SetTheory.models P.r Core.ZFC →
    ∀ d, Woodin.IsWoodin V.r (p d) → Woodin.IsWoodin P.r d →
    V.r (s A.B.support) (p d) →
    q (A.map d) = p d ∧
    ∀ (j : V.X → P.X), SetTheory.elementary V.r P.r j →
      Restrictions V V id (p ∘ j) →
      ∀ θ, V.r θ (s A.B.κ) →
      (∀ i, V.r i θ ∨ i = θ → p (j i) = i) →
      ∀ R L, Core.hierarchy V.r R L → Reflection.Def₂ V.r R →
      ∀ x i, R x i → V.r i θ ∨ i = θ →
        p (j x) = x ∧ q (A.map (j x)) = x

end PC2D1.FND06.FixedDelta
