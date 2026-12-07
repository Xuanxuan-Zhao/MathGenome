import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingByProjectiveTranslation
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionResidualCycle
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ChowMovingLemma

open _root_.SchemeFoundations.ChowCycleSpecs
open MovingByProjectiveTranslation (TestSubvariety)
open MovingProjectionResidualCycle (P projectiveSpace)
open private embeddingNoetherian from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionResidualCycle

/-- A graded cycle meets the tests properly if each integral component
satisfies the intersection dimension bound, with bottom denoting the empty set. -/
def MeetsTests {X : Scheme.{u}} {ι : Type u} {d : ℤ}
    (n : ℕ) (T : ι → TestSubvariety X) (a : Cycles X d) : Prop :=
  ∀ y ∈ a.support, ∀ j,
    topologicalKrullDim ↥(closure ({y.1} : Set X) ∩ Set.range (T j).ι) ≤
      dimBound (d + (T j).dim - n)

/-- Every cycle on a smooth projective integral variety over an algebraically
closed field has a rationally equivalent representative meeting the finite
family properly. An embedding in projective space presents projectivity. -/
def movingLemmaType : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (N n : ℕ) {X : Scheme.{u}}
    [IsIntegral X] (i : X ⟶ P k N) [IsClosedImmersion i]
    [Smooth (i ≫ (projectiveSpace k N).hom)],
    topologicalKrullDim X = (n : WithBot ℕ∞) →
    ∀ {ι : Type u} [Finite ι] (T : ι → TestSubvariety X) (d : ℤ),
    letI := embeddingNoetherian i
    ∀ a : Cycles X d, ∃ b : Cycles X d, MeetsTests n T b ∧
      QuotientAddGroup.mk' (RationalEquivalence X d) b =
        QuotientAddGroup.mk' (RationalEquivalence X d) a

end Specs.SchemeFoundations.ChowMovingLemma
