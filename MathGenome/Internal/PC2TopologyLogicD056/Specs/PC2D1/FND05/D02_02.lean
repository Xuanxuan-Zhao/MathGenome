import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DenseDecEq

namespace PC2D1.FND05.D02_02
open MetricNames RationalCodes Oracle DenseDecEq Encodable
universe u

def Scaled {X : Type u} [m : MetricSpace X] (a b : ℕ → X) (A : Set ℕ)
    (r : ℝ) (M : MetricSpace X) : Prop :=
  r ∈ Set.Icc (1 : ℝ) 2 ∧ (Subsingleton X → r = 1) ∧
  (∀ x y : X, @dist X M.toDist x y = r * @dist X m.toDist x y) ∧
  @CompleteSpace X M.toUniformSpace ∧
  @ComputableMap X X m M a b A id ∧ @ComputableMap X X M m b a A id

def Tests {X : Type u} [MetricSpace X] (b : ℕ → X) (lt le : ℕ → ℕ) : Prop :=
  ∀ i j k : ℕ, (lt (encode (i,j,k)) = 1 ↔ dist (b i) (b j) < center k) ∧
    (le (encode (i,j,k)) = 1 ↔ dist (b i) (b j) ≤ center k)

def ordinarySpec : Prop :=
  ∀ {X : Type u} [m : MetricSpace X] [CompleteSpace X] (a : ℕ → X), Presentation a →
    ∃ b r M, @Scaled X m a b ∅ r M ∧ ComputablePoint center r ∧ @Presentation X M b ∧
      ∃ lt le, Computable lt ∧ Computable le ∧ @Tests X M b lt le

def relativeSpec : Prop :=
  ∀ {X : Type u} [m : MetricSpace X] [CompleteSpace X] (a : ℕ → X) (A : Set ℕ),
    RelativePresentation a A →
    ∃ b r M, @Scaled X m a b A r M ∧ PointRelative center A r ∧ @RelativePresentation X M b A ∧
      ∃ lt le, functionReducible lt A ∧ functionReducible le A ∧ @Tests X M b lt le

end PC2D1.FND05.D02_02
