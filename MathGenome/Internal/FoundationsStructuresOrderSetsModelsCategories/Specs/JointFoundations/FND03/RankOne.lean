import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_05
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Order.Interval.Set.OrdConnected

open JointFoundations.FND03.Valued JointFoundations.FND07.HolderSup
namespace JointFoundations.FND03.RankOne
universe u v w

def IsRankOne (G : Type u) [AddCommGroup G] [LinearOrder G] : Prop :=
  Nontrivial G ∧ ∀ H : AddSubgroup G, Set.OrdConnected (H : Set G) → H ≠ ⊥ → H = ⊤

namespace Laws

def coordinates : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G],
    IsRankOne G → ∀ a : G, 0 < a →
    (∀ x : G, ∃ n : ℕ, |x| ≤ n • a) ∧
    ∃ r : G →+o ℝ, Function.Injective r ∧ (∀ x y, r x ≤ r y ↔ x ≤ y) ∧
      r a = 1 ∧ ∀ x, r x = sSup (cut a x)

def completion : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K), IsRankOne (Gamma A) →
    ∃ (L : Type u) (_ : Field L) (V : _root_.Valued L A.ValueGroup) (f : K →+* L),
      CompleteSpace L ∧ DenseRange f ∧ (∀ x, V.v (f x) = A.valuation x) ∧
      Henselian V.v.valuationSubring ∧
      ∃ h : IsValuedEmbedding A V.v.valuationSubring f, Immediate h

/-- A separably algebraic element is equivalently a simple polynomial root. -/
def descent : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K), Henselian A →
    ∀ {L : Type v} [Field L] {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
      [V : _root_.Valued L Γ] (f : K →+* L),
    IsValuedEmbedding A V.v.valuationSubring f → DenseRange f →
    ∀ (b : L) (p : Polynomial K), (p.map f).eval b = 0 →
      (p.derivative.map f).eval b ≠ 0 → ∃ a, f a = b

end Laws
end JointFoundations.FND03.RankOne
