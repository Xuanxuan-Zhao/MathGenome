import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_FLAT_PROPERTIES

noncomputable section
open scoped ENNReal
namespace A056.Flat
attribute [local instance] group uniform topology compatible

def MinimizesInBox [Fact IntegerFlatMetric.Spec.laws] [Fact PolyhedralOperations.Spec.boundary]
    {N : ℕ} (K : Set (E N)) (m : ℤ) (B : Chain N (m-1)) : Prop :=
  ∃ A : Chain N m, A ∈ inSet K m ∧ mass A < ∞ ∧ boundary A = B ∧
    ∀ C : Chain N m, mass C < ∞ → boundary C = B → mass A ≤ mass C

namespace Spec

def plateau : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
    ∀ {N : ℕ} {m : ℤ} {K : Set (E N)}, 1 ≤ m → m ≤ N → IsChainBox K →
      (interior K).Nonempty → ∀ B : Chain N (m-1), B ∈ inSet K (m-1) → mass B < ∞ →
      (∃ A : Chain N m, A ∈ inSet K m ∧ mass A < ∞ ∧ boundary A = B) →
      MinimizesInBox K m B

/-- Use m = k+1. In degree zero require a finite signed point sum of total zero. -/
def polyhedralPlateau : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
    ∀ {N k : ℕ} {K : Set (E N)}, k+1 ≤ N → IsChainBox K → (interior K).Nonempty →
    ∀ B : PolyhedralChain N k, B.val ∈ polyhedralIn K k → currentBoundary B.val = 0 →
    (∀ h : k = 0, ∃ (s : Finset (E N)) (n : E N → ℤ),
      (∀ x ∈ s, x ∈ K) ∧ (h ▸ B : PolyhedralChain N (0 : ℕ)).val =
        ∑ x ∈ s, n x • pointCurrent x ∧ ∑ x ∈ s, n x = 0) →
    MinimizesInBox K ((k : ℤ)+1)
      (embed (show PolyhedralChain N ((k : ℤ)+1-1) from
        (add_sub_cancel_right (k : ℤ) 1).symm ▸ B))

end Spec
end A056.Flat
