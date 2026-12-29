import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Data.EReal.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped RealInnerProductSpace

namespace A056

universe u v

/-- Cost cyclical monotonicity. The second coordinates advance one place,
including the last-to-first step. Cross-costs may be infinite. -/
def CostCyclicallyMonotone {X : Type u} {Y : Type v}
    (c : X × Y → EReal) (Γ : Set (X × Y)) : Prop :=
  ∀ (n : ℕ) (z : Fin (n + 1) → X × Y), (∀ i, z i ∈ Γ) →
    ∑ i, c (z i) ≤ ∑ i, c ((z i).1, (z (finRotate (n + 1) i)).2)

/-- Scalar-product cyclical monotonicity, with forward differences in x.
A cycle is any nonempty tuple in the set, possibly with repetitions. -/
def InnerCyclicallyMonotone {d : ℕ} (Γ : Set (E d × E d)) : Prop :=
  ∀ (n : ℕ) (z : Fin (n + 1) → E d × E d), (∀ i, z i ∈ Γ) →
    ∑ i, ⟪(z i).2, (z (finRotate (n + 1) i)).1 - (z i).1⟫ ≤ 0

namespace OTCyclesSpec

def costType := ∀ {X : Type u} {Y : Type v}, (X × Y → EReal) → Set (X × Y) → Prop
def costValue : costType.{u,v} := @CostCyclicallyMonotone.{u,v}

def innerType := ∀ {d : ℕ}, Set (E d × E d) → Prop
def innerValue : innerType := @InnerCyclicallyMonotone

end OTCyclesSpec
end A056
