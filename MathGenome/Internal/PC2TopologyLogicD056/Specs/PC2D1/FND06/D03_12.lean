import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Presented
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

namespace PC2D1.FND06.D03_12
open FND05 Lightface Presented OrdinalApprox
universe u

/-- The instance of joint preservation needed here has parameters e and x.
Both input and output formulas are evaluated only on canonical names. -/
def Joint {X : Type u} [TopologicalSpace X] (z : Base) (D : Data X)
    (Φ : Set X →o Set X) : Prop :=
  ∀ P : Lightface.Relation 1 2, Lightface.Pi11 z P →
    ∃ Q : Lightface.Relation 1 2, Lightface.Pi11 z Q ∧
      ∀ (e : ℕ) (x y : X),
        Q (fun _ => e) ![canonical D x, canonical D y] ↔
        y ∈ Φ {w | P (fun _ => e) ![canonical D x, canonical D w]}

def Expected.inductionThroughNorm : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Base) (D : Data X),
    Presented.Recursive z D → ∀ Φ : Set X →o Set X, Joint z D Φ →
    Presented.Pi11 z D Φ.lfp ∧ Φ Φ.lfp = Φ.lfp ∧
    (∀ B, Φ B ⊆ B → Φ.lfp ⊆ B) ∧
    let A := lfpApprox Φ ⊥
    A 0 = ∅ ∧ (∀ i, A (i+1) = Φ (A i)) ∧
    (∀ i, Order.IsSuccLimit i → A i = ⋃ j : Set.Iio i, A j) ∧
    (∀ i, A i ⊆ Φ.lfp) ∧ ∃ i, A i = Φ.lfp

end PC2D1.FND06.D03_12
