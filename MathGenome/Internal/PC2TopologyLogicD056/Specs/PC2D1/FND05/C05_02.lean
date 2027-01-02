import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.KBOrder

namespace PC2D1.FND05.C05_02
open Lightface SequenceTrees Oracle KBOrder StringCodes
noncomputable section

def integers (A : Set ℕ) : Lightface.Relation 1 0 := fun a _ => a 0 ∈ A
def reals (A : Set Baire) : Lightface.Relation 0 1 := fun _ x => x 0 ∈ A
def wellOrders : Set Baire :=
  {x | (∀ i, x i ≤ 1) ∧ {i | x i = 1} ∈ woNames}

namespace Expected
def indices : Prop := ∀ z : Base, ∃ T : ℕ → SequenceTrees.Tree ℕ,
  (z = none → PrimrecPred (fun p : ℕ × ℕ => decode p.2 ∈ (T p.1).val)) ∧
  (∃ d, ∀ i q, characteristic {_n : ℕ | decode q ∈ (T i).val} 0 ∈
    phi d (oracle z) (FND04.PairData.pairT i q)) ∧
  Pi11 z (integers {i | WellFoundedTree (T i)}) ∧
  ∀ A, Pi11 z (integers A) → ∃ f : ℕ → ℕ, Primrec f ∧
    ∀ i, i ∈ A ↔ WellFoundedTree (T (f i))

def orders : Prop := ∀ z : Base, Pi11 z (reals wellOrders) ∧
  ∀ A, Pi11 z (reals A) → ∃ f : Baire → Baire,
    (∃ e, ∀ x : Reals 1, ∀ i, f (x 0) i ∈ phi e (inputOracle z x) i) ∧
    (∀ x i, f x i ≤ 1) ∧ ∀ x, x ∈ A ↔ f x ∈ wellOrders

def separation : Prop := ∀ z : Base,
  (∃ A, Pi11 z (integers A) ∧ ¬ Sigma11 z (integers A)) ∧
  ∃ B, Pi11 z (reals B) ∧ ¬ Sigma11 z (reals B)
end Expected
end
end PC2D1.FND05.C05_02
