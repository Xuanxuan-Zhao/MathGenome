import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProgressLift

namespace PC2D1.FND04.D02_02
open Arithmetic HilbertSyntax PABase InductionOrders FiniteRecords ProgressLift

/-- One arithmetic presentation of the Cantor notation system, with a
separate closed PAX derivation for each standard bound and formula. -/
def expected : Prop :=
  ∃ (p : Presentation) (a c s n m : F) (A : Nat → Nat → Nat),
    p.arg = 1 ∧ p.left = 1 ∧ p.right = 2 ∧ p.D = dom a ∧ p.R = rel c ∧
    unary a (fun x => (Cantor.valid x).toNat) ∧
    binary c (fun x y => (Cantor.less x y).toNat) ∧
    Primrec₂ A ∧ binary s A ∧ CantorAdd.Laws c a s n m ∧
    (∀ i, i ∈ p.domain ↔ Cantor.Term i) ∧ (∀ i j, p.precedes i j ↔ Cantor.Lt i j) ∧
    ∀ i, Cantor.Term i → ∀ x Y, Proves PAX (p.TIbelow i x Y)

end PC2D1.FND04.D02_02
