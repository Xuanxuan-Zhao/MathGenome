import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ReadSequent

namespace PC2D1.FND04.C01_02.Expected
open FirstOrder FOL Sequents Deductions ReadSequent
universe u v

def lj : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Finset (Pure L)) (C : Pure L),
    Nonempty (LJ true Γ C) ↔ Derives false ↑Γ C

def lk : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Finset (Pure L))
    (xs : List (Pure L)), xs.toFinset = Δ →
    (Nonempty (LK true Γ Δ) ↔ Derives true ↑Γ (disjunction xs))

end PC2D1.FND04.C01_02.Expected
