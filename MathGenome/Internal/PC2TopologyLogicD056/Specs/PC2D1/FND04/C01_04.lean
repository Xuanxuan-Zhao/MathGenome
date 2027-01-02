import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Invert
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CutBound
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_03

namespace PC2D1.FND04.ProofHeight
open FirstOrder PC2D1.FND04.FOL Sequents CutElim
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)]

def bound (r : Nat) : Nat → Nat :=
  Nat.rec 0 (fun _ t => 1 + t + OneCut.budget r (2*t))

def rankK {Γ Δ : Context L} : LK true Γ Δ → Nat
  | .leaf _ => 0
  | .conjL _ p | .disjR _ p | .impR _ p | .allL _ _ p | .exR _ _ p
  | .allR _ _ _ p | .exL _ _ _ p => rankK p
  | .conjR _ p q | .disjL _ p q | .impL _ p q =>
    max (rankK p) (rankK q)
  | .cut _ D p q => max D.rank (max (rankK p) (rankK q))

def rankJ {Γ : Context L} {C : Pure L} : LJ true Γ C → Nat
  | .leaf _ => 0
  | .conjL _ p | .disjR₁ p | .disjR₂ p | .impR p | .allL _ _ p | .exR _ p
  | .allR _ _ p | .exL _ _ _ p => rankJ p
  | .conjR p q | .disjL _ p q | .impL _ p q =>
    max (rankJ p) (rankJ q)
  | .cut _ D p q => max D.rank (max (rankJ p) (rankJ q))

namespace Expected

def inversion : Prop :=
  Invert.Expected.lkConjL.{u,v} ∧
  Invert.Expected.lkConjR.{u,v} ∧
  Invert.Expected.lkDisjL.{u,v} ∧
  Invert.Expected.lkDisjR.{u,v} ∧
  Invert.Expected.lkImpL.{u,v} ∧
  Invert.Expected.lkImpR.{u,v} ∧
  Invert.Expected.lkAllL.{u,v} ∧
  Invert.Expected.lkAllR.{u,v} ∧
  Invert.Expected.lkExL.{u,v} ∧
  Invert.Expected.lkExR.{u,v} ∧
  Invert.Expected.ljConjL.{u,v} ∧
  Invert.Expected.ljConjR.{u,v} ∧
  Invert.Expected.ljDisjL.{u,v} ∧
  Invert.Expected.ljImpL.{u,v} ∧
  Invert.Expected.ljImpR.{u,v} ∧
  Invert.Expected.ljAllL.{u,v} ∧
  Invert.Expected.ljAllR.{u,v} ∧
  Invert.Expected.ljExL.{u,v}

def recursive : Prop := Computable₂ bound

def boundedK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ : Context L} (p : LK true Γ Δ) (r : Nat), rankK p ≤ r →
    ∃ w : LKFree Γ Δ, RunK p w ∧ w.height ≤ bound r p.height

def boundedJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Context L} {C : Pure L} (p : LJ true Γ C) (r : Nat), rankJ p ≤ r →
    ∃ w : LJFree Γ C, RunJ p w ∧ w.height ≤ bound r p.height

end Expected
end PC2D1.FND04.ProofHeight
