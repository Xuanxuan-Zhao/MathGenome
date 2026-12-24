import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLossDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green

namespace Specs.YeChenExp.CRestrict

open Set
open Geometry (conformalRadius)
open Green (planeGreen)
open CLossDef (X)

/-- Lemma 3.1, with the finitely valued Green height at distinct points. -/
def cost_of_restriction_type : Prop :=
  ∀ {Y V : Set ℂ} {z p : ℂ},
    IsOpen Y → IsSimplyConnected Y → Y ≠ univ →
    IsOpen V → IsSimplyConnected V → V ≠ univ →
    Y ⊆ V → z ∈ Y → p ≠ z →
    X (planeGreen Y z p) ≤ (conformalRadius Y z / conformalRadius V z) *
      X (planeGreen V z p)

/-- The inclusion inequality (7.5), expressed with the pole at zero. -/
def cost_of_restriction_zero_type : Prop :=
  ∀ {Y V : Set ℂ} {z : ℂ},
    IsOpen Y → IsSimplyConnected Y → Y ≠ univ →
    IsOpen V → IsSimplyConnected V → V ≠ univ →
    Y ⊆ V → z ∈ Y → z ≠ 0 →
    X (planeGreen Y 0 z) ≤ (conformalRadius Y z / conformalRadius V z) *
      X (planeGreen V 0 z)

end Specs.YeChenExp.CRestrict
