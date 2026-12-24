import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMass

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CTransport

/-- The one-step loss of Green-weighted area under a universal punctured covering.
The pushforward is evaluated by taking the preimage, since the source measure is
supported on `V` and the representative of `F` is arbitrary off `V`. -/
def greenWeightedArea_punctured_le_type : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
    ∀ {U V : Set ℂ} {F : ℂ → ℂ} {y : ℂ},
      IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
      IsSimplyConnected V → Geometry.PlaneHolomorphicCover V (U \ {0}) F →
      y ∈ V → ∀ B : Set ℂ, MeasurableSet B → B ⊆ U →
        CWeightedDef.greenWeightedArea U (F y) p B ≤
          CWeightedDef.greenWeightedArea V y p (F ⁻¹' B) +
            ENNReal.ofReal (C * min ((Geometry.green U 0 (F y)).toReal ^ p) 1)

end Specs.YeChenExp.CTransport
