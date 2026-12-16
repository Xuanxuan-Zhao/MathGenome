import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Twists
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TwistsDirect
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DistanceHeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SixConditions

namespace ShiftLimits.Classical.Twists

open OrdinaryV89

universe u

/-- The direct arithmetic equivalence uses the long-mean estimate and the
odd Euler-product argument. -/
theorem twistsIff : TwistsSpec.twistsIffStatement :=
  TwistsDirect.twists_iff

theorem heightIff : TwistsSpec.heightIffStatement :=
  TwistsDirect.height_iff

theorem cutoffIncrement : TwistsSpec.cutoffIncrementStatement :=
  DistanceHeights.cutoffIncrement

theorem twistTests : TwistsSpec.twistTestsStatement.{u} := by
  intro b hb hm
  obtain ⟨hU, hC, hO, hM, hE, _⟩ := SixConditions.sixConditions.{u} b hb hm
  have hD := (twistsIff b hb hm).symm
  exact ⟨hD, hD.trans hU, hD.trans hC, hD.trans hO, hD.trans hM, hD.trans hE⟩

theorem heightTests : TwistsSpec.heightTestsStatement.{u} := by
  intro b hb hm A hA
  obtain ⟨hU, hC, hO, hM, hE, _⟩ := SixConditions.sixConditions.{u} b hb hm
  have hD := (heightIff b hb A hA).symm
  exact ⟨hD, hD.trans hU, hD.trans hC, hD.trans hO, hD.trans hM, hD.trans hE⟩

theorem zeroTests : TwistsSpec.zeroTestsStatement.{u} := by
  intro b hb
  obtain ⟨hD, hU, hC, hO, hM, hE, _, _, _, _, hT, hHeight, _⟩ :=
    SixConditions.zeroConditions.{u} b hb
  exact ⟨hD, hU, hC, hO, hM, hE, hT, hHeight⟩

end ShiftLimits.Classical.Twists
