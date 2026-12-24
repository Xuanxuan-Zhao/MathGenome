import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef

/-! # Two returns in strip coordinates

The inverse used in a return is chosen on the prescribed coordinate
neighborhood. Its inverse laws are available on the return domain.
-/

open Set
open scoped Function

namespace YeChenExp

abbrev returnStrip := Specs.YeChenExp.CReturnDef.returnStrip
abbrev returnRectangle := Specs.YeChenExp.CReturnDef.returnRectangle
abbrev ReturnChartFamily := @Specs.YeChenExp.CReturnDef.ReturnChartFamily
abbrev returnTime := Specs.YeChenExp.CReturnDef.returnTime
abbrev returnGCD := Specs.YeChenExp.CReturnDef.returnGCD
abbrev returnSliceCount := Specs.YeChenExp.CReturnDef.returnSliceCount
noncomputable abbrev returnHeight := Specs.YeChenExp.CReturnDef.returnHeight
abbrev returnMapDomain := Specs.YeChenExp.CReturnDef.returnMapDomain
noncomputable abbrev returnMap := Specs.YeChenExp.CReturnDef.returnMap
abbrev ReturnConverges := @Specs.YeChenExp.CReturnDef.ReturnConverges
abbrev ReturnOverlap := @Specs.YeChenExp.CReturnDef.ReturnOverlap
abbrev ReturnData := @Specs.YeChenExp.CReturnDef.ReturnData

theorem returnMap_spec {f chart : ℂ → ℂ} {U : Set ℂ} {t : ℕ} {Z : ℂ}
    (hZ : Z ∈ returnMapDomain f chart U t) :
    returnMap f chart U t Z ∈ U ∧ chart (returnMap f chart U t Z) = (f^[t]) (chart Z) := by
  obtain ⟨_, hImage⟩ := hZ
  exact Function.invFunOn_pos hImage

theorem returnMap_eq_of_eq {f chart : ℂ → ℂ} {U : Set ℂ} {t : ℕ} {Z W : ℂ}
    (hChart : InjOn chart U) (hW : W ∈ U) (hEq : chart W = (f^[t]) (chart Z)) :
    returnMap f chart U t Z = W := by
  change Function.invFunOn chart U ((f^[t]) (chart Z)) = W
  rw [← hEq]
  exact hChart.leftInvOn_invFunOn hW

end YeChenExp
