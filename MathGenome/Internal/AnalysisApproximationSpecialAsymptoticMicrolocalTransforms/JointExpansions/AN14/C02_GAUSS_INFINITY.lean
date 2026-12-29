import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS_INFINITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS_EULER
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS_CONNECT

open Complex
namespace JointExpansions.AN14

theorem gaussConnectAtInfinity : Specs.gaussConnectAtInfinity := by
  intro a b c hab hc z hnorm hz
  dsimp only
  have hv : (1-z)⁻¹ ∈ slitPlane := by
    rw [← Pfaff.one_sub hz]
    exact Pfaff.maps hz
  have hn : ‖(1-z)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hnorm
  have hd : c-a-(c-b) = b-a := by ring
  have hi : ∀ n : ℤ, c-a-(c-b) ≠ n := by
    intro n he
    apply hab (-n)
    rw [Int.cast_neg, ← he, hd]
    ring
  have hp : (1-z) ^ (-a) * principalPower (1-z)⁻¹ (b-a) = (1-z) ^ (-b) := by
    have h0 : 1-z ≠ 0 := slitPlane_ne_zero hz
    rw [cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h0, principalPower,
      Complex.log_inv _ (slitPlane_arg_ne_pi hz), ← Complex.exp_add]
    congr 1
    ring
  have harg : z/(z-1) = 1-(1-z)⁻¹ := by
    rw [← Pfaff.one_sub hz, sub_sub_cancel]
  rw [one_div, gaussF_pfaff a b c hc z hz, harg,
    gaussConnectAtOne.1 a (c-b) c hc hi _ hn hv]
  unfold gaussConnectionSum
  dsimp only
  rw [hd, sub_sub_cancel, neg_sub, show 1-(b-a) = 1+a-b by ring,
    show 1+(b-a) = 1+b-a by ring, ← hp]
  ring

end JointExpansions.AN14
