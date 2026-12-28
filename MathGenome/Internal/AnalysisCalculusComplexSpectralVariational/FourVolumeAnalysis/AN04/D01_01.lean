import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01

noncomputable section
namespace FourVolumeAnalysis.AN04.Hardy

def η : FourVolumeAnalysis.AN04.HardySpec.ηType := FourVolumeAnalysis.AN04.HardySpec.η
def dm : FourVolumeAnalysis.AN04.HardySpec.dmType := FourVolumeAnalysis.AN04.HardySpec.dm
def holomorphic : FourVolumeAnalysis.AN04.HardySpec.holomorphicType := FourVolumeAnalysis.AN04.HardySpec.holomorphic
def radial : FourVolumeAnalysis.AN04.HardySpec.radialType := FourVolumeAnalysis.AN04.HardySpec.radial
def powerMean : FourVolumeAnalysis.AN04.HardySpec.powerMeanType := FourVolumeAnalysis.AN04.HardySpec.powerMean
def Mp : FourVolumeAnalysis.AN04.HardySpec.MpType := FourVolumeAnalysis.AN04.HardySpec.Mp
def hpNorm : FourVolumeAnalysis.AN04.HardySpec.hpNormType := FourVolumeAnalysis.AN04.HardySpec.hpNorm
def Hp : FourVolumeAnalysis.AN04.HardySpec.HpType := FourVolumeAnalysis.AN04.HardySpec.Hp
def hInfNorm : FourVolumeAnalysis.AN04.HardySpec.hInfNormType := FourVolumeAnalysis.AN04.HardySpec.hInfNorm
def HInf : FourVolumeAnalysis.AN04.HardySpec.HInfType := FourVolumeAnalysis.AN04.HardySpec.HInf
def cone : FourVolumeAnalysis.AN04.HardySpec.coneType := FourVolumeAnalysis.AN04.HardySpec.cone
def NTLimit : FourVolumeAnalysis.AN04.HardySpec.NTLimitType := FourVolumeAnalysis.AN04.HardySpec.NTLimit
def radius : FourVolumeAnalysis.AN04.HardySpec.radiusType := FourVolumeAnalysis.AN04.HardySpec.radius
def star : FourVolumeAnalysis.AN04.HardySpec.starType := FourVolumeAnalysis.AN04.HardySpec.star
def boundaryNorm : FourVolumeAnalysis.AN04.HardySpec.boundaryNormType := FourVolumeAnalysis.AN04.HardySpec.boundaryNorm
def radialLpConvergence : FourVolumeAnalysis.AN04.HardySpec.radialLpConvergenceType := FourVolumeAnalysis.AN04.HardySpec.radialLpConvergence

open Filter MeasureTheory HardySpec
open scoped Topology

theorem radius_mem (n : ℕ) : Hardy.radius n ∈ Set.Ioo (0 : ℝ) 1 := by
  change 0 < 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1
  constructor
  · exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  · exact sub_lt_self _ (by positivity)

theorem radius_tendsto : Tendsto Hardy.radius atTop (𝓝[<] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => (radius_mem n).2⟩
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ 2 h)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h'
  rw [sub_zero] at ht
  exact ht

theorem Mp_rpow {p : ℝ} (hp : 0 < p) (f : Disk → ℂ) (r : ℝ) :
    Hardy.Mp p f r ^ p = Hardy.powerMean p f r := by
  have h : 0 ≤ Hardy.powerMean p f r :=
    integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _
  change (Hardy.powerMean p f r ^ (1 / p)) ^ p = _
  rw [← Real.rpow_mul h, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

end FourVolumeAnalysis.AN04.Hardy
