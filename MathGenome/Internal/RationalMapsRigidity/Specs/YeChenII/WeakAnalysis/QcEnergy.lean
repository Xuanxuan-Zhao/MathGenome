import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Change
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

open D12Complex (SphereCoordinate sphereCoordinate)
open scoped ENNReal ContDiff

namespace YeChenII.QcEnergySpec

open DiskSpec QcSpec

/-- A property checked at a sphere point in every conformal chart pair containing it
and its image. -/
def InSphereCharts (H : S → S)
    (P : (ℂ → ℂ) → ℂ → Prop) : Prop :=
  ∀ (c d : SphereCoordinate) (x : S),
    x ∈ (sphereCoordinate c).source → H x ∈ (sphereCoordinate d).source →
    P (sphereMapIn H c d) (sphereCoordinate c x)

/-- Smoothness of the coordinate expressions of a sphere map. -/
def SmoothInSphereCharts (H : S → S) : Prop :=
  InSphereCharts H (fun f z => ContDiffAt ℝ ∞ f z)

/-- Positive real Jacobian in the conformal coordinates. -/
def PositiveInSphereCharts (H : S → S) : Prop :=
  InSphereCharts H (fun f z => 0 < (fderiv ℝ f z).det)

/-- The pointwise absolute-value Beltrami inequality for a smooth map. -/
def BeltramiBound (k : ℝ) (H : S → S) : Prop :=
  InSphereCharts H (fun f z => ‖planeDbar f z‖ ≤ k * ‖planeDz f z‖)

/-- The extremal-stretch ratio bound in variational form. It compares all
pairs of unit vectors. Both stretches are multiplied by the same density
ratio when measured in spherical length. -/
def SingularValueRatioLE (K : ℝ) (H : S → S) : Prop :=
  InSphereCharts H (fun f z => ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
    ‖planePartial u f z‖ ≤ K * ‖planePartial v f z‖)

def smooth_qc_energy_type : Prop :=
  ∀ (H : S ≃ₜ S) (k : ℝ), 0 ≤ k → k < 1 →
    SmoothInSphereCharts H → SmoothInSphereCharts H.symm →
    PositiveInSphereCharts H → BeltramiBound k H →
    let K := (1 + k) / (1 - k)
    SingularValueRatioLE K H ∧ SingularValueRatioLE K H.symm ∧
    sphericalDirichletEnergy H ≤ ENNReal.ofReal (K + 1) * sphericalArea Set.univ ∧
    sphericalDirichletEnergy H.symm ≤ ENNReal.ofReal (K + 1) * sphericalArea Set.univ

end YeChenII.QcEnergySpec
