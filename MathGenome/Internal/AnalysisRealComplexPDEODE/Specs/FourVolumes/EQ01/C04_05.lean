import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HalfSpace
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HalfUnique
import MathGenome.Internal.LinearPDE.P201Specs.Potential.BallGreen

open Metric Set MeasureTheory Filter P201 P201Specs.Elliptic.HalfSpaceLift
open scoped Topology
namespace FourVolumes.EQ01.C04_05.Spec

def ballExtension : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (R : ℝ), 0 < R →
    ∀ g : C(sphere (0 : Space n) R, ℝ), ∃ u, C03_04.Solves 0 R g u ∧
      (∀ x ∈ ball (0 : Space n) R,
        Integrable (fun y => BallPoisson.kernel 0 R x y • BallPoisson.boundaryValue 0 R g y)
          (sphereSurface 0 R) ∧ u x = BallPoisson.poissonIntegral 0 R g x) ∧
      ∀ v, C03_04.Solves 0 R g v → EqOn v u (closedBall 0 R)

open P201Specs.BallGreen in
def inversion : Prop :=
  DistributionStatement ∧ BoundaryZeroStatement ∧ SmoothStatement ∧
  CorrectionHarmonicStatement ∧ NormalDerivativeStatement ∧ CenterStatement ∧
  ∀ {n : ℕ}, 2 ≤ n → ∀ (R : ℝ), 0 < R → ∀ x ∈ ball (0 : Space n) R, x ≠ 0 →
    R < ‖imagePoint R x‖ ∧ ∀ y ∈ closedBall (0 : Space n) R,
      kernel 0 R x y = fundamentalKernel n (y-x) -
        ((R / ‖x‖) ^ (n-2) * fundamentalKernel n (y-imagePoint R x) +
          if n = 2 then Real.log (R / ‖x‖) / (2 * Real.pi) else 0)

def halfExtension : Prop :=
  HalfSpace.Spec.reflection ∧ HalfSpace.Spec.mass ∧ HalfSpace.Spec.dirichlet ∧
  ∀ {m : ℕ}, 1 ≤ m → ∀ (g : BoundedContinuousFunction (Space m) ℝ)
    (v : Space (m+1) → ℝ),
    ContDiffOn ℝ 2 v (openHalfSpace m) →
    (∀ p ∈ openHalfSpace m, laplacian v p = 0) →
    (∃ M : ℝ, ∀ p ∈ openHalfSpace m, |v p| ≤ M) →
    (∀ a : Space m, Tendsto v (𝓝[openHalfSpace m] (point a 0)) (𝓝 (g a))) →
    EqOn v (HalfSpace.Spec.extension g) (openHalfSpace m)

def complexBallExtension : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (R : ℝ), 0 < R →
    ∀ g : C(sphere (0 : Space n) R, ℂ), ∃ u, C03_04.Solves 0 R g u ∧
      (∀ x ∈ ball (0 : Space n) R,
        Integrable (fun y => BallPoisson.kernel 0 R x y • BallPoisson.boundaryValue 0 R g y)
          (sphereSurface 0 R) ∧ u x = BallPoisson.poissonIntegral 0 R g x) ∧
      ∀ v, C03_04.Solves 0 R g v → EqOn v u (closedBall 0 R)

def complexHalfExtension : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ g : BoundedContinuousFunction (Space m) ℂ,
    ∃ u : Space (m+1) → ℂ,
      (∀ p ∈ openHalfSpace m,
        Integrable (fun y => HalfSpace.Spec.density p y • g y) volume ∧
        u p = ∫ y, HalfSpace.Spec.density p y • g y) ∧
      (∀ p ∈ openHalfSpace m, ‖u p‖ ≤ ‖g‖) ∧
      ContDiffOn ℝ 2 u (openHalfSpace m) ∧
      (∀ p ∈ openHalfSpace m, laplacian u p = 0) ∧
      (∀ a : Space m, Tendsto u (𝓝[openHalfSpace m] (point a 0)) (𝓝 (g a))) ∧
      ∀ v : Space (m+1) → ℂ, ContDiffOn ℝ 2 v (openHalfSpace m) →
        (∀ p ∈ openHalfSpace m, laplacian v p = 0) →
        (∃ M : ℝ, ∀ p ∈ openHalfSpace m, ‖v p‖ ≤ M) →
        (∀ a : Space m, Tendsto v (𝓝[openHalfSpace m] (point a 0)) (𝓝 (g a))) →
        EqOn v u (openHalfSpace m)

end FourVolumes.EQ01.C04_05.Spec
