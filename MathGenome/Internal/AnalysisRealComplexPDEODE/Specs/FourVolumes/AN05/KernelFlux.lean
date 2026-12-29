import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Boundary
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FormCalculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace FourVolumes.AN05

abbrev BMUnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1

def bmAngular (n : ℕ) : Measure (BMUnitSphere n) :=
  (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere

def bmSigma (n : ℕ) : ℝ := (bmAngular n).real Set.univ

def bmKernel {n : ℕ} (z : Cn n) : FunctionForm n :=
  fun A B x => complexContract (x-z) (Complex.I • (x-z)) (volumeForm n) A B /
    ((bmSigma n : ℂ) * (euclideanDist x z : ℂ) ^ (2*n))

/-- Exterior multiplication by the real metric dual of u, in complex coordinates.
For a unit normal this represents the oriented hypersurface trace as an ambient
top form, with the outward area element represented by V. -/
def normalWedge {n : ℕ} (u : Cn n) (a : CoordForm n ℂ) : CoordForm n ℂ :=
  ∑ j, ((conj (u j) / 2) • leftWedge (dz j) a +
    (u j / 2) • leftWedge (dzBar j) a)

namespace Expected
def bmKernelType := {n : ℕ} → Cn n → FunctionForm n

def bmDegree : Prop := ∀ {n : ℕ}, 0 < n → ∀ z : Cn n, HasBidegree n (n-1) (bmKernel z)

def bmClosed : Prop := ∀ {n : ℕ}, 0 < n → ∀ z x : Cn n, x ≠ z → ∀ A B,
  formDelBar (bmKernel z) A B x = 0 ∧ formD (bmKernel z) A B x = 0

def bmTrace : Prop := ∀ {n : ℕ}, 0 < n → ∀ z x : Cn n, ∀ r : ℝ, 0 < r →
  euclideanDist x z = r →
  normalWedge ((r⁻¹ : ℝ) • (x-z)) (fun A B => bmKernel z A B x) =
    ((bmSigma n : ℂ) * (r : ℂ) ^ (2*n-1))⁻¹ • volumeForm n

def bmMass : Prop := ∀ {n : ℕ}, 0 < n → ∀ r : ℝ, 0 < r →
  (∫ _ : BMUnitSphere n, (bmSigma n * r ^ (2*n-1))⁻¹ * r ^ (2*n-1)
    ∂bmAngular n) = 1

def bmEstimate : Prop := ∀ {n : ℕ}, 0 < n → ∃ C : ℝ, 0 < C ∧
  ∀ (z : Cn n) A B, LocallyIntegrable (bmKernel z A B) (lebesgueVolume n) ∧
    ∀ x : Cn n, x ≠ z → ‖bmKernel z A B x‖ ≤ C / euclideanDist x z ^ (2*n-1)
end Expected
end FourVolumes.AN05
