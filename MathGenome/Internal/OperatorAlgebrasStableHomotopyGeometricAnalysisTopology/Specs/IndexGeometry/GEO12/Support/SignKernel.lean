import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignBlock
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData

noncomputable section
namespace IndexGeometry.GEO12.SignKernel
open JointExpansions.AN19 SignBlock Complex Filter MeasureTheory Topology
open scoped Real

def point (t : E 1) : AddCircle (2 * π) := ↑(t 0)

def RayData (K D : ℂ → ℂ) : Prop :=
    (∀ z, exp z ≠ 1 → AnalyticAt ℂ K z) ∧
    (∀ z, z = 0 ∨ exp z ≠ 1 → AnalyticAt ℂ D z) ∧
    (∀ z : ℂ, 0 < z.re →
      HasSum (fun n : ℕ => exp (-z) ^ (n+1)) (K z) ∧
      K z = (∫ ξ : ℝ in Set.Ioi 0, exp (-z * ξ)) + D z)

def regular (K : ℂ → ℂ) (s : ℝ) (z : E 1 × E 1) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * (twist (z.1 0) * K ((s : ℂ) - I * ((z.1 0 : ℂ) - z.2 0)) +
    K ((s : ℂ) + I * ((z.1 0 : ℂ) - z.2 0)) + (1 + twist (z.1 0))/2)

def Spec.exists_kernel : Prop :=
  ∀ (A : SmoothAtlas 1) (e : AddCircle (2 * π) ≃ₜ A.Base),
    (∀ i t, t ∈ patch A i → e (point t) = (A.chart i).symm t) →
    ∀ (B R : FrameBundle A 1),
    (∀ i j t, t ∈ overlap A i j → ∀ a b, B.S i j t a b = 1) →
    (∀ i j t, t ∈ overlap A i j → ∀ a b, R.S i j t a b = 1) →
    (∀ i j t, t ∈ overlap A i j → absJacobian (transition A i j) t = 1) →
    ∃ (K D : ℂ → ℂ) (L : BundleKernel B R), RayData K D ∧ BundleSmoothOffDiagonal L ∧
      ∀ i j a b (φ : RectangleTest (patch A i) (patch A j)),
        Tendsto (fun s => ∫ z, regular K s z * φ z ∂(euclideanVolume 1).prod (euclideanVolume 1))
          (𝓝[>] 0) (𝓝 (L.val i j a b φ))

end IndexGeometry.GEO12.SignKernel
