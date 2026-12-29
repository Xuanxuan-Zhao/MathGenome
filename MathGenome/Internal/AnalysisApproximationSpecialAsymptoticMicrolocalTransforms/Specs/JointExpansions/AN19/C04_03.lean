import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DetectorConverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_06

open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Detection.Expected

def sobolev : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (s : ℝ) (u : DistributionSpace U)
    (q : E n × E n), q.1 ∈ U → q.2 ≠ 0 →
    (q ∉ sobolevWavefrontSet s u ↔ ∃ K : Kernel U, IsProperPsi 0 K ∧
      IsCompact (kernelSupport K) ∧ KernelEllipticAt 0 K q ∧
      ∃ A, LocalMapping.DualAction K A ∧ DetectorConstruction.GlobalHs s (A u))

def smooth : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (u : DistributionSpace U)
    (q : E n × E n), q.1 ∈ U → q.2 ≠ 0 →
    (q ∉ smoothWavefrontSet u ↔ ∃ K : Kernel U, IsProperPsi 0 K ∧
      IsCompact (kernelSupport K) ∧ KernelEllipticAt 0 K q ∧
      ∃ A, LocalMapping.DualAction K A ∧ ∃ f : E n → ℂ,
        ContDiffOn ℝ ∞ f (U : Set _) ∧
        ∀ φ : TestSpace U, Integrable (fun x => f x * φ x) ∧ A u φ = testPairing f φ)

def conic : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (s : ℝ) (u : DistributionSpace U)
    (x ξ : E n) (t : ℝ), 0 < t →
    ((x,t • ξ) ∈ smoothWavefrontSet u ↔ (x,ξ) ∈ smoothWavefrontSet u) ∧
    ((x,t • ξ) ∈ sobolevWavefrontSet s u ↔ (x,ξ) ∈ sobolevWavefrontSet s u)

def coordinates : Prop :=
  ∀ {n : ℕ} {U V : Opens (E n)} (F : P102.U4.SmoothChart U V)
    (u : DistributionSpace U) (v : DistributionSpace V), Change.Pulls F u v →
    ∀ t ∈ V, ∀ ζ : E n, ζ ≠ 0 →
    let q := (F.toFun t, Coordinate.dualInv (fderiv ℝ F.toFun t) ζ)
    ((t,ζ) ∈ smoothWavefrontSet v ↔ q ∈ smoothWavefrontSet u) ∧
    ∀ s : ℝ, ((t,ζ) ∈ sobolevWavefrontSet s v ↔ q ∈ sobolevWavefrontSet s u)

def smoothProjection : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (u : DistributionSpace U),
    Prod.fst '' smoothWavefrontSet u = JointAnalysis.AN11.singularSupport u

/-- The local condition tests every cutoff supported in a single neighborhood. -/
def sobolevProjection : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (s : ℝ) (u : DistributionSpace U),
    Prod.fst '' sobolevWavefrontSet s u = (U : Set _) \
      {x | ∃ W ∈ 𝓝 x, W ⊆ (U : Set _) ∧ ∀ χ : TestSpace U, tsupport χ ⊆ W →
        MemLp (sobolevWeight s (localizedFourier u χ)) 2 (euclideanVolume n)}

end JointExpansions.AN19.Detection.Expected
