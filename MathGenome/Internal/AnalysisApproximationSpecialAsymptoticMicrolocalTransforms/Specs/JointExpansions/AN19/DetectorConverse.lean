import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DetectorConstruction

open TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.DetectorConverse.Expected

def sobolev : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (s : ℝ) (u : DistributionSpace U)
    (q : E n × E n) (K : Kernel U), IsProperPsi 0 K →
    IsCompact (kernelSupport K) → KernelEllipticAt 0 K q →
    ∀ A, LocalMapping.DualAction K A → DetectorConstruction.GlobalHs s (A u) →
      sobolevRegularAt s u q

def smooth : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (u : DistributionSpace U)
    (q : E n × E n) (K : Kernel U), IsProperPsi 0 K →
    IsCompact (kernelSupport K) → KernelEllipticAt 0 K q →
    ∀ A, LocalMapping.DualAction K A →
    (∃ f : E n → ℂ, ContDiffOn ℝ ∞ f (U : Set _) ∧
      ∀ φ : TestSpace U, Integrable (fun x => f x * φ x) ∧ A u φ = testPairing f φ) →
      smoothRegularAt u q

end JointExpansions.AN19.DetectorConverse.Expected
