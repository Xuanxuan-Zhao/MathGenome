import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MellinContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_GAMMA
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

open MeasureTheory Set Filter Topology Asymptotics Complex
namespace JointExpansions.AN16.Expected

def mellinPoles : Prop := mellinContinuation

def exponentialMellin : Prop :=
  ∀ s : ℂ, 0 < s.re →
    MellinConvergent (fun x => (Real.exp (-x) : ℂ)) s ∧
    mellinTransform (fun x => (Real.exp (-x) : ℂ)) s = Gamma s ∧
    Gamma s = GammaIntegral s ∧ GammaIntegral s = mellin (fun x => (Real.exp (-x) : ℂ)) s

def exponentialContinuation : Prop :=
  ∀ n : ℕ,
    (fun x : ℝ => (Real.exp (-x) : ℂ) -
      ∑ k ∈ Finset.range (n+1), (-(x : ℂ)) ^ k / k.factorial)
      =O[𝓝[>] 0] (fun x => x ^ (n+1)) ∧
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re → F s = mellinTransform (fun x => (Real.exp (-x) : ℂ)) s) ∧
      MeromorphicOn F {s | -((n+1 : ℕ) : ℝ) < s.re} ∧
      (∀ s : ℂ, -((n+1 : ℕ) : ℝ) < s.re → F =ᶠ[𝓝[≠] s] Gamma) ∧
      ∀ k : ℕ, k ≤ n →
        meromorphicOrderAt F (-↑k) = -1 ∧
        ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-↑k) ∧
          ∀ z, F z = H z + ((-1 : ℂ)^k / k.factorial) / (z + k)

def gammaIdentities : Prop :=
  AN14.Specs.Gamma_continuation ∧ AN14.Specs.Gamma_normalization ∧ AN14.Specs.Gamma_simplePole

def laplacePower : Prop :=
  (∀ x : ℝ, 0 < x → log x = (Real.log x : ℂ)) ∧
  ∀ ν : ℝ, 0 < ν → ∀ s : ℂ, 0 < s.re →
    |(log s).im| < Real.pi / 2 ∧
    IntegrableOn (fun t : ℝ => exp (-s*t) * ↑(t ^ (ν-1))) (Ioi 0) ∧
    laplace (fun t => ↑(t ^ (ν-1))) s = Gamma ν * s ^ (-(ν : ℂ))

end JointExpansions.AN16.Expected
