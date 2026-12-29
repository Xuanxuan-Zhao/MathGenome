import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Filter Complex Finset
open scoped Topology
namespace JointExpansions.AN14.Specs

def harmonic_limit : Prop :=
  Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop (𝓝 Real.eulerMascheroniConstant)

def Gamma_product : Prop :=
  ∀ K : Set ℂ, IsCompact K →
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) =>
      z * exp (Real.eulerMascheroniConstant * z) *
        ∏ k ∈ range n, ((1 + z / (k + 1 : ℂ)) * exp (-(z / (k + 1 : ℂ)))))
      (fun z => (Gamma z)⁻¹) atTop K

end JointExpansions.AN14.Specs
