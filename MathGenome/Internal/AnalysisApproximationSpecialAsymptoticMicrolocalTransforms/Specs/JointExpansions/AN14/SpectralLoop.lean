import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaxCompatibility
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed

open Set Metric Filter Topology
open scoped Matrix.Norms.Elementwise
namespace Specs.JointExpansions.AN14

/-- A regular open domain containing the compact trace at t₀ suffices.
The returned disks carry simultaneous fundamental matrices acting on arbitrary
constant vectors. Neighboring representatives agree as spectral germs. -/
def spectralLoopIType : Prop :=
  ∀ {q p : ℂ → ℂ} {D : Set (ℂ × ℂ)} {γ : unitInterval → ℂ} {t₀ : ℂ}
    {C : Matrix (Fin 2) (Fin 2) ℂ},
    IsOpen D →
    (∀ z ∈ D, DifferentiableAt ℂ q z.1 ∧ DifferentiableAt ℂ p z.1 ∧
      laxRI q z.2 z.1 ≠ 0) →
    laxCompatibleI q p D → Continuous γ → γ 1 = γ 0 →
    (∀ u, (t₀, γ u) ∈ D) → IsUnit C →
    ∃ (r : ℝ) (W : unitInterval → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      0 < r ∧ W 0 (t₀, γ 0) = C ∧
      (∀ u, (∃ d > (0 : ℝ), ball t₀ r ×ˢ ball (γ u) d ⊆ D ∧
        ∀ z ∈ ball t₀ r ×ˢ ball (γ u) d, IsUnit (W u z) ∧
          ∀ v : Fin 2 → ℂ, DifferentiableAt ℂ (fun w => (W u w).mulVec v) z ∧
            HasDerivAt (fun y => (W u (z.1,y)).mulVec v)
              ((laxAI q p z.2 z.1).mulVec ((W u z).mulVec v)) z.2 ∧
            HasDerivAt (fun s => (W u (s,z.2)).mulVec v)
              ((laxBI q p z.2 z.1).mulVec ((W u z).mulVec v)) z.1) ∧
        ∀ᶠ a in 𝓝 u, ∀ t ∈ ball t₀ r,
          (fun y => W a (t,y)) =ᶠ[𝓝 (γ a)] (fun y => W u (t,y))) ∧
      ∀ t ∈ ball t₀ r,
        HasDerivAt (fun s => (W 0 (s,γ 0))⁻¹ * W 1 (s,γ 0)) 0 t

end Specs.JointExpansions.AN14
