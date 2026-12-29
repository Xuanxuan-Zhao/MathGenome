import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RadialFiber
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiPairing

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.FastMass

def wave {d : ℕ} (g : E d → ℂ) (η : E d) (h : SemiParam) (x : E d) : ℂ :=
  g x * Complex.exp (Complex.I * ((dot x η / h.val ^ 2 : ℝ) : ℂ))

def mass {d : ℕ} (g : E d → ℂ) (s : Set (E d)) : ℝ :=
  Real.sqrt (∫ ξ in s, ‖g ξ‖ ^ 2)

def Expected.shift : Prop :=
  ∀ {d : ℕ} (g : E d → ℂ) (η : E d) (h : SemiParam) (ξ : E d),
    semiFourier h (wave g η h) ξ =
      (((2 * Real.pi * h.val) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        fourier g (h.val⁻¹ • (ξ - h.val⁻¹ • η))

/-- g is the full localized amplitude χ f. -/
def Expected.concentration : Prop :=
  ∀ {d : ℕ} (g : E d → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
  ∀ (η : E d) (hη : η ≠ 0) (U : Set (CompactFiber d)),
    U ∈ 𝓝 (infiniteFiber ⟨‖η‖⁻¹ • η, norm_smul_inv_norm hη⟩) →
    let s := finiteFiber ⁻¹' U
    let F := fun h => semiFourier h (wave g η h)
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ h in semiZero, ∀ ξ ∉ s,
      c / h.val ^ 2 ≤ ‖h.val⁻¹ • (ξ - h.val⁻¹ • η)‖) ∧
    IsSemiNegligible (fun h => mass (F h) sᶜ) ∧
    (g ≠ 0 → ∃ b : ℝ, 0 < b ∧ ∀ᶠ h in semiZero, b ≤ mass (F h) s)

end JointExpansions.AN19.FastMass
