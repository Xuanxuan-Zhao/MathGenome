import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiLocality

noncomputable section
open Filter Topology Metric Set
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19
open SemiLocality

/-- The same symbol and neighborhood work for every exponent. -/
def semiWavefront {d : ℕ} (u : SemiParam → L2 d) : Set (CompactPhase d) :=
  {z | ∃ b, IsSemiTest b ∧ (∀ᶠ w in 𝓝 z, b w = 1) ∧
    IsSemiNegligible (fun h => testOp b h (u h))}ᶜ

namespace D02_04.Expected

def wavefrontType := {d : ℕ} → (SemiParam → L2 d) → Set (CompactPhase d)

def closed : Prop := ∀ {d : ℕ} (u : SemiParam → L2 d), HasPolynomialL2Growth u →
  IsClosed (semiWavefront u)

def localize : Prop := ∀ {d : ℕ} (u : SemiParam → L2 d), HasPolynomialL2Growth u →
  ∀ b c : CompactPhase d → ℂ, IsSemiTest b → IsSemiTest c → OneNear b c →
    IsSemiNegligible (fun h => testOp b h (u h)) →
    IsSemiNegligible (fun h => testOp c h (u h))

def finite : Prop := ∀ {d : ℕ} (u : SemiParam → L2 d), HasPolynomialL2Growth u →
  ∀ x ξ : E d, (x, finiteFiber ξ) ∉ semiWavefront u →
  ∀ r : ℝ, 0 < r → ∃ c, IsSemiTest c ∧
    (∀ᶠ w in 𝓝 (x, finiteFiber ξ), c w = 1) ∧
    tsupport c ⊆ {w | w.2 ∈ finiteFiber '' closedBall ξ r} ∧
    IsSemiNegligible (fun h => testOp c h (u h))

def infinity : Prop := ∀ {d : ℕ} (u : SemiParam → L2 d), HasPolynomialL2Growth u →
  ∀ (x : E d) (θ : FiberDirection d), (x, infiniteFiber θ) ∉ semiWavefront u →
  ∀ R : ℝ, 0 < R → ∀ A : Set (E d), IsOpen A → θ.val ∈ A →
  ∃ c, IsSemiTest c ∧ (∀ᶠ w in 𝓝 (x, infiniteFiber θ), c w = 1) ∧
    (∀ y ξ, (y, finiteFiber ξ) ∈ tsupport c → R < ‖ξ‖ ∧ ‖ξ‖⁻¹ • ξ ∈ A) ∧
    (∀ y η, (y, infiniteFiber η) ∈ tsupport c → η.val ∈ A) ∧
    IsSemiNegligible (fun h => testOp c h (u h))

def derivativeBounds : Prop := ∀ {d : ℕ} (ξ : E d), ξ ≠ 0 →
  ‖fderiv ℝ (fun y : E d => ‖y‖⁻¹) ξ‖ ≤ (‖ξ‖⁻¹)^2 ∧
  ‖fderiv ℝ (fun y : E d => ‖y‖⁻¹ • y) ξ‖ ≤ 2 * ‖ξ‖⁻¹

end D02_04.Expected
end JointExpansions.AN19
