import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RadialFiber
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_03

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.SemiLocality
open WeylOscillation
variable {d : ℕ}

def IsProductCutoff (χ : E d → ℂ) (ψ : CompactFiber d → ℂ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    IsRadiallySmooth (fun z : CompactPhase d => ψ z.2)

def separated (χ : E d → ℂ) (ψ : CompactFiber d → ℂ) (z : CompactPhase d) :=
  χ z.1 * ψ z.2

def testOp (b : CompactPhase d → ℂ) (h : SemiParam) := boundedWeyl h (finiteSymbol b)

/-- The two Weyl factors have the momentum and position pairings of SemiPairing. -/
def productOp (χ : E d → ℂ) (ψ : CompactFiber d → ℂ) (h : SemiParam) :=
  (boundedWeyl h (fun z : Phase d => ψ (finiteFiber z.2))).comp
    (boundedWeyl h (fun z : Phase d => χ z.1))

def OneNear (b c : CompactPhase d → ℂ) : Prop :=
  ∀ z ∈ tsupport c, ∀ᶠ w in 𝓝 z, b w = 1

namespace Expected
def tests : Prop := ∀ {d : ℕ} (b : CompactPhase d → ℂ), IsSemiTest b →
  IsSemiSymbol (fun _ => finiteSymbol b)

def factors : Prop := ∀ {d : ℕ} (χ : E d → ℂ) (ψ : CompactFiber d → ℂ),
  IsProductCutoff χ ψ → IsSemiTest (separated χ ψ) ∧
  IsSemiSymbol (fun _ (z : Phase d) => χ z.1) ∧
  IsSemiSymbol (fun _ (z : Phase d) => ψ (finiteFiber z.2))

/-- Finite chart balls and inverse-radius/angular boxes are among these neighborhoods. -/
def cutoffs : Prop := ∀ {d : ℕ} (z : CompactPhase d) (U : Set (CompactPhase d)),
  U ∈ 𝓝 z → ∃ χ ψ, IsProductCutoff χ ψ ∧
    (∀ᶠ w in 𝓝 z, separated χ ψ w = 1) ∧ tsupport (separated χ ψ) ⊆ U

def absorb : Prop := ∀ {d : ℕ} (c b : CompactPhase d → ℂ),
  IsSemiTest c → IsSemiTest b → OneNear b c →
  IsSemiNegligible (fun h => (testOp c h).comp (testOp b h) - testOp c h)

def insert : Prop := ∀ {d : ℕ} (c b : CompactPhase d → ℂ) (a : Family d),
  IsSemiTest c → IsSemiTest b → IsSemiSymbol a → OneNear b c →
  IsSemiNegligible (fun h => ((testOp c h).comp (boundedWeyl h (a h))).comp (1 - testOp b h))

def productAbsorb : Prop := ∀ {d : ℕ} (χ : E d → ℂ) (ψ : CompactFiber d → ℂ)
  (b : CompactPhase d → ℂ), IsProductCutoff χ ψ → IsSemiTest b → OneNear b (separated χ ψ) →
  IsSemiNegligible (fun h => (productOp χ ψ h).comp (testOp b h) - productOp χ ψ h)

def absorbProduct : Prop := ∀ {d : ℕ} (c : CompactPhase d → ℂ) (χ : E d → ℂ)
  (ψ : CompactFiber d → ℂ), IsSemiTest c → IsProductCutoff χ ψ → OneNear (separated χ ψ) c →
  IsSemiNegligible (fun h => (testOp c h).comp (productOp χ ψ h) - testOp c h)

end Expected
end JointExpansions.AN19.SemiLocality
