import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MaskedMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HomogeneousMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_04

noncomputable section
open MeasureTheory Filter Topology JointExpansions.AN19
open P102.Specs.U3.TemperedFourier (Induces)
open scoped ContDiff
namespace JointExpansions.AN16.LocalizedMask
open MaskedMultiplier HomogeneousMultiplier
variable {n : ℕ}

def dir (ξ : E n) (h : ξ ≠ 0) : Direction n :=
  (homeomorphUnitSphereProd (E n) ⟨ξ,h⟩).1

def radial (a : Direction n → ℂ) (ξ : E n) :=
  if h : ξ ≠ 0 then a (dir ξ h) else 0

def SmoothMask (a : Direction n → ℂ) :=
  ContDiffOn ℝ ∞ (radial a) {ξ | ξ ≠ 0}

def applySymbol (p F : E n → ℂ) : Tempered n :=
  Classical.epsilon fun v => Induces (fourierDual v) (p * F)

def restrictTest (v : Tempered n) : DistributionSpace (n := n) ⊤ :=
  v.comp (P102.U4.testToSchwartzCLM n ℂ)

def N (a : Direction n → ℂ) (u : DistributionSpace (n := n) ⊤)
    (h : IsCompact (relativeSupport u)) :=
  restrictTest (applySymbol (symbol a) (compactFourier u h))

def SmoothOutput (u : DistributionSpace (n := n) ⊤) :=
  ∃ g : E n → ℂ, ContDiff ℝ ∞ g ∧ ∀ φ : TestSpace (n := n) ⊤, u φ = testPairing g φ

namespace Expected

def agreement : Prop := ∀ {n : ℕ}, 2 ≤ n → ∀ a : Direction n → ℂ, SmoothMask a →
  LocallyIntegrable (symbol a) volume ∧
  (∀ f : SchwartzTests n, Integrable (symbol a * fourier f) ∧
    Induces (applySymbol (symbol a) (fourier f)) (normal a f) ∧
    Induces (fourierDual (applySymbol (symbol a) (fourier f))) (symbol a * fourier f)) ∧
  ∀ (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u)),
    LocallyIntegrable (symbol a * compactFourier u h) volume ∧
    Induces (fourierDual (applySymbol (symbol a) (compactFourier u h)))
      (symbol a * compactFourier u h)

def localization : Prop := ∀ {n : ℕ}, 2 ≤ n → ∀ a : Direction n → ℂ, SmoothMask a →
  let m := 1 - (n : ℝ)
  ∃ χ : E n → ℂ, Cut χ ∧
    let p := χ * symbol a
    let l := (1 - χ) * symbol a
    PrincipalHomogeneous Set.univ m (liftSym p) (liftSym (symbol a)) ∧
    ∃ b, ProperAction.DiagonalCutoff (n := n) ⊤ b ∧ ∃ K : Kernel (n := n) ⊤,
      IsAmplitudeKernel (ProperAction.cut b (liftSym p)) K ∧ IsProperPsi m K ∧
      HasLeftSymbol m K (liftSym p) ∧
      (∀ (x ξ : E n) (h : ξ ≠ 0),
        let w := dir ξ h
        let ν : Direction n := ⟨-w.val, by simp⟩
        (0 < ‖a w‖ + ‖a ν‖ → KernelEllipticAt m K (x,ξ)) ∧
        ((∀ᶠ v in 𝓝 w, a v = 0) → (∀ᶠ v in 𝓝 ν, a v = 0) →
          (x,ξ) ∉ kernelMicrosupport K)) ∧
      ∃ A, LocalMapping.DualAction K A ∧
        ∀ (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u)),
          let F := compactFourier u h
          let L := applySymbol l F
          let H := applySymbol p F
          Integrable (l * F) ∧ Induces (fourierDual L) (l * F) ∧
          Induces (fourierDual H) (p * F) ∧
          N a u h = restrictTest H + restrictTest L ∧
          SmoothOutput (restrictTest L) ∧ SmoothOutput (restrictTest H - A u) ∧
          SmoothOutput (N a u h - A u)

end Expected
end JointExpansions.AN16.LocalizedMask
