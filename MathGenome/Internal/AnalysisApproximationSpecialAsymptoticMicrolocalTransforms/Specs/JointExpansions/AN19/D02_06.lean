import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseMass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FastMass

noncomputable section
open MeasureTheory Filter Asymptotics Topology
open scoped ContDiff
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_06
variable {d : ℕ}

open Classical in
def state (u : SemiParam → E d → ℂ) (h : SemiParam) : L2 d :=
  if hu : MemLp (u h) 2 volume then hu.toLp else 0

def Expected.wkb : Prop :=
  ∀ {d : ℕ} (f : E d → ℂ) (φ : E d → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
  (∀ x ∈ tsupport f, ContDiffAt ℝ ∞ φ x) →
  let u := state (PhaseMass.wave f φ)
  HasPolynomialL2Growth u ∧
    semiWavefront u = {z | z.1 ∈ tsupport f ∧ z.2 = finiteFiber (gradient φ z.1)}

def Expected.fast : Prop :=
  ∀ {d : ℕ} (f : E d → ℂ) (η : E d), ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ hη : η ≠ 0, let u := state (FastMass.wave f η)
  HasPolynomialL2Growth u ∧
    semiWavefront u = {z | z.1 ∈ tsupport f ∧
      z.2 = infiniteFiber ⟨‖η‖⁻¹ • η, norm_smul_inv_norm hη⟩}

/-- The derivative on the line is represented by the gradient along the unit basis. -/
def Expected.signs : Prop :=
  ∀ (f : E 1 → ℂ) (s q : E 1 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
  (∀ x ∈ tsupport f, ContDiffAt ℝ ∞ q x ∧ q x < 0 ∧
    ∀ᶠ y in 𝓝 x, HasGradientAt s (Real.sqrt |q y| • EuclideanSpace.single 0 (1 : ℝ)) y) →
  ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    semiWavefront (state (PhaseMass.wave f (fun x => ε * s x))) =
      {z | z.1 ∈ tsupport f ∧ z.2 =
        finiteFiber ((ε * Real.sqrt |q z.1|) • EuclideanSpace.single 0 (1 : ℝ))}

def Expected.finiteError : Prop :=
  ∀ {d : ℕ} (f g : E d → ℂ) (φ : E d → ℝ),
  ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x ∈ tsupport f, ContDiffAt ℝ ∞ φ x) →
  ContDiff ℝ ∞ g → HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
  ∀ k : ℝ, 0 < k →
  let u := state (PhaseMass.wave f φ)
  let v := fun h : SemiParam => ((h.val ^ k : ℝ) : ℂ) • state (fun _ => g) h
  IsBigO semiZero v (fun h => h.val ^ k) ∧ HasPolynomialL2Growth (u + v) ∧
    semiWavefront (u + v) = semiWavefront u ∪ {z | z.1 ∈ tsupport g ∧ z.2 = finiteFiber 0}

def Expected.stability : Prop :=
  ∀ {d : ℕ} (u v : SemiParam → L2 d), HasPolynomialL2Growth u →
    IsSemiNegligible (v - u) → HasPolynomialL2Growth v ∧ semiWavefront v = semiWavefront u

end JointExpansions.AN19.D02_06
