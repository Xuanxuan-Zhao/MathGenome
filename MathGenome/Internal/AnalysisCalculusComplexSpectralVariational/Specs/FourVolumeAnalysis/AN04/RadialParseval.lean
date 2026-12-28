import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01

noncomputable section
open scoped ENNReal
open ExpandedFA.PartIV.HardyDiskSpec (H2 eval)
namespace FourVolumeAnalysis.AN04.RadialParsevalSpec
open HardySpec

def Represents (f : Disk → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z : Disk, HasSum (fun n => a n * z.val ^ n) (f z)

def expansion : Prop :=
  ∀ f, holomorphic f → ∃ a, Represents f a

def parseval : Prop :=
  ∀ (f : Disk → ℂ) (a : ℕ → ℂ), holomorphic f → Represents f a →
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      HasSum (fun n => ‖a n‖ ^ 2 * r ^ (2 * n)) (powerMean 2 f r)

def supremum : Prop :=
  ∀ (f : Disk → ℂ) (a : ℕ → ℂ), holomorphic f → Represents f a →
    (⨆ r : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (powerMean 2 f r)) =
      ∑' n, ENNReal.ofReal (‖a n‖ ^ 2)

def membership : Prop :=
  ∀ (f : Disk → ℂ) (a : ℕ → ℂ), holomorphic f → Represents f a →
    (f ∈ Hp 2 ↔ Summable (fun n => ‖a n‖ ^ 2)) ∧
    (f ∈ Hp 2 → HasSum (fun n => ‖a n‖ ^ 2) (hpNorm 2 f ^ 2))

def model : Prop :=
  ∃ E : H2 →ₗ[ℂ] (Disk → ℂ), (∀ b z, E b z = eval b z) ∧
    Function.Injective E ∧ Set.range E = Hp 2 ∧
    (∀ b, hpNorm 2 (E b) = ‖b‖) ∧
    ∀ b a, Represents (E b) a → ∀ n, b n = a n

end FourVolumeAnalysis.AN04.RadialParsevalSpec
