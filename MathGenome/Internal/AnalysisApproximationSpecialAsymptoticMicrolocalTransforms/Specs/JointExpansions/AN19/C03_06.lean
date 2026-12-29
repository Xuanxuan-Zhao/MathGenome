import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_05

noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.Divergence
variable {n : ℕ}

abbrev MetricCoeff (n : ℕ) := Fin n → Fin n → E n → ℝ

def Coefficients (U : Opens (E n)) (g : MetricCoeff n) (c : E n → ℂ) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (g i j) U) ∧
  (∀ i j x, x ∈ U → g i j x = g j i x) ∧
  (∀ K ⊆ (U : Set _), IsCompact K → ∃ b : ℝ, 0 < b ∧
    ∀ x ∈ K, ∀ ξ : E n, b * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j x * ξ i * ξ j) ∧
  ContDiffOn ℝ ∞ c U

def dx (i : Fin n) (f : E n → ℂ) (x : E n) :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

def applyTest (g : MetricCoeff n) (c u : E n → ℂ) (x : E n) :=
  -(∑ i, ∑ j, dx i (fun t => (g i j t : ℂ) * dx j u t) x) + c x * u x

def quadratic (g : MetricCoeff n) : Sym n :=
  fun z => ∑ i, ∑ j, (g i j z.1 : ℂ) * z.2 i * z.2 j

def linearPart (g : MetricCoeff n) : Sym n :=
  fun z => ∑ i, ∑ j, D i (fun x => (g i j x : ℂ)) z.1 * z.2 j

def full (g : MetricCoeff n) (c : E n → ℂ) : Sym n :=
  quadratic g + (linearPart g + fun z => c z.1)

/-- Distributional equation by bilinear transposition on compact tests. -/
def Solves {U : Opens (E n)} (g : MetricCoeff n) (c : E n → ℂ)
    (u f : DistributionSpace U) : Prop :=
  ∀ v w : TestSpace U, (∀ t : TestSpace U,
    testPairing (applyTest g c t) v = testPairing w t) → f v = u w

def Expected.equation : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (g : MetricCoeff n) (c : E n → ℂ), Coefficients U g c →
    ∃ K : Kernel U, IsProperPsi 2 K ∧ HasLeftSymbol 2 K (full g c) ∧
      (∀ z ∈ kernelSupport K, z.1 = z.2) ∧
      (∀ v w : TestSpace U, kernelAction K v w = testPairing (applyTest g c v) w) ∧
      (∀ v : TestSpace U, ∃ w : TestSpace U, ∀ t : TestSpace U,
        testPairing (applyTest g c t) v = testPairing w t) ∧
      (∀ u, ∃! f, Solves (U := U) g c u f) ∧
      ∀ s : ℝ, ∀ u f, Solves (U := U) g c u f →
        (memLocalSobolev (s + 2) u ↔ memLocalSobolev s f)
end JointExpansions.AN19.Divergence
