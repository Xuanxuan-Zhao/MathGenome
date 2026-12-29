import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeriesData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_BETA

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology
namespace JointExpansions.AN14

def kummerCoeff (a b : ℂ) (n : ℕ) := rising a n / (rising b n * n.factorial)
def kummerM (a b z : ℂ) := ∑' n, kummerCoeff a b n * z ^ n
def regularizedKummerTerm (n : ℕ) (p : ℂ × ℂ × ℂ) :=
  rising p.1 n / (Gamma (p.2.1 + n) * n.factorial) * p.2.2 ^ n
def regularizedKummerM (a b z : ℂ) := ∑' n, regularizedKummerTerm n (a,b,z)
def kummerOperator (a b : ℂ) (y : ℂ → ℂ) (z : ℂ) :=
  z * deriv (deriv y) z + (b - z) * deriv y z - a * y z

namespace Specs
def kummerType := ℂ → ℂ → ℂ → ℂ
def kummerOperatorType := ℂ → ℂ → (ℂ → ℂ) → ℂ → ℂ
def kummer_normal : Prop :=
  ∀ K : Set (ℂ × ℂ × ℂ), IsCompact K → (∀ p ∈ K, allowed p.2.1) →
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ p ∈ K, ‖kummerCoeff p.1 p.2.1 n * p.2.2 ^ n‖ ≤ u n
def kummer_regularized_normal : Prop :=
  ∀ K : Set (ℂ × ℂ × ℂ), IsCompact K →
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ p ∈ K, ‖regularizedKummerTerm n p‖ ≤ u n
def kummer_regularized_entire : Prop :=
  Differentiable ℂ (fun p : ℂ × ℂ × ℂ => regularizedKummerM p.1 p.2.1 p.2.2)
def kummer_regularized_eq : Prop :=
  ∀ a b z : ℂ, allowed b → regularizedKummerM a b z = kummerM a b z / Gamma b
def kummer_solution : Prop :=
  ∀ a b : ℂ, allowed b → Differentiable ℂ (kummerM a b) ∧ kummerM a b 0 = 1 ∧
    ∀ z, kummerOperator a b (kummerM a b) z = 0
def kummer_unique : Prop :=
  ∀ a b : ℂ, allowed b → ∀ y : ℂ → ℂ, AnalyticAt ℂ y 0 → y 0 = 1 →
    (∀ᶠ z in 𝓝 0, kummerOperator a b y z = 0) → y =ᶠ[𝓝 0] kummerM a b
def kummer_euler : Prop :=
  ∀ a b z : ℂ, 0 < a.re → a.re < b.re →
    let f := fun t : ℝ => exp (z * t) * ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1))
    IntervalIntegrable f volume 0 1 ∧
      kummerM a b z = Gamma b / (Gamma a * Gamma (b-a)) * ∫ t in (0:ℝ)..1, f t
end Specs
end JointExpansions.AN14
