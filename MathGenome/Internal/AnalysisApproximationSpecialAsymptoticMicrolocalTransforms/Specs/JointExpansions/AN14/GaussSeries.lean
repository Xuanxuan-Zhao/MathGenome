import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeriesData

noncomputable section
open Complex Filter
open scoped Topology
namespace JointExpansions.AN14

def gaussCoeff (a b c : ℂ) (n : ℕ) :=
  rising a n * rising b n / (rising c n * n.factorial)

def regGaussCoeff (a b c : ℂ) (n : ℕ) :=
  rising a n * rising b n / (n.factorial * Gamma (c + n))

def gaussRec (a b c : ℂ) (u : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (n + 1 : ℂ) * (n + c) * u (n+1) = (n + a) * (n + b) * u n

abbrev GaussPoint := ℂ × ℂ × ℂ × ℂ

def gaussTerm (u : ℂ → ℂ → ℂ → ℕ → ℂ) (n : ℕ) (p : GaussPoint) :=
  u p.1 p.2.1 p.2.2.1 n * p.2.2.2 ^ n

def gaussNormal (u : ℂ → ℂ → ℂ → ℕ → ℂ) (D : ℂ → Prop) : Prop :=
  ∀ K : Set GaussPoint, IsCompact K → (∀ p ∈ K, D p.2.2.1 ∧ ‖p.2.2.2‖ < 1) →
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n p, p ∈ K → ‖gaussTerm u n p‖ ≤ v n

namespace Specs

def rising_gamma : Prop := ∀ a, allowed a → ∀ n : ℕ,
  rising a n = Gamma (a + n) / Gamma a

def rising_terminate : Prop := ∀ m n : ℕ, m < n → rising (-m) n = 0

def gauss_terminate : Prop := ∀ a b c : ℂ, ∀ m n : ℕ, a = -m ∨ b = -m → m < n →
  gaussCoeff a b c n = 0 ∧ regGaussCoeff a b c n = 0

def gauss_recurrence : Prop := ∀ a b c, allowed c → gaussRec a b c (gaussCoeff a b c)

def regGauss_recurrence : Prop := ∀ a b c, gaussRec a b c (regGaussCoeff a b c)

def gauss_normal : Prop := gaussNormal gaussCoeff allowed

def regGauss_normal : Prop := gaussNormal regGaussCoeff (fun _ => True)

def gauss_div_gamma : Prop := ∀ a b c z, allowed c →
  gaussSeries a b c z / Gamma c = regularizedGaussSeries a b c z

def gauss_disk : Prop := ∀ a b c z : ℂ, allowed c → ‖z‖ < 1 →
  HasSum (fun n => gaussCoeff a b c n * z ^ n) (gaussSeries a b c z) ∧
  AnalyticAt ℂ (gaussSeries a b c) z ∧ gaussOperator a b c (gaussSeries a b c) z = 0

def regGauss_disk : Prop := ∀ a b c z : ℂ, ‖z‖ < 1 →
  HasSum (fun n => regGaussCoeff a b c n * z ^ n) (regularizedGaussSeries a b c z) ∧
  AnalyticAt ℂ (regularizedGaussSeries a b c) z ∧
  gaussOperator a b c (regularizedGaussSeries a b c) z = 0

def regGauss_holomorphic : Prop := ∀ p : GaussPoint, ‖p.2.2.2‖ < 1 →
  DifferentiableAt ℂ (fun q : GaussPoint =>
    regularizedGaussSeries q.1 q.2.1 q.2.2.1 q.2.2.2) p

def gauss_origin : Prop := ∀ a b c, allowed c → gaussSeries a b c 0 = 1 ∧
  ∀ y : ℂ → ℂ, AnalyticAt ℂ y 0 → y 0 = 1 → (∀ᶠ z in 𝓝 0, gaussOperator a b c y z = 0) →
    y =ᶠ[𝓝 0] gaussSeries a b c

end Specs
end JointExpansions.AN14
