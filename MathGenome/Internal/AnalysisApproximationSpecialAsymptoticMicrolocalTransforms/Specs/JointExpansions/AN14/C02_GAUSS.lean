import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussSlit

noncomputable section
open Complex Filter Topology
namespace JointExpansions.AN14

/-- Values are specified on the slit domain for allowed c. -/
def gaussF (a b c z : ℂ) : ℂ :=
  Classical.epsilon (GaussContinuation allowed gaussSeries) ((a,b,c),z)

/-- The regularized branch on the slit domain, for arbitrary c. -/
def regGaussF (a b c z : ℂ) : ℂ :=
  Classical.epsilon (GaussContinuation (fun _ => True) regularizedGaussSeries) ((a,b,c),z)

namespace Specs

def gaussF_continuation : Prop :=
  GaussContinuation allowed gaussSeries
    (fun x => gaussF x.1.1 x.1.2.1 x.1.2.2 x.2)

def regGaussF_continuation : Prop :=
  GaussContinuation (fun _ => True) regularizedGaussSeries
    (fun x => regGaussF x.1.1 x.1.2.1 x.1.2.2 x.2)

def gaussF_disk : Prop := ∀ a b c z : ℂ, allowed c → ‖z‖ < 1 →
  HasSum (fun n => gaussCoeff a b c n * z ^ n) (gaussF a b c z)

def regGaussF_disk : Prop := ∀ a b c z : ℂ, ‖z‖ < 1 →
  HasSum (fun n => regGaussCoeff a b c n * z ^ n) (regGaussF a b c z)

def gaussF_origin : Prop := ∀ a b c, allowed c → gaussF a b c 0 = 1 ∧
  ∀ y : ℂ → ℂ, AnalyticAt ℂ y 0 → y 0 = 1 → (∀ᶠ z in 𝓝 0, gaussOperator a b c y z = 0) →
    y =ᶠ[𝓝 0] gaussF a b c

def gaussF_solution : Prop := ∀ a b c, allowed c → ∀ z ∈ gaussDomain,
  AnalyticAt ℂ (gaussF a b c) z ∧ gaussOperator a b c (gaussF a b c) z = 0

def regGaussF_solution : Prop := ∀ a b c, ∀ z ∈ gaussDomain,
  AnalyticAt ℂ (regGaussF a b c) z ∧ gaussOperator a b c (regGaussF a b c) z = 0

def gaussF_div_gamma : Prop := ∀ a b c, allowed c → ∀ z ∈ gaussDomain,
  gaussF a b c z / Gamma c = regGaussF a b c z

def gauss_series_data : Prop :=
  Expected.risingProduct ∧ rising_gamma ∧ rising_terminate ∧ gauss_terminate ∧
  gauss_normal ∧ regGauss_normal ∧ regGauss_holomorphic

end Specs
end JointExpansions.AN14
