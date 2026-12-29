import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EllipticData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS

noncomputable section
open Real
namespace JointExpansions.AN14.Elliptic

def u (t : ℝ) : ℂ := ↑(sin t ^ 2)
def root (m : ℂ) (t : ℝ) := (1 - m * u t) ^ (1 / 2 : ℂ)
def K (m : ℂ) := ∫ t in (0 : ℝ)..π/2, 1 / root m t
def E (m : ℂ) := ∫ t in (0 : ℝ)..π/2, root m t
def third (p : ℂ × ℂ) := ∫ t in (0 : ℝ)..π/2, 1 / ((1 - p.1 * u t) * root p.2 t)

def appellTerm (a b b' c n m : ℂ) (i : ℕ × ℕ) :=
  rising a (i.1+i.2) * rising b i.1 * rising b' i.2 /
    (rising c (i.1+i.2) * i.1.factorial * i.2.factorial) * n^i.1 * m^i.2

def term (n m : ℂ) (i : ℕ × ℕ) :=
  rising (1/2) (i.1+i.2) * rising (1/2) i.2 /
    (↑(i.1+i.2).factorial * (i.2.factorial : ℂ)) * n^i.1 * m^i.2

namespace Expected
def realValues : Prop := ∀ m n : ℝ, m < 1 → n < 1 →
  K m = ↑(_root_.Specs.JointExpansions.AN14.Legendre.K m) ∧
  E m = ↑(_root_.Specs.JointExpansions.AN14.Legendre.completeE m) ∧
  third (↑n,↑m) = ↑(_root_.Specs.JointExpansions.AN14.Legendre.completePi n m)

def holomorphic : Prop :=
  DifferentiableOn ℂ K gaussDomain ∧ DifferentiableOn ℂ E gaussDomain ∧
  DifferentiableOn ℂ third (gaussDomain ×ˢ gaussDomain)

def gauss : Prop := ∀ m : ℂ, ‖m‖ < 1 →
  K m = (π/2 : ℂ) * gaussSeries (1/2) (1/2) 1 m ∧
  E m = (π/2 : ℂ) * gaussSeries (-1/2) (1/2) 1 m

def continuation : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → z ∈ gaussDomain) ∧
  ∀ m ∈ gaussDomain, K m = (π/2 : ℂ) * gaussF (1/2) (1/2) 1 m ∧
    E m = (π/2 : ℂ) * gaussF (-1/2) (1/2) 1 m

def appell : Prop :=
  (∀ n m : ℂ, term n m = appellTerm (1/2) 1 (1/2) 1 n m) ∧
  ∀ n m : ℂ, ‖n‖ < 1 → ‖m‖ < 1 →
    Summable (fun i => ‖term n m i‖) ∧ third (n,m) = (π/2 : ℂ) * ∑' i, term n m i
end Expected
end JointExpansions.AN14.Elliptic
