import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

noncomputable section
open MeasureTheory Filter Topology ComplexConjugate
open scoped ContDiff
namespace JointExpansions.AN15.Transport
abbrev Space (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def partialD (j : Fin d) (f : Space d → ℂ) (x : Space d) : ℂ :=
  fderiv ℝ f x (Pi.single j 1)

def energy (φ : Space d → ℂ) (x : Space d) : ℝ :=
  ∑ j, ‖partialD j φ x‖ ^ 2

def V (φ : Space d → ℂ) (j : Fin d) (x : Space d) : ℂ :=
  conj (partialD j φ x) * (energy φ x : ℂ)⁻¹

def T (φ a : Space d → ℂ) (x : Space d) : ℂ :=
  -∑ j, partialD j (fun y => V φ j y * a y) x

/-- Bounds on all ordered coordinate derivatives up to and including n. -/
def jetBound (B : ℝ) (x : Space d) : ℕ → (Space d → ℂ) → Prop
  | 0, f => ‖f x‖ ≤ B
  | n+1, f => ‖f x‖ ≤ B ∧ ∀ j, jetBound B x n (partialD j f)

def NearSmooth (f : Space d → ℂ) (x : Space d) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

def expectedTransport : Prop :=
  ∀ {d : ℕ} (φ a : Space d → ℂ), ContDiff ℝ ∞ a → HasCompactSupport a →
    (∀ x ∈ tsupport a, NearSmooth φ x ∧ 0 < energy φ x) →
    ∀ n : ℕ, ContDiff ℝ ∞ ((T φ)^[n] a) ∧ tsupport ((T φ)^[n] a) ⊆ tsupport a ∧
    ∀ r : ℝ, 0 < r →
      (∫ x, Complex.exp (Complex.I * r * φ x) * a x) =
      ((Complex.I * r) ^ n)⁻¹ *
        ∫ x, Complex.exp (Complex.I * r * φ x) * (T φ)^[n] a x

def expectedBound : Prop :=
  ∀ (d n : ℕ) (c B : ℝ), 0 < c → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ a : Space d → ℂ) (x : Space d), NearSmooth φ x → NearSmooth a x →
      c ^ 2 ≤ energy φ x → (∀ j, jetBound B x n (partialD j φ)) →
      jetBound B x n a → ‖(T φ)^[n] a x‖ ≤ C

end JointExpansions.AN15.Transport
