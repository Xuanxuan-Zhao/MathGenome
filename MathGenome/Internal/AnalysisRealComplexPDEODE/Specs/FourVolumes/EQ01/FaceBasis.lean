import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

noncomputable section
open MeasureTheory Set Real
open scoped ContDiff
namespace FourVolumes.EQ01.FaceBasis
open Spatial.Spec

abbrev Mode (D : ℕ) := Fin D → ℕ+
variable {D : ℕ}

def face (A : Fin D → ℝ) : Set (Space D) := {x | ∀ i, x i ∈ Ioo 0 (A i)}

def measure (A : Fin D → ℝ) : Measure (Space D) := volume.restrict (face A)

def factor (a : ℝ) (n : ℕ+) (t : ℝ) : ℝ :=
  √(2 / a) * sin ((n : ℝ) * π / a * t)

def wave (A : Fin D → ℝ) (p : Mode D) (x : Space D) : ℝ :=
  ∏ i, factor (A i) (p i) (x i)

def frequency (A : Fin D → ℝ) (p : Mode D) : ℝ :=
  √(∑ i, ((p i : ℝ) * π / A i) ^ 2)

variable {𝕜 : Type} [RCLike 𝕜]

def coeff (A : Fin D → ℝ) (p : Mode D) (d : Space D → 𝕜) : 𝕜 :=
  ∫ x, wave A p x • d x ∂measure A

def negLap (d : Space D → 𝕜) : Space D → 𝕜 := -laplacian d

namespace Spec

def orthogonality : Prop :=
  ∀ {D : ℕ}, 1 ≤ D → ∀ A : Fin D → ℝ, (∀ i, 0 < A i) →
    ∀ p q : Mode D, MemLp (wave A p) 2 (measure A) ∧
      coeff A p (wave A q) = if p = q then 1 else 0

/-- Totality via the trivial orthogonal complement in L². -/
def completeness : Prop :=
  ∀ {D : ℕ}, 1 ≤ D → ∀ A : Fin D → ℝ, (∀ i, 0 < A i) →
    ∀ {𝕜 : Type} [RCLike 𝕜] (d : Space D → 𝕜), MemLp d 2 (measure A) →
      (∀ p, coeff A p d = 0) → d =ᵐ[measure A] 0

def decay : Prop :=
  ∀ {D : ℕ}, 1 ≤ D → ∀ A : Fin D → ℝ, (∀ i, 0 < A i) →
    ∀ {𝕜 : Type} [RCLike 𝕜] (d : Space D → 𝕜), ContDiff ℝ ∞ d →
      HasCompactSupport d → tsupport d ⊆ face A →
      ∀ (p : Mode D) (N : ℕ),
        ‖coeff A p d‖ ≤ (frequency A p ^ (2 * N))⁻¹ *
          lpNorm (negLap^[N] d) 2 (measure A)

end Spec
end FourVolumes.EQ01.FaceBasis
