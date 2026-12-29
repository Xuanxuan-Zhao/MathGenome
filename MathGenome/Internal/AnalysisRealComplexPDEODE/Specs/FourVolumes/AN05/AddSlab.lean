import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Blocks
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CauchyTransform
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ParamCircle

noncomputable section
open MeasureTheory Set
namespace FourVolumes.AN05.Slab

/-- Coordinates after putting the real cut in the first place. -/
abbrev Space (n : ℕ) := ℂ × Cn n
abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℂ

def left (D : Set ℂ) (b : ℝ) := D ∩ {z | z.re < b}
def right (D : Set ℂ) (a : ℝ) := D ∩ {z | a < z.re}

/-- Entrywise maximum norm bounded by M, including empty matrices. -/
def BoundedHolo {n p q : ℕ} (E : Space n → Mat p q) (U : Set (Space n)) (M : ℝ) : Prop :=
  ∀ i j, DifferentiableOn ℂ (fun x => E x i j) U ∧ ∀ x ∈ U, ‖E x i j‖ ≤ M

def Estimate : Prop :=
  ∀ (D : Set ℂ), Bornology.IsBounded D → ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M →
    Measurable f → (∀ w, ‖f w‖ ≤ M) → (∀ w ∉ D, f w = 0) →
    ∀ z ∈ D, Integrable (fun w => f w / (z - w)) volume ∧
      ‖cauchyTransform f z‖ ≤ 2 * Metric.diam D * M

def Splitting : Prop :=
  ∀ {n : ℕ} (D : Set ℂ) (U : Set (Cn n)) (a b : ℝ),
    IsOpen D → Bornology.IsBounded D → Convex ℝ D → IsOpen U → a < b →
    ∃ C : ℝ, 0 < C ∧ ∀ {p q : ℕ} (E : Space n → Mat p q) (M : ℝ), 0 ≤ M →
      BoundedHolo E ((left D b ∩ right D a) ×ˢ U) M →
      ∃ L R : Space n → Mat p q, BoundedHolo L (left D b ×ˢ U) (C * M) ∧
        BoundedHolo R (right D a ×ˢ U) (C * M) ∧
        ∀ x ∈ (left D b ∩ right D a) ×ˢ U, E x = L x + R x

end FourVolumes.AN05.Slab
