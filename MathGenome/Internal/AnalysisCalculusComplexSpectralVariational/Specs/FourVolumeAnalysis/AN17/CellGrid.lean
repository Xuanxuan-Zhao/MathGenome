import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF

noncomputable section
open MeasureTheory
open VariationalNotes.Sobolev (Domain VectorTest)
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)

namespace FourVolumeAnalysis.AN17.CellGrid

abbrev Index (n k : ℕ) := Fin n → Fin k
abbrev Test (m n : ℕ) := VectorTest (unitCube n) m

variable {m n k : ℕ}

def side (k : ℕ) : ℝ := (k : ℝ)⁻¹

def corner (i : Index n k) : Domain n :=
  WithLp.toLp 2 fun j => side k * ((i j).val : ℝ)

def localCoord (i : Index n k) (x : Domain n) : Domain n :=
  (k : ℝ) • (x - corner i)

def cell (i : Index n k) : Set (Domain n) :=
  localCoord i ⁻¹' (unitCube n : Set (Domain n))

def insert (φ : Index n k → Test m n) (x : Domain n) : State m :=
  ∑ i, side k • φ i (localCoord i x)

namespace Spec

def smooth : Prop :=
  ∀ {m n k : ℕ} [NeZero k] (φ : Index n k → Test m n),
    ∃ ψ : Test m n, (ψ : Domain n → State m) = insert φ

def bounds : Prop :=
  ∀ {m n k : ℕ} [NeZero k] (φ : Index n k → Test m n) (x : Domain n),
    (∀ C : ℝ, 0 ≤ C → (∀ i y, ‖φ i y‖ ≤ C) → ‖insert φ x‖ ≤ side k * C) ∧
    (∀ C : ℝ, 0 ≤ C → (∀ i y, ‖classicalGradient (φ i) y‖ ≤ C) →
      ‖classicalGradient (insert φ) x‖ ≤ C)

def gradientOn : Prop :=
  ∀ {m n k : ℕ} [NeZero k] (φ : Index n k → Test m n) (i : Index n k)
    (x : Domain n), x ∈ cell i →
      classicalGradient (insert φ) x = classicalGradient (φ i) (localCoord i x)

def energy : Prop :=
  ∀ {m n k : ℕ} [NeZero k] (φ : Index n k → Test m n) (i : Index n k)
    (A : Gradient m n) (f : Gradient m n → ℝ), Continuous f →
    (∫ x in cell i, f (A + classicalGradient (insert φ) x)) =
      side k ^ n * ∫ y in (unitCube n : Set (Domain n)), f (A + classicalGradient (φ i) y)

end Spec
end FourVolumeAnalysis.AN17.CellGrid
