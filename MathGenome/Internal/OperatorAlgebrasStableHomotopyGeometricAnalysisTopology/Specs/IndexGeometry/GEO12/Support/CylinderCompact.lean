import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TruncationEnergy

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace IndexGeometry.GEO12.CylinderCompact
open WeakCylinders

variable {n : ℕ}

/-- The gradient witnessing the distributional inequality is retained. -/
def BoundedSubsolutions (U : Set (Point n)) (l L D : ℝ)
    (A : ℕ → Diffusion n) (B g : ℕ → Field n) (u : ℕ → Scalar n) : Prop :=
  ∀ j, Coefficients U l L D (A j) (B j) ∧ LocalEnergy U (u j) (g j) ∧
    (∀ φ, Test U φ → (∀ z, 0 ≤ φ z) → residual U (A j) (B j) 0 (u j) (g j) φ ≤ 0) ∧
    (∀ᵐ z ∂measureOn U, u j z ∈ Icc (0 : ℝ) 1)

def GradientBound (U : Set (Point n)) (g : ℕ → Field n) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ j, (∫⁻ z, ‖g j z‖ₑ ^ 2 ∂measureOn K) ≤ C

/-- The measures live on the open cylinder, a locally compact Polish space. -/
def Defects (U : Set (Point n)) (A : ℕ → Diffusion n) (B g : ℕ → Field n)
    (u : ℕ → Scalar n) : Prop :=
  ∃ ν : ℕ → Measure U, (∀ j, IsLocallyFiniteMeasure (ν j)) ∧
    (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ j, ν j (Subtype.val ⁻¹' K) ≤ C) ∧
    ∀ j φ, Test U φ →
      (∫ z : U, φ z ∂ν j) = -residual U (A j) (B j) 0 (u j) (g j) φ

def SmallShifts (U : Set (Point n)) (u : ℕ → Scalar n) : Prop :=
  ∀ K ⊆ U, IsCompact K →
    Tendsto (fun h : Point n => ⨆ j, eLpNorm (fun z => u j (z + h) - u j z) 1
      (measureOn K)) (𝓝 0) (𝓝 0)

def LocalLimit (U : Set (Point n)) (g : ℕ → Field n) (u : ℕ → Scalar n) : Prop :=
  ∃ (σ : ℕ → ℕ) (v : Scalar n) (G : Field n), StrictMono σ ∧ LocalEnergy U v G ∧
    ∀ K ⊆ U, IsCompact K →
      Tendsto (fun j => eLpNorm (u (σ j) - v) 1 (measureOn K)) atTop (𝓝 0) ∧
      ∀ H : Field n, MemLp H 2 (measureOn K) →
        Tendsto (fun j => ∫ z, ⟪g (σ j) z, H z⟫_ℝ ∂measureOn K) atTop
          (𝓝 (∫ z, ⟪G z, H z⟫_ℝ ∂measureOn K))
end IndexGeometry.GEO12.CylinderCompact

namespace Specs.IndexGeometry.GEO12.CylinderCompact
open _root_.IndexGeometry.GEO12.WeakCylinders _root_.IndexGeometry.GEO12.CylinderCompact

def gradient : Prop :=
  ∀ {n : ℕ} {c : Point n} {l L D : ℝ} {A : ℕ → Diffusion n} {B g : ℕ → Field n}
    {u : ℕ → Scalar n}, BoundedSubsolutions (Q (3/2) c) l L D A B g u →
    GradientBound (Q (3/2) c) g

def compactness : Prop :=
  ∀ {n : ℕ} {c : Point n} {l L D : ℝ} {A : ℕ → Diffusion n} {B g : ℕ → Field n}
    {u : ℕ → Scalar n}, BoundedSubsolutions (Q (3/2) c) l L D A B g u →
    Defects (Q (3/2) c) A B g u ∧ SmallShifts (Q (3/2) c) u ∧ LocalLimit (Q (3/2) c) g u
end Specs.IndexGeometry.GEO12.CylinderCompact
