import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DiskMinimization

noncomputable section
open MeasureTheory
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace IndexGeometry.GEO12.Plateau

def minimizing {m} (Γ : JordanCurve m) (U : Disk m) : Prop :=
  admissible Γ U ∧ harmonicInterior U.u ∧ ∀ V, admissible Γ V → energy U ≤ energy V

def diskHopf {m} (U : Disk m) (z : ℂ) : ℂ :=
  let X := fderiv ℝ U.u z 1
  let Y := fderiv ℝ U.u z Complex.I
  ⟨(‖X‖ ^ 2 - ‖Y‖ ^ 2) / 4, -⟪X, Y⟫ / 2⟩

def dbarField (V : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ V z 1 + Complex.I * fderiv ℝ V z Complex.I) / 2

def tangentField (V : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ V closedDisk ∧ ∀ z : Circle, (V z * conj (z : ℂ)).re = 0

end IndexGeometry.GEO12.Plateau

namespace Specs.IndexGeometry.GEO12.DiskLimit
open _root_.IndexGeometry.GEO12.Plateau

def attainment : Prop := ∀ {m} (Γ : JordanCurve m), ∃ U, minimizing Γ U

def stationarity : Prop :=
  ∀ {m} (Γ : JordanCurve m) (U : Disk m), minimizing Γ U →
    ∀ V, tangentField V → (∫ z in interiorDisk, diskHopf U z * dbarField V z).re = 0

def hopfMoments : Prop :=
  ∀ {m} (Γ : JordanCurve m) (U : Disk m), minimizing Γ U →
    DifferentiableOn ℂ (diskHopf U) interiorDisk ∧ IntegrableOn (diskHopf U) interiorDisk ∧
    ∀ k : ℕ, (∫ z in interiorDisk, diskHopf U z * conj z ^ k) = 0

def conformality : Prop :=
  ∀ {m} (Γ : JordanCurve m) (U : Disk m), minimizing Γ U → weaklyConformal U

end Specs.IndexGeometry.GEO12.DiskLimit
