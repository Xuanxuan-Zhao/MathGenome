import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.Extension
import MathGenome.Internal.FourierSobolev.Specs.P102.Trace.FlatTrace

noncomputable section
open Set MeasureTheory Metric P102.U4 P102.U4.GraphPieces P102.Sobolev.Geometry
open P102.Fractional (Domain geometryCoordinates IsBoundedLipschitzOpen)
open scoped ContDiff

namespace JointAnalysis.AN11

def H (n : ℕ) : Set (Domain (n+1)) := P102.Trace.halfSpace n

def surfaceMeasure {n : ℕ} (G : Set (Domain (n+1))) : Measure (Domain (n+1)) :=
  (μHE[n] : Measure (Domain (n+1))).restrict (frontier G)

def HasFiniteChartCover {n : ℕ} (G : Set (Domain (n+1))) : Prop :=
  let Ω := geometryCoordinates n ⁻¹' G
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∃ (k : ℕ) (C : Fin k → BoundaryChart Ω),
      frontier Ω ⊆ ⋃ i, chartImage (C i).frame (C i).graphFunction (C i).center
        (C i).radius (C i).height

def IsBoundedSmoothOpen {n : ℕ} (G : Set (Domain (n+1))) : Prop :=
  let Ω := geometryCoordinates n ⁻¹' G
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ p ∈ frontier Ω, ∃ C : BoundaryChart Ω,
      C.frame (graph C.graphFunction C.center) = p ∧
      ContDiffOn ℝ ∞ C.graphFunction (ball C.center C.radius)

namespace Expected
def HType := (n : ℕ) → Set (Domain (n+1))
def surfaceMeasureType := {n : ℕ} → Set (Domain (n+1)) → Measure (Domain (n+1))
def predicateType := {n : ℕ} → Set (Domain (n+1)) → Prop

def finiteCover : Prop := ∀ {n : ℕ} (G : Set (Domain (n+1))),
  IsBoundedLipschitzOpen G ↔ HasFiniteChartCover G

def counting : Prop := ∀ G : Set (Domain (0+1)),
  surfaceMeasure (n := 0) G = Measure.count.restrict (frontier G)

end Expected
end JointAnalysis.AN11
