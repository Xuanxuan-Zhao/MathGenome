import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

noncomputable section
open Set MeasureTheory Metric P201 P102.U4.GraphPieces P102.U4.GraphArea
open P102.Sobolev.Geometry P102.Sobolev.Extension
open scoped InnerProductSpace
namespace FourVolumes.EQ01.FaceFlux.Spec

/-- One side at a time, with the outward normal in that side's rigid chart.
The opposite orientation uses the chart of the opposite open side.
Only the diagonal sum of the interior derivatives needs a continuous trace.
Neither the field nor the geometry is constrained beyond the patch. -/
def faceFlux : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1))
    (C : BoundaryChart (geometricOpen (graphFrame m) Ω : Set (Ambient m)))
    (a : Space m → Space m),
    GradientRepresentative ⟨ball C.center C.radius, isOpen_ball⟩ C.graphFunction a →
    ∀ (ν F : Space (m+1) → Space (m+1)) (v : Space (m+1) → ℝ),
    (∀ᵐ z ∂surfaceMeasure ⟨ball C.center C.radius, isOpen_ball⟩ C.graphFunction,
      ν (graphFrame m (C.frame z)) =
        graphFrame m (C.frame.linearIsometryEquiv (normalField a z))) →
    let Q := graphFrame m '' chartImage C.frame C.graphFunction C.center C.radius C.height
    let S := (Ω : Set (Space (m+1)))
    ContDiffOn ℝ 1 F (S ∩ Q) →
    ContinuousOn F (closure S ∩ Q) →
    (∃ d : Space (m+1) → ℝ, ContinuousOn d (closure S ∩ Q) ∧
      EqOn d (divergence F) (S ∩ Q)) →
    ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ Q →
    IntegrableOn (fun x => inner ℝ (F x) (gradient v x) + divergence F x * v x) S ∧
    Integrable (fun x => v x * inner ℝ (F x) (ν x)) (boundaryMeasure Ω) ∧
    (∫ x in S, inner ℝ (F x) (gradient v x) + divergence F x * v x) =
      ∫ x, v x * inner ℝ (F x) (ν x) ∂boundaryMeasure Ω

end FourVolumes.EQ01.FaceFlux.Spec
