import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Boundary
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section
namespace FourVolumes.AN05.Boundary

abbrev UpToClosure := @FourVolumes.AN05.UpToClosure
abbrev C1UpToClosure := @FourVolumes.AN05.C1UpToClosure
abbrev FormUpToClosure := @FourVolumes.AN05.FormUpToClosure
abbrev DefinesBoundaryAt := @FourVolumes.AN05.DefinesBoundaryAt
abbrev HasRegularBoundary := @FourVolumes.AN05.HasRegularBoundary
abbrev IsDefiningFunction := @FourVolumes.AN05.IsDefiningFunction
abbrev SmoothBoundedDomain := @FourVolumes.AN05.SmoothBoundedDomain
abbrev FaceSpace := @FourVolumes.AN05.FaceSpace
abbrev faceFrame := @FourVolumes.AN05.faceFrame
abbrev faceArea := @FourVolumes.AN05.faceArea
abbrev OutwardFace := @FourVolumes.AN05.OutwardFace
abbrev boundarySeams := @FourVolumes.AN05.boundarySeams
abbrev IsOutwardAtlas := @FourVolumes.AN05.IsOutwardAtlas
abbrev PiecewiseSmoothOpen := @FourVolumes.AN05.PiecewiseSmoothOpen
abbrev PiecewiseSmoothDomain := @FourVolumes.AN05.PiecewiseSmoothDomain
abbrev facePullback := @FourVolumes.AN05.facePullback
abbrev boundaryIntegral := @FourVolumes.AN05.boundaryIntegral
abbrev surfaceIntegral := @FourVolumes.AN05.surfaceIntegral
abbrev BoundaryFace := @FourVolumes.AN05.BoundaryFace
abbrev BoundaryAtlas := @FourVolumes.AN05.BoundaryAtlas

abbrev HasSeamCover := @FourVolumes.AN05.HasSeamCover
abbrev NullSeamAtlas := @FourVolumes.AN05.NullSeamAtlas
abbrev NullSeamOpen := @FourVolumes.AN05.NullSeamOpen
abbrev NullSeamDomain := @FourVolumes.AN05.NullSeamDomain

open MeasureTheory

theorem seamCover_null {n : ℕ} {S : Set (Cn n)} (h : HasSeamCover S) :
    Measure.hausdorffMeasure ((n * 2 - 1 : ℕ) : ℝ) S = 0 := by
  obtain ⟨m, d, K, p, hd, _, hloc, hcover⟩ := h
  refine measure_mono_null hcover (measure_iUnion_null fun i => ?_)
  have hp : DifferentiableOn ℝ (p i) (K i) := by
    intro x hx
    obtain ⟨g, hg, heq⟩ := hloc i x hx
    exact (hg.differentiableAt one_ne_zero).differentiableWithinAt.congr_of_eventuallyEq_of_mem heq hx
  apply hp.hausdorffMeasure_image_eq_zero (Nat.cast_nonneg _)
  have hdim : (Module.finrank ℝ (Fin (d i) → ℝ) : ℝ) < ((n * 2 - 1 : ℕ) : ℝ) := by
    simpa using hd i
  rw [Real.hausdorffMeasure_of_finrank_lt hdim]
  simp

theorem atlasToNullSeam {n : ℕ} {G : Set (Cn n)} {A : BoundaryAtlas n}
    (h : IsOutwardAtlas G A) : NullSeamAtlas G A :=
  ⟨h.1, h.2.1, seamCover_null h.2.2⟩

theorem openToNullSeam {n : ℕ} {G : Set (Cn n)} (h : PiecewiseSmoothOpen G) :
    NullSeamOpen G :=
  ⟨h.1, h.2.imp fun _ => atlasToNullSeam⟩

theorem domainToNullSeam {n : ℕ} {G : Set (Cn n)} (h : PiecewiseSmoothDomain G) :
    NullSeamDomain G :=
  ⟨h.1, h.2.1, openToNullSeam h.2.2⟩

end FourVolumes.AN05.Boundary
