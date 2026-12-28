import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF

namespace FourVolumeAnalysis.AN17

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Morrey's test on the open unit cube, with a defined extended integral
for every smooth compactly supported perturbation. -/
def IsQuasiconvex (f : Gradient m n → ℝ) : Prop :=
  QCSpecs.quasiconvexValue f

/-- Convexity on every affine line with direction given by an outer product. -/
def IsRankOneConvex (f : Gradient m n → ℝ) : Prop :=
  QCSpecs.rankOneConvexValue f

/-- A finite convex representation on the full space of minor coordinates. -/
def IsPolyconvex (f : Gradient m n → ℝ) : Prop :=
  QCSpecs.polyconvexValue f

end FourVolumeAnalysis.AN17
