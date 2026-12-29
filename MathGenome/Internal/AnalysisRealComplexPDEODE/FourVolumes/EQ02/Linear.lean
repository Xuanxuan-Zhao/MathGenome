import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

noncomputable section
namespace FourVolumes.EQ02.Linear

abbrev LinearSystemData := @FourVolumes.EQ02.LinearSystemData
abbrev LinearSolution := @FourVolumes.EQ02.LinearSolution
abbrev LinearIVP := @FourVolumes.EQ02.LinearIVP
abbrev HomogeneousSolution := @FourVolumes.EQ02.HomogeneousSolution
abbrev homogeneousSpace := @FourVolumes.EQ02.homogeneousSpace
abbrev solutionEvaluation := @FourVolumes.EQ02.solutionEvaluation
abbrev FundamentalMatrix := @FourVolumes.EQ02.FundamentalMatrix
abbrev evolution := @FourVolumes.EQ02.evolution
abbrev linearExponential := @FourVolumes.EQ02.linearExponential
abbrev euclideanOperatorNorm := @FourVolumes.EQ02.euclideanOperatorNorm
abbrev operatorNormIn := @FourVolumes.EQ02.operatorNormIn
abbrev complexMatrix := @FourVolumes.EQ02.complexMatrix
abbrev complexEigenspace := @FourVolumes.EQ02.complexEigenspace
abbrev complexGeneralizedEigenspace := @FourVolumes.EQ02.complexGeneralizedEigenspace
abbrev SemisimpleEigenvalue := @FourVolumes.EQ02.SemisimpleEigenvalue
abbrev Hurwitz := @FourVolumes.EQ02.Hurwitz
abbrev RealHurwitz := @FourVolumes.EQ02.RealHurwitz

variable {n : ℕ}

@[simp] theorem complexMatrix_real (A : Matrix (Fin n) (Fin n) ℝ) :
    complexMatrix A = A.map Complex.ofReal := by
  ext i j
  simp [complexMatrix, FourVolumes.EQ02.complexMatrix]

@[simp] theorem complexMatrix_complex (A : Matrix (Fin n) (Fin n) ℂ) :
    complexMatrix A = A := by
  ext i j
  simp [complexMatrix, FourVolumes.EQ02.complexMatrix]

theorem hurwitz_real_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    Hurwitz A ↔ RealHurwitz A := by
  unfold Hurwitz FourVolumes.EQ02.Hurwitz
  rw [show FourVolumes.EQ02.complexMatrix A = A.map Complex.ofReal from complexMatrix_real A]
  rfl

end FourVolumes.EQ02.Linear
