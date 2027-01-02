import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Fredholm
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Toeplitz.MatrixIndex

noncomputable section
namespace IndexGeometry.AN10.ToeplitzModel
open ExpandedFA.Toeplitz ExpandedFA.Toeplitz.Definitions.Spec ExpandedFA.Fredholm
open MeasureTheory

abbrev Symbol (d : ℕ) := C(_root_.Circle, Matrix.GeneralLinearGroup (Fin d) ℂ)

def detLoop {d : ℕ} (f : Symbol d) : C(_root_.Circle, ℂˣ) :=
  ContinuousMap.comp
    (⟨Matrix.GeneralLinearGroup.det, Units.continuous_iff.mpr
      ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩⟩ :
      C(Matrix.GeneralLinearGroup (Fin d) ℂ, ℂˣ)) f

def entry {d : ℕ} (f : Symbol d) (i j : Fin d) : C(Definitions.Spec.Circle, ℂ) :=
  ⟨fun t => (f (AddCircle.homeomorphCircle' t)).val i j,
    (Units.continuous_val.comp (f.continuous.comp
      AddCircle.homeomorphCircle'.continuous)).matrix_elem i j⟩

def symbol {d : ℕ} (f : Symbol d) : MatrixSymbol d :=
  continuousMatrixSymbol (fun i j => entry f i j)

def compression {d : ℕ} (f : Symbol d) (U : VectorH2 d ≃ₗᵢ[ℂ] VectorBoundaryH2 d) :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((matrixToeplitz (symbol f)).comp U.toContinuousLinearEquiv.symm.toContinuousLinearMap)

namespace Spec

def model : Prop :=
  HardyIdentification ∧ NativeProjections ∧
  (∀ (n : ℕ) (f : Symbol (n+1)), matrixToeplitz (symbol f) = MatrixIndex.Spec.operator n f) ∧
  ∀ d : ℕ, ∃ U : VectorH2 d ≃ₗᵢ[ℂ] VectorBoundaryH2 d,
    (∀ (x : VectorH2 d) (i : Fin d), (U x i).val = boundary (x i)) ∧
    ∀ f : Symbol d,
      (∀ (g : VectorBoundaryL2 d) (i : Fin d),
        (matrixMultiplication (symbol f) g i : Definitions.Spec.Circle → ℂ) =ᵐ[circleMeasure]
          fun t => ∑ j, (f (AddCircle.homeomorphCircle' t)).val i j * g j t) ∧
      (∀ (x : VectorBoundaryH2 d) (i : Fin d),
        (compression f U x i).val = positiveProjection
          (matrixMultiplication (symbol f) (WithLp.toLp 2 (fun j => (x j).val)) i))

def index : Prop :=
  ∀ (d : ℕ) (f : Symbol d),
    (∃ h : IsFredholm (matrixToeplitz (symbol f)),
      fredholmIndex (matrixToeplitz (symbol f)) h = -MatrixLoops.winding (detLoop f)) ∧
    ∀ U : VectorH2 d ≃ₗᵢ[ℂ] VectorBoundaryH2 d,
      ∃ h : IsFredholm (compression f U),
        fredholmIndex (compression f U) h = -MatrixLoops.winding (detLoop f)

end Spec
end IndexGeometry.AN10.ToeplitzModel
