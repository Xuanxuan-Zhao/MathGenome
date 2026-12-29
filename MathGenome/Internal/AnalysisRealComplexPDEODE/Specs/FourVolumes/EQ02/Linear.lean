import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch07.EvolutionMatrix
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch12.MatrixLyapunov
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Linear systems in real time. The data hypothesis records nondegeneracy
separately because TimeInterval itself only requires nonemptiness. -/
noncomputable section
open D13Unified
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02

def LinearSystemData {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → (Fin n → 𝕂)) :
    Prop :=
  I.carrier.Nontrivial ∧ ContinuousOn A I.carrier ∧ ContinuousOn b I.carrier

def LinearSolution {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → (Fin n → 𝕂)) (x : ℝ → (Fin n → 𝕂)) :
    Prop :=
  ContDiffOn ℝ 1 x I.carrier ∧
    ∀ t ∈ I.carrier, HasDerivWithinAt x (A t *ᵥ x t + b t) I.carrier t

def LinearIVP {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → (Fin n → 𝕂)) (x : ℝ → (Fin n → 𝕂)) (s : ℝ) (ξ : (Fin n → 𝕂)) :
    Prop :=
  LinearSolution I A b x ∧ BasedAt I.carrier x s ξ

def HomogeneousSolution {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (x : ℝ → (Fin n → 𝕂)) :
    Prop :=
  LinearSolution I A 0 x

def homogeneousSpace {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) :
    Submodule 𝕂 (I.carrier → Fin n → 𝕂) where
  carrier := {u | ∃ x, HomogeneousSolution I A x ∧ ∀ t : I.carrier, x t = u t}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiffOn_const, ?_⟩, fun _ => rfl⟩
    intro t ht
    simpa using (hasDerivWithinAt_const t I.carrier (0 : Fin n → 𝕂))
  add_mem' := by
    rintro u v ⟨x, ⟨hx, dx⟩, ex⟩ ⟨y, ⟨hy, dy⟩, ey⟩
    refine ⟨x + y, ⟨hx.add hy, ?_⟩, fun t => congrArg₂ (· + ·) (ex t) (ey t)⟩
    intro t ht
    simpa [Matrix.mulVec_add] using (dx t ht).add (dy t ht)
  smul_mem' := by
    rintro r u ⟨x, ⟨hx, dx⟩, ex⟩
    refine ⟨r • x, ⟨hx.const_smul r, ?_⟩, fun t => congrArg (r • ·) (ex t)⟩
    intro t ht
    simpa [Matrix.mulVec_smul] using (dx t ht).const_smul r

def solutionEvaluation {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (s : I.carrier) :
    homogeneousSpace I A →ₗ[𝕂] (Fin n → 𝕂) :=
  { toFun := fun x => x.val s
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def FundamentalMatrix {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (X : ℝ → Matrix (Fin n) (Fin n) 𝕂) :
    Prop :=
  ∃ B : Module.Basis (Fin n) 𝕂 (homogeneousSpace I A),
    ∀ j (t : I.carrier) i, (B j).val t i = X t i j

def evolution {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (t s : ℝ) :
    Matrix (Fin n) (Fin n) 𝕂 :=
  Ch07.EvolutionMatrix.U I A t s

def linearExponential {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (h : ℝ) :
    Matrix (Fin n) (Fin n) 𝕂 :=
  NormedSpace.exp (h • A)

def euclideanOperatorNorm {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

def operatorNormIn {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (A : Matrix (Fin n) (Fin n) 𝕂) :
    ℝ :=
  ‖Ch07.LinearSystemExistence.matrixOperatorIn e A‖

def complexMatrix {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.map (fun z => (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I)

def complexEigenspace {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (μ : ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  Module.End.eigenspace (Matrix.toLinAlgEquiv' (complexMatrix A)) μ

def complexGeneralizedEigenspace {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (μ : ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' (complexMatrix A)) μ

def SemisimpleEigenvalue {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (μ : ℂ) :
    Prop :=
  complexGeneralizedEigenspace A μ = complexEigenspace A μ

def Hurwitz {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' (complexMatrix A)) μ →
    μ.re < 0

def RealHurwitz {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  Ch12.IsHurwitz A

set_option linter.unusedVariables false
namespace LinearTypes

def LinearSystemData := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → (Fin n → 𝕂)), Prop

def LinearSolution := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → (Fin n → 𝕂)) (x : ℝ → (Fin n → 𝕂)), Prop

def LinearIVP := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → (Fin n → 𝕂)) (x : ℝ → (Fin n → 𝕂)) (s : ℝ) (ξ : (Fin n → 𝕂)), Prop

def HomogeneousSolution := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (x : ℝ → (Fin n → 𝕂)), Prop

def homogeneousSpace := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂), Submodule 𝕂 (I.carrier → Fin n → 𝕂)

def solutionEvaluation := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (s : I.carrier), FourVolumes.EQ02.homogeneousSpace I A →ₗ[𝕂] (Fin n → 𝕂)

def FundamentalMatrix := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (X : ℝ → Matrix (Fin n) (Fin n) 𝕂), Prop

def evolution := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (t s : ℝ), Matrix (Fin n) (Fin n) 𝕂

def linearExponential := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (h : ℝ), Matrix (Fin n) (Fin n) 𝕂

def euclideanOperatorNorm := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂), ℝ

def operatorNormIn := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (A : Matrix (Fin n) (Fin n) 𝕂), ℝ

def complexMatrix := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂), Matrix (Fin n) (Fin n) ℂ

def complexEigenspace := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (μ : ℂ), Submodule ℂ (Fin n → ℂ)

def complexGeneralizedEigenspace := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (μ : ℂ), Submodule ℂ (Fin n → ℂ)

def SemisimpleEigenvalue := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂) (μ : ℂ), Prop

def Hurwitz := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕂), Prop

def RealHurwitz := ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ), Prop

end LinearTypes
end FourVolumes.EQ02
