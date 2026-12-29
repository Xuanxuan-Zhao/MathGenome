import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.LinearACGlobal
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACVector

noncomputable section
open Set MeasureTheory D13Unified
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.D02_08
variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) 𝕂
local notation "V" => Fin n → 𝕂

def MatrixSolution (I : Set ℝ) (A X : ℝ → M) : Prop :=
  LocallyACOn I X ∧ ∀ᵐ t ∂volume.restrict I, HasDerivAt X (A t * X t) t

def U (I : Set ℝ) (A : ℝ → M) (t s : ℝ) : M :=
  (Classical.epsilon (fun X => MatrixSolution I A X ∧ X s = 1)) t

def synthesis (I : Set ℝ) (X : ℝ → M) : (V) →ₗ[𝕂] (I → V) where
  toFun v t := X t *ᵥ v
  map_add' _ _ := funext fun _ => Matrix.mulVec_add _ _ _
  map_smul' _ _ := funext fun _ => Matrix.mulVec_smul _ _ _

def solutions (I : Set ℝ) (A : ℝ → M) : Set (I → V) :=
  {y | ∃ x, ACSolution univ (fun t v => A t *ᵥ v) I x ∧ ∀ t : I, x t = y t}

/-- Unique expansion in the columns on the actual interval. -/
def Fundamental (I : Set ℝ) (A X : ℝ → M) : Prop :=
  Function.Injective (synthesis I X) ∧ Set.range (synthesis I X) = solutions I A

namespace Spec
def globalIVP : Prop := LinearACGlobal.Spec.globalIVP

def normalized : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) 𝕂},
  SolutionInterval I → LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I →
  ∀ s ∈ I, MatrixSolution I A (fun t => U I A t s) ∧ U I A s s = 1 ∧
    ∀ X, MatrixSolution I A X → X s = 1 → EqOn X (fun t => U I A t s) I

def transport : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) 𝕂},
  SolutionInterval I → LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I →
  ∀ s ∈ I, Fundamental I A (fun t => U I A t s) ∧
    ∀ t ∈ I, IsUnit (U I A t s) ∧ (U I A t s)⁻¹ = U I A s t ∧
      ∀ r ∈ I, U I A t r * U I A r s = U I A t s

def basisChange : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) 𝕂},
  SolutionInterval I → LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I →
  ∀ X, Fundamental I A X →
    (∀ s ∈ I, IsUnit (X s) ∧ ∀ t ∈ I, U I A t s = X t * (X s)⁻¹) ∧
    ∀ Y, Fundamental I A Y ↔ ∃ C : Matrix (Fin n) (Fin n) 𝕂, IsUnit C ∧ EqOn Y (fun t => X t * C) I

def criterion : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) 𝕂},
  SolutionInterval I → LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I →
  ∀ X, MatrixSolution I A X → (∃ s ∈ I, IsUnit (X s)) → Fundamental I A X

def inverseAC : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) 𝕂},
  SolutionInterval I → LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I →
  ∀ X, MatrixSolution I A X → (∃ s ∈ I, IsUnit (X s)) →
    LocallyACOn I (fun t => (X t)⁻¹)

def variation : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) 𝕂},
  SolutionInterval I → LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I →
  ∀ b : ℝ → (Fin n → 𝕂), LocallyIntegrableOn b I → ∀ s ∈ I, ∀ (ξ : (Fin n → 𝕂)) x,
    ACIVP univ (fun t v => A t *ᵥ v + b t) I x s ξ →
    ∀ X, MatrixSolution I A X → X s = 1 → ∀ t ∈ I,
      IntervalIntegrable (fun u => (X u)⁻¹ *ᵥ b u) volume s t ∧
      x t = X t *ᵥ (ξ + ∫ u in s..t, (X u)⁻¹ *ᵥ b u)

def classical : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
  I.carrier.Nontrivial → ContinuousOn A I.carrier →
  ∀ s ∈ I.carrier, ∀ t ∈ I.carrier, U I.carrier A t s = evolution I A t s

end Spec
end FourVolumes.EQ02.D02_08
