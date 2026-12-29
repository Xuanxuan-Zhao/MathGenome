import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.NormalQuadratic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.QuadraticData

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.NormalSubstitution

def H {n : ℕ} (g : E n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => AN15.hess g 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

def J {P : Type} {n : ℕ} (X : P × E n → E n) (z : P × E n) : ℝ :=
  |(fderiv ℝ (fun y => X (z.1,y)) z.2).det|

def Coordinates {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    (F : P → E n → ℝ) (p₀ : P) : Prop :=
  ∃ (s : Fin n → ℝ) (U V : Set (P × E n)) (Y X : P × E n → E n),
    (∀ i, s i = -1 ∨ s i = 1) ∧
    IsOpen U ∧ (p₀,0) ∈ U ∧ IsOpen V ∧ (p₀,0) ∈ V ∧
    (∀ z ∈ U, ContDiffAt ℝ ∞ Y z ∧ (z.1,Y z) ∈ V ∧ X (z.1,Y z) = z.2) ∧
    (∀ z ∈ V, ContDiffAt ℝ ∞ X z ∧ (z.1,X z) ∈ U ∧ Y (z.1,X z) = z.2 ∧
      ContDiffAt ℝ ∞ (J X) z ∧ 0 < J X z ∧
      F z.1 (X z) - F z.1 0 = dot z.2 ((Matrix.diagonal s).toEuclideanLin z.2) / 2) ∧
    (∀ᶠ p in 𝓝 p₀, Y (p,0) = 0 ∧ X (p,0) = 0 ∧ (H (F p)).det ≠ 0 ∧
      J X (p,0) = 1 / Real.sqrt |(H (F p)).det| ∧
      AN15.hessianSignature (H (F p)) = AN15.hessianSignature (Matrix.diagonal s)) ∧
    ∀ (p : P) (a : E n → ℂ), Continuous a → HasCompactSupport a →
      tsupport a ⊆ {v | (p,v) ∈ U} →
      (∫ v, a v) = ∫ y in {y | (p,y) ∈ V}, J X (p,y) • a (X (p,y))

def Expected : Prop :=
  ∀ {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {n : ℕ} (p₀ : P) (f : P → W → ℝ) (b : E n ≃L[ℝ] W),
    (∀ᶠ z in 𝓝 (p₀,(0 : W)), ContDiffAt ℝ ∞ (Function.uncurry f) z) →
    Normal.Reduction f p₀ → Coordinates (fun p v => f p (b v)) p₀
end JointExpansions.AN19.NormalSubstitution
