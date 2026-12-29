import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ExpBlocks
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_06
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

open Matrix D13Unified Module
open scoped Matrix.Norms.Operator ComplexConjugate ENat
namespace FourVolumes.EQ02.C04_07.Types
noncomputable section

def constant : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : Matrix (Fin n) (Fin n) 𝕂), ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
      evolution I (fun _ => A) t s = linearExponential A (t-s)

def blocks : Prop := ExpBlocks.Types.complexBlock ∧ ExpBlocks.Types.realBlock ∧
  ExpBlocks.Types.jordanBasis ∧ ExpBlocks.Types.powerKernels

/-- All orders, including 1 (ordinary) and infinity (maximal generalized). -/
def fibers : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : ℝ), h ≠ 0 →
    ∀ (μ : ℂ) (k : ℕ∞),
      let F := fun z : {z : ℂ // Complex.exp (z * h) = μ} =>
        End.genEigenspace (toLinAlgEquiv' A) z.val k
      iSupIndep F ∧ End.genEigenspace (toLinAlgEquiv' (linearExponential A h)) μ k = ⨆ z, F z

def collision : Prop :=
  let d : Fin 2 → ℂ := ![0, 2 * Real.pi * Complex.I]
  let A := diagonal d
  linearExponential A 1 = 1 ∧ d 0 ≠ d 1 ∧
    (∀ i, A *ᵥ Pi.single i 1 = d i • Pi.single i 1) ∧
    End.eigenspace (toLinAlgEquiv' (linearExponential A 1)) 1 =
      Submodule.span ℂ (Set.range (fun i : Fin 2 => Pi.single i (1 : ℂ)))

def paired : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ), z ≠ conj z →
    let E := complexGeneralizedEigenspace A
    (∀ v ∈ E z, (fun i => conj (v i)) ∈ E (conj z)) ∧
    ∀ {ι : Type} (b : Basis ι ℂ (E z)),
      ∃ B : Basis (Fin 2 × ι) ℝ
        ((E z ⊔ E (conj z)).restrictScalars ℝ |>.map
          (LinearMap.pi (fun i => Complex.reLm.comp (LinearMap.proj i)))),
        ∀ j i, (B (0,j)).val i = ((b j).val i).re ∧
          (B (1,j)).val i = -((b j).val i).im

def oscillations : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ)
    (v : Fin n → ℂ), v ∈ complexGeneralizedEigenspace A z →
    ∃ (m : ℕ) (c : ℕ → Fin n → ℂ), ∀ (h : ℝ) (i : Fin n),
      let w := linearExponential (complexMatrix A) h *ᵥ v
      (linearExponential A h *ᵥ (fun l => (v l).re)) i = (w i).re ∧
      (linearExponential A h *ᵥ (fun l => (v l).im)) i = (w i).im ∧
      (w i).re = ∑ j ∈ Finset.range m, h^j * Real.exp (z.re*h) *
        ((c j i).re * Real.cos (z.im*h) - (c j i).im * Real.sin (z.im*h)) ∧
      (w i).im = ∑ j ∈ Finset.range m, h^j * Real.exp (z.re*h) *
        ((c j i).im * Real.cos (z.im*h) + (c j i).re * Real.sin (z.im*h))
end
end FourVolumes.EQ02.C04_07.Types
