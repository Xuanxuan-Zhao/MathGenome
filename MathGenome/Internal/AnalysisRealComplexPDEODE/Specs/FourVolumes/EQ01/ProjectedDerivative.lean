import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PolynomialGalerkin
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace FourVolumes.EQ01.ProjectedDerivative.Spec
open P201 PolynomialGalerkin.Spec ReactionBasis.Spec MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

/-- Coordinates scaled by the square roots of the weights. -/
abbrev D := lp (fun _ : ℕ => ℝ) 2
abbrev Dstar := D →L[ℝ] ℝ

variable {n m : ℕ} {Ω : Domain n} (e : ℕ → Test ℝ Ω) (r : ℝ≥0∞) [Fact (1 ≤ r)]

def size (j : ℕ) := sumNorm Ω r (testPair Ω r (e j))

def coeff (v : D) (j : ℕ) :=
  v j * Real.sqrt ((1/2 : ℝ)^(j+1)) / (1 + size e r j)

def synth (a : Fin m → ℝ) : P201.Lp ℝ Ω 2 := ∑ j, a j • mode e j

def reactionNorm (p : ℕ) (F : Polynomial ℝ) (a : Fin m → ℝ) :=
  (∫ x, |F.eval (field e a x)| ^ dual p ∂domainMeasure Ω) ^ (dual p)⁻¹

def Construction (i : D →L[ℝ] Pair Ω r) (J : P201.Lp ℝ Ω 2 →L[ℝ] Dstar) : Prop :=
  Function.Injective i ∧ Function.Injective J ∧
  (∀ h v, J h v = ⟪h, pivot Ω r (i v)⟫) ∧
  ∀ v : D, InZ Ω r (i v) ∧
    HasSum (fun j => coeff e r v j • testPair Ω r (e j)) (i v) ∧
    Summable (fun j => |coeff e r v j| * size e r j) ∧
    sumNorm Ω r (i v) ≤ ‖v‖ ∧
    (∀ j, ⟪pivot Ω r (i v), mode e j⟫ = coeff e r v j) ∧
    HasSum (fun j => (2:ℝ)^(j+1) * (1 + size e r j)^2 * |coeff e r v j|^2) (‖v‖^2) ∧
    ∀ m : ℕ, sumNorm Ω r (∑ j : Fin m, coeff e r v j • testPair Ω r (e j)) ≤ ‖v‖

def Bounds (p : ℕ) (J : P201.Lp ℝ Ω 2 →L[ℝ] Dstar) : Prop :=
  ∀ (F : Polynomial ℝ) (g : P201.Lp ℝ Ω 2) (T c C B : ℝ), 0 < T →
    ∃ K : ℝ, ∀ {m : ℕ} (a : ℝ → Fin m → ℝ), Solution e p F g T c C B a →
      let d := fun t => J (synth e (rhs e F (a t)))
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => J (synth e (a s))) (d t) (Icc 0 T) t ∧
        ‖d t‖ ≤ ‖grad e (a t)‖ + reactionNorm e p F (a t)) ∧
      BoundedIntegral (volume.restrict (Icc 0 T)) K (fun t => ‖d t‖ ^ dual p)

def Projected : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n), Bornology.IsBounded (Ω : Set (Space n)) →
  ∀ (p : ℕ), 1 ≤ p → ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)], r = 2 * p →
  ∀ e : ℕ → Test ℝ Ω, Orthonormal ℝ (mode e) →
  Dense (Submodule.span ℝ (range (mode e)) : Set (P201.Lp ℝ Ω 2)) →
  ∃ (i : D →L[ℝ] Pair Ω r) (J : P201.Lp ℝ Ω 2 →L[ℝ] Dstar),
    Construction e r i J ∧ Bounds e p J
end FourVolumes.EQ01.ProjectedDerivative.Spec
