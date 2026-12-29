import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ReactionBasis
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
namespace FourVolumes.EQ01.PolynomialGalerkin.Spec
open P201 MeasureTheory Set
open scoped RealInnerProductSpace

def dual (p : ℕ) : ℝ := (2 * (p : ℝ)) / (2 * p - 1)

def Estimates (p : ℕ) (F : Polynomial ℝ) (c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧ ∀ s : ℝ,
    c * |s|^(2*p) - C ≤ s * F.eval s ∧
    |F.eval s| ^ dual p ≤ C * (1 + |s|^(2*p))

def Growth : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ F : Polynomial ℝ, F.natDegree = 2*p-1 →
    0 < F.leadingCoeff → ∃ c C, Estimates p F c C

variable {n m : ℕ} {Ω : Domain n} (e : ℕ → Test ℝ Ω)

def mode (j : ℕ) := hUnderlying Ω 1 (P201Specs.Truncation.testToH Ω (e j))
def gradMode (j : ℕ) := hGradient (P201Specs.Truncation.testToH Ω (e j))
def field (a : Fin m → ℝ) (x : Space n) := ∑ j, a j * e j x
def grad (a : Fin m → ℝ) := ∑ j, a j • gradMode e j

/-- Squared pivot norm in orthonormal coordinates. -/
def mass (a : Fin m → ℝ) := ∑ j, (a j)^2

def rhs (F : Polynomial ℝ) (a : Fin m → ℝ) (j : Fin m) : ℝ :=
  -⟪grad e a, gradMode e j⟫ - ∫ x, F.eval (field e a x) * e j x ∂domainMeasure Ω

def BoundedIntegral {X : Type} [MeasurableSpace X] (μ : Measure X) (B : ℝ)
    (f : X → ℝ) : Prop := Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B

def Solution (p : ℕ) (F : Polynomial ℝ) (g : P201.Lp ℝ Ω 2)
    (T c C B : ℝ) (a : ℝ → Fin m → ℝ) : Prop :=
  let I := Icc 0 T
  let ν := volume.restrict I
  let μ := domainMeasure Ω
  let u := fun z : ℝ × Space n => field e (a z.1) z.2
  (∀ j : Fin m, a 0 j = ⟪g, mode e j⟫) ∧
  (∀ t ∈ I, HasDerivWithinAt a (rhs e F (a t)) I t) ∧
  (∀ t ∈ I, ∃ d : ℝ, HasDerivWithinAt (fun s => mass (a s)) d I t ∧
    d / 2 + ‖grad e (a t)‖^2 + c * (∫ x, |field e (a t) x|^(2*p) ∂μ) ≤ C * μ.real univ) ∧
  (∀ t ∈ I, mass (a t) ≤ B) ∧
  BoundedIntegral ν B (fun t => ‖grad e (a t)‖^2) ∧
  BoundedIntegral (ν.prod μ) B (fun z => |u z|^(2*p)) ∧
  BoundedIntegral (ν.prod μ) B (fun z => |F.eval (u z)| ^ dual p)

def Galerkin : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ F : Polynomial ℝ, F.natDegree = 2*p-1 →
  0 < F.leadingCoeff → ∃ c C, Estimates p F c C ∧
  ∀ {n : ℕ} (Ω : Domain n), Bornology.IsBounded (Ω : Set (Space n)) →
  ∀ e : ℕ → Test ℝ Ω, Orthonormal ℝ (mode e) →
  ∀ (g : P201.Lp ℝ Ω 2) (T : ℝ), 0 < T →
    ∃ B : ℝ, ∀ m : ℕ, ∃ a : ℝ → Fin m → ℝ, Solution e p F g T c C B a

end FourVolumes.EQ01.PolynomialGalerkin.Spec
