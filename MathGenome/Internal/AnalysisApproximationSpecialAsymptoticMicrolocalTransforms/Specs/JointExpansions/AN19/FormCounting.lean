import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SpectralForms
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
namespace JointExpansions.AN19.Spectral
variable {n : ℕ} (p : FormData n) (c : ℝ)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (J : H →L[ℂ] Space p)

/-- A Hilbert space presentation of the complete shifted form domain. -/
structure ClosedForm : Prop where
  inj : Function.Injective J
  dense : DenseRange J
  compact : IsCompactOperator J
  domain : Set.range J = formDomain p
  metric : ∀ x y g r, formJet p (J x) g → formJet p (J y) r →
    pairing p (J x) g (J y) r + (c : ℂ) * hermitian (J x) (J y) = hermitian x y

def RayleighMax (R : ℝ → ℝ → Prop) (a : ℝ) (k : ℕ) : Prop :=
  let good := fun S : Submodule ℂ (Space p) =>
    (↑S : Set _) ⊆ formDomain p ∧ ∀ u ∈ S, u ≠ 0 → ∀ g, formJet p u g →
      R (energy p u g) (a * ‖u‖ ^ 2)
  (∃ S, good S ∧ FiniteDimensional ℂ S ∧ Module.finrank ℂ S = k) ∧
  ∀ S, good S → FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ k

def Resolvent : Prop :=
  ∃ T : Space p →L[ℂ] Space p, IsCompactOperator T ∧ Function.Injective T ∧
    T.IsSymmetric ∧ (∀ f, 0 ≤ (hermitian (T f) f).re) ∧
    ∀ u f, operatorGraph p u f ↔ T (f + (c : ℂ) • u) = u

def Expansion : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ (Space p)) (t : ι → ℝ),
    (∀ i, 0 < t i + c ∧ operatorGraph p (b i) ((t i : ℂ) • b i)) ∧
    (∀ a, Set.Finite {i | t i ≤ a}) ∧
    ∀ u g, formJet p u g →
      HasSum (fun i => (t i + c) * ‖hermitian u (b i)‖ ^ 2)
        (energy p u g + c * ‖u‖ ^ 2)

def Expected.formCounting : Prop :=
  ∀ {n : ℕ} (p : FormData n) (c : ℝ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : H →L[ℂ] Space p), ClosedForm p c J →
    Resolvent p c ∧ Expansion p c ∧
    ∀ a, RayleighMax p (· < ·) a (countBelow p a) ∧
      RayleighMax p (· ≤ ·) a (countThrough p a)
end JointExpansions.AN19.Spectral
