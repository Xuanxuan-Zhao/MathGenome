import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Triple
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09
open scoped Real ContDiff
namespace IndexGeometry.AN10.CircleDirac
abbrev period : ℝ := 2 * π
instance periodPos : Fact (0 < period) := ⟨by unfold period; positivity⟩
abbrev X := AddCircle period
abbrev μ : Measure X := AddCircle.haarAddCircle
abbrev H := Lp ℂ 2 μ
abbrev Symbol := C(X, ℂ)
abbrev basis : HilbertBasis ℤ ℂ H := fourierBasis
abbrev vec (f : Symbol) : H := f.toLp 2 μ ℂ
def smooth (f : Symbol) := ContDiff ℝ ∞ (fun t : ℝ => f t)
def derivative (f g : Symbol) := ∀ t : ℝ, HasDerivAt (fun s : ℝ => f s) (Complex.I * g t) t

/-- Distributional graph of -i d/dt tested against smooth periodic functions. -/
def weakGraph (x y : H) : Prop :=
  ∀ f g : Symbol, smooth f → derivative f g → inner ℂ (vec f) y = inner ℂ (vec g) x

namespace Spec
def circle : Prop :=
  ∃ (A : StarSubalgebra ℂ Symbol) (M : Symbol →⋆ₐ[ℂ] (H →L[ℂ] H))
    (D : Operator ℂ H H) (E : ProjectionValuedMeasure ℝ H),
    (∀ f, f ∈ A ↔ smooth f) ∧
    (∀ f x, ⇑(M f x) =ᵐ[μ] fun t => f t * x t) ∧
    (∀ x y, (x,y) ∈ D.graph ↔ weakGraph x y) ∧
    (∀ x, x ∈ D.domain ↔ Summable (fun k : ℤ => (k : ℝ)^2 * ‖basis.repr x k‖^2)) ∧
    (∀ x : D.domain, ∀ k : ℤ, basis.repr (D x) k = k * basis.repr x.val k) ∧
    Triple.Spec.Odd (M.comp A.subtype) D ∧
    PVMSpec.pvmIntegralValue E Complex.ofReal = D ∧
    (∀ k : ℤ, E (Set.Ici 0) (basis k) = if 0 ≤ k then basis k else 0) ∧
    Dense (A : Set Symbol) ∧ (∀ f, M f ∈ Triple.Spec.B (M.comp A.subtype))
end Spec
end IndexGeometry.AN10.CircleDirac
