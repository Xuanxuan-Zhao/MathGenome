import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Manifold
namespace IndexGeometry.GEO12.Dirichlet

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- H carries the shifted form as its inner product. -/
def Expansion (J : H →L[ℝ] L) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Countable I) (u : I → H) (ev : I → ℝ),
    Orthonormal ℝ (J ∘ u) ∧
    (Submodule.span ℝ (range (J ∘ u))).topologicalClosure = ⊤ ∧
    (Submodule.span ℝ (range u)).topologicalClosure = ⊤ ∧
    (∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0) ∧
    (∀ i, -c < ev i ∧ ∀ v, inner ℝ (u i) v - c * inner ℝ (J (u i)) (J v) =
      ev i * inner ℝ (J (u i)) (J v)) ∧
    ∀ R, {i | ev i ≤ R}.Finite

variable {M : Manifold}
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

def Core (M : Manifold) := {f : M → ℝ // ScalarOn M univ f ∧
  tsupport f ⊆ M.model.interior M}

/-- The injective completion of the interior smooth core in the shifted
energy, with the equivalent H¹ norm given explicitly on the core. -/
def Realization (g : RiemannianMetric M) (μ : Measure M) (V : M → ℝ) (c : ℝ)
    (J : H →L[ℝ] Lp ℝ 2 μ) : Prop :=
  Function.Injective J ∧ DenseRange J ∧ IsCompactOperator J ∧
  ∃ lift : Core M → H, DenseRange lift ∧
    (∀ f, ⇑(J (lift f)) =ᵐ[μ] f.val) ∧
    (∀ f h, inner ℝ (lift f) (lift h) =
      ∫ x, g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x) +
        (V x + c) * f.val x * h.val x ∂μ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ f,
      let A := ∫ x, g.g x (Geometry.gradient g f.val x) (Geometry.gradient g f.val x) +
        (f.val x)^2 ∂μ
      A ≤ ‖lift f‖^2 ∧ ‖lift f‖^2 ≤ C * A

def spectrumType : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (g : RiemannianMetric M)
    (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
    ∀ (ν : Sobolev.DensityMeasure d) (V : M → ℝ), ScalarOn M univ V →
    ∀ B : ℝ, 0 ≤ B → (∀ x, |V x| ≤ B) → ∀ c : ℝ, B + 1 < c →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (J : H →L[ℝ] Lp ℝ 2 ν.μ),
      Realization g ν.μ V c J ∧ Expansion J c

end IndexGeometry.GEO12.Dirichlet
