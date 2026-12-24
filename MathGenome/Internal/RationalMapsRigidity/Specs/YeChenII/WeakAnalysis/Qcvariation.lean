import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.CauchyKernel
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Germs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open Set MeasureTheory
open scoped ENNReal
open D12Complex (SphereCoordinate)

noncomputable section

namespace YeChenII.QcvariationSpec

open DiskSpec CoefficientSpec QcSpec

/-- Bounded Beltrami coefficients in the finite coordinate, modulo spherical area. -/
abbrev BoundedBeltrami := Lp ℂ ∞ (sphericalArea.restrict univ)

/-- A smooth cutoff equal to one on the unit disk and zero outside the disk
of radius two. -/
def cutoff (z : ℂ) : ℂ :=
  (Real.smoothTransition ((4 - Complex.normSq z) / 3) : ℝ)

/-- The complementary partition function in the reciprocal coordinate. -/
def reciprocalCutoff (z : ℂ) : ℂ := if z = 0 then 1 else 1 - cutoff z⁻¹

/-- The two parts of the coefficient in the fixed partition. In the reciprocal
coordinate the partition weight is one near the origin. -/
def localData (ν : BoundedBeltrami) : SphereCoordinate → ℂ → ℂ
  | .finite => fun z => cutoff z * sphereCoefficientIn .finite ν z
  | .reciprocal => fun z => reciprocalCutoff z * sphereCoefficientIn .reciprocal ν z

/-- Inversion of a vector coefficient that is holomorphic and decays at
infinity. Its coefficient at the missing point is zero. -/
def invertDecaying (v : ℂ → ℂ) (z : ℂ) : ℂ := -(z ^ 2) * v z⁻¹

/-- Two complementary Cauchy transforms assembled into one sphere vector field. -/
def solution (ν : BoundedBeltrami) : SphereVectorField :=
  let F := CauchyKernelSpec.transform (localData ν .finite)
  let G := CauchyKernelSpec.transform (localData ν .reciprocal)
  ⟨fun z => F z + invertDecaying G z, G 0⟩

/-- The coefficient of a sphere vector field in an arbitrary conformal chart.
The chosen standard chart contains the point at which the coefficient is taken. -/
def vectorInChart (e : OpenPartialHomeomorph S ℂ) (X : SphereVectorField) (z : ℂ) : ℂ :=
  let c := GermSpec.chosenChart .sphere (e.symm z)
  planeVectorPull (GermSpec.chart c ∘ e.symm) (sphereVectorIn c X) z

def LogLipschitzBound (U : Set ℂ) (v : BoundedBeltrami → ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C > 0, ∃ δ > 0,
    ∀ (ν : BoundedBeltrami) (z w : ℂ), z ∈ K → w ∈ K →
      0 < dist z w → dist z w < δ →
      ‖v ν z - v ν w‖ ≤ C * ‖ν‖ * dist z w * (1 + |Real.log (dist z w)|)

/-- The fixed two-chart construction gives a complex-linear right inverse of
the distributional d-bar on sphere vector fields. A field is encoded by its
finite coefficient and the reciprocal coefficient at infinity. -/
def right_inverse_type : Prop :=
  (∃ L : BoundedBeltrami →ₗ[ℂ] ((ℂ → ℂ) × ℂ), ∀ ν,
    L ν = ((solution ν).finite, (solution ν).atInfinity)) ∧
  (∀ ν : BoundedBeltrami,
    (∀ c, Continuous (sphereVectorIn c (solution ν))) ∧
    SphereVectorW12Loc univ (solution ν) ∧
    HasSphereVectorDbar univ (solution ν) ν.1) ∧
  (∀ e : OpenPartialHomeomorph S ℂ,
    (∀ x ∈ e.source, GermSpec.ConformalChartAt (M := .sphere) e x) →
    LogLipschitzBound e.target (fun ν => vectorInChart e (solution ν)))

end YeChenII.QcvariationSpec
