import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ModelSampling
import Mathlib.Topology.Order.ProjIcc

open MeasureTheory Set
open scoped BoundedContinuousFunction
open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)

namespace ArithmeticShiftLaws.SamplerApproxSpec

noncomputable section

abbrev UnitInterval := ↥(Icc (0 : ℝ) 1)

abbrev Input (I : Type*) :=
  ResidueSpecs.profiniteIntValue × UnitInterval × (I → Circle) × UnitInterval

/-- The sampler receives the translated residue and phase coordinates at the same site,
and one independent uniform. Clipping is the identity on the limiting position. -/
def compactInput {I : Type*} (h : ℤ) (x : BackgroundSpec.Point I × UniformDomain) : Input I :=
  let s := BackgroundSpec.expandBackground x.1 h
  (s.1, projIcc 0 1 zero_le_one s.2.1, s.2.2, ⟨x.2.val, x.2.property.1, x.2.property.2.le⟩)

/-- Dependence on finitely many positive moduli and frequency labels, along with the
position and the single uniform coordinate. -/
def UsesFiniteCoordinates {I E : Type*} (f : Input I → E) : Prop :=
  ∃ (Q : Finset ℕ+) (J : Finset I), ∀ x y : Input I,
    (∀ q : ℕ+, q ∈ Q → ResidueSpecs.residueValue q.val x.1 =
      ResidueSpecs.residueValue q.val y.1) →
    x.2.1 = y.2.1 →
    (∀ i ∈ J, x.2.2.1 i = y.2.2.1 i) →
    x.2.2.2 = y.2.2.2 → f x = f y

/-- The estimate is under the joint limiting input law, so correlations among the
background coordinates are retained. The Borel sampler need not be bounded. -/
def samplerApproximationStatement : Prop :=
  ∀ {I : Type*} [Countable I] (r : ℕ) (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    ∀ (D : BackgroundSpec.Site I × UniformDomain → (Fin r → ℂ)), Measurable D →
    ∃ (Dₗ : ℕ → Input I →ᵇ (Fin r → ℂ)),
      (∀ l, UsesFiniteCoordinates (Dₗ l)) ∧
      ∀ (l : ℕ) (h : ℤ), (∫ x, min 1 ‖Dₗ l (compactInput h x) - D (BackgroundSpec.expandBackground x.1 h, x.2)‖
        ∂((μ : Measure (BackgroundSpec.Point I)).prod uniform)) < (2 : ℝ)⁻¹ ^ l

end

end ArithmeticShiftLaws.SamplerApproxSpec
