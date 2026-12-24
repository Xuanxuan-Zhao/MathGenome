import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

noncomputable section

namespace YeChenII.ClOntoSpec

open Set MeasureTheory
open DiskSpec (S planeArea)
open CoefficientSpec (SphereCoefficient sphereCoefficientIn)
open FieldsSpec (JuliaField)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open D12Complex (SphereCoordinate sphereCoordinate)

/-- A continuous nowhere-zero representative on each coordinate portion of the patch.
The almost-everywhere condition allows the reciprocal chart to take its continuous
value at zero, regardless of the original representative's value there. -/
def HasContinuousNonvanishingRepresentative
    (ν : SphereCoefficient univ) (U : Set S) : Prop :=
  ∀ c : SphereCoordinate,
    let chart := sphereCoordinate c
    let W := chart.target ∩ chart.symm ⁻¹' U
    ∃ g : ℂ → ℂ, ContinuousOn g W ∧ (∀ z ∈ W, g z ≠ 0) ∧
      sphereCoefficientIn c ν =ᵐ[planeArea.restrict W] g

/-- The regular patch lies in the Julia set, which is the whole sphere.
The forward images of every nonempty open set cover the sphere. -/
def cl_onto_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (ν : SphereCoefficient univ)
    (U : Set S), JuliaField hd f ν → IsOpen U → U.Nonempty →
    HasContinuousNonvanishingRepresentative ν U →
    U ⊆ juliaSet f ∧ juliaSet f = univ ∧
      ∀ V : Set S, IsOpen V → V.Nonempty → (⋃ n : ℕ, ratIterate f n '' V) = univ

end YeChenII.ClOntoSpec
