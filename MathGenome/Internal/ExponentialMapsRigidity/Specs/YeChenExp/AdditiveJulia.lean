import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterModels

open D12Complex Function

namespace Specs.YeChenExp.AdditiveJulia

abbrev additiveJulia_type := ℂ → Set ℂ

/-- The complement of the locus of spherical normality of all plane iterates
of the additive exponential map, including the zeroth iterate. -/
def additiveJulia : additiveJulia_type := fun c =>
  {z | ∃ (w : ℂ) (r : ℝ), z ∈ Base.disk w r ∧
    SphericalCompleteness.SphericallyNormal (Base.disk w r)
      (Set.range fun n : ℕ => sphereFinite ∘ (ParameterModels.additiveExp c)^[n])}ᶜ

def mem_additiveJulia_iff_type : Prop :=
  ∀ c x : ℂ, x + c ∈ additiveJulia c ↔ x ∈ Julia.J (Complex.exp c)

end Specs.YeChenExp.AdditiveJulia
