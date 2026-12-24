import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AdditiveJulia

open Set Filter
open scoped Topology

namespace Specs.YeChenExp.JuliaStability

open AdditiveJulia ParameterModels

abbrev additiveStabilityLocus_type := Set ℂ

/-- Stability on the Julia set, with continuous joint evaluation on the parameter
neighborhood times the base Julia set. The witness `w` represents the image of
`z` under the base dynamics as a point of the Julia subtype. -/
def additiveStabilityLocus : additiveStabilityLocus_type :=
  {c | ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧
    ∃ h : (d : U) → additiveJulia c ≃ₜ additiveJulia (d : ℂ),
      Continuous (fun q : U × additiveJulia c => (h q.1 q.2 : ℂ)) ∧
      ∀ (d : U) (z : additiveJulia c), ∃ w : additiveJulia c,
        (w : ℂ) = additiveExp c z ∧ (h d w : ℂ) = additiveExp d (h d z)}

def additiveExp_mapsTo_additiveJulia_type : Prop :=
  ∀ c : ℂ, MapsTo (additiveExp c) (additiveJulia c) (additiveJulia c)

def isOpen_additiveStabilityLocus_type : Prop :=
  IsOpen additiveStabilityLocus

def additiveJulia_surjOn_iff_type : Prop :=
  ∀ c : ℂ, additiveExp c '' additiveJulia c = additiveJulia c ↔
    (0 : ℂ) ∈ Julia.Fatou (Complex.exp c)

def stable_fatou_zero_iff_nearby_type : Prop :=
  ∀ c ∈ additiveStabilityLocus, ∀ᶠ d in 𝓝 c,
    (0 : ℂ) ∈ Julia.Fatou (Complex.exp d) ↔ (0 : ℂ) ∈ Julia.Fatou (Complex.exp c)

end Specs.YeChenExp.JuliaStability
