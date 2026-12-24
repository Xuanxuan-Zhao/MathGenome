import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs

namespace YeChenII.ThicknessSpec

open Set DiskSpec CoverdefsSpec
open D12Complex (SphereCoordinate sphereCoordinate)

def boundaryDistance_le_coveringRadius_type : Prop :=
  ∀ {U : Set S}, IsHyperbolic U → Uᶜ.Nonempty → ∀ x ∈ U,
    boundaryDistance U x ≤ coveringRadius U x

/-- Omitted points in the physical chart at the boundary scale. -/
def uniformPerfect_scaledComplementTriples_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, (∀ U ∈ 𝒰, IsOpen U) →
    IsUniformlyPerfect ((fun U : Set S => Uᶜ) '' 𝒰) →
    ∃ ρ ε B : ℝ, 0 < ρ ∧ 0 < ε ∧ 0 < B ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, let r := boundaryDistance U x
        0 < r → r < ρ →
        ∀ (c : SphereCoordinate) (u : UnitPhase), x ∈ (sphereCoordinate c).source →
          ∃ a b d : ℂ, A c u x r a ∈ Uᶜ ∧ A c u x r b ∈ Uᶜ ∧
            A c u x r d ∈ Uᶜ ∧ ‖a‖ ≤ B ∧ ‖b‖ ≤ B ∧ ‖d‖ ≤ B ∧
            ε ≤ ‖a - b‖ ∧ ε ≤ ‖a - d‖ ∧ ε ≤ ‖b - d‖

def uniformlyThick_iff_uniformlyPerfect_complements_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, (∀ U ∈ 𝒰, IsOpen U) → HasSeparatedComplementTriples 𝒰 →
    (IsUniformlyThick 𝒰 ↔ IsUniformlyPerfect ((fun U : Set S => Uᶜ) '' 𝒰))

/-- Components and intersections of nonempty finite subfamilies admit common
comparison constants and a common separated-triple bound. -/
def uniformlyThick_components_intersections_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    IsUniformlyThick
      ({V | ∃ U ∈ 𝒰, ∃ x ∈ U, V = connectedComponentIn U x} ∪
        {V | ∃ F : Finset (Set S), F.Nonempty ∧ (↑F : Set (Set S)) ⊆ 𝒰 ∧
          V = ⋂ U ∈ F, U})

end YeChenII.ThicknessSpec
