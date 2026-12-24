import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAutomorphism
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Hyperbolic

open Set D12Complex
open scoped ENNReal

namespace Specs.YeChenExp.MCapRigid

open LAut
local notation "𝔻" => Base.unitDisk
local notation "ℍ" => upperHalfPlane

/-- A uniformly separated family in one centralizer or one unordered hyperbolic
endpoint stabilizer admits a common displaced cap away from at most two points. -/
def common_displaced_cap_type : Prop :=
  ∀ S : Set (Aut 𝔻),
    (∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ f ∈ S, f ≠ 1 → ε ≤ Geometry.hyperbolicDistance 𝔻 (toPlaneMap f 0) 0) →
    (S ⊆ {1} ∨ (∃ D : Aut 𝔻, D ≠ 1 ∧ ∀ f ∈ S, Commute f D) ∨
      (∃ p q : ℂ → ℂ, BiholomorphicPair 𝔻 ℍ p q ∧
        ∀ f ∈ S, ∃ g : Aut ℍ, MAutomorphism.PreservesAxisEndpoints g ∧
          EqOn (p ∘ toPlaneMap f) (toPlaneMap g ∘ p) 𝔻)) →
    ∃ B : Finset ℂ, B.card ≤ 2 ∧ (↑B : Set ℂ) ⊆ Base.T ∧
      ∀ ξ ∈ Base.T, ξ ∉ B → ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        ∀ f ∈ S, f ≠ 1 →
          Disjoint (toPlaneMap f '' (𝔻 ∩ Base.disk ξ s)) (𝔻 ∩ Base.disk ξ s)

end Specs.YeChenExp.MCapRigid
