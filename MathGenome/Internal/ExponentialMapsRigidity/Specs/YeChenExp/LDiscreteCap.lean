import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAut

namespace Specs.YeChenExp.LDiscreteCap

open Set LAut

/-- A discrete abelian group of disk automorphisms has a common displaced cap
at each boundary point outside a set of at most two points. -/
def discrete_abelian_displaced_cap_type : Prop :=
  ∀ H : Subgroup (Aut Base.unitDisk), DiscreteTopology H →
    (∀ f ∈ H, ∀ g ∈ H, Commute f g) →
    ∃ S : Finset ℂ, (↑S : Set ℂ) ⊆ Base.T ∧ S.card ≤ 2 ∧
      ∀ ξ ∈ Base.T, ξ ∉ S →
        ∃ s : ℝ, 0 < s ∧ s < 1 ∧
          ∀ f ∈ H, f ≠ 1 →
            Disjoint (toPlaneMap f '' (Base.unitDisk ∩ Base.disk ξ s))
              (Base.unitDisk ∩ Base.disk ξ s)

end Specs.YeChenExp.LDiscreteCap
