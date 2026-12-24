import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Set

namespace Specs.YeChenExp.CExpPull

/-- Each component over a simply connected domain omitting zero has a holomorphic inverse. -/
def f_preimage_biholomorphic_type : Prop :=
  ∀ {c : ℂ} {U : Set ℂ}, c ≠ 0 → IsOpen U → IsSimplyConnected U → U ≠ univ →
    0 ∉ U → ∀ z ∈ Exp.f c ⁻¹' U, ∃ g : ℂ → ℂ,
      D12Complex.BiholomorphicPair (connectedComponentIn (Exp.f c ⁻¹' U) z) U (Exp.f c) g

/-- The full inverse image of a simply connected domain containing zero is the
simply connected covering space over the punctured domain. -/
def f_preimage_universal_type : Prop :=
  ∀ {c : ℂ} {U : Set ℂ}, c ≠ 0 → IsOpen U → IsSimplyConnected U → U ≠ univ →
    0 ∈ U → IsConnected (Exp.f c ⁻¹' U) ∧ IsSimplyConnected (Exp.f c ⁻¹' U) ∧
      Geometry.PlaneHolomorphicCover (Exp.f c ⁻¹' U) (U \ {0}) (Exp.f c)

end Specs.YeChenExp.CExpPull
