import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Set

namespace Specs.YeChenExp.PuncturedModel

open Base (unitDisk)
open Geometry (PlaneHolomorphicCover)

/-- The universal holomorphic covering of the punctured disk in half-plane coordinates. -/
def halfPlane_cover_type : Prop :=
  IsSimplyConnected {w : ℂ | 0 < w.re} ∧
    PlaneHolomorphicCover {w : ℂ | 0 < w.re} (unitDisk \ {0}) (fun w => Complex.exp (-w))

/-- A centered disk coordinate and a conformal coordinate of the covering space
in which the projection is the negative exponential. -/
def universal_cover_model_type : Prop :=
  ∀ {U V : Set ℂ} {F : ℂ → ℂ},
    IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
    IsSimplyConnected V → PlaneHolomorphicCover V (U \ {0}) F →
    ∃ ψ φ g k : ℂ → ℂ,
      D12Complex.BiholomorphicPair unitDisk U ψ φ ∧ ψ 0 = 0 ∧
      D12Complex.BiholomorphicPair V {w : ℂ | 0 < w.re} g k ∧
      EqOn (φ ∘ F) (fun z => Complex.exp (-g z)) V

/-- Restricting the exponential to the full inverse of a simply connected
neighborhood of its omitted value gives a universal covering. -/
def exp_preimage_universal_type : Prop :=
  ∀ {U : Set ℂ}, IsOpen U → IsSimplyConnected U → 0 ∈ U →
    IsSimplyConnected (Complex.exp ⁻¹' U) ∧
      PlaneHolomorphicCover (Complex.exp ⁻¹' U) (U \ {0}) Complex.exp

/-- The entire inverse of the punctured subdomain in the covering space is connected. -/
def punctured_preimage_connected_type : Prop :=
  ∀ {U D V : Set ℂ} {F : ℂ → ℂ},
    IsOpen U → IsSimplyConnected U → U ≠ univ →
    IsOpen D → IsSimplyConnected D → 0 ∈ D → D ⊆ U →
    IsSimplyConnected V → PlaneHolomorphicCover V (U \ {0}) F →
    IsConnected (V ∩ F ⁻¹' (D \ {0}))

/-- The inclusion of punctured domains induces a group isomorphism at every
basepoint. The ambient domain can be the whole plane. -/
def punctured_inclusion_pi1_type : Prop :=
  ∀ {U D : Set ℂ}, IsOpen U → IsSimplyConnected U →
    IsOpen D → IsSimplyConnected D → 0 ∈ D → ∀ hDU : D ⊆ U,
    ∀ a : ↥(D \ ({0} : Set ℂ)),
      Function.Bijective (FundamentalGroup.map
        (⟨Set.inclusion (sdiff_subset_sdiff_left hDU), continuous_inclusion _⟩ :
          C(↥(D \ ({0} : Set ℂ)), ↥(U \ ({0} : Set ℂ)))) a)

end Specs.YeChenExp.PuncturedModel
