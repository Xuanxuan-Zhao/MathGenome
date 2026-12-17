import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueCRT

namespace ComplexShiftLimits.MaskSubgroupFiniteSpec

open ResidueSpec

/-- Finiteness of the phase projection of a closed subgroup with finite residue kernel.
The multiplicative wrapper represents the additive group of profinite integers. -/
def finiteTorusProjectionStatement : Prop :=
  ∀ (m : ℕ) (J : Subgroup (Multiplicative ProfiniteInt × (Fin m → Circle))),
    IsClosed (J : Set (Multiplicative ProfiniteInt × (Fin m → Circle))) →
    Set.Finite {x ∈ (J : Set (Multiplicative ProfiniteInt × (Fin m → Circle))) | x.1 = 1} →
    Set.Finite (Prod.snd '' (J : Set (Multiplicative ProfiniteInt × (Fin m → Circle))))

def finiteCircleProjectionStatement : Prop :=
  ∀ (J : Subgroup (Multiplicative ProfiniteInt × Circle)),
    IsClosed (J : Set (Multiplicative ProfiniteInt × Circle)) →
    Set.Finite {x ∈ (J : Set (Multiplicative ProfiniteInt × Circle)) | x.1 = 1} →
    Set.Finite (Prod.snd '' (J : Set (Multiplicative ProfiniteInt × Circle)))

end ComplexShiftLimits.MaskSubgroupFiniteSpec
