import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.RepellerCodes

namespace YeChenII.EnRepellersSpec

open Set
open DiskSpec (S)
open RatdefsSpec (Rat)
open DynSpec (juliaSet forwardOrbit)
open CoverdefsSpec (IsUniformlyPerfect)
open RepellerCodesSpec (SphericalLengthZero)

/-- An invariant set of zero length avoiding a compact forward invariant
obstacle and all forward orbits of a finite set of starting points. -/
def enRepellers_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ (K : Set S), IsCompact K → K ⊂ juliaSet f → MapsTo f.val K K →
    ∀ (E : Set S), E.Finite →
      ∃ H : Set S, H.Nonempty ∧ IsCompact H ∧ H ⊂ juliaSet f ∧
        IsUniformlyPerfect {H} ∧ SphericalLengthZero H ∧
        f.val '' H = H ∧ Disjoint H K ∧
        (∀ x ∈ E, Disjoint H (forwardOrbit f x)) ∧
        Perfect H ∧ IsTotallyDisconnected H

end YeChenII.EnRepellersSpec
