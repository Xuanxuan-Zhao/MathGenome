import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtIdentityData

open Filter Set
open scoped Topology

namespace YeChenII.TermNoidentitySpec

open DiskSpec (S)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient PlaneCoefficient)
open RtIdentityDataSpec (LocalIdentityReturn)

/-- Theorem 12.1, including the free-filter convention for locally uniform
limits. The filter is nontrivial and refines the sequence filter. -/
def termNoidentity_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ)
    (l : Filter ℕ) [l.NeBot], l ≤ atTop →
    ∀ (U : ℕ → Set ℂ) (Y : ℕ → ℂ → S) (h : ℕ → ℕ)
      (V : Set ℂ) (ν : PlaneCoefficient V),
      ¬ LocalIdentityReturn hd f μ l U Y h V ν

end YeChenII.TermNoidentitySpec
