import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Radius
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Uniform
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

namespace YeChenII.ClExpandRateSpec

open Set
open DiskSpec CoverdefsSpec
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)

/-- The componentwise Euclidean covering radius is the maximum of the
derivative norms of the pointed disks, hence their supremum. -/
def planeRadius_isGreatest_type : Prop :=
  ∀ {V : Set ℂ}, IsOpen V → Bornology.IsBounded V → ∀ z ∈ V,
    IsGreatest {r : ℝ | ∃ g : ℂ → ℂ, HolomorphicOn unitDisk g ∧
      MapsTo g unitDisk V ∧ g 0 = z ∧ r = ‖deriv g 0‖} (planeCoveringRadius V z)

def planeRadius_cover_type : Prop :=
  ∀ {U V : Set ℂ} {f : ℂ → ℂ},
    Bornology.IsBounded U → Bornology.IsBounded V → IsPlaneHolomorphicCover U V f →
    ∀ z ∈ U, planeCoveringRadius V (f z) = ‖deriv f z‖ * planeCoveringRadius U z

def planeRadius_gain_type : Prop :=
  ∀ {U V : Set ℂ}, IsOpen U → IsOpen V → Bornology.IsBounded V →
    IsCompact (closure U) → closure U ⊆ V →
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ U,
      (1 + η) * planeCoveringRadius U z ≤ planeCoveringRadius V z

def planeRadius_bounds_type : Prop :=
  ∀ {V K : Set ℂ}, IsOpen V → Bornology.IsBounded V → IsCompact K → K ⊆ V →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ z ∈ K, a ≤ planeCoveringRadius V z ∧ planeCoveringRadius V z ≤ b

/-- The two open sets are given in the finite coordinate chosen with infinity
in the trapping set. The covering here is the restriction of the sphere map. -/
def expansionRate_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {U V : Set ℂ},
    IsOpen U → IsOpen V → Bornology.IsBounded V →
    IsCompact (closure U) → closure U ⊆ V →
    IsUnbranchedHolomorphicCover (sphereFinite '' U) (sphereFinite '' V) f.val →
    juliaSet f ⊆ sphereFinite '' U → MapsTo f.val (juliaSet f) (juliaSet f) →
    ∃ C Λ : ℝ, 0 < C ∧ 1 < Λ ∧
      ∀ (n : ℕ) (z : S), z ∈ juliaSet f →
        C * Λ ^ n ≤ sphereSphericalDeriv (ratIterate f n) z

end YeChenII.ClExpandRateSpec
