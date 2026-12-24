import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

namespace YeChenII.RtFiniteTimesSpec

open DiskSpec RatdefsSpec DynSpec

/-- A fixed disk image meeting the Julia set has only finitely many positive
times at which the iterate is univalent on that image. -/
def finiteUnivalentIterateTimes_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (Y : ℂ → S) (a : ℂ) (r : ℝ),
    0 < r → PlaneSphereUnivalentOn (disk a r) Y →
    ((Y '' disk a r) ∩ juliaSet f).Nonempty →
    Set.Finite {j : ℕ | 0 < j ∧ SphereUnivalentOn (Y '' disk a r) (ratIterate f j)}

/-- On a subdisk of a univalent chart, injectivity of the iterate composed
with the chart expresses the injectivity of the iterate on its image. -/
def finiteUnivalentIterateTimes_subdisk_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (Y : ℂ → S) (U : Set ℂ)
    (a : ℂ) (r : ℝ), 0 < r → disk a r ⊆ U → PlaneSphereUnivalentOn U Y →
    ((Y '' disk a r) ∩ juliaSet f).Nonempty →
    Set.Finite {j : ℕ | 0 < j ∧ Set.InjOn (ratIterate f j ∘ Y) (disk a r)}

end YeChenII.RtFiniteTimesSpec
