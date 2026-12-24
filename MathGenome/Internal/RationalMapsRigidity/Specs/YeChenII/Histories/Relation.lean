import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled

open Filter Set
open scoped Topology

namespace YeChenII.RelationSpec

open HiRescaledSpec RatdefsSpec LimitSpec DegreeDefsSpec

/-- Every local relation of an actual prefix limit is real affine, including at lag zero. -/
def rescaledLocalRelation_affine_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    {j : RescaledLag h} {V : Set ℂ} {T : ℂ → ℂ},
    HasRescaledHistory h → IsRescaledLocalRelation j V T →
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ EqOn T (fun z => (a : ℂ) * z + b) V

/-- The terminal limit has degree at most two throughout the kernel.
At a branch point the germ is invariant under the half-turn about the point. -/
def rescaledLimit_degree_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledHistory h → ∀ z ∈ h.kernel,
      planeLocalDegree h.F z ≤ 2 ∧
      (1 < planeLocalDegree h.F z →
        (fun w => h.F (z + (z - w))) =ᶠ[𝓝 z] h.F)

/-- In the positive case, the local degree of the next iterate at the
terminal center times the order of each zero of the limit is at most two. -/
def rescaledPositiveLimit_extraDegree_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    IsPositiveRescaledHistory h → ∀ z ∈ h.kernel, h.F z = 0 →
      localDegree f.val h.q * analyticOrderNatAt h.F z ≤ 2

end YeChenII.RelationSpec
