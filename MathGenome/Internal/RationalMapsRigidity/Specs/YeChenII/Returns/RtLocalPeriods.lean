import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

namespace YeChenII.RtLocalPeriodsSpec

/-- Local invariance under the two sides of an enlarged period cell forces
a holomorphic function to be constant on its connected domain. -/
def eqOn_const_of_local_periods_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ) (ξ A B : ℂ) (ε : ℝ),
    YeChenII.DiskSpec.IsDomain U →
    YeChenII.DiskSpec.HolomorphicOn U f →
    LinearIndependent ℝ ![A, B] →
    0 < ε → ε < 1 / 4 →
    let P := {z : ℂ | ∃ u v : ℝ, u ∈ Set.Ioo (-ε) (1 + ε) ∧
      v ∈ Set.Ioo (-ε) (1 + ε) ∧ z = ξ + u • A + v • B}
    P ⊆ U →
    (∀ z ∈ P, z + A ∈ P → f (z + A) = f z) →
    (∀ z ∈ P, z + B ∈ P → f (z + B) = f z) →
    Set.EqOn f (fun _ => f ξ) U

end YeChenII.RtLocalPeriodsSpec
