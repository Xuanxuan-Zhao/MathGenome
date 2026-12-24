import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Mobius
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Normal

namespace YeChenII.MovingSpec

open DiskSpec (S PlaneSphereHolomorphicOn)
open GermSpec MobiusSpec NormalitySpec

/-- Omission is tested on the stated domain, at the value of the triple
at each source point. A constant triple gives ordinary omitted values. -/
def OmitsTriple {X : Type*} (U : Set X) (f : X → S) (t : X → MobiusTriple) : Prop :=
  ∀ z ∈ U, f z ≠ (t z).val.1 ∧ f z ≠ (t z).val.2.1 ∧ f z ≠ (t z).val.2.2

/-- The bound on each compact set is uniform over all maps and all triples
with the prescribed separation. The triple can be chosen separately for each map. -/
def separatedOmissions_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} (ε : ℝ), IsOpen U → 0 < ε →
    let family : Set (M.Point → S) :=
      {f | Holomorphic (M := M) (N := .sphere) U f ∧
        ∃ t : MobiusTriple, tripleSeparation ε t ∧ OmitsTriple U f (fun _ => t)}
    NormalSpec.NormalOn U family ∧ LocallyBoundedSphericalDerivatives (M := M) U family

/-- The omitted sections are common to the family and can vary holomorphically
over the parameter disk. The conclusion gives uniform bounds on every smaller
closed disk and, more generally, on every compact subset of the parameter domain. -/
def holomorphicOmissions_type : Prop :=
  ∀ {U : Set ℂ} (t : ℂ → MobiusTriple), IsOpen U →
    PlaneSphereHolomorphicOn U (fun z => (t z).val.1) →
    PlaneSphereHolomorphicOn U (fun z => (t z).val.2.1) →
    PlaneSphereHolomorphicOn U (fun z => (t z).val.2.2) →
    let family : Set (ℂ → S) := {f | PlaneSphereHolomorphicOn U f ∧ OmitsTriple U f t}
    NormalSpec.NormalOn U family ∧ LocallyBoundedSphericalDerivatives (M := .plane) U family

end YeChenII.MovingSpec
