import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMulti
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Normal

namespace YeChenII.ClLabelcompactSpec

open Set Metric
open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn IsHolomorphicMotion)
open DiskSpec (S)

/-- The compact-open closure of the restrictions of the label functions to the ball. -/
def labelClosure {n : ℕ} {E : Set S} (U : Set (ParameterSpace n))
    (h : ParameterSpace n → E → S) : Set C(U, S) :=
  closure (NormalitySpec.restrictedFamily U (Set.range fun x : E => fun t => h t x))

/-- Compactness, holomorphicity and separation of the limiting labels. -/
def labelClosure_properties_type : Prop :=
  ∀ {n : ℕ} {center base : ParameterSpace n} {R : ℝ} {E : Set S}
    {h : ParameterSpace n → E → S},
    (∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    IsHolomorphicMotion center R base E h →
    let U := ball center R
    let H := labelClosure U h
    IsCompact H ∧
      (∀ g ∈ H, ∃ G : ParameterSpace n → S,
        ParameterSphereHolomorphicOn U G ∧ ∀ t : U, G t = g t) ∧
      ∀ t : U, InjOn (fun g : C(U, S) => g t) H

end YeChenII.ClLabelcompactSpec
