import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTwoDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness

open Filter
open D12Complex (SphereCoordinate)

namespace YeChenII.IndAllSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec MarkSpec
open HiActiveDefsSpec HiTwoDefsSpec TrDefWitnessSpec

/-- Proposition 16.3. One constant works at every active critical point for
all sufficiently large levels of the two systems attached to the marked point. -/
def ind_all_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient Set.univ)
    (xStar : S) (kStar : SphereCoordinate) (vStar : ℂ) (H : Fin 2 → Set S),
    NormalizedJuliaField hd f μ → μ ≠ 0 →
    (¬ ∃ (U : Set S) (ν : SphereCoefficient U), U.Nonempty ∧
      SphereCoefficientRegular ν ∧
      (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)) →
    xStar ∈ juliaSet f →
    coefficientLebesgueValue kStar μ xStar vStar → ‖vStar‖ = 1 →
    (∀ j, ratIterate f j xStar ∉ criticalSet Set.univ f.val ∧
      ¬ IsPeriodic f (ratIterate f j xStar)) →
    IsTwoLevelSystem f xStar H →
    ∃ B₀ : ℝ, 8 ≤ B₀ ∧ ∀ᶠ b in atTop, ∀ p ∈ activeCriticalSet f xStar,
      ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (maxLevelRadius f H b p) B₀ L I

end YeChenII.IndAllSpec
