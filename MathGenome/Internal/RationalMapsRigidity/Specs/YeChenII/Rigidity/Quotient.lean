import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClStabilizer
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSign
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.Mobius

open Set
open D12Complex.Mobius

noncomputable section

namespace YeChenII.QuotientSpec

open ClCurveSpec ClQuadSpec ClLiftSpec ClStabilizerSpec ClLattesSpec ClSignSpec
open ClFlatSpec (flatProjection)
open RatdefsSpec (Rat)

def quartic_flexible_presentation_type : Prop :=
  ∀ (s : Roots) (d : ℕ) (_ : 2 ≤ d) (f : Rat d),
    sphereQuadraticGermEq (sphereQuadraticPull f.val (quarticDifferential s))
      ⟨fun p => (d : ℂ) * (quarticDifferential s).coefficient p⟩ →
    ∃ (T : Curve s → Curve s) (F : ℂ → Curve s → Curve s) (o : Curve s)
      (U : Uniformization F o) (b : ℂ) (P : FlexiblePresentation f),
      let p := fun u => F u o
      let k := Real.sqrt (d : ℝ)
      holomorphicOn univ T ∧
      (∀ x, projection s (T x) = f.val (projection s x)) ∧
      (∀ x, T (involution s x) = involution s (T x)) ∧
      (∀ c e : Chart s,
        EqOn (pullCoefficient (e.chart ∘ T ∘ c.chart.symm) (omega e))
          (fun u => (k : ℂ) * omega c u)
          (c.chart.target ∩ c.chart.symm ⁻¹' (T ⁻¹' e.chart.source))) ∧
      projection s o ∈ ClCoverSpec.branchValues s ∧ IsTranslationAction F ∧
      (∀ u, involution s (p u) = p (-u)) ∧
      (∀ u, T (p u) = p ((k : ℂ) * u + b)) ∧
      b + b ∈ U.periods.carrier ∧
      (∀ a ∈ U.periods.carrier, (k : ℂ) * a ∈ U.periods.carrier) ∧
      (∃ h : P.lattice = U.periods,
        (∀ u, P.projection (cast (congrArg ClFlatSpec.FlatTorus h.symm) u) =
          projection s (U.equiv u)) ∧
        P.beta = cast (congrArg ClFlatSpec.FlatTorus h.symm) (flatProjection U.periods b)) ∧
      (P.m : ℝ) = k ∧ d = P.m.toNat ^ 2 ∧
      flatSignBranchValues P.lattice P.projection = ClCoverSpec.branchValues s

/-- Transport the torus presentation and its branch set to the original coordinate.
Here the Möbius map goes from the chosen quartic coordinate to the original sphere. -/
def flexible_presentation_change_coordinate_type : Prop :=
  ∀ {d : ℕ} (g f : Rat d) (M : Coefficients), Regular M →
    Function.Semiconj (mobiusMap M) g.val f.val →
    ∀ P : FlexiblePresentation g, ∃ P' : FlexiblePresentation f,
      P'.m = P.m ∧
      (∃ h : P'.lattice = P.lattice,
        P'.beta = cast (congrArg ClFlatSpec.FlatTorus h.symm) P.beta ∧
        ∀ u, P'.projection (cast (congrArg ClFlatSpec.FlatTorus h.symm) u) =
          mobiusMap M (P.projection u)) ∧
      flatSignBranchValues P'.lattice P'.projection =
        mobiusMap M '' flatSignBranchValues P.lattice P.projection

end YeChenII.QuotientSpec
