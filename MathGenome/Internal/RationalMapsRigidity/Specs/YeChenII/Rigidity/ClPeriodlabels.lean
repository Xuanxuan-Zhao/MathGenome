import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClNeutral
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRootcover

namespace YeChenII.ClPeriodlabelsSpec

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DynSpec (HasExactPeriod)
open ClBallSpec (ParameterBall)
open ClParamdefsSpec (IsHolomorphicMotion)
open ClRootcoverSpec (IsRootLabel)

/-- The solutions on the sphere of the positive return equation at the chosen base. -/
abbrev ReturnPoints {d : ℕ} (B : ParameterBall d) (t₀ : B.ball) (m : ℕ) :=
  {z : S // ratIterate (B.rat t₀) m z = z}

/-- The repelling periodic points, tested using the multiplier of the first return. -/
def repellingPeriodicPoints {d : ℕ} (f : Rat d) : Set S :=
  {z | ∃ m, HasExactPeriod f z m ∧
    1 < ‖ClDivisorSpec.fixedPointMultiplier (ratIterate f m) z‖}

/-- Labels based at any parameter, compatible with returns, incidences and dynamics. -/
def periodicRootLabels_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (t₀ : B.ball),
    ∃ g : (m : ℕ) → 0 < m → ReturnPoints B t₀ m → B.ball → S,
      (∀ m hm x,
        IsRootLabel (U := B.ball)
          (fun t z => ∀ ht : t ∈ B.ball, ratIterate (B.rat ⟨t, ht⟩) m z = z)
          (g m hm x) ∧ g m hm x t₀ = x.val) ∧
      (∀ m hm t, Function.Injective (fun x => g m hm x t) ∧
        ∀ z, ratIterate (B.rat t) m z = z → ∃ x, g m hm x t = z) ∧
      (∀ m n hm hn (x : ReturnPoints B t₀ m) (y : ReturnPoints B t₀ n) t,
        g m hm x t = g n hn y t ↔ x.val = y.val) ∧
      (∀ m hm (x : ReturnPoints B t₀ m) t n,
        HasExactPeriod (B.rat t) (g m hm x t) n ↔ HasExactPeriod (B.rat t₀) x.val n) ∧
      (∀ m hm (x y : ReturnPoints B t₀ m), (B.rat t₀).val x.val = y.val →
        ∀ t, (B.rat t).val (g m hm x t) = g m hm y t)

/-- The labelled repelling points form a conjugating motion whose image at
each parameter is the full set of repelling periodic points there. -/
def repellingPeriodicMotion_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (t₀ : B.ball),
    let E := repellingPeriodicPoints (B.rat t₀)
    ∃ (h : ClParamdefsSpec.ParameterSpace (2 * d + 1) → E → S)
      (hf : Set.MapsTo (B.rat t₀).val E E),
      IsHolomorphicMotion B.center B.radius t₀.val E h ∧
      ∀ t : B.ball, Set.range (h t.val) = repellingPeriodicPoints (B.rat t) ∧
        ∀ x : E, (B.rat t).val (h t.val x) = h t.val ⟨(B.rat t₀).val x.val, hf x.property⟩

end YeChenII.ClPeriodlabelsSpec
