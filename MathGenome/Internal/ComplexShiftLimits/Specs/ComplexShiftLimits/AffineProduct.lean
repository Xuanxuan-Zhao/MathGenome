import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineIndependence
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineLocal
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineOscillation

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.AffineProductSpec

open ShiftSpec ResidueSpec AffineDataSpec AffineFactorsSpec AffineSplitSpec
open AffineIndependenceSpec AffineLocalSpec
open ShiftLimits.ProcessSpec (iid)
open FourierTestsSpec (UnitDisc)

noncomputable section

local instance : BorelSpace (UnitDisc : Type) :=
  inferInstance

local instance (k : ℕ) : BorelSpace (ResidualAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (TwistAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (ResidualAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (TwistAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (ℝ × Path (TwistAlphabet k)) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Background k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Sample k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k × Background k) := Prod.borelSpace


/-- The extracted affine main term with the residual means taken from the
same joint law as the one-site means. All centres use the original cutoff. -/
def affineProductStatement : Prop :=
  ∀ {k K Y : ℕ} {q₀ : Positive} {C : ℝ} (forms : AffineForms k)
    (D : Positive) (hD : ∀ j, (forms.slope j).val ∣ D.val),
    AffineCutoffAdmissible forms q₀ K C Y →
    ∀ (N : ℕ → Positive) (row : ℕ → AffineRow k q₀)
      (χ : Fin k → ModelCharacter) (t : ℕ → Fin k → ℝ)
      (ψ : ℤ → ℂ) (h u : Fin k → Positive → ℂ) (w : Fin k → Phase)
      (r : ℕ → Fin k → Positive → ℂ)
      (hr : ∀ i j n, ‖r i j n‖ ≤ 1)
      (ν : ProbabilityMeasure (ResidualAlphabet k)) (ρ : ProbabilityMeasure (Background k)),
    Tendsto (fun i => (N i).val) atTop atTop →
    (∀ i, AffineModelsAdmissible (row i) (N i) K C χ (t i)) →
    Function.Periodic ψ (q₀.val : ℤ) → (∀ n, ‖ψ n‖ ≤ 1) →
    Tendsto (fun i => ⨆ a : ZMod q₀.val, ‖(row i).weight (a.val : ℤ) - ψ (a.val : ℤ)‖)
      atTop (𝓝 0) →
    (∀ j n, Tendsto (fun i => affineUntwisted (row i) χ (t i) j n) atTop (𝓝 (h j n))) →
    (∀ j, IsMultiplicative (h j)) → (∀ j, h j 1 = 1) → (∀ j n, ‖h j n‖ ≤ 1) →
    (∀ j, IsMultiplicative (u j)) → (∀ j, u j 1 = 1) → (∀ j n, ‖u j n‖ ≤ 1) →
    (∀ j n, h j n = (w j n.val : ℂ) * u j n) →
    (∀ j p, u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ)) →
    (∀ j, Summable (fun p : Nat.Primes =>
      (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ))) →
    (∀ j, AdmissiblePhase (w j)) →
    (∀ i j, IsCompletelyMultiplicative (r i j)) →
    (∀ j, ∀ᶠ i in atTop, r i j (slopeQuotient forms D hD j) = 1) →
    Tendsto (fun i => (uniformPrefix (D * N i)).map
      (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ)) →
    ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw →
    (∀ j, Tendsto (fun i =>
      (∑ n ∈ Finset.range (N i).val,
        if hp : 0 < affineArgument forms j ((n + 1 : ℕ) : ℤ) then
          splitError 0 (affineUntwisted (row i) χ (t i) j) (w j) (u j) (r i j)
            ⟨(affineArgument forms j ((n + 1 : ℕ) : ℤ)).toNat,
              Int.pos_iff_toNat_pos.mp hp⟩
        else 0) / ((N i).val : ℝ)) atTop (𝓝 0)) →
    Tendsto (fun i =>
      affineCorrelation forms (row i) (N i) -
        (∏ j, (twist (t i j) ((forms.slope j).val * (N i).val) : ℂ)) *
          affineOscillatoryIntegral forms (N i) K (t i) *
          affineSmallPrimeMean forms (row i) χ (t i) Y *
          affineSingularProduct (affineUntwisted (row i) χ (t i)) Y *
          ∏ j, (largePrimeCentre (w j) Y (N i).val : ℂ) *
            siteMeans ν j * centredLargePrimeMean (h j) (w j) Y)
      atTop (𝓝 0)

end
end ComplexShiftLimits.AffineProductSpec
