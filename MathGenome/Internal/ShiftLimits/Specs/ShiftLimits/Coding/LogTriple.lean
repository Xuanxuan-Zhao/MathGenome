import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineThreePoint

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.LogTripleSpec

open OrdinaryV89
open LocalUniformity (CubeVertex)

/-- The eight un-conjugated Liouville factors at the signed subset sums. -/
noncomputable def vertexProduct (r : Fin 3 → ℤ) : ArithmeticSequence :=
  fun n => ∏ ω : CubeVertex 3, zeroExtend liouville ((n : ℤ) + ∑ i ∈ ω, r i)

/-- Cancellation for each fixed distinct-vertex triple, taking the cutoff limit first. -/
def cancellation : Prop :=
  ∀ r : Fin 3 → ℤ, DistinctCubeShifts r →
    limsup (fun R : ℝ =>
      limsup (fun x : ℝ => ‖logAverage (R * x) R (vertexProduct r)‖) atTop) atTop = 0

def limsupBoundStatement : Prop :=
  cancellation → ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 0 < m →
    limsup (Q 3 m liouville) atTop ≤ K * (m : ℝ) ^ (-(1 / 8 : ℝ))

def windowTestStatement : Prop :=
  cancellation → C_s 3 liouville

def mixedThreePointStatement : Prop :=
  cancellation →
    ∀ h l : ℤ, 0 < h → h < l →
      ∀ f g : ArithmeticSequence,
        OneBounded f → OneBounded g →
        LocalUniformity.CoprimeMultiplicative f → LocalUniformity.CoprimeMultiplicative g →
        Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
          liouville n * f ((n : ℤ) + h).toNat * g ((n : ℤ) + l).toNat)) atTop (𝓝 (0 : ℂ))

def threePointStatement : Prop :=
  cancellation →
    ∀ h l : ℤ, 0 < h → h < l →
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
        liouville n * liouville ((n : ℤ) + h).toNat * liouville ((n : ℤ) + l).toNat))
        atTop (𝓝 (0 : ℂ))

end ShiftLimits.LogTripleSpec
