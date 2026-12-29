import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace JointExpansions.AN13

abbrev SymmInterval := Set.Icc (-1 : ℝ) 1

def endpointWeight (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

def weightedAdmissible (r : ℕ) (t : ℝ) (x : SymmInterval) (h : ℝ) : Prop :=
  0 < h ∧ h ≤ t ∧
  x.val - r * h * endpointWeight x / 2 ∈ SymmInterval ∧
  x.val + r * h * endpointWeight x / 2 ∈ SymmInterval

/-- Total evaluation map. On the admissible grid the projection fixes every sample. -/
def intervalPoint : ℝ → SymmInterval :=
  Set.projIcc (-1 : ℝ) 1 (by exact neg_le_self zero_le_one)

variable {𝕂 : Type*} [RCLike 𝕂]

def weightedDiff (r : ℕ) (f : C(SymmInterval, 𝕂)) (x : SymmInterval) (h : ℝ) : 𝕂 :=
  ∑ i ∈ Finset.range (r + 1), (-1 : 𝕂) ^ (r - i) * (r.choose i : 𝕂) *
    f (intervalPoint (x.val + ((i : ℝ) - r / 2) * h * endpointWeight x))

def weightedValues (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ) : Set ℝ :=
  {y | ∃ x h, weightedAdmissible r t x h ∧ y = ‖weightedDiff r f x h‖}

def weightedModulus (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ) : ℝ :=
  sSup (weightedValues r f t)

def firstWeightedModulus (f : C(SymmInterval, 𝕂)) (t : ℝ) : ℝ :=
  sSup {y | ∃ (x : SymmInterval) (h : ℝ), weightedAdmissible 1 t x h ∧
    y = ‖f (intervalPoint (x.val + h * endpointWeight x / 2)) -
      f (intervalPoint (x.val - h * endpointWeight x / 2))‖}

namespace Expected

def weightedSample : Prop :=
  ∀ (r : ℕ) (t : ℝ) (x : SymmInterval) (h : ℝ), weightedAdmissible r t x h →
    ∀ i : ℕ, i ≤ r →
      let z := x.val + ((i : ℝ) - r / 2) * h * endpointWeight x
      (intervalPoint z).val = z

def weightedEndpoints : Prop :=
  ∀ (r : ℕ) (t : ℝ) (x : SymmInterval) (h : ℝ), 0 < h → h ≤ t →
    (x.val = -1 ∨ x.val = 1) → weightedAdmissible r t x h ∧ h * endpointWeight x = 0

def weightedZero : Prop :=
  ∀ {𝕂 : Type*} [RCLike 𝕂] (r : ℕ), 1 ≤ r → ∀ (f : C(SymmInterval, 𝕂))
    (x : SymmInterval) (h : ℝ), h * endpointWeight x = 0 → weightedDiff r f x h = 0

def weightedSup : Prop :=
  ∀ {𝕂 : Type*} [RCLike 𝕂] (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ), 0 < t →
    IsLUB (weightedValues r f t) (weightedModulus r f t)

def weightedFirst : Prop :=
  ∀ {𝕂 : Type*} [RCLike 𝕂] (f : C(SymmInterval, 𝕂)) (t : ℝ),
    weightedModulus 1 f t = firstWeightedModulus f t

def weightedAdd : Prop :=
  ∀ {𝕂 : Type*} [RCLike 𝕂] (r : ℕ) (f g : C(SymmInterval, 𝕂)) (t : ℝ), 0 < t →
    weightedModulus r (f + g) t ≤ weightedModulus r f t + weightedModulus r g t

def weightedBound : Prop :=
  ∀ {𝕂 : Type*} [RCLike 𝕂] (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ), 0 < t →
    weightedModulus r f t ≤ 2 ^ r * ‖f‖

def weightedConst : Prop :=
  ∀ {𝕂 : Type*} [RCLike 𝕂] (r : ℕ), 1 ≤ r → ∀ (c : 𝕂) (t : ℝ), 0 < t →
    weightedModulus r (ContinuousMap.const SymmInterval c) t = 0

end Expected
end JointExpansions.AN13
