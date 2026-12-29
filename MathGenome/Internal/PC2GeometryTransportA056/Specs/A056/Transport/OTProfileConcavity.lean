import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTProfile
import Mathlib.Analysis.Convex.Function

noncomputable section
open Set
namespace Specs.A056.Transport.Profile

def F_bijection : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    ContinuousOn (F K N) (Icc 0 (SineModel.length K N)) ∧
    StrictMonoOn (F K N) (Icc 0 (SineModel.length K N)) ∧
    BijOn (F K N) (Icc 0 (SineModel.length K N)) (Icc 0 1) ∧
    MapsTo (invF K N) (Icc 0 1) (Icc 0 (SineModel.length K N)) ∧
    InvOn (invF K N) (F K N) (Icc 0 (SineModel.length K N)) (Icc 0 1)

def J_regular : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    ContinuousOn (J K N) (Icc 0 1) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, J K N (1-v) = J K N v) ∧
    (∀ v ∈ Ioo (0 : ℝ) 1,
      let c := Real.sqrt (K / (N-1))
      HasDerivAt (J K N) ((N-1)*c*(Real.cos (c*invF K N v) / Real.sin (c*invF K N v))) v)

def J_concave : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    ConcaveOn ℝ (Icc 0 1) (J K N) ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → J K N (a+b) ≤ J K N a + J K N b

end Specs.A056.Transport.Profile
