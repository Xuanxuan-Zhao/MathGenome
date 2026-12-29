import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Extrema
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section
namespace JointExpansions.AN13

/-- The hull in condition (2) of C01-ACTIVE. -/
def signedHull {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {V : Submodule ℝ C(K, ℝ)} {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (e : C(K, ℝ)) : Set (Fin d → ℝ) :=
  convexHull ℝ ((fun x i => activeSign e x * (b i).val x) '' activeSet e)

namespace Expected

def isCompact_signedHull : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (e : C(K, ℝ)), 0 < d → 0 < ‖e‖ →
    IsCompact (signedHull b e)

def certificate_of_zero_mem : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (e : C(K, ℝ)), 0 < d → 0 < ‖e‖ →
    0 ∈ signedHull b e → HasCertificate V e

def exists_positive_of_zero_notMem : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (e : C(K, ℝ)), 0 < d → 0 < ‖e‖ →
    0 ∉ signedHull b e →
      ∃ h ∈ V, ∀ x ∈ activeSet e, 0 < activeSign e x * h x

end Expected
end JointExpansions.AN13
