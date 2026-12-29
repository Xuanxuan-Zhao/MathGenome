import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.QuantizationData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_02

open TopologicalSpace MeasureTheory
namespace JointExpansions.AN19.WeightedMapping

/-- The input and output are Sobolev subtypes of tempered distributions.
The common finite derivative bound is needed only on the translated compact. -/
def Expected.mapping : Prop :=
  ∀ (n : ℕ) (s m : ℝ) (K : Set (E n)), IsCompact K →
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
  ∀ (t : E n) (a : Sym n), IsSymbol Set.univ m a →
    (∀ x ξ, x - t ∉ K → a (x, ξ) = 0) →
    ∃ T : SobolevSpace n s → SobolevSpace n (s - m),
      (∀ u v w : SobolevSpace n s, w.val = u.val + v.val → (T w).val = (T u).val + (T v).val) ∧
      (∀ (c : ℂ) (u v : SobolevSpace n s), v.val = c • u.val → (T v).val = c • (T u).val) ∧
      (∀ B : ℝ, 0 ≤ B →
        (∀ x, x - t ∈ K → ∀ ξ, Bookkeeping.Bound N B m a (x, ξ)) →
        ∀ u, sobolevNorm (T u) ≤ C * B * sobolevNorm u) ∧
      ∀ (φ : TestSpace (⊤ : Opens (E n))) (u : SobolevSpace n s),
        (∀ ψ, u.val ψ = testPairing φ ψ) →
        ∀ ψ : SchwartzTests n, Integrable (fun x => Op a φ x * ψ x) (euclideanVolume n) ∧
          (T u).val ψ = testPairing (Op a φ) ψ

end JointExpansions.AN19.WeightedMapping
