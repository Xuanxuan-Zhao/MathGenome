import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompositionBlocks


noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.Composition.Dyadic
open Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def Expected.interior : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
    (L : Coordinates n k y) (b : E y) S e Λ,
    Data P Q L b S e Λ →
    ∀ {l : ℕ} (ψ : Fin l → Point x w n k y → ℂ),
    (∀ i, Window S (ψ i)) →
    (∀ q, Relevant P Q L b q → ∀ᶠ r in 𝓝 q, ∑ i, ψ i r = 1) →
    ∀ α β χ, FrequencyCutoff α → FrequencyCutoff β → SymbolCutoff χ →
    ∀ d : ℕ, ∃ B : ℕ × ℕ → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ p : ℕ × ℕ, 0 < p.1 → 0 < p.2 → ∀ z,
        ‖iteratedFDeriv ℝ d (bandIntegral P Q L b χ ψ α β p) z‖ ≤ B p

end JointExpansions.AN19.Composition.Dyadic
