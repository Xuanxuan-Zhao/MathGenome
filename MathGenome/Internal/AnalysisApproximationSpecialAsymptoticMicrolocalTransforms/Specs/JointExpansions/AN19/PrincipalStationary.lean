import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PrincipalSlice

open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion

def Expected.stationaryContribution : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {Ω : Set (Space i k N)}
    {φ : Space i k N → ℝ} {a : Space i k N → ℂ} {K : Kernel U} {m : ℝ},
    phaseRepresentation U Ω φ m a K →
    ∀ {χ : TestFunction U ℂ ⊤} {W : Set (Base i k)} {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → ∀ (a₀ : Space i k N → ℂ),
    (∀ q ∈ Ω, Tendsto (fun r : ℝ =>
      (r ^ (-phaseOrder (i+k) N m) : ℝ) • a (q.1,r • q.2)) atTop (𝓝 (a₀ q))) →
    ∀ p ∈ W, ∃ β, Admissible Ω W β ∧ (∀ᶠ z in 𝓝 (p, center Q p), β z = 1) ∧
      ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ ∃ d,
        PatchExpansion V (near φ a χ Q β) (Reduction.order (phaseOrder (i+k) N m) N k 0) d ∧
        d 0 p = a₀ (Q p) * Complex.exp (Complex.I * π * ↑(sig (H φ (Q p))) / 4) /
          ↑(Real.sqrt |(H φ (Q p)).det|)

end JointExpansions.AN19.Principal
