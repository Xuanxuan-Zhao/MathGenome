import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_LEVI
import Mathlib.Analysis.Convex.Function

open scoped ContDiff Topology
open Filter Set
namespace FourVolumes.AN05.Specs

def smoothMax : Prop :=
  ∃ M : ℝ → ℝ × ℝ → ℝ,
    (∀ δ > 0, ContDiff ℝ ∞ (M δ) ∧ ConvexOn ℝ univ (M δ) ∧ Monotone (M δ) ∧
      (∀ s t, (δ ≤ |s - t| → M δ (s,t) = max s t) ∧
        max s t ≤ M δ (s,t) ∧ M δ (s,t) ≤ max s t + δ / 2) ∧
      ∀ {n : ℕ} {D : Set (Cn n)} {a b : Cn n → ℝ},
        ContDiffOn ℝ ∞ a D → ContDiffOn ℝ ∞ b D →
        IsPlurisubharmonicOn D (fun z => (a z : EReal)) →
        IsPlurisubharmonicOn D (fun z => (b z : EReal)) →
        let c := fun z => M δ (a z, b z)
        ContDiffOn ℝ ∞ c D ∧ IsPlurisubharmonicOn D (fun z => (c z : EReal)) ∧
          (IsStrictlyPlurisubharmonicOn D (fun z => (a z : EReal)) →
           IsStrictlyPlurisubharmonicOn D (fun z => (b z : EReal)) →
           IsStrictlyPlurisubharmonicOn D (fun z => (c z : EReal)))) ∧
    ∀ s t, MonotoneOn (fun δ => M δ (s,t)) (Ioi 0) ∧
      Tendsto (fun δ => M δ (s,t)) (𝓝[>] 0) (𝓝 (max s t))

end FourVolumes.AN05.Specs
