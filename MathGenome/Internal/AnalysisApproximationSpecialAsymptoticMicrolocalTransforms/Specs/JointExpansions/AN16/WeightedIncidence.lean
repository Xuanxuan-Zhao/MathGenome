import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightedRadonData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrthogonalCoordinates

noncomputable section
open JointExpansions.AN19
open scoped ContDiff RealInnerProductSpace
namespace JointExpansions.AN16.WeightedIncidence

variable {n : ℕ}
def phase (z : E n × ℝ × E n) : ℝ := z.2.1 - ⟪z.2.2, z.1⟫

/-- Ambient extension of the data projection, using (ω,x,τ) on F=0.
The angular covector is represented by its round metric dual. -/
def project (z : E n × E n × ℝ) : E n × ℝ × E n × ℝ :=
  let p := ⟪z.2.1, z.1⟫
  (z.1, p, (-z.2.2) • (z.2.1 - p • z.1), z.2.2)

def recover (d : E n × ℝ × E n × ℝ) : E n × E n × ℝ :=
  (d.1, d.2.1 • d.1 - d.2.2.2⁻¹ • d.2.2.1, d.2.2.2)

namespace Expected

def compact : Prop :=
  ∀ {n} (w : RadonWeight n),
    IsCompact (tsupport (fun z : Direction n × ℝ × E n => w.val z.1 z.2.1 z.2.2))

def differentials : Prop :=
  ∀ {n}, ContDiff ℝ ∞ (@phase n) ∧
    ∀ (v : Direction n) (p : ℝ) (x : E n),
    let D := fderiv ℝ phase (v.val, p, x)
    D (0, 1, 0) = 1 ∧ D (0, 0, v.val) = -1 ∧
    ∀ t : ℝ, t ≠ 0 → phase (v.val, p, x) = 0 →
      let η := (project (v.val, x, t)).2.2.1
      η ∈ perp v ∧ t • v.val ≠ 0 ∧
      (∀ (a : perp v) (b : ℝ), t * D (a.val, b, 0) =
        ⟪η, a.val⟫ + t * b ∧ ⟪η, a.val⟫ = -t * ⟪x, a.val⟫) ∧
      ∀ h : E n, -t * D (0, 0, h) = ⟪t • v.val, h⟫

def projection : Prop :=
  ∀ {n}, ContDiff ℝ ∞ (@project n) ∧
    ContDiffOn ℝ ∞ (@recover n) {d | d.2.2.2 ≠ 0} ∧
    Set.InjOn (@project n) {z | z.2.2 ≠ 0} ∧
    ∀ z : E n × E n × ℝ, z.2.2 ≠ 0 →
      recover (project z) = z ∧ Function.Injective (fderiv ℝ project z)

def branches : Prop :=
  ∀ {n} (x ξ : E n), ξ ≠ 0 →
    ∃ u v : Direction n, u.val = ‖ξ‖⁻¹ • ξ ∧ v.val = -u.val ∧ u ≠ v ∧
    ∀ (θ : Direction n) (p t : ℝ),
      (phase (θ.val, p, x) = 0 ∧ t ≠ 0 ∧ t • θ.val = ξ) ↔
      (θ = u ∧ p = ⟪x, u.val⟫ ∧ t = ‖ξ‖) ∨
      (θ = v ∧ p = ⟪x, v.val⟫ ∧ t = -‖ξ‖)

end Expected
end JointExpansions.AN16.WeightedIncidence
