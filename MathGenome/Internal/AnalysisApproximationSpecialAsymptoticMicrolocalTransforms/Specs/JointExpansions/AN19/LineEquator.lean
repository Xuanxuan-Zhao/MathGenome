import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LineAdjoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_01

noncomputable section
open MeasureTheory Set JointExpansions.AN16 Filter Topology
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.LineEquator
open LineAdjoint (Weight amplitude)
variable {n : ℕ}

def unitVec (ξ : E n) := ‖ξ‖⁻¹ • ξ

def localSymbol (w : Weight n) (χ : ℝ → ℂ) : Sym n := fun z =>
  ∫ θ, ∫ t : ℝ, Complex.exp (Complex.I * ↑(t * dot θ.val z.2)) *
    (χ t * amplitude w z.1 θ t) ∂volume ∂surfaceMeasure n

def part (w : Weight n) (χ ψ : ℝ → ℂ) : Sym n := fun z =>
  ∫ θ, ψ (dot θ.val (unitVec z.2)) *
    (∫ t : ℝ, Complex.exp (Complex.I * ↑(t * dot θ.val z.2)) *
      (χ t * amplitude w z.1 θ t)) ∂surfaceMeasure n

def TimeCut (χ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1

def Band (ψ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) ∧
    ∀ u, 3/4 ≤ |u| → ψ u = 0

def Expected.away : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (w : Weight n) χ ψ κ, TimeCut χ → Band ψ → SymbolCutoff κ →
    Smoothing univ (fun z => κ z.2 * (localSymbol w χ z - part w χ ψ z))

abbrev Amp (n : ℕ) := ℝ × ℝ × E n × E n → ℂ

def wave (b : Amp n) (p : E n × E n) (s u : ℝ) :=
  ∫ t : ℝ, Complex.exp (Complex.I * ↑(t * s)) * b (t,u,p)

def scaled (b : Amp n) : Sym n := fun z =>
  (‖z.2‖ : ℂ)⁻¹ * ∫ s : ℝ, wave b (z.1,unitVec z.2) s (s / ‖z.2‖)

def Expected.rescale : Prop :=
  ∀ {n : ℕ} (b : Amp n) (p : E n × E n) (R : ℝ), 0 < R →
    (∫ u : ℝ, wave b p (u * R) u) =
      (R : ℂ)⁻¹ * ∫ s : ℝ, wave b p s (s / R)

def Expected.inversion : Prop :=
  ∀ {n : ℕ} (b : Amp n), ContDiff ℝ ∞ b → HasCompactSupport b →
    ∀ p, (∫ s : ℝ, wave b p s 0) = 2 * (Real.pi : ℂ) * b (0,0,p)

def Expected.expansion : Prop :=
  ∀ {n : ℕ} (b : Amp n), ContDiff ℝ ∞ b → HasCompactSupport b →
    ∀ κ, SymbolCutoff κ →
    PrincipalHomogeneous univ (-1) (fun z => κ z.2 * scaled b z)
      (fun z => (2 * (Real.pi : ℂ) / ↑‖z.2‖) * b (0,0,z.1,unitVec z.2))

variable {k : ℕ}
abbrev Frame (v : Direction (k+1)) := E k ≃ₗᵢ[ℝ] perp v

def latitude (v : Direction (k+1)) (e : Frame v) (u : ℝ) (η : Direction k) :=
  u • v.val + Real.sqrt (1-u^2) • (e η.val).val

def density (k : ℕ) (u : ℝ) := (1-u^2) ^ (((k : ℝ)-2)/2)

def Expected.frames : Prop :=
  ∀ {k : ℕ} (c : Direction (k+1)), ∃ F : E (k+1) × E k → E (k+1),
    ContDiffOn ℝ ∞ F {p | p.1 + c.val ≠ 0} ∧
    ∀ v ∈ Metric.ball c 2, ∃ e : Frame v, ∀ y, F (v.val,y) = (e y).val

def Expected.slicing : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ (v : Direction (k+1)) (e : Frame v)
    (f : E (k+1) → ℂ), ContinuousOn f (Metric.sphere 0 1) →
    (∫ θ, f θ.val ∂surfaceMeasure (k+1)) =
      ∫ u in Ioo (-1 : ℝ) 1, (density k u : ℂ) *
        ∫ η, f (latitude v e u η) ∂surfaceMeasure k

def Expected.counting : Prop :=
  surfaceMeasure 1 = Measure.count ∧ surfaceMeasure 1 univ = 2

def Expected.reduction : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ (w : Weight (k+1)) χ ψ, TimeCut χ → Band ψ →
    ∃ b : Amp (k+1), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
    (∀ t u x (v : Direction (k+1)) (e : Frame v),
      b (t,u,x,v.val) = χ t * ψ u * (density k u : ℂ) *
        ∫ η, let θ := latitude v e u η
             conj (w.W (x,θ)) * w.W (x+t • θ,θ) ∂surfaceMeasure k) ∧
    ∀ x ξ, ξ ≠ 0 → part w χ ψ (x,ξ) = scaled b (x,ξ)

def Expected.normalExpansion : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ (w : Weight (k+1)) χ, TimeCut χ →
    ∃ κ a, ClassicalExpansion univ (-1) (localSymbol w χ) κ a ∧
      ∀ x (v : Direction (k+1)) (e : Frame v) (R : ℝ), 0 < R →
        a 0 (x,R • v.val) = 2 * (Real.pi : ℂ) / R *
          ∫ η, (↑(‖w.W (x,(e η.val).val)‖ ^ 2) : ℂ) ∂surfaceMeasure k

end JointExpansions.AN19.LineEquator
