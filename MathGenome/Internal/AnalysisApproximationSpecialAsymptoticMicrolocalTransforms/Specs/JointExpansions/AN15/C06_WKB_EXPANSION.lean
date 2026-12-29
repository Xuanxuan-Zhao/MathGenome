import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.WkbChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.WkbCorrection

noncomputable section
open Set
open scoped ContDiff
namespace JointExpansions.AN15.WKB

def defect (S : ℝ) (R f : ℝ → ℂ) (s : ℝ) : ℂ :=
  R s * f s - derivWithin (derivWithin f (Icc 0 S)) (Icc 0 S) s

def transportCoeff (S : ℝ) (R : ℝ → ℂ) (z : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | j+1 => fun s => ∫ t in (if z = -1 then S else 0)..s,
      defect S R (transportCoeff S R z j) t / (2*z)

def approxWKB (A : ℕ → ℝ → ℂ) (z : ℂ) (h : ℝ) (N : ℕ) (s : ℝ) :=
  Complex.exp (z * s / h) * ∑ j ∈ Finset.range (N+1), (h : ℂ)^j * A j s

def expansionSpec : Prop :=
  ∀ {a b σ : ℝ} {q R : ℝ → ℝ}, Chart a b q σ R →
  let S := phase a q b
  let J := Icc 0 S
  ∀ N : ℕ, ContDiffOn ℝ N R J →
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z : ℂ, z^2 = σ →
    let p := if z = -1 then S else 0
    let A := transportCoeff S (fun s => R s) z
    A 0 = (fun _ => 1) ∧
    (∀ j ≤ N, ContDiffOn ℝ (↑(N-j+2) : ℕ∞ω) (A j) J) ∧
    (∀ j < N, A (j+1) p = 0 ∧ ∀ s ∈ J,
      2*z*derivWithin (A (j+1)) J s = (R s : ℂ)*A j s -
        derivWithin (derivWithin (A j) J) J s) ∧
    ∀ h : ℝ, 0 < h → h < δ →
      let V := approxWKB A z h N
      ∃ W : ℝ → ℂ, ContDiffOn ℝ 2 W J ∧
        W p = V p ∧ derivWithin W J p = derivWithin V J p ∧
        ∀ s ∈ J, derivWithin (derivWithin W J) J s =
          ((σ : ℂ)/(h : ℂ)^2 + R s)*W s ∧
          ‖W s - V s‖ + h * ‖derivWithin W J s - derivWithin V J s‖ ≤
            C*h^(N+1)*‖Complex.exp (z*s/h)‖

end JointExpansions.AN15.WKB
