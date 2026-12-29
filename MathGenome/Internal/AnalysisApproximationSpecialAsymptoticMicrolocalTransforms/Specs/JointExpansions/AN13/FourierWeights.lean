import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Scheme
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.RealMethod
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TorusBasis

noncomputable section
namespace JointExpansions.AN13.FourierWeights
open AN06.Fourier.TorusSpec MeasureTheory SchemeSpec

abbrev X := Lp ℂ 2 (haar 1 1)
/-- Coordinates of the Sobolev space are the weighted Fourier coefficients. -/
abbrev Y := lp (fun _ : Frequency 1 => ℂ) 2
abbrev OrderParam := {r : ℝ // 0 < r}

def freq : ℤ ≃ Frequency 1 where
  toFun k _ := k
  invFun m := m 0
  left_inv _ := rfl
  right_inv m := by funext j; exact congrArg m (Subsingleton.elim _ _)

def e (k : ℤ) : X := AN06.Fourier.TorusBasisSpec.modeL2 1 1 (freq k)
def coeff (f : X) (k : ℤ) := coefficient 1 1 f (freq k)
def V (n : ℕ+) := Submodule.span ℂ (e '' {k : ℤ | k.natAbs ≤ n.val})
def tail (n : ℕ+) (f : X) (k : ℤ) : ℝ :=
  if k.natAbs ≤ n.val then 0 else ‖coeff f k‖ ^ 2
def energy (r : OrderParam) (f : X) (k : ℤ) : ℝ :=
  (1 + (k.natAbs : ℝ)) ^ (2 * r.val) * ‖coeff f k‖ ^ 2

def schemeResult : Prop :=
  ∃ S : Scheme ℂ X, S.κ = 1 ∧ (∀ n, S.V n = ↑(V n)) ∧
    ∀ n f, HasSum (tail n f) (schemeError S n f ^ 2)

def weightsResult : Prop :=
  ∀ r : OrderParam, ∃ i : InterpolationInclusion ℂ Y X,
    (∀ f : X, f ∈ Set.range i.val ↔ Summable (energy r f)) ∧
    (∀ y : Y, HasSum (energy r (i.val y)) (‖y‖ ^ 2)) ∧
    (∀ n : ℕ+, ∀ y : Y, Metric.infDist (i.val y) (V n : Set X) ≤
      (n.val : ℝ) ^ (-r.val) * ‖y‖) ∧
    (∀ n : ℕ+, ∀ v ∈ V n, ∃ y : Y, i.val y = v ∧
      ‖y‖ ≤ (2 : ℝ) ^ r.val * (n.val : ℝ) ^ r.val * ‖v‖)

end JointExpansions.AN13.FourierWeights
