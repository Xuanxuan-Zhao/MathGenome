import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.FourierWeights

open scoped ENNReal
noncomputable section
namespace JointExpansions.AN13.FourierScaleSpec
open FourierWeights SchemeSpec ScaleDataSpec RealMethodSpec

def mass (f : X) (k : ℤ) := ENNReal.ofReal (‖coeff f k‖ ^ 2)

/-- Index j represents shell j+1 of the corollary. -/
def block (f : X) (j : ℕ) : ℝ≥0∞ :=
  ∑' k : ℤ, if 2^j < k.natAbs ∧ k.natAbs ≤ 2^(j+1) then mass f k else 0

def shell (s : OrderParam) (f : X) (j : ℕ) :=
  ((2 : ℝ≥0∞) ^ (j+1)) ^ s.val * (block f j) ^ (2 : ℝ)⁻¹

def shellNorm (s : OrderParam) (q : ScaleExponent) (f : X) :=
  ENNReal.ofReal ‖f‖ + ellQ q (shell s f)

def sobolev (s : OrderParam) (f : X) :=
  (∑' k, ENNReal.ofReal (energy s f k)) ^ (2 : ℝ)⁻¹

def two : ScaleExponent := ⟨2, by norm_num⟩

def statement : Prop :=
  ∃ S : Scheme ℂ X, S.κ = 1 ∧ (∀ n, S.V n = ↑(V n)) ∧
  ∀ r : OrderParam, ∃ i : InterpolationInclusion ℂ Y X,
    (∀ f, f ∈ Set.range i.val ↔ Summable (energy r f)) ∧
    (∀ y, HasSum (energy r (i.val y)) (‖y‖ ^ 2)) ∧
    ∀ (s : OrderParam) (hs : s.val < r.val),
    let θ : InterpolationTheta :=
      ⟨s.val / r.val, div_pos s.property r.property, (div_lt_one r.property).2 hs⟩
    (∀ q : ScaleExponent,
      approximationSpace S s q = realMethodSpace i θ q ∧
      scaleEquivalent (approximationNorm S s q) (realMethodNorm i θ q) ∧
      scaleEquivalent (approximationNorm S s q) (shellNorm s q)) ∧
    approximationSpace S s two = {f | Summable (energy s f)} ∧
    scaleEquivalent (shellNorm s two) (sobolev s)

end JointExpansions.AN13.FourierScaleSpec
