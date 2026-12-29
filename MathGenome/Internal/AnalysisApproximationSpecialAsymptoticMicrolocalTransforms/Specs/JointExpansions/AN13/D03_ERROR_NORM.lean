import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Scheme
import Mathlib.Analysis.Asymptotics.Defs

open scoped ENNReal NNReal
namespace JointExpansions.AN13.ErrorNormSpec
open SchemeSpec ScaleDataSpec
universe u v

def errorSampling : Prop :=
  ∀ (s : {s : ℝ // 0 < s}) (q : ScaleExponent),
  ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (f : X),
    let B := ellQ q fun j : ℕ =>
      ((2 : ℝ≥0∞) ^ j) ^ s.val * ENNReal.ofReal (schemeError S (2 ^ j) f)
    Antitone (fun n => schemeError S n f) ∧
    (∀ n, schemeError S n f ≤ ‖f‖) ∧
    errorTerm S s q f ≤ C * B ∧ B ≤ D * errorTerm S s q f

def approximationQuasiNorm : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (s : {s : ℝ // 0 < s}) (q : ScaleExponent),
    quasiNormOnFinite 𝕜 (approximationNorm S s q)

def approximationRate : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (s : {s : ℝ // 0 < s}) (q : ScaleExponent), q.val = ⊤ →
    ∀ f : X, f ∈ approximationSpace S s q ↔
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ+ => schemeError S n f)
        (fun n : ℕ+ => (n.val : ℝ) ^ (-s.val))

end JointExpansions.AN13.ErrorNormSpec
