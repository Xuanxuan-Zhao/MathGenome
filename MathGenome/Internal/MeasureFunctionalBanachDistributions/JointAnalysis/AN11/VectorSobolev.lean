import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorSobolev
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_01

noncomputable section
open TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal
namespace JointAnalysis.AN11

/-- Coordinate weak graphs. The graph norm is given separately by
`vectorSobolevNorm`, since the ordinary function-space norm takes a maximum. -/
abbrev VectorSobolev {d : ℕ} (k : ℕ) (Ω : Opens (Space d)) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] := Fin k → Sobolev ℝ Ω m p

abbrev vectorDerivative := @Expected.vectorDerivativeValue
abbrev vectorUnderlying := @Expected.vectorUnderlyingValue
abbrev vectorSobolevNorm := @Expected.vectorSobolevNormValue
abbrev MemVectorSobolev := @Expected.MemVectorSobolevValue
abbrev MemVectorSobolevLoc := @Expected.MemVectorSobolevLocValue
abbrev vectorEssSup := @Expected.vectorEssSupValue
abbrev derivativeSup := @Expected.derivativeSupValue
abbrev derivativeBallSup := @Expected.derivativeBallSupValue

variable {d k m : ℕ} {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem vectorDerivative_memLp (u : VectorSobolev k Ω m p) (α : SobolevIndex d m) :
    MemLp (vectorDerivative u α) p (volume.restrict (Ω : Set (Space d))) := by
  apply MemLp.of_eval_piLp
  intro i
  exact Lp.memLp (sobolevDerivative (u i) α)

theorem vectorDerivative_test (u : VectorSobolev k Ω m p) (α : SobolevIndex d m)
    (i : Fin k) (φ : TestSpace ℝ Ω) :
    (∫ x in Ω, vectorDerivative u α x i * φ x) =
      (-1 : ℝ) ^ α.val.card * ∫ x in Ω, vectorUnderlying u x i * multiPartial φ α.val x := by
  have h := (JointAnalysis.AN11.sobolev_tuple_image (𝕜 := ℝ) Ω m p).le
    (Set.mem_range_self (f := fun w : Sobolev ℝ Ω m p => w.val) (u i))
  exact h α φ

theorem vectorUnderlying_ae_injective {u v : VectorSobolev k Ω m p}
    (h : vectorUnderlying u =ᵐ[volume.restrict (Ω : Set (Space d))] vectorUnderlying v) :
    u = v := by
  funext i
  apply JointAnalysis.AN11.sobolevUnderlying_injective Ω m p
  apply Lp.ext
  exact h.mono fun x hx => congrArg (fun z : Space k => z i) hx

end JointAnalysis.AN11
