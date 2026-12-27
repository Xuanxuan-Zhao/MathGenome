import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.LocalRepresentation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.RealConverse
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.PairingEndpoint

open MeasureTheory D11.Ch20.IntegralPairing D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.D02_06

variable {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜] (μ : Measure X)

open RCLike

/-- Scalar extensions of real functions span the scalar L¹ space. -/
private lemma ext_real (L N : Lp 𝕜 1 μ →L[𝕜] 𝕜)
    (h : ∀ f : Lp ℝ 1 μ, L (ofRealCLM.compLpL 1 μ f) = N (ofRealCLM.compLpL 1 μ f)) :
    L = N := by
  let J := (ofRealCLM : ℝ →L[ℝ] 𝕜).compLpL 1 μ
  apply ContinuousLinearMap.ext
  intro f
  let a := reCLM.compLpL 1 μ f
  let b := imCLM.compLpL 1 μ f
  have hf : f = J a + (I : 𝕜) • J b := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (J a) ((I : 𝕜) • J b), Lp.coeFn_smul (I : 𝕜) (J b),
      (ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLpL a, (ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLpL b,
      reCLM.coeFn_compLpL f, imCLM.coeFn_compLpL f] with x hx hs ha hb hr hi
    change J a x = (a x : 𝕜) at ha
    change J b x = (b x : 𝕜) at hb
    change a x = re (f x) at hr
    change b x = im (f x) at hi
    rw [hx, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, ha, hb, hr, hi, mul_comm, re_add_im]
  change ∀ f, L (J f) = N (J f) at h
  rw [hf, map_add, map_add, map_smul, map_smul, h, h]

private lemma onto (hl : D02_01.localizable μ) :
    Function.Surjective (pairing (𝕜 := 𝕜) μ 1 ∞) := by
  intro L
  let J := (ofRealCLM : ℝ →L[ℝ] 𝕜).compLpL 1 μ
  let K := (L.restrictScalars ℝ).comp J
  let A := reCLM.comp K
  let B := imCLM.comp K
  obtain ⟨a, ma, ba, ra⟩ := LocalRepresentation.representation μ hl A
  obtain ⟨b, mb, bb, rb⟩ := LocalRepresentation.representation μ hl B
  let g : X → 𝕜 := fun x => (a x : 𝕜) + (b x : 𝕜) * I
  have mg : Measurable g :=
    (continuous_ofReal.measurable.comp ma).add
      ((continuous_ofReal.measurable.comp mb).mul measurable_const)
  have hg : MemLp g ∞ μ := by
    apply memLp_top_of_bound mg.aestronglyMeasurable (‖A‖ + ‖B‖ * ‖(I : 𝕜)‖)
    refine ae_of_all μ fun x => (norm_add_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
    exact add_le_add (ba x) (mul_le_mul_of_nonneg_right (bb x) (norm_nonneg _))
  refine ⟨hg.toLp g, ext_real μ _ L ?_⟩
  intro f
  obtain ⟨ia, ea⟩ := ra f
  obtain ⟨ib, eb⟩ := rb f
  change re (L (J f)) = _ at ea
  change im (L (J f)) = _ at eb
  rw [(PairingEndpoint.pairing_apply μ _ _).2]
  calc
    _ = ∫ x, ((f x * a x : ℝ) : 𝕜) + ((f x * b x : ℝ) : 𝕜) * I ∂μ := by
      apply integral_congr_ae
      filter_upwards [(ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLpL f, hg.coeFn_toLp] with x hx hy
      change J f x = (f x : 𝕜) at hx
      change J f x * hg.toLp g x = _
      rw [hx, hy]
      simp only [g, mul_add, mul_assoc, ofReal_mul]
    _ = L (J f) := by
      rw [integral_add ia.ofReal (ib.ofReal.mul_const (I : 𝕜)), integral_mul_const,
        integral_ofReal, integral_ofReal, ← ea, ← eb, re_add_im]

theorem duality (hl : D02_01.localizable μ) :
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ 1 ∞) := by
  have hi := PairingEndpoint.pairing_isometry (𝕜 := 𝕜) μ hl.1
  exact ⟨hi, hi.injective, onto μ hl⟩

theorem converse (hμ : semifinite μ) (hs : Function.Surjective (pairing (𝕜 := ℝ) μ 1 ∞)) :
    D02_01.localizable μ :=
  RealConverse.localizable_of_surjective hμ hs

end JointAnalysis.AN03.D02_06
