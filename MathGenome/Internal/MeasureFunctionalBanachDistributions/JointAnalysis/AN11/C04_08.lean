import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.HigherContinuous
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.HigherOne
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C05_01

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 Filter
open P102.Fractional (geometryCoordinates IsBoundedLipschitzOpen)
open scoped ENNReal NNReal
namespace JointAnalysis.AN11
namespace Higher

variable {n d m k : ℕ} {𝕜 : Type} [RCLike 𝕜]

private lemma extend (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space (n+1)))
    (hΩ : IsBoundedLipschitzOpen (n := n) Ω) (hm : 1 ≤ m)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : Sobolev 𝕜 Ω m p,
      ∃ w, Expected.AgreesOn u w ∧ ‖w‖ ≤ A * ‖u‖ := by
  obtain ⟨_,_,E,hE⟩ := integerExtension 𝕜 Ω hΩ m hm p
  refine ⟨‖E‖, E.opNorm_nonneg, fun u => ⟨E u, ?_, E.le_opNorm u⟩⟩
  have he : sobolevRestrict Ω (E u) = u := by
    apply P102.U4.sobolevUnderlying_injective Ω m p
    apply Lp.ext
    exact (domainLpRestrict_ae Ω (sobolevUnderlying (E u))).trans (hE u).1
  intro α
  have h := congrArg (fun v => sobolevDerivative v α) he
  rw [← h]
  exact domainLpRestrict_ae Ω (sobolevDerivative (E u) α)

private lemma transferHolder (Ω : Opens (Space (n+1)))
    (hΩ : IsBoundedLipschitzOpen (n := n) Ω) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ}
    (H : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p,
      Expected.BoundedHolderJet w k β (C * ‖w‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω m p,
      ∃ w, Expected.AgreesOn u w ∧ Expected.BoundedHolderJet w k β (C * ‖u‖) := by
  obtain ⟨A,hA,h⟩ := extend 𝕜 Ω hΩ hm p
  obtain ⟨C,hC,H⟩ := H
  refine ⟨C*A, mul_nonneg hC hA, fun u => ?_⟩
  obtain ⟨w,hw,hn⟩ := h u
  obtain ⟨f,hf,hd⟩ := H w
  have hb : C * ‖w‖ ≤ C*A * ‖u‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hC
  refine ⟨w, hw, f, fun α hα => ?_, hd⟩
  obtain ⟨hc,he,hs,hl⟩ := hf α hα
  exact ⟨hc, he, fun x => (hs x).trans hb, fun x y =>
    (hl x y).trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem domainHigherContinuous : Expected.DomainHigherContinuous := by
  intro 𝕜 _ n Ω hΩ m k hk p _ hp β hβ h1 h2 h3
  exact transferHolder Ω hΩ (by omega : 1 ≤ m)
    (higherContinuous 𝕜 (n+1) m k hk p hp β hβ h1 h2 h3)

theorem domainHigherInfinity : Expected.DomainHigherInfinity := by
  intro 𝕜 _ n Ω hΩ m hm
  exact transferHolder Ω hΩ hm (higherInfinity 𝕜 (n+1) m hm)

theorem domainHigherOne : Expected.DomainHigherOne := by
  intro 𝕜 _ n Ω hΩ m hm
  obtain ⟨A,hA,H⟩ := extend 𝕜 Ω hΩ (by omega : 1 ≤ m) 1
  refine ⟨A,hA,fun u => ?_⟩
  obtain ⟨w,hw,hn⟩ := H u
  obtain ⟨f,hf,h⟩ := higherOne hm w
  refine ⟨f,hf,fun α hα => ?_⟩
  obtain ⟨he,hc,_,hs,hl⟩ := h α hα
  exact ⟨(hw α).trans (ae_restrict_of_ae he), hc, fun x => (hs x).trans hn,
    fun ha x y => (hl ha x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) (norm_nonneg _))⟩

/-- Finite measure lets us lower both the order and the exponent directly
in the weak derivative graph. -/
lemma lowerOnFinite (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (Space d)))] (hk : k ≤ m)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤) (hqp : q ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω m p,
      ∃ v : Sobolev 𝕜 Ω k q,
        (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume.restrict Ω] sobolevUnderlying u ∧
        ‖v‖ ≤ C * ‖u‖ := by
  let μ := volume.restrict (Ω : Set (Space d))
  let B := μ Set.univ ^ (1 / q.toReal - 1 / p.toReal)
  have hq : 0 < q.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' (ne_top_of_le_ne_top hp hqp)
  have hB : B ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hq (ENNReal.toReal_mono hp hqp)))
    (measure_ne_top μ Set.univ)).ne
  refine ⟨Fintype.card (SobolevIndex d k) * B.toReal, by positivity, fun u => ?_⟩
  let j : SobolevIndex d k → SobolevIndex d m := fun α => ⟨α.val, α.property.trans hk⟩
  let f := fun α => sobolevDerivative u (j α)
  have hf (α) : MemLp (f α) q μ := (Lp.memLp (f α)).mono_exponent hqp
  let t : SobolevTuple 𝕜 Ω k q := WithLp.toLp 1 fun α => (hf α).toLp (f α)
  have he (α) : t α =ᵐ[μ] f α := (hf α).coeFn_toLp
  have ht : t ∈ sobolevSubmodule 𝕜 Ω k q := by
    apply (mem_sobolevSubmodule_iff Ω k q t).mpr
    intro α φ
    have hu := (mem_sobolevSubmodule_iff Ω m p u.val).mp u.property (j α) φ
    simp only [lpTestPairing_eq_integral] at hu ⊢
    calc
      _ = ∫ x in Ω, f α x * φ x := integral_congr_ae ((he α).mul EventuallyEq.rfl)
      _ = _ := hu
      _ = _ := congrArg (fun z => (-1 : 𝕜) ^ α.val.card * z)
        (integral_congr_ae ((he (zeroSobolevIndex d k)).mul EventuallyEq.rfl)).symm
  refine ⟨⟨t,ht⟩, he (zeroSobolevIndex d k), ?_⟩
  rw [P102.U4.sobolev_norm]
  calc
    _ ≤ ∑ _α : SobolevIndex d k, B.toReal * ‖u‖ := by
      apply Finset.sum_le_sum
      intro α _
      change ‖(hf α).toLp (f α)‖ ≤ _
      rw [Lp.norm_toLp]
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.memLp (f α)).eLpNorm_ne_top hB)
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.memLp (f α)).aestronglyMeasurable)
      rw [ENNReal.toReal_mul, mul_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (show ‖f α‖ ≤ ‖u‖ from PiLp.norm_apply_le u.val (j α)) ENNReal.toReal_nonneg)
    _ = _ := by simp [mul_assoc]

theorem domainHigherLp : Expected.DomainHigherLp := by
  intro 𝕜 _ n Ω hΩ m k hk p q _ _ hr
  rcases le_total p q with hpq | hqp
  · obtain ⟨A,hA,H⟩ := extend 𝕜 Ω hΩ (by omega : 1 ≤ m) p
    obtain ⟨C,hC,h⟩ := higherLp 𝕜 (n+1) m k hk p q hpq hr
    refine ⟨C*A, mul_nonneg hC hA, fun u => ?_⟩
    obtain ⟨w,hw,hn⟩ := H u
    obtain ⟨v,hv,hb⟩ := h w
    refine ⟨sobolevRestrict Ω v, ?_, (sobolevRestrict_norm_le Ω v).trans (hb.trans ?_)⟩
    · exact (domainLpRestrict_ae Ω (sobolevUnderlying v)).trans
        (EventuallyEq.trans (ae_restrict_of_ae hv) (hw (zeroSobolevIndex _ _)).symm)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hn hC
  · have hb : Bornology.IsBounded (Ω : Set (Space (n+1))) := by
      have h := (geometryCoordinates n).isometry.lipschitzWith.isBounded_image hΩ.2.1
      rwa [Set.image_preimage_eq _ (geometryCoordinates n).surjective] at h
    let _ : IsFiniteMeasure (volume.restrict (Ω : Set (Space (n+1)))) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    exact lowerOnFinite 𝕜 Ω hk.le ENNReal.coe_ne_top (ENNReal.coe_le_coe.mpr hqp)

end Higher

theorem higherEmbedding : Expected.HigherEmbedding :=
  ⟨higherLp, higherContinuous, higherOne, higherInfinity, Higher.domainHigherLp,
    Higher.domainHigherContinuous, Higher.domainHigherOne, Higher.domainHigherInfinity⟩

end JointAnalysis.AN11
