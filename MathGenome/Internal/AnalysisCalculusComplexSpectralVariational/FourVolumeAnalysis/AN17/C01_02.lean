import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C01_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Frozen
import Mathlib.Basic.Real.ConjExponents

open MeasureTheory Filter VariationalNotes.Existence.Specs VariationalNotes.Sobolev
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17

theorem convexWeakLSC : C01_02Specs.convexWeakLSC :=
  fun J hc hl => weakLowerSemicontinuous_of_convex J hc hl

private theorem integral_shift_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f k g w : Ω → ℝ} {e : ℝ}
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    (hg : Integrable g μ) (hf' : ∀ᵐ x ∂μ, -g x ≤ f x) (hk' : ∀ᵐ x ∂μ, -g x ≤ k x)
    (hw : Integrable w μ) (he : (∫ x, w x ∂μ) ≤ e)
    (h : ∀ᵐ x ∂μ, f x ≤ k x + w x) :
    extendedIntegral μ f ≤ extendedIntegral μ k + (e : EReal) := by
  by_cases ht : extendedIntegral μ k = ⊤
  · rw [ht, EReal.top_add_coe]
    exact le_top
  have hi := integrable_of_extendedIntegral_finite hk
    (negativePartIntegrable_of_lower_bound hk hg hk') ht
  have hj := integrable_of_le_of_le hf.aestronglyMeasurable hf' h hg.neg (hi.add hw)
  rw [extendedIntegral_eq_integral hj, extendedIntegral_eq_integral hi,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine (integral_mono_ae hj (hi.add hw) h).trans ?_
  rw [integral_add' hi hw]
  exact add_le_add_right he _

theorem fieldEnergy_comparison :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m d : ℕ} {p : ℝ} (_hp : 1 < p)
    {F : Integrand Ω m d} {g a : Ω → ℝ},
    IsCaratheodory μ F → Integrable g μ →
    (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    MemLp a (ENNReal.ofReal (p / (p - 1))) μ →
    (∀ᵐ x ∂μ, ∀ s t A, |F x s A - F x t A| ≤ a x * ‖s - t‖) →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr _hp.le⟩
    ∀ (v u : StateLp μ p m) (B : GradientLp μ p m d),
    let e := (eLpNorm a (ENNReal.ofReal (p / (p - 1))) μ).toReal * ‖v - u‖
    fieldEnergy μ F v B ≤ fieldEnergy μ F u B + (e : EReal) ∧
    fieldEnergy μ F u B ≤ fieldEnergy μ F v B + (e : EReal) := by
  intro Ω _ μ m d p hp F g a hF hg hl ha hLip v u B e
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let q := ENNReal.ofReal (p / (p - 1))
  let : ENNReal.HolderConjugate q (ENNReal.ofReal p) :=
    ((Real.holderConjugate_iff_eq_conjExponent hp).2 rfl).symm.ennrealOfReal
  let D := v - u
  let W := a • (⇑D)
  have hw : Integrable W μ := memLp_one_iff_integrable.mp (ha.smul (Lp.memLp D))
  have he : (∫ x, ‖W x‖ ∂μ) ≤ e := by
    rw [integral_norm_eq_lintegral_enorm hw.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm hw.aestronglyMeasurable]
    have h : eLpNorm W 1 μ ≤ eLpNorm a q μ * eLpNorm D (ENNReal.ofReal p) μ :=
      eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable (Lp.memLp D).aestronglyMeasurable
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ha.ne (Lp.memLp D).ne) h
    rw [ENNReal.toReal_mul] at h'
    exact h'
  let f := fun (z : StateLp μ p m) x => F x (z x) (B x)
  have hm (z : StateLp μ p m) : AEMeasurable (f z) μ :=
    (fieldEnergy_wellDefined hF hg hl z B).1
  have hb (z : StateLp μ p m) : ∀ᵐ x ∂μ, -g x ≤ f z x :=
    hl.mono fun x hx => hx _ _
  have h : ∀ᵐ x ∂μ, |f v x - f u x| ≤ ‖W x‖ := by
    filter_upwards [hLip, Lp.coeFn_sub v u] with x hx hd
    change _ ≤ ‖a x • (v - u) x‖
    rw [norm_smul, hd, Pi.sub_apply]
    exact (hx (v x) (u x) (B x)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  constructor
  · apply integral_shift_bound (hm v) (hm u) hg (hb v) (hb u) hw.norm he
    filter_upwards [h] with x hx
    exact sub_le_iff_le_add'.mp (abs_le.mp hx).2
  · apply integral_shift_bound (hm u) (hm v) hg (hb u) (hb v) hw.norm he
    filter_upwards [h] with x hx
    rw [abs_sub_comm] at hx
    exact sub_le_iff_le_add'.mp (abs_le.mp hx).2

theorem fieldEnergy_liminf :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p : ℝ} (_hp : 1 < p)
    {F : Integrand Ω m d} {g a : Ω → ℝ},
    IsCaratheodory μ F → Integrable g μ →
    (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    (∀ᵐ x ∂μ, ∀ s, ConvexOn ℝ Set.univ (F x s)) →
    MemLp a (ENNReal.ofReal (p / (p - 1))) μ →
    (∀ᵐ x ∂μ, ∀ s t A, |F x s A - F x t A| ≤ a x * ‖s - t‖) →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr _hp.le⟩
    ∀ (v : ℕ → StateLp μ p m) (u : StateLp μ p m)
      (B : ℕ → GradientLp μ p m d) (A : GradientLp μ p m d),
    Tendsto v atTop (𝓝 u) →
    Tendsto B atTop (@nhds _ (weakTopology (GradientLp μ p m d)) A) →
    fieldEnergy μ F u A ≤ liminf (fun n => fieldEnergy μ F (v n) (B n)) atTop := by
  intro Ω _ μ _ m d p hp F g a hF hg hl hc ha hLip v u B A hv hB
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let C := (eLpNorm a (ENNReal.ofReal (p / (p - 1))) μ).toReal
  have ht : Tendsto (fun n => C * ‖v n - u‖) atTop (𝓝 0) := by
    simpa using (hv.sub (tendsto_const_nhds (x := u))).norm.const_mul C
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
  obtain ⟨s, hrs, hs⟩ := EReal.exists_between_coe_real hr'
  have hweak := (frozenEnergy hp hF hg hl hc u).2.2
  have hlow := hB.eventually (hweak A _ hs)
  refine hr.not_ge (le_liminf_of_le (h := ?_))
  filter_upwards [hlow, ht.eventually (gt_mem_nhds
    (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrs)))] with n hn he
  have hcomp := (fieldEnergy_comparison hp hF hg hl ha hLip (v n) u (B n)).2
  by_contra! hn'
  have hlt := EReal.add_lt_add_right_coe hn' (C * ‖v n - u‖)
  rw [← EReal.coe_add] at hlt
  exact (hn.trans_le hcomp).not_ge
    (hlt.trans (EReal.coe_lt_coe_iff.mpr (lt_sub_iff_add_lt'.mp he))).le

end FourVolumeAnalysis.AN17
