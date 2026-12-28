import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Frozen
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Fields
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WeakConvex
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.StrictConvexUniqueness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter VariationalNotes.Sobolev VariationalNotes.Existence.Specs
open scoped ENNReal Topology
namespace FourVolumeAnalysis.AN17
open private lsc_of_real_sublevels from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WeakConvex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}

private lemma real_bound {f : Ω → ℝ} {r : ℝ} (hm : AEMeasurable f μ)
    (hg : Integrable g μ) (hl : ∀ᵐ x ∂μ, -g x ≤ f x)
    (hr : extendedIntegral μ f ≤ (r : EReal)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ r := by
  have hi := integrable_of_extendedIntegral_finite hm
    (negativePartIntegrable_of_lower_bound hm hg hl) (hr.trans_lt (EReal.coe_lt_top r)).ne
  rw [extendedIntegral_eq_integral hi] at hr
  exact ⟨hi, EReal.coe_le_coe_iff.mp hr⟩

/-- Fatou for a fixed real sublevel. The shifted limit is integrable as a consequence
    of the uniform integral bound, even without upper growth. -/
private lemma fatou_sublevel {f : Ω → ℝ} {v : ℕ → Ω → ℝ} {r : ℝ}
    (hg : Integrable g μ) (hm : AEMeasurable f μ) (hl : ∀ᵐ x ∂μ, -g x ≤ f x)
    (hv : ∀ n, AEMeasurable (v n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, -g x ≤ v n x)
    (hr : ∀ n, extendedIntegral μ (v n) ≤ (r : EReal))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    extendedIntegral μ f ≤ (r : EReal) := by
  have hi n := real_bound (hv n) hg (hb n) (hr n)
  have hn (n : ℕ) : 0 ≤ᵐ[μ] v n + g :=
    (hb n).mono fun x hx => neg_le_iff_add_nonneg.mp hx
  have h0 : 0 ≤ r + ∫ x, g x ∂μ := by
    have h := integral_nonneg_of_ae (hn 0)
    rw [integral_add' (hi 0).1 hg] at h
    exact h.trans (add_le_add_left (hi 0).2 _)
  let w := fun n x => ENNReal.ofReal (v n x + g x)
  have hw (n : ℕ) : AEMeasurable (w n) μ :=
    ((hv n).add hg.aemeasurable).ennreal_ofReal
  have hlim : (∫⁻ x, ENNReal.ofReal (f x + g x) ∂μ) ≤
      ENNReal.ofReal (r + ∫ x, g x ∂μ) := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hw).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ht] with x hx
      exact (ENNReal.tendsto_ofReal (hx.add (tendsto_const_nhds (x := g x)))).liminf_eq.ge
    · refine liminf_le_of_le (h := ?_)
      intro b h
      obtain ⟨n, hbn⟩ := h.exists
      refine hbn.trans ?_
      change (∫⁻ x, ENNReal.ofReal ((v n + g) x) ∂μ) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal ((hi n).1.add hg) (hn n),
        integral_add' (hi n).1 hg]
      exact ENNReal.ofReal_le_ofReal (add_le_add_left (hi n).2 _)
  have hn' : 0 ≤ᵐ[μ] f + g := hl.mono fun x hx => neg_le_iff_add_nonneg.mp hx
  have hs := (lintegral_ofReal_ne_top_iff_integrable
    (hm.add hg.aemeasurable).aestronglyMeasurable hn').mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim)
  have hf : Integrable f μ := by simpa using hs.sub hg
  rw [extendedIntegral_eq_integral hf, EReal.coe_le_coe_iff]
  change (∫⁻ x, ENNReal.ofReal ((f + g) x) ∂μ) ≤ _ at hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hs hn', integral_add' hf hg,
    ENNReal.ofReal_le_ofReal_iff h0] at hlim
  exact le_of_add_le_add_right hlim

theorem frozenEnergy :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p : ℝ} (_hp : 1 < p)
    {F : Integrand Ω m d} {g : Ω → ℝ},
    IsCaratheodory μ F → Integrable g μ →
    (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    (∀ᵐ x ∂μ, ∀ s, ConvexOn ℝ Set.univ (F x s)) →
    ∀ u : StateLp μ p m,
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr _hp.le⟩
    let J := fieldEnergy (d := d) μ F u
    Convex ℝ {z : GradientLp μ p m d × ℝ | J z.1 ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous J ∧
      @LowerSemicontinuous _ EReal (weakTopology (GradientLp μ p m d)) _ J := by
  intro Ω _ μ _ m d p hp F g hF hg hl hc u J
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let f := fun (A : GradientLp μ p m d) x => F x (u x) (A x)
  have hm (A : GradientLp μ p m d) : AEMeasurable (f A) μ :=
    (fieldEnergy_wellDefined hF hg hl u A).1
  have hb (A : GradientLp μ p m d) : ∀ᵐ x ∂μ, -g x ≤ f A x :=
    hl.mono fun x hx => hx _ _
  have hepi : Convex ℝ {z : GradientLp μ p m d × ℝ | J z.1 ≤ (z.2 : EReal)} := by
    rintro ⟨A,r⟩ hA ⟨B,s⟩ hB a b ha hb' hab
    obtain ⟨hi, hr⟩ := real_bound (r := r) (hm A) hg (hb A) hA
    obtain ⟨hj, hs⟩ := real_bound (r := s) (hm B) hg (hb B) hB
    let C := a • A + b • B
    have hupper : ∀ᵐ x ∂μ, f C x ≤ a * f A x + b * f B x := by
      filter_upwards [hc, Lp.coeFn_add (a • A) (b • B),
        Lp.coeFn_smul a A, Lp.coeFn_smul b B] with x hx hadd h1 h2
      simp only [f, C, hadd, Pi.add_apply, h1, h2, Pi.smul_apply]
      exact (hx (u x)).2 (Set.mem_univ _) (Set.mem_univ _) ha hb' hab
    have hu : Integrable (fun x => a * f A x + b * f B x) μ :=
      (hi.const_mul a).add (hj.const_mul b)
    have hC := integrable_of_le_of_le (hm C).aestronglyMeasurable (hb C) hupper hg.neg hu
    change extendedIntegral μ (f C) ≤ ((a*r + b*s : ℝ) : EReal)
    rw [extendedIntegral_eq_integral hC, EReal.coe_le_coe_iff]
    refine (integral_mono_ae hC hu hupper).trans ?_
    rw [integral_add (hi.const_mul a) (hj.const_mul b), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hr ha) (mul_le_mul_of_nonneg_left hs hb')
  have hnorm : LowerSemicontinuous J := by
    apply lsc_of_real_sublevels
    intro r
    apply IsSeqClosed.isClosed
    intro v A hv ht
    obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    refine fatou_sublevel (r := r) (v := fun n => f (v (k n))) hg (hm A) (hb A)
      (fun _ => hm _) (fun _ => hb _) (fun n => hv (k n)) ?_
    filter_upwards [hk, hF.2] with x hx hcont
    exact hcont.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := u x)).prodMk_nhds hx)
  exact ⟨hepi, hnorm, weakLowerSemicontinuous_of_convex J hepi hnorm⟩

end FourVolumeAnalysis.AN17
