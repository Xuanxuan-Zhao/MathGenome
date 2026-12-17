import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LinearMarks
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Kernel.MeasurableIntegral

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ContDiff

namespace ComplexShiftLimits

noncomputable section

abbrev angleLawAt := LinearMarksSpec.angleLawAt
abbrev IsConstantPairMark := LinearMarksSpec.IsConstantPairMark

private def realAngleKernel (κ : Kernel PartSize Angle) : Kernel ℝ Angle where
  toFun := angleLawAt κ
  measurable' := κ.measurable.dite measurable_const measurableSet_Ioc

private instance (κ : Kernel PartSize Angle) [IsMarkovKernel κ] (x : ℝ) :
    IsProbabilityMeasure (angleLawAt κ x) := by
  unfold angleLawAt LinearMarksSpec.angleLawAt
  split_ifs <;> infer_instance

private instance (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    IsMarkovKernel (realAngleKernel κ) := ⟨fun _ => inferInstanceAs
      (IsProbabilityMeasure (angleLawAt κ _))⟩

private def anglePhase (θ : Angle) : ℂ := (Circle.exp (θ : ℝ) : ℂ)

private theorem measurable_anglePhase : Measurable anglePhase := by
  unfold anglePhase
  simp only [Circle.coe_exp]
  fun_prop

private theorem norm_anglePhase (θ : Angle) : ‖anglePhase θ‖ = 1 :=
  Circle.norm_coe _

private def phaseMean (κ : Kernel PartSize Angle) (x : ℝ) : ℂ :=
  ∫ θ, anglePhase θ ∂angleLawAt κ x

private theorem measurable_phaseMean (κ : Kernel PartSize Angle) : Measurable (phaseMean κ) :=
  (measurable_anglePhase.stronglyMeasurable.integral_kernel
    (κ := realAngleKernel κ)).measurable

private theorem norm_phaseMean_le (κ : Kernel PartSize Angle) [IsMarkovKernel κ] (x : ℝ) :
    ‖phaseMean κ x‖ ≤ 1 := by
  simpa only [phaseMean, norm_anglePhase, integral_const, probReal_univ, one_smul]
    using (norm_integral_le_integral_norm (μ := angleLawAt κ x) anglePhase)

private theorem ae_phase_eq_mean_of_ae_phase_eq_const (κ : Kernel PartSize Angle)
    [IsMarkovKernel κ] (x : ℝ) {c : ℂ}
    (h : ∀ᵐ θ ∂angleLawAt κ x, anglePhase θ = c) :
    (∀ᵐ θ ∂angleLawAt κ x, anglePhase θ = phaseMean κ x) ∧ phaseMean κ x = c := by
  have heq : phaseMean κ x = c := by
    rw [phaseMean, integral_congr_ae (g := fun _ => c) h]
    simp
  exact ⟨heq ▸ h, heq⟩

private theorem ae_phase_eq_mean_of_pair (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (x y : ℝ) (c : Circle)
    (h : ∀ᵐ (θ : Angle) ∂angleLawAt κ x, ∀ᵐ (ψ : Angle) ∂angleLawAt κ y,
      Circle.exp (θ : ℝ) * Circle.exp (ψ : ℝ) = c) :
    (∀ᵐ θ ∂angleLawAt κ x, anglePhase θ = phaseMean κ x) ∧
    (∀ᵐ ψ ∂angleLawAt κ y, anglePhase ψ = phaseMean κ y) ∧
    phaseMean κ x * phaseMean κ y = (c : ℂ) := by
  have hc : ∀ᵐ θ ∂angleLawAt κ x, ∀ᵐ ψ ∂angleLawAt κ y,
      anglePhase θ * anglePhase ψ = (c : ℂ) :=
    h.mono fun θ hθ => hθ.mono fun ψ hψ =>
      congrArg ((↑) : Circle → ℂ) hψ
  obtain ⟨θ₀, hθ₀⟩ := hc.exists
  have hn (θ : Angle) : anglePhase θ ≠ 0 := by
    intro he
    simpa [he] using norm_anglePhase θ
  have hy := ae_phase_eq_mean_of_ae_phase_eq_const κ y
    (hθ₀.mono fun ψ hψ => (eq_div_iff (hn θ₀)).2 (by rw [mul_comm]; exact hψ))
  obtain ⟨ψ₀, hψ₀, hb⟩ := (hθ₀.and hy.1).exists
  have hx := ae_phase_eq_mean_of_ae_phase_eq_const κ x
    (hc.mono fun θ hθ => by
      obtain ⟨ψ, hψ, hμ⟩ := (hθ.and hy.1).exists
      exact (eq_div_iff (hn ψ₀)).2 (by rw [hb, ← hμ]; exact hψ))
  refine ⟨hx.1, hy.1, ?_⟩
  rw [hx.2, ← hb, div_mul_cancel₀ _ (hn ψ₀)]

private def phaseConcentrated (κ : Kernel PartSize Angle) (x : ℝ) : Prop :=
  ∀ᵐ θ ∂angleLawAt κ x, anglePhase θ = phaseMean κ x

private theorem measurableSet_phaseConcentrated (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    MeasurableSet {x | phaseConcentrated κ x} := by
  let S : Set (ℝ × Angle) := {p | anglePhase p.2 ≠ phaseMean κ p.1}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (measurable_anglePhase.comp measurable_snd)
      ((measurable_phaseMean κ).comp measurable_fst)).compl
  change MeasurableSet {x | (∀ᵐ θ ∂angleLawAt κ x, anglePhase θ = phaseMean κ x)}
  simp only [ae_iff]
  exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := realAngleKernel κ) hS) measurable_const

private theorem paired_means (a : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 a)), IsConstantPairMark κ s) :
    ∃ c : ℝ → ℂ, Measurable c ∧
      (∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
        0 < x → 0 < y → x + y < a → phaseMean κ x * phaseMean κ y = c (x + y)) ∧
      (∀ᵐ x ∂(volume.restrict (Ioo 0 a)), phaseConcentrated κ x) := by
  let m := phaseMean κ
  have hm : Measurable m := measurable_phaseMean κ
  let c : ℝ → ℂ := fun s => (s : ℂ)⁻¹ *
    ∫ x in Ioo 0 s, m x * m (s - x)
  have hc : Measurable c := by
    refine Complex.measurable_ofReal.inv.mul ?_
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ =>
        ({z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1}).indicator
          (fun z => m z.2 * m (z.1 - z.2)) p) :=
      ((hm.comp measurable_snd).mul (hm.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    have hint := hsm.integral_prod_right' (ν := (volume : Measure ℝ))
    convert hint.measurable using 1
    funext s
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  have hsx : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      s ∈ Ioo 0 a → x ∈ Ioo 0 s → m x * m (s - x) = c s ∧ phaseConcentrated κ x := by
    filter_upwards [ae_imp_of_ae_restrict h] with s hs
    by_cases hsa : s ∈ Ioo 0 a
    · obtain ⟨z, hz⟩ := hs hsa
      have hp : ∀ᵐ x ∂(volume.restrict (Ioo 0 s)),
          m x * m (s - x) = (z : ℂ) ∧ phaseConcentrated κ x :=
        hz.mono fun x hx =>
          let hh := ae_phase_eq_mean_of_pair κ x (s - x) z hx
          ⟨hh.2.2, hh.1⟩
      have hcz : c s = (z : ℂ) := by
        change (s : ℂ)⁻¹ * (∫ x in Ioo 0 s, m x * m (s - x)) = _
        rw [integral_congr_ae (g := fun _ => (z : ℂ)) (hp.mono fun x hx => hx.1)]
        simp [hsa.1.le, Complex.ofReal_ne_zero.mpr hsa.1.ne']
      filter_upwards [ae_imp_of_ae_restrict hp] with x hx _ hxs
      simpa only [hcz] using hx hxs
    · exact ae_of_all _ (fun _ hsa' => (hsa hsa').elim)
  have hmeas : MeasurableSet {p : ℝ × ℝ |
      p.1 ∈ Ioo 0 a → p.2 ∈ Ioo 0 p.1 →
        m p.2 * m (p.1 - p.2) = c p.1 ∧ phaseConcentrated κ p.2} := by
    apply MeasurableSet.imp (measurable_fst measurableSet_Ioo)
    apply MeasurableSet.imp ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
    exact (measurableSet_eq_fun
      ((hm.comp measurable_snd).mul (hm.comp (measurable_fst.sub measurable_snd)))
      (hc.comp measurable_fst)).inter
      (measurable_snd (measurableSet_phaseConcentrated κ))
  have hprod := (Measure.ae_prod_iff_ae_ae hmeas).mpr hsx
  have htrans := (measurePreserving_add_prod
    (volume : Measure ℝ) (volume : Measure ℝ)).quasiMeasurePreserving.ae hprod
  -- Swap the input so that the transformed coordinates are (x + y, x).
  have htrans := Measure.measurePreserving_swap.quasiMeasurePreserving.ae htrans
  have hxy : ∀ᵐ p ∂((volume : Measure ℝ).prod volume),
      0 < p.1 → 0 < p.2 → p.1 + p.2 < a →
        m p.1 * m p.2 = c (p.1 + p.2) ∧ phaseConcentrated κ p.1 := by
    filter_upwards [htrans] with ⟨x, y⟩ hp hx hy hxy
    change y + x ∈ Ioo 0 a → x ∈ Ioo 0 (y + x) →
      m x * m (y + x - x) = c (y + x) ∧ phaseConcentrated κ x at hp
    simpa [add_comm y x] using hp ⟨by linarith, by linarith⟩ ⟨hx, by linarith⟩
  have hmx : MeasurableSet {p : ℝ × ℝ |
      0 < p.1 → 0 < p.2 → p.1 + p.2 < a →
        m p.1 * m p.2 = c (p.1 + p.2) ∧ phaseConcentrated κ p.1} := by
    refine (measurableSet_lt measurable_const measurable_fst).imp
      ((measurableSet_lt measurable_const measurable_snd).imp
        ((measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).imp ?_))
    exact (measurableSet_eq_fun ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
      (hc.comp (measurable_fst.add measurable_snd))).inter
      (measurable_fst (measurableSet_phaseConcentrated κ))
  have hfib := (Measure.ae_prod_iff_ae_ae hmx).mp hxy
  refine ⟨c, hc, hfib.mono fun x hx => hx.mono fun y hy h₁ h₂ h₃ => (hy h₁ h₂ h₃).1, ?_⟩
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hfib] with x hx hxa
  have hh : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioo 0 (a - x))),
      phaseConcentrated κ x := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact hx.mono fun y hy hya => (hy hxa.1 hya.1 (by linarith [hya.2])).2
  have : NeZero ((volume : Measure ℝ).restrict (Ioo 0 (a - x))) :=
    ⟨by intro he; have hh := congrArg (fun ν : Measure ℝ => ν univ) he
        simp [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hh
        linarith [hxa.2]⟩
  exact hh.exists.elim (fun _ hp => hp)

private theorem volume_Ioo_neZero {a b : ℝ} (h : a < b) :
    NeZero ((volume : Measure ℝ).restrict (Ioo a b)) := by
  refine ⟨fun he => ?_⟩
  have hh := congrArg (fun ν : Measure ℝ => ν univ) he
  simp [Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le.mpr (sub_pos.mpr h)] at hh

private theorem locallyIntegrable_of_bound {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) : LocallyIntegrable f volume :=
  (locallyIntegrable_const (μ := (volume : Measure ℝ)) (c := (1 : ℝ))).mono
    hf.aestronglyMeasurable (ae_of_all _ (fun x => by simpa using hb x))

/-- A compactly supported smooth test on a short interval gives a smooth
representative of a measurable solution of the local Pexider equation. -/
private theorem smooth_representative {a r : ℝ} (hr : 0 < r) (hra : r < a)
    {m c : ℝ → ℂ} (hm : Measurable m) (hc : Measurable c)
    (hmb : ∀ x, ‖m x‖ ≤ 1)
    (hu : ∀ᵐ x ∂(volume.restrict (Ioo 0 a)), ‖m x‖ = 1)
    (heq : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      0 < x → 0 < y → x + y < a → m x * m y = c (x + y)) :
    ∃ f : ℝ → ℂ, ContDiff ℝ (∞ : WithTop ℕ∞) f ∧
      f =ᵐ[volume.restrict (Ioo 0 r)] m := by
  let d := a - r
  have hd : 0 < d := sub_pos.mpr hra
  have hda : d ≤ a := by dsimp [d]; linarith
  have hn : ∃ g : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioo 0 d ∧ (∫ y, g y • m y) ≠ 0 := by
    by_contra! hn
    have haz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((locallyIntegrable_of_bound hm hmb).locallyIntegrableOn (Ioo 0 d)) hn
    have hnu := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right hda) hu
    have hcontr : ∀ᵐ x ∂(volume.restrict (Ioo 0 d)), False := by
      filter_upwards [hnu, (ae_restrict_iff' measurableSet_Ioo).mpr haz] with x hu hz
      simp [hz] at hu
    have := volume_Ioo_neZero hd
    exact hcontr.exists.elim (fun _ he => he)
  obtain ⟨g, hgd, hgc, hgs, hg⟩ := hn
  let c₁ : ℝ → ℂ := fun t => if ‖c t‖ ≤ 1 then c t else 0
  have hc₁ : Measurable c₁ := hc.ite (measurableSet_le hc.norm measurable_const) measurable_const
  have hcb x : ‖c₁ x‖ ≤ 1 := by
    dsimp [c₁]
    split_ifs <;> simp_all
  let gn : ℝ → ℝ := fun x => g (-x)
  let f : ℝ → ℂ := fun x => (∫ y, gn (x - y) • c₁ y) / (∫ y, g y • m y)
  have hgn : HasCompactSupport gn := hgc.comp_homeomorph (Homeomorph.neg ℝ)
  have hfd : ContDiff ℝ (∞ : WithTop ℕ∞) f := by
    have hs := hgn.contDiff_convolution_left (μ := (volume : Measure ℝ))
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
      (hgd.comp contDiff_neg) (locallyIntegrable_of_bound hc₁ hcb)
    have hs' : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ∫ y, gn (x - y) • c₁ y) := by
      rw [← convolution_flip] at hs
      exact hs
    change ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun x => (∫ y, gn (x - y) • c₁ y) * (∫ y, g y • m y)⁻¹)
    fun_prop
  refine ⟨f, hfd, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [heq] with x hx hxr
  have hint : (∫ y, gn (x - y) • c₁ y) = ∫ y, g y • c₁ (x + y) := by
    have hh := (measurePreserving_add_left (volume : Measure ℝ) x).integral_comp
      (MeasurableEquiv.addLeft x).measurableEmbedding (fun y => gn (x - y) • c₁ y)
    simpa [gn, show ∀ y : ℝ, -(x - (x + y)) = y by intro y; ring] using hh.symm
  have hprod : (∫ y, g y • c₁ (x + y)) = m x * (∫ y, g y • m y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    by_cases hgy : g y = 0
    · simp [hgy]
    have hyd : y ∈ Ioo 0 d := hgs (subset_tsupport _ hgy)
    have hxy : x + y < a := by linarith [hxr.2, hyd.2]
    have hh := hy hxr.1 hyd.1 hxy
    have hcn : ‖c (x + y)‖ ≤ 1 := by
      rw [← hh, norm_mul]
      calc
        _ ≤ 1 * 1 := mul_le_mul (hmb x) (hmb y) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [show c₁ (x + y) = c (x + y) from ite_eq_left hcn, ← hh, mul_smul_comm]
  exact (div_eq_iff hg).mpr (hint.trans hprod)

private theorem smooth_pair_identity {a r : ℝ} (hra : r ≤ a) {m c f : ℝ → ℂ}
    (hc : Measurable c) (hf : Continuous f)
    (hfm : f =ᵐ[volume.restrict (Ioo 0 r)] m)
    (heq : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      0 < x → 0 < y → x + y < a → m x * m y = c (x + y)) :
    ∀ x y : ℝ, 0 < x → 0 < y → x + y < r →
      f x * f y = f ((x + y) / 2) ^ 2 := by
  let L (p : ℝ × ℝ) := f p.1 * f p.2
  let R (p : ℝ × ℝ) := f ((p.1 + p.2) / 2) ^ 2
  have hL : Continuous L := by unfold L; fun_prop
  have hR : Continuous R := by unfold R; fun_prop
  have h1meas : MeasurableSet {p : ℝ × ℝ |
      0 < p.1 → 0 < p.2 → p.1 + p.2 < r → L p = c (p.1 + p.2)} :=
    (measurableSet_lt measurable_const measurable_fst).imp
      ((measurableSet_lt measurable_const measurable_snd).imp
        ((measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).imp
          (measurableSet_eq_fun hL.measurable (hc.comp (measurable_fst.add measurable_snd)))))
  have hxy : ∀ᵐ p ∂((volume : Measure ℝ).prod volume),
      0 < p.1 → 0 < p.2 → p.1 + p.2 < r → L p = c (p.1 + p.2) := by
    refine (Measure.ae_prod_iff_ae_ae h1meas).mpr ?_
    filter_upwards [heq, ae_imp_of_ae_restrict hfm] with x hx hfx
    filter_upwards [hx, ae_imp_of_ae_restrict hfm] with y hy hfy hxp hyp hlt
    exact (congrArg₂ (· * ·) (hfx ⟨hxp, by linarith⟩) (hfy ⟨hyp, by linarith⟩)).trans
      (hy hxp hyp (hlt.trans_le hra))
  have hsv := (measurePreserving_prod_sub_swap (volume : Measure ℝ)
    (volume : Measure ℝ)).quasiMeasurePreserving.ae hxy
  have h2meas : MeasurableSet {p : ℝ × ℝ |
      p.2 ∈ Ioo 0 p.1 → p.1 < r → f p.2 * f (p.1 - p.2) = c p.1} :=
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)).imp
        ((measurableSet_lt measurable_fst measurable_const).imp
          (measurableSet_eq_fun ((hf.measurable.comp measurable_snd).mul
            (hf.measurable.comp (measurable_fst.sub measurable_snd)))
            (hc.comp measurable_fst)))
  have hsv' : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Ioo 0 s → s < r → f x * f (s - x) = c s := by
    refine (Measure.ae_prod_iff_ae_ae h2meas).mp ?_
    filter_upwards [hsv] with ⟨s, x⟩ hh hx hs
    simpa [L] using hh hx.1 (sub_pos.mpr hx.2) (by simpa using hs)
  have hs : ∀ᵐ s ∂(volume : Measure ℝ), 0 < s → s < r →
      ∀ x ∈ Ioo 0 s, f x * f (s - x) = f (s / 2) ^ 2 := by
    filter_upwards [hsv'] with s hs hsp hsr
    have hh : EqOn (fun x => f x * f (s - x)) (fun _ => c s) (Ioo 0 s) :=
      Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr
        (hs.mono fun x hx hxs => hx hxs hsr)) isOpen_Ioo (by fun_prop) continuousOn_const
    have hmid := hh (show s / 2 ∈ Ioo 0 s from ⟨by linarith, by linarith⟩)
    have hm : s - s / 2 = s / 2 := by ring
    change f (s / 2) * f (s - s / 2) = c s at hmid
    rw [hm, ← sq] at hmid
    exact fun x hx => (hh hx).trans hmid.symm
  have hprod : ∀ᵐ p ∂((volume : Measure ℝ).prod volume),
      0 < p.1 → p.1 < r → p.2 ∈ Ioo 0 p.1 → f p.2 * f (p.1 - p.2) = f (p.1 / 2) ^ 2 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr (hs.mono fun s h => ae_of_all _ fun x hp hr hx =>
      h hp hr x hx)
    refine (measurableSet_lt measurable_const measurable_fst).imp
      ((measurableSet_lt measurable_fst measurable_const).imp
        (((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)).imp ?_))
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have htrans := ((measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)).comp
    Measure.measurePreserving_swap).quasiMeasurePreserving.ae hprod
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < r}
  have hS : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have he : L =ᵐ[((volume : Measure ℝ).prod volume).restrict S] R := by
    refine (ae_restrict_iff' hS.measurableSet).mpr ?_
    filter_upwards [htrans] with ⟨x, y⟩ hp hxy
    change 0 < y + x → y + x < r → x ∈ Ioo 0 (y + x) →
      f x * f (y + x - x) = f ((y + x) / 2) ^ 2 at hp
    simpa [L, R, add_comm y x] using
      hp (by linarith [hxy.1, hxy.2.1]) (by linarith [hxy.2.2])
        ⟨hxy.1, by linarith [hxy.2.1]⟩
  exact fun x y hx hy hxy =>
    Measure.eqOn_open_of_ae_eq he hS hL.continuousOn hR.continuousOn (show (x, y) ∈ S from ⟨hx, hy, hxy⟩)

private theorem hasDerivAt_complex_rate (w : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)))
      (Complex.exp (w * (x : ℂ)) * w) x := by
  simpa using (((hasDerivAt_id x).ofReal_comp).const_mul w).cexp

private theorem smooth_character {r : ℝ} (hr : 0 < r) {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hn : ∀ x ∈ Ioo 0 r, ‖f x‖ = 1)
    (hp : ∀ x y : ℝ, 0 < x → 0 < y → x + y < r →
      f x * f y = f ((x + y) / 2) ^ 2) :
    ∃ b : ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ x ∈ Ioo 0 r, f x = z * (Circle.exp (b * x) : ℂ) := by
  have hnz x (hx : x ∈ Ioo 0 r) : f x ≠ 0 := by
    intro he
    simpa [he] using hn x hx
  have hratio x y (hx : 0 < x) (hy : 0 < y) (hxy : x + y < r) :
      deriv f x / f x = deriv f y / f y := by
    have hder : HasDerivAt (fun t => f (x + t) * f (y - t))
        (deriv f x * f y + f x * (-deriv f y)) 0 := by
      have hdx : HasDerivAt (fun t => f (x + t)) (deriv f x) 0 := by
        simpa only [Function.comp_def, id, one_smul, neg_smul] using (HasDerivAt.scomp (x := (0 : ℝ))
          (show HasDerivAt f (deriv f x) (x + id 0) by simpa using (hf x).hasDerivAt)
          ((hasDerivAt_id (0 : ℝ)).const_add x))
      have hdy : HasDerivAt (fun t => f (y - t)) (-deriv f y) 0 := by
        simpa only [Function.comp_def, id, one_smul, neg_smul] using (HasDerivAt.scomp (x := (0 : ℝ))
          (show HasDerivAt f (deriv f y) (y - id 0) by simpa using (hf y).hasDerivAt)
          ((hasDerivAt_id (0 : ℝ)).const_sub y))
      simpa only [Pi.mul_def, add_zero, sub_zero, id, mul_comm (f x)] using hdx.mul hdy
    have hev : (fun t => f (x + t) * f (y - t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => f ((x + y) / 2) ^ 2) := by
      have hx' : ∀ᶠ t : ℝ in 𝓝 0, 0 < x + t :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa)
      have hy' : ∀ᶠ t : ℝ in 𝓝 0, 0 < y - t :=
        (isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds (by simpa)
      filter_upwards [hx', hy'] with t ht hu
      rw [hp _ _ ht hu (by linarith), show x + t + (y - t) = x + y by ring]
    have hz := hder.congr_of_eventuallyEq hev.symm
    have hzero := hz.unique (hasDerivAt_const (0 : ℝ) (f ((x + y) / 2) ^ 2))
    exact (div_eq_div_iff (hnz x ⟨hx, by linarith⟩) (hnz y ⟨hy, by linarith⟩)).mpr (by
      rw [mul_neg, ← sub_eq_add_neg] at hzero
      rw [mul_comm (deriv f y)]
      exact sub_eq_zero.mp hzero)
  let t := r / 2
  let w := deriv f t / f t
  have hw x (hx : x ∈ Ioo 0 r) : deriv f x = w * f x := by
    let y := min (r - x) (r - t) / 2
    have ht : 0 < t := half_pos hr
    have hy : 0 < y := half_pos (lt_min (sub_pos.mpr hx.2) (by dsimp [t]; linarith))
    have hyl := min_le_left (r - x) (r - t)
    have hyr := min_le_right (r - x) (r - t)
    have h := (hratio x y hx.1 hy (by dsimp [y] at hy ⊢; linarith)).trans
      (hratio t y ht hy (by dsimp [y] at hy ⊢; linarith)).symm
    exact (div_eq_iff (hnz x hx)).mp h
  let F := fun x : ℝ => f x * Complex.exp (-w * (x : ℂ))
  have hF x (hx : x ∈ Ioo 0 r) : HasDerivAt F 0 x := by
    have hd := ((hf x).hasDerivAt).mul (hasDerivAt_complex_rate (-w) x)
    have hzero : deriv f x * Complex.exp (-w * (x : ℂ)) +
        f x * (Complex.exp (-w * (x : ℂ)) * -w) = 0 := by rw [hw x hx]; ring
    exact hzero ▸ hd
  obtain ⟨z, hz⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) r).isPreconnected
    (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hF x hx).deriv)
  have hform x (hx : x ∈ Ioo 0 r) : f x = z * Complex.exp (w * (x : ℂ)) := by
    have h := congrArg (· * Complex.exp (w * (x : ℂ))) (hz x hx)
    simpa [F, mul_assoc, ← Complex.exp_add, neg_mul] using h
  have hnform x (hx : x ∈ Ioo 0 r) : ‖z‖ * Real.exp (w.re * x) = 1 := by
    simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using (congrArg norm (hform x hx)).symm.trans (hn x hx)
  have hrew : w.re = 0 := by
    have h₁ := hnform (r / 2) ⟨by linarith, by linarith⟩
    have h₂ := hnform (r / 3) ⟨by linarith, by linarith⟩
    have hz' : ‖z‖ ≠ 0 := by intro hz'; simp [hz'] at h₁
    have := Real.exp_injective (mul_left_cancel₀ hz' (h₁.trans h₂.symm))
    nlinarith
  have hzw : w = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hrew]
  refine ⟨w.im, z, ?_, fun x hx => ?_⟩
  · simpa [hrew] using hnform (r / 2) ⟨by linarith, by linarith⟩
  · rw [hform x hx, Circle.coe_exp]
    conv_lhs => rw [hzw]
    push_cast
    ring_nf

private theorem sizeIntensity_band {δ d : ℝ} (hδ : 0 < δ) (hδd : δ < d) (hd : d ≤ 1) :
    sizeIntensity ((Subtype.val : PartSize → ℝ) ⁻¹' Ioc δ d) =
      ENNReal.ofReal (Real.log (d / δ)) := by
  have hset : MeasurableSet ((Subtype.val : PartSize → ℝ) ⁻¹' Ioc δ d) :=
    measurable_subtype_coe measurableSet_Ioc
  unfold sizeIntensity NoiseDataSpec.sizeIntensity
  rw [withDensity_apply _ hset, setLIntegral_subtype measurableSet_Ioc _
    (fun x : ℝ => ENNReal.ofReal x⁻¹)]
  have himage : (Subtype.val : PartSize → ℝ) '' (Subtype.val ⁻¹' Ioc δ d) = Ioc δ d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hδ.trans hx.1, hx.2.trans hd⟩, hx, rfl⟩
  rw [himage]
  have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) volume δ d := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.inv₀ (fun x hx => ?_)
    rw [uIcc_of_le hδd.le] at hx
    exact (hδ.trans_le hx.1).ne'
  have hpos : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioc δ d)), 0 ≤ x⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => inv_nonneg.mpr (hδ.trans hx.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.1) hpos,
    ← intervalIntegral.integral_of_le hδd.le, integral_inv_of_pos hδ (hδ.trans hδd)]

private theorem ae_sizeIntensity_of_ae_volume {p : ℝ → Prop}
    (hp : MeasurableSet {x | p x}) (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ (x : PartSize) ∂sizeIntensity, p (x : ℝ) := by
  let ν := (volume : Measure ℝ).comap ((↑) : PartSize → ℝ)
  apply (withDensity_absolutelyContinuous ν _)
  have hm : ν.map ((↑) : PartSize → ℝ) = volume.restrict (Ioc (0 : ℝ) 1) :=
    map_comap_subtype_coe measurableSet_Ioc volume
  refine (ae_map_iff (μ := ν) measurable_subtype_coe.aemeasurable hp).mp ?_
  rw [hm]
  exact ae_restrict_of_ae h

private theorem prefactor_eq_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (henergy : angleEnergy μ < ⊤) (hdis : IsNoiseDisintegration μ κ)
    (z : ℂ) (b : ℝ)
    (h : ∀ᵐ x ∂(volume.restrict (Ioo 0 r)),
      phaseConcentrated κ x ∧ phaseMean κ x = z * (Circle.exp (b * x) : ℂ)) :
    z = 1 := by
  by_contra hz
  let G := fun x : ℝ => z * (Circle.exp (b * x) : ℂ)
  have hG : Continuous G := by
    unfold G
    simp only [Circle.coe_exp]
    fun_prop
  let ε := ‖z - 1‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  have hnb : {x | ε < ‖G x - 1‖} ∈ 𝓝 (0 : ℝ) := by
    apply (isOpen_lt continuous_const (hG.sub continuous_const).norm).mem_nhds
    change ε < ‖G 0 - 1‖
    simpa [G, Circle.exp_zero, ε] using half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  obtain ⟨e, he, hes⟩ := Metric.mem_nhds_iff.mp hnb
  let d := min (e / 2) (r / 2)
  have hd : 0 < d := lt_min (half_pos he) (half_pos hr)
  have hdr : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hde : d < e := (min_le_left _ _).trans_lt (half_lt_self he)
  have hd1 : d ≤ 1 := hdr.le.trans hr1
  have hsep (x : ℝ) (hx : 0 < x) (hxd : x ≤ d) : ε < ‖G x - 1‖ := by
    apply hes
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    exact hxd.trans_lt hde
  have hprop : MeasurableSet {x | x ∈ Ioo 0 r →
      phaseConcentrated κ x ∧ phaseMean κ x = G x} :=
    measurableSet_Ioo.imp ((measurableSet_phaseConcentrated κ).inter
      (measurableSet_eq_fun (measurable_phaseMean κ) hG.measurable))
  have ha := ae_sizeIntensity_of_ae_volume hprop (ae_imp_of_ae_restrict h)
  let E := (angleEnergy μ).toReal
  let L := E / ε ^ 2 + 1
  let δ := d / Real.exp L
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hδ : 0 < δ := div_pos hd (Real.exp_pos _)
  have hδd : δ < d := by
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr
      (lt_mul_of_one_lt_right hd (Real.one_lt_exp_iff.mpr hL))
  let ν := sizeIntensity.restrict (sizeStrip δ)
  have hδ1 : δ < 1 := hδd.trans_le hd1
  have hstrip' : sizeStrip δ = ((↑) : PartSize → ℝ) ⁻¹' Ioc δ 1 := by
    ext x
    exact ⟨fun hx => ⟨hx, x.property.2⟩, fun hx => hx.1⟩
  have : IsFiniteMeasure ν := ⟨by
    rw [show ν univ = sizeIntensity (sizeStrip δ) by simp [ν], hstrip',
      sizeIntensity_band hδ hδ1 le_rfl]
    exact ENNReal.ofReal_lt_top⟩
  let B : Set PartSize := ((↑) : PartSize → ℝ) ⁻¹' Ioc δ d
  have hB : MeasurableSet B := measurable_subtype_coe measurableSet_Ioc
  have hBstrip : B ⊆ sizeStrip δ := fun _ hx => hx.1
  have hLower : ∀ᵐ x ∂ν, B.indicator (fun _ => ENNReal.ofReal (ε ^ 2)) x ≤
      ∫⁻ θ : Angle, ENNReal.ofReal ((θ : ℝ) ^ 2) ∂κ x := by
    filter_upwards [ae_restrict_of_ae ha] with x hx
    by_cases hxb : x ∈ B
    · rw [indicator_of_mem hxb, ← show (∫⁻ _ : Angle, ENNReal.ofReal (ε ^ 2) ∂κ x) =
          ENNReal.ofReal (ε ^ 2) by simp]
      have hx0 : 0 < (x : ℝ) := x.property.1
      have hxr : (x : ℝ) < r := hxb.2.trans_lt hdr
      obtain ⟨hdet, hmean⟩ := hx ⟨hx0, hxr⟩
      have hdet' : ∀ᵐ θ ∂κ x, anglePhase θ = G (x : ℝ) := by
        simpa [phaseConcentrated, angleLawAt, LinearMarksSpec.angleLawAt, x.property, hmean] using hdet
      apply lintegral_mono_ae
      filter_upwards [hdet'] with θ hθ
      have hbound : ‖anglePhase θ - 1‖ ≤ |(θ : ℝ)| := by
        simpa [anglePhase, Circle.coe_exp, mul_comm, Real.norm_eq_abs] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (θ : ℝ)))
      have heθ := (hsep _ hx0 hxb.2).le.trans (by simpa only [hθ] using hbound)
      exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg (θ : ℝ), sq_abs (θ : ℝ)])
    · simp [hxb]
  have hmeas : Measurable (fun p : MarkedPart => ENNReal.ofReal ((p.2 : ℝ) ^ 2)) :=
    ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  have hineq : ENNReal.ofReal (ε ^ 2) * sizeIntensity B ≤ angleEnergy μ := by
    calc
      _ = ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (ε ^ 2)) x ∂ν := by
        rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ,
          Measure.restrict_apply hB, inter_eq_left.mpr hBstrip]
      _ ≤ ∫⁻ x, ∫⁻ θ : Angle, ENNReal.ofReal ((θ : ℝ) ^ 2) ∂κ x ∂ν :=
        lintegral_mono_ae hLower
      _ = ∫⁻ p, ENNReal.ofReal ((p.2 : ℝ) ^ 2) ∂(μ.restrict (markStrip δ)) := by
        rw [hdis δ hδ, Measure.lintegral_compProd hmeas]
      _ ≤ angleEnergy μ := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [sizeIntensity_band hδ hδd hd1, show Real.log (d / δ) = L by
    dsimp [δ]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hd.ne', Real.log_exp],
    ← ENNReal.ofReal_mul (sq_nonneg ε)] at hineq
  have hlast : ε ^ 2 * L ≤ E := (ENNReal.ofReal_le_iff_le_toReal henergy.ne).mp hineq
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  dsimp [L] at hlast
  rw [mul_add, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hε2.ne'] at hlast
  linarith

private theorem hasDerivAt_circle_exp_rate (b x : ℝ) :
    HasDerivAt (fun t => (Circle.exp (b * t) : ℂ))
      ((Circle.exp (b * x) : ℂ) * ((b : ℂ) * Complex.I)) x := by
  convert hasDerivAt_complex_rate ((b : ℂ) * Complex.I) x using 1 <;>
    simp [Circle.coe_exp, mul_right_comm]

private theorem rate_eq_of_ae {r b c : ℝ} (hr : 0 < r)
    (h : (fun x => (Circle.exp (b * x) : ℂ)) =ᵐ[volume.restrict (Ioo 0 r)]
      (fun x => (Circle.exp (c * x) : ℂ))) : b = c := by
  have hcont (b : ℝ) : Continuous (fun x : ℝ => (Circle.exp (b * x) : ℂ)) := by
    simp only [Circle.coe_exp]
    fun_prop
  have he := Measure.eqOn_open_of_ae_eq h isOpen_Ioo
    (hcont b).continuousOn (hcont c).continuousOn
  let x := r / 2
  have hx : x ∈ Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  have hev : (fun t : ℝ => (Circle.exp (b * t) : ℂ)) =ᶠ[𝓝 x]
      (fun t => (Circle.exp (c * t) : ℂ)) :=
    mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun _ hy => he hy)
  have hd := ((hasDerivAt_circle_exp_rate b x).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_circle_exp_rate c x)
  have hex : (Circle.exp (b * x) : ℂ) = (Circle.exp (c * x) : ℂ) := he hx
  rw [hex] at hd
  have hne : (Circle.exp (c * x) : ℂ) ≠ 0 := by simp [Circle.coe_exp, Complex.exp_ne_zero]
  have hz := mul_right_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ hne hd)
  exact Complex.ofReal_injective hz

theorem linearMarks : LinearMarksSpec.linearMarksStatement := by
  intro a ha ha1 μ κ hκ hμ hdis hp
  obtain ⟨c, hc, heq, hdet⟩ := paired_means a κ hp
  let m := phaseMean κ
  have hnm : ∀ᵐ x ∂(volume.restrict (Ioo 0 a)), ‖m x‖ = 1 := by
    filter_upwards [hdet] with x hx
    obtain ⟨θ, hθ⟩ := hx.exists
    simpa only [m, ← hθ] using norm_anglePhase θ
  have hfam : ∀ r : ℝ, 0 < r → r < a →
      ∃ b : ℝ, ∀ᵐ x ∂(volume.restrict (Ioo 0 r)), m x = (Circle.exp (b * x) : ℂ) := by
    intro r hr hra
    obtain ⟨f, hf, hfm⟩ := smooth_representative hr hra (measurable_phaseMean κ)
      hc (norm_phaseMean_le κ) hnm heq
    have hf1 : ∀ x ∈ Ioo 0 r, ‖f x‖ = 1 := by
      apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ))
        (f := fun x => ‖f x‖) (g := fun _ => 1) ?_ isOpen_Ioo hf.continuous.norm.continuousOn
        continuousOn_const
      filter_upwards [hfm, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hra.le) hnm]
        with x h₁ h₂
      rwa [h₁]
    obtain ⟨b, z, _, hform⟩ := smooth_character hr (hf.differentiable (by simp)) hf1
      (smooth_pair_identity hra.le hc hf.continuous hfm heq)
    have hh : ∀ᵐ x ∂(volume.restrict (Ioo 0 r)),
        phaseConcentrated κ x ∧ m x = z * (Circle.exp (b * x) : ℂ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hra.le) hdet,
        hfm, ae_restrict_mem measurableSet_Ioo] with x h₁ h₂ hx
      exact ⟨h₁, h₂.symm.trans (hform x hx)⟩
    have hz := prefactor_eq_one hr (hra.le.trans ha1) μ κ hμ.2 hdis z b hh
    exact ⟨b, hh.mono fun _ hx => by simpa [hz] using hx.2⟩
  obtain ⟨b, hb⟩ := hfam (a / 2) (half_pos ha) (half_lt_self ha)
  have hall : ∀ r : ℝ, 0 < r → r < a →
      ∀ᵐ x ∂(volume.restrict (Ioo 0 r)), m x = (Circle.exp (b * x) : ℂ) := by
    intro r hr hra
    obtain ⟨b', hb'⟩ := hfam r hr hra
    have h₁ := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_left r (a / 2))) hb'
    have h₂ := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_right r (a / 2))) hb
    have he : b' = b := rate_eq_of_ae (lt_min hr (half_pos ha))
      (h₁.mp (h₂.mono fun _ h₂x h₁x => h₁x.symm.trans h₂x))
    simpa only [he] using hb'
  let J := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < a}
  have hcover : Ioo (0 : ℝ) a = ⋃ q : J, Ioo 0 ((q : ℚ) : ℝ) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q, hxq, hqa⟩ := exists_rat_btwn hx.2
      exact ⟨⟨q, hx.1.trans hxq, hqa⟩, hx.1, hxq⟩
    · rintro ⟨q, hx⟩
      exact ⟨hx.1, hx.2.trans q.property.2⟩
  have hglobal : ∀ᵐ x ∂(volume.restrict (Ioo 0 a)), m x = (Circle.exp (b * x) : ℂ) := by
    rw [hcover, ae_restrict_iUnion_iff]
    exact fun q => hall ((q : ℚ) : ℝ) q.property.1 q.property.2
  refine ⟨b, ?_⟩
  filter_upwards [hdet, hglobal] with x hx hbx
  have hAE : ∀ᵐ (θ : Angle) ∂angleLawAt κ x, Circle.exp (θ : ℝ) = Circle.exp (b * x) :=
    hx.mono fun θ hθ => Subtype.ext (hθ.trans hbx)
  rw [Measure.map_congr hAE]
  simp

end
end ComplexShiftLimits
