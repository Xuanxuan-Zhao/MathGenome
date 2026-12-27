import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RealCouple
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_02
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RealLebesgueInterpolation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter Topology AN06.Interpolation AN06.Interpolation.RearrangementSpec
open scoped ENNReal NNReal
open private halfLineNorm_eq_eLpNorm ae_pos_real_interpolation dtOverT_ne_zero from MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RealLebesgueInterpolation

noncomputable section
namespace JointAnalysis.AN11.Lebesgue
variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
  {a b q : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]
  (C : RealCouple 𝕜 (Ω →ₘ[μ] 𝕜) (Lp 𝕜 a μ) (Lp 𝕜 b μ))

def couple (𝕜 : Type*) [RCLike 𝕜] (μ : Measure Ω) (a b : ℝ≥0∞)
    [Fact (1 ≤ a)] [Fact (1 ≤ b)] :
    RealCouple 𝕜 (Ω →ₘ[μ] 𝕜) (Lp 𝕜 a μ) (Lp 𝕜 b μ) where
  left := ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  right := ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  left_injective := Subtype.val_injective
  right_injective := Subtype.val_injective
  closed_kernel := by
    apply IsSeqClosed.isClosed
    intro u z hu hz
    change z.1.val + z.2.val = 0
    apply eq_neg_iff_add_eq_zero.mp
    apply AEEqFun.ext
    have H := tendstoInMeasure_of_tendsto_Lp hz.fst_nhds
    have G := tendstoInMeasure_of_tendsto_Lp hz.snd_nhds.neg
    refine tendstoInMeasure_ae_unique H (G.congr_left ?_)
    intro i
    have e : (u i).1.val = -(u i).2.val := eq_neg_iff_add_eq_zero.mpr (hu i)
    change ⇑(-(u i).2.val) =ᵐ[μ] ⇑(u i).1.val
    rw [e]

theorem K_eq (t : ℝ) (f : Ω →ₘ[μ] 𝕜) :
    (couple 𝕜 μ a b).K t f = lebesgueKValue μ a b f t := by
  unfold RealCouple.K lebesgueKValue
  congr 1
  ext r
  constructor
  · rintro ⟨x,y,h,rfl⟩
    change x.val + y.val = f at h
    refine ⟨x,y,⟨Lp.memLp x,Lp.memLp y,?_⟩, by rw [Lp.enorm_def, Lp.enorm_def]⟩
    rw [← h]
    exact (AEEqFun.coeFn_add x.val y.val).symm
  · rintro ⟨g,h,⟨hg,hh,e⟩,rfl⟩
    refine ⟨hg.toLp g, hh.toLp h, ?_, by rw [Lp.enorm_toLp, Lp.enorm_toLp]⟩
    apply AEEqFun.ext
    exact (AEEqFun.coeFn_add _ _).trans ((hg.coeFn_toLp.add hh.coeFn_toLp).trans e)


variable (s : ℝ) (f : Ω →ₘ[μ] 𝕜)

theorem profile_bound {B : ℝ≥0∞} (h : ∀ᵐ t ∂dtOverT, C.profile s f t ≤ B)
    {t : ℝ} (ht : 0 < t) : C.profile s f t ≤ B := by
  have hh : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) →
      ENNReal.ofReal x⁻¹ ≠ 0 → C.profile s f x ≤ B :=
    (ae_restrict_iff' measurableSet_Ioi).mp
      ((ae_withDensity_iff (f := fun x : ℝ => ENNReal.ofReal x⁻¹) (by fun_prop)).mp h)
  let S := {x : ℝ | t < x ∧ C.profile s f x ≤ B}
  have hc : t ∈ closure S := by
    apply mem_closure_iff.mpr
    intro o ho hot
    have hn : (o ∩ Ioi t).Nonempty :=
      mem_closure_iff.mp (by rw [closure_Ioi]; exact le_refl t : t ∈ closure (Ioi t)) o ho hot
    by_contra he
    apply ((ho.inter isOpen_Ioi).measure_pos volume hn).ne'
    apply measure_mono_null _ (ae_iff.mp hh)
    intro x hx hgood
    exact he ⟨x,hx.1,hx.2,hgood (ht.trans hx.2)
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ht.trans hx.2))).ne'⟩
  have hw : Continuous (fun x : ℝ => ENNReal.ofReal x ^ (-s)) :=
    ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
  have hm : ContinuousAt (fun x : ℝ => ENNReal.ofReal x ^ (-s) * C.K t f) t :=
    (ENNReal.continuousAt_mul_const (a := C.K t f) (b := ENNReal.ofReal t ^ (-s)) (Or.inr
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top).ne')).comp (f := fun x : ℝ => ENNReal.ofReal x ^ (-s)) hw.continuousAt
  exact ContinuousWithinAt.closure_le hc hm.continuousWithinAt
    (continuousWithinAt_const (b := B)) fun x hx =>
      (mul_le_mul_right (C.monotone_K f hx.1.le) _).trans hx.2


theorem profile_meas : Measurable (C.profile s f) :=
  (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal x ^ (-s))).mul (C.monotone_K f).measurable

theorem size_half : C.size s q f = halfLineNormValue q (C.profile s f) := by
  unfold RealCouple.size halfLineNormValue
  split
  · apply le_antisymm
    · exact iSup₂_le fun t ht => profile_bound C s f ae_le_essSup ht
    · apply essSup_le_of_ae_le _ _ isCobounded_le_of_bot
      filter_upwards [ae_pos_real_interpolation] with t ht
      exact le_iSup₂ (f := fun x (_ : x ∈ Ioi (0 : ℝ)) => C.profile s f x) t ht
  · rfl

theorem size_lp (hq : 1 ≤ q) : C.size s q f = eLpNorm (C.profile s f) q dtOverT :=
  (size_half C s f).trans (halfLineNorm_eq_eLpNorm (zero_lt_one.trans_le hq).ne' (profile_meas C s f))

theorem K_add (g : Ω →ₘ[μ] 𝕜) (t : ℝ) : C.K t (f + g) ≤ C.K t f + C.K t g := by
  unfold RealCouple.K
  rw [ENNReal.sInf_add]
  apply le_iInf₂
  rintro _ ⟨x,y,rfl,rfl⟩
  rw [ENNReal.add_sInf]
  apply le_iInf₂
  rintro _ ⟨z,w,rfl,rfl⟩
  have H := C.K_le_cost t (x+z) (y+w)
  rw [map_add,map_add,add_add_add_comm (C.left x)] at H
  refine H.trans ?_
  rw [add_add_add_comm ‖x‖ₑ, ← mul_add]
  exact add_le_add (enorm_add_le _ _) (mul_le_mul_right (enorm_add_le _ _) _)

theorem K_zero (t : ℝ) : C.K t 0 = 0 := by
  simpa using (C.K_le_cost t 0 0)

theorem K_scale_le (c : 𝕜) (t : ℝ) : C.K t (c • f) ≤ ‖c‖ₑ * C.K t f := by
  by_cases h : c = 0
  · rw [h, zero_smul 𝕜 f, K_zero, enorm_zero, zero_mul]
  rw [mul_comm, ← ENNReal.div_le_iff (enorm_ne_zero.mpr h) enorm_ne_top]
  apply le_sInf
  rintro _ ⟨x,y,rfl,rfl⟩
  rw [ENNReal.div_le_iff (enorm_ne_zero.mpr h) enorm_ne_top]
  have H := C.K_le_cost t (c • x) (c • y)
  rw [map_smul,map_smul,← smul_add c (C.left x) (C.right y),enorm_smul,enorm_smul] at H
  refine H.trans_eq ?_
  rw [add_mul]
  ac_rfl


theorem definite (h : C.K 1 f = 0) : f = 0 := by
  obtain ⟨x,y,hxy⟩ := (C.mem_sumSpace_iff f).mp ((C.K_lt_top_iff 1 f).mp (by simp [h]))
  let S := {r : ℝ≥0∞ | ∃ u v, C.left u + C.right v = f ∧
    r = ‖u‖ₑ + ENNReal.ofReal 1 * ‖v‖ₑ}
  obtain ⟨r,_,hr,hm⟩ := exists_seq_tendsto_sInf
    (show S.Nonempty from ⟨_,x,y,hxy,rfl⟩) (OrderBot.bddBelow _)
  change sInf S = 0 at h
  rw [h] at hr
  change ∀ n, ∃ u v, C.left u + C.right v = f ∧ r n = ‖u‖ₑ + ENNReal.ofReal 1 * ‖v‖ₑ at hm
  simp only [ENNReal.ofReal_one, one_mul] at hm
  choose u v huv he using hm
  have hu : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_enorm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => zero_le) (fun n => (he n).symm ▸ le_self_add))
  have hv : Tendsto v atTop (𝓝 0) := tendsto_zero_iff_enorm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => zero_le) (fun n => (he n).symm ▸ le_add_self))
  have H : C.left (0 - x) + C.right (0 - y) = 0 := by
    apply C.closed_kernel.isSeqClosed (p := (0-x,0-y)) (x := fun n => (u n - x,v n - y))
    · intro n
      change C.left (u n - x) + C.right (v n - y) = 0
      rw [map_sub,map_sub,sub_add_sub_comm,huv,hxy,sub_self]
    · exact (hu.sub tendsto_const_nhds).prodMk_nhds (hv.sub tendsto_const_nhds)
  simpa [← neg_add,hxy] using H


theorem homogeneous_of_le (N : (Ω →ₘ[μ] 𝕜) → ℝ≥0∞)
    (h : ∀ (c : 𝕜) f, N (c • f) ≤ ‖c‖ₑ * N f) (c : 𝕜) (g : Ω →ₘ[μ] 𝕜) :
    N (c • g) = ‖c‖ₑ * N g := by
  refine le_antisymm (h c g) ?_
  by_cases hc : c = 0
  · simp [hc]
  have H := mul_le_mul_right (h c⁻¹ (c • g)) ‖c‖ₑ
  rw [inv_smul_smul₀ hc g, enorm_inv hc, ← mul_assoc,
    ENNReal.mul_inv_cancel (enorm_ne_zero.mpr hc) enorm_ne_top, one_mul] at H
  exact H

theorem laws (hq : 1 ≤ q) : NormLaws (C.size s q) := by
  refine ⟨?_, homogeneous_of_le _ ?_, ?_⟩
  · intro g
    rw [size_lp C s g hq, eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq).ne']
    constructor
    · intro h
      have h1 := profile_bound C s g (B := 0) (h.mono fun _ e => e.le) zero_lt_one
      apply definite C g
      simpa [RealCouple.profile] using h1
    · rintro rfl
      exact ae_of_all _ fun t => by simp [RealCouple.profile,K_zero]
  · intro c g
    rw [size_lp C s _ hq, size_lp C s _ hq,
      ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hq)]
    apply eLpNorm_mono_enorm_ae (profile_meas C s _).aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    simp only [enorm_eq_self,RealCouple.profile]
    rw [mul_left_comm ‖c‖ₑ]
    exact mul_le_mul_right (K_scale_le C g c t) _
  · intro g k
    simp only [size_lp C s _ hq]
    refine le_trans ?_ (eLpNorm_add_le hq)
    apply eLpNorm_mono_enorm_ae (profile_meas C s _).aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    simp only [Pi.add_apply,enorm_eq_self,RealCouple.profile,← mul_add]
    exact mul_le_mul_right (K_add C g k t) _


variable {p θ : ℝ}
theorem comparison [SigmaFinite μ] (ha : 1 ≤ a) (hab : a < b)
    (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : 1 / p = (1 - θ) * a.toReal⁻¹ + θ * b.toReal⁻¹) (hq : 1 ≤ q) :
    Comparison (couple 𝕜 μ a b) θ p q := by
  let D := couple 𝕜 μ a b
  obtain ⟨A,B,hA,hB,H⟩ := realLebesgueInterpolation ha hab hθ hθ' hp hq
  have main (g : Ω →ₘ[μ] 𝕜) :
      Q p q g ≤ A * D.size θ q g ∧ D.size θ q g ≤ B * Q p q g ∧
      (Q p q g < ∞ ↔ g ∈ D.sumSpace ∧ D.size θ q g < ∞) := by
    have e : D.size θ q g = realLebesgueInterpolationSize μ a b θ q g := by
      rw [size_half]
      unfold realLebesgueInterpolationSize RealLebesgueInterpolationSpec.realLebesgueInterpolationSizeValue
      congr 1
      funext t
      exact congrArg (ENNReal.ofReal t ^ (-θ) * ·) (K_eq t g)
    rw [e, ← D.K_lt_top_iff 1 g]
    change _ ∧ _ ∧ (_ ↔ (couple 𝕜 μ a b).K 1 g < ∞ ∧ _)
    rw [K_eq, lebesgueK_lt_top_iff]
    exact H g.aestronglyMeasurable
  refine ⟨fun _ => rfl,fun _ => rfl,?_,laws D θ hq,A,B,hA,hB,
    fun g => ⟨(main g).1,(main g).2.1⟩⟩
  ext g
  exact ⟨fun h => (main g).2.2.mpr h.2.2,
    fun h => ⟨⟨hθ,hθ'⟩,hq,(main g).2.2.mp h⟩⟩

theorem rearr_scale (c : 𝕜) (hc : c ≠ 0) (t : ℝ) :
    rearrangement μ (c • f : Ω →ₘ[μ] 𝕜) t ≤ ‖c‖ₑ * rearrangement μ f t := by
  rw [rearrangement_congr_ae (AEEqFun.coeFn_smul c f), mul_comm,
    ← ENNReal.div_le_iff (enorm_ne_zero.mpr hc) enorm_ne_top]
  apply le_sInf
  rintro _ ⟨r,⟨hr,hmeas⟩,rfl⟩
  rw [ENNReal.div_le_iff (enorm_ne_zero.mpr hc) enorm_ne_top]
  apply sInf_le
  refine ⟨‖c‖ * r, ⟨mul_nonneg (norm_nonneg _) hr, ?_⟩, ?_⟩
  · change μ {x | ‖c‖ * r < ‖c • f x‖} ≤ ENNReal.ofReal t
    simpa only [norm_smul,mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hc)] using
      (show μ {x | r < ‖f x‖} ≤ ENNReal.ofReal t from hmeas)
  · rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]


theorem Q_lp (hq : 1 ≤ q) :
    Q p q f = eLpNorm (fun t => ENNReal.ofReal t ^ (1/p) * rearrangement μ f t) q dtOverT :=
  halfLineNorm_eq_eLpNorm (zero_lt_one.trans_le hq).ne'
    ((by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal t ^ (1/p))).mul
      (measurable_rearrangement μ f))

theorem Q_scale (hq : 1 ≤ q) (hz : Q p q (0 : Ω →ₘ[μ] 𝕜) = 0) :
    ∀ (c : 𝕜) (g : Ω →ₘ[μ] 𝕜), Q p q (c • g) = ‖c‖ₑ * Q p q g := by
  apply homogeneous_of_le
  intro c g
  by_cases hc : c = 0
  · rw [hc, zero_smul 𝕜 g,hz]
    exact zero_le
  rw [Q_lp _ hq, Q_lp _ hq, ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hq)]
  apply eLpNorm_mono_enorm_ae
  · exact ((by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal t ^ (1/p))).mul
      (measurable_rearrangement μ _)).aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  simp only [enorm_eq_self]
  rw [mul_left_comm ‖c‖ₑ]
  exact mul_le_mul_right (rearr_scale g c hc t) _


theorem interpolation : Statement := by
  intro Ω 𝕜 _ _ μ _ a b θ p q ha hab hθ ht hp hq
  let : Fact (1 ≤ a) := ⟨ha⟩
  let : Fact (1 ≤ b) := ⟨ha.trans hab.le⟩
  have hd : 0 < a.toReal⁻¹ - b.toReal⁻¹ := (lebesgueK_scale ha hab one_pos).1
  have h1 : a.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    simpa using ENNReal.toReal_mono (hab.trans_le le_top).ne ha)
  have hlow : 0 < 1/p := by
    nlinarith [mul_pos (sub_pos.mpr ht) hd, inv_nonneg.mpr (ENNReal.toReal_nonneg (a := b))]
  have hhigh : 1/p < 1 := by nlinarith [mul_pos hθ hd]
  let C := couple 𝕜 μ a b
  let D := couple 𝕜 μ 1 ∞
  have HC : Comparison C θ p q := comparison ha hab hθ ht hp hq
  have HD : Comparison D (1 - 1/p) p q := comparison le_rfl ENNReal.one_lt_top
    (sub_pos.mpr hhigh) (sub_lt_self _ hlow) (by simp) hq
  refine ⟨⟨C,HC⟩,⟨D,HD⟩,?_⟩
  obtain ⟨_,_,_,⟨hz,_,hadd⟩,A,B,hA,hB,H⟩ := HD
  have z (g : Ω →ₘ[μ] 𝕜) : Q p q g = 0 ↔ g = 0 := by
    constructor
    · intro e
      apply (hz g).mp
      simpa [e] using (H g).2
    · intro e
      have h := (H g).1
      rw [(hz g).mpr e,mul_zero] at h
      exact le_antisymm h zero_le
  refine ⟨z,Q_scale hq ((z 0).mpr rfl),A*B,mul_pos hA hB,?_⟩
  intro g k
  rw [ENNReal.coe_mul,mul_assoc,mul_add (B : ℝ≥0∞)]
  exact (H (g+k)).1.trans (mul_le_mul_right
    ((hadd g k).trans (add_le_add (H g).2 (H k).2)) _)

end JointAnalysis.AN11.Lebesgue
