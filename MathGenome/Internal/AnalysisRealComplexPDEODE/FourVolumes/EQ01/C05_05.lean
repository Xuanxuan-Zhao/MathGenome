import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletScale
import MathGenome.Internal.LinearPDE.P201.Heat.WeakDirichlet
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Evolution.HyperbolicWeakEnergyUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

noncomputable section
namespace FourVolumes.EQ01.C05_05
open ExpandedFA.Evolution HilbertTripleSpec HilbertTripleTraceSpec
open P201Specs.Heat.WeakDirichlet P201Specs P201.Heat.WeakDirichlet
open MeasureTheory hiding Lp
open Set Filter
open scoped Topology
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Domain n} {T : ℝ} {hT : 0 ≤ T}
  {f b : Path T (Hminus1 ℝ Ω)} {g a : Lp ℝ Ω 2}

def difference (z : Solution Ω T hT f g) (w : Solution Ω T hT b a) :
    Solution Ω T hT (f-b) (g-a) where
  value := z.value - w.value
  derivative := z.derivative - w.derivative
  curve := z.curve - w.curve
  initial := by rw [ContinuousMap.sub_apply, z.initial, w.initial]
  represents := by
    filter_upwards [z.represents, w.represents, MeasureTheory.Lp.coeFn_sub z.value w.value]
      with t hz hw hs
    rw [hs, Pi.sub_apply, map_sub, ← hz, ← hw]
    simp only [extendCurve]
    split <;> simp
  has_derivative := by
    have hd := HyperbolicWeakEnergyUniqueness.derivativeValue_sub T _ _ _ _
      z.has_derivative w.has_derivative
    refine (hasTimeDerivative_congr T _ _ _ _ ?_ (MeasureTheory.Lp.coeFn_sub
      z.derivative w.derivative).symm).mp hd
    filter_upwards [MeasureTheory.Lp.coeFn_sub z.value w.value] with t ht
    simp only [ht, Pi.sub_apply, map_sub]
  equation := by
    filter_upwards [z.equation, w.equation, MeasureTheory.Lp.coeFn_sub z.value w.value,
      MeasureTheory.Lp.coeFn_sub z.derivative w.derivative, MeasureTheory.Lp.coeFn_sub f b]
      with t hz hw hu hd hf
    intro v
    simp only [hu, hd, hf, Pi.sub_apply, sub_apply,
      ← form_apply, map_sub, ← hz v, ← hw v]
    abel

private theorem path_sq {X : Type} [NormedAddCommGroup X] (ht : 0 ≤ T) (u : Path T X) :
    IntervalIntegrable (fun s => ‖u s‖ ^ 2) volume 0 T ∧
    ‖u‖ ^ 2 = ∫ s in 0..T, ‖u s‖ ^ 2 := by
  have h := MeasureTheory.Lp.memLp u
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, intervalIntegral.integral_of_le ht,
    IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc, lp_two_norm_eq_sqrt_integral,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact ⟨hi, rfl⟩

private theorem differential (z : Solution Ω T hT f g) (he : EnergyIdentity z) :
    ∀ᵐ t ∂timeMeasureValue T, HasDerivAt (fun s => (1/2 : ℝ) * ‖extendCurve z.curve s‖ ^ 2)
      (f t (z.value t) - ‖hGradient (z.value t).val‖ ^ 2) t := by
  obtain ⟨hu, hw, _⟩ := he ⟨T, hT, le_rfl⟩
  unfold timeMeasureValue
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt_integral, hw.ae_hasDerivAt_integral] with t h1 h2 ht
  have hm : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht
  have hd := ((h2 hm 0 left_mem_uIcc).const_add ((1/2 : ℝ) * ‖g‖ ^ 2)).sub
    (h1 hm 0 left_mem_uIcc)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have h : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  simp only [extendCurve, dite_eq_left h, Pi.sub_apply]
  exact eq_sub_of_add_eq (he ⟨s,h⟩).2.2

private theorem bounds {X : Type} [NormedAddCommGroup X] (ht : 0 ≤ T)
    (c : C(Icc 0 T, X)) (G : ℝ) (U W F : ℝ → ℝ)
    (hu : ∀ s, 0 ≤ U s) (hf : ∀ s, 0 ≤ F s)
    (hi : IntervalIntegrable F volume 0 T)
    (hy : ∀ᵐ s ∂timeMeasureValue T, 2 * W s ≤ F s + U s)
    (he : ∀ t : Icc 0 T, IntervalIntegrable U volume 0 t.val ∧
      IntervalIntegrable W volume 0 t.val ∧
      1/2 * ‖c t‖ ^ 2 + (∫ s in 0..t.val, U s) =
        1/2 * G + (∫ s in 0..t.val, W s)) :
    (∀ t : Icc 0 T, ‖c t‖ ^ 2 + (∫ s in 0..t.val, U s) ≤
      G + (∫ s in 0..t.val, F s)) ∧
    ‖c‖ ^ 2 + (∫ s in 0..T, U s) ≤ 2 * (G + (∫ s in 0..T, F s)) := by
  have point (t : Icc 0 T) : ‖c t‖ ^ 2 + (∫ s in 0..t.val, U s) ≤
      G + (∫ s in 0..t.val, F s) := by
    obtain ⟨ha, hb, h⟩ := he t
    have hi' : IntervalIntegrable F volume 0 t.val := hi.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le t.property.1]
      exact Icc_subset_Icc_right t.property.2)
    have hle := intervalIntegral.integral_mono_ae_restrict t.property.1
      (hb.const_mul 2) (hi'.add ha) (by
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right t.property.2) le_rfl) hy)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi' ha] at hle
    linarith
  refine ⟨point, ?_⟩
  let R := G + (∫ s in 0..T, F s)
  have hp (t : Icc 0 T) : ‖c t‖ ^ 2 ≤ R :=
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg t.property.1
      (fun s _ => hu s))).trans ((point t).trans (add_le_add_right
        (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
          (ae_of_all _ hf) hi) G))
  have hc : ‖c‖ ≤ Real.sqrt R :=
    (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t =>
      Real.le_sqrt_of_sq_le (hp t)
  let e : Icc 0 T := ⟨T, ht, le_rfl⟩
  have hr := (sq_nonneg _).trans (hp e)
  have hc' := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [Real.sq_sqrt hr] at hc'
  change ‖c‖ ^ 2 + (∫ s in 0..e.val, U s) ≤ 2 * R
  have hend : ‖c e‖ ^ 2 + (∫ s in 0..e.val, U s) ≤ R := point e
  linarith [sq_nonneg ‖c e‖]

private theorem estimates (E : H10 ℝ Ω ≃L[ℝ] V Ω) (P : PrimalMap Ω T) (Q : DualMap Ω T)
    (hn : ∀ v, ‖E v‖ = ‖hGradient v.val‖)
    (hp : ∀ u, ∀ᵐ t ∂timeMeasureValue T, P u t = E (u t))
    (hq : ∀ f, ∀ᵐ t ∂timeMeasureValue T, ∀ v, Q f t (E v) = f t v)
    (z : Solution Ω T hT f g) (he : EnergyIdentity z) : Estimates P Q z := by
  have hy : ∀ᵐ s ∂timeMeasureValue T, 2 * f s (z.value s) ≤
      ‖Q f s‖ ^ 2 + ‖hGradient (z.value s).val‖ ^ 2 := by
    filter_upwards [hq f] with s hs
    rw [← hs, ← hn]
    have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((Q f s).le_opNorm (E (z.value s))))
    nlinarith only [h, sq_nonneg (‖Q f s‖ - ‖E (z.value s)‖)]
  obtain ⟨hi, hq'⟩ := path_sq hT (Q f)
  obtain ⟨ht, hb⟩ := bounds hT z.curve (‖g‖ ^ 2)
    (fun s => ‖hGradient (z.value s).val‖ ^ 2) (fun s => f s (z.value s))
    (fun s => ‖Q f s‖ ^ 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hi hy he
  have hu : ‖P z.value‖ ^ 2 = ∫ s in 0..T, ‖hGradient (z.value s).val‖ ^ 2 := by
    rw [(path_sq hT (P z.value)).2, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le hT, ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [hp z.value] with s hs
    rw [hs, hn]
  refine ⟨differential z he, ht, ?_⟩
  rw [hu, hq']
  exact hb

theorem forcedHeat : ForcedHeat := by
  intro m Ω hΩ T hT
  obtain ⟨_, E, he, hn, _⟩ := GradientNorm.gradientEquivalence
    (by omega : 1 ≤ m+1) ℝ Ω (P201.Dirichlet.lipschitz_isBounded Ω hΩ)
  let D : Hminus1 ℝ Ω ≃L[ℝ] Dual Ω := E.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  obtain ⟨P, hp⟩ := DirichletScale.lift_paths ⟨T,hT⟩ E
  obtain ⟨Q, hd⟩ := DirichletScale.lift_paths (𝕜 := ℝ) (V := Hminus1 ℝ Ω) (W := Dual Ω) ⟨T,hT⟩ D
  have hq : ∀ f, ∀ᵐ t ∂timeMeasureValue T, ∀ v, Q f t (E v) = f t v := by
    intro f
    filter_upwards [hd f] with t ht
    intro v
    rw [ht]
    change f t (E.symm (E v)) = _
    rw [E.symm_apply_apply]
  obtain ⟨_, _, _, hsolve⟩ := weak_dirichlet m Ω hΩ
  obtain ⟨_, _, solve⟩ := hsolve T hT
  refine ⟨E, P, Q, he, hp, hq, ?_⟩
  intro f g
  obtain ⟨z, hz, _, _, hu⟩ := solve f g
  refine ⟨z, hu, estimates E P Q hn hp hq z hz, ?_⟩
  intro b a w
  refine ⟨difference z w, rfl, rfl, rfl, estimates E P Q hn hp hq _ ?_⟩
  obtain ⟨d, hd', _, _, huniq⟩ := solve (f-b) (g-a)
  rw [huniq (difference z w)]
  exact hd'

end FourVolumes.EQ01.C05_05
