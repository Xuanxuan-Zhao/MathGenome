import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ConstantRatioBoundaryCone
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialHomogeneity
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace A056
namespace BoundaryCone
open private fixed gen dil dil_apply scale_const from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialHomogeneity
variable {n m : ℕ} {s : Set (E n)}

private lemma weak (hs : GloballyMinimizesPerimeter s)
    (V : Varifold (univ : Set (E n)) m) (hv : V.IsUnitBoundary s)
    (hm : 1 ≤ m)
    (hc : ∀ r t : ℝ, 0 < r → 0 < t → V.massRatio 0 r = V.massRatio 0 t)
    (f : E n → ℝ) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    (∫ x, characteristic s x * ((n : ℝ) * f x + fderiv ℝ f x x) ∂euclideanVolume n) = 0 := by
  have hstat := PerimeterStationarity.stationary hs hv
  obtain ⟨_,ν,T,hp,hT,hproj,hmap⟩ := hv
  have ha := V.val.support_mem_ae
  rw [hmap] at ha
  have ha' := (ae_map_iff (aemeasurable_id.prodMk hT)
    (Measure.isClosed_support.measurableSet)).mp ha
  let X := fun x => f x • x
  have hX : IsBVTest univ X :=
    ⟨hf.smul contDiff_id,hk.smul_right (f' := id),subset_univ _⟩
  have flux := (PerimeterScaling.outward_iff isOpen_univ hs.2.1
    (PerimeterLimit.radon isOpen_univ hp) hp.1 hp.2.1).mp hp X hX
  have hd (x : E n) : divergence X x = n * f x + fderiv ℝ f x x := by
    have der := ((hf.differentiable one_ne_zero x).hasFDerivAt).smul
      (hasFDerivAt_id (𝕜 := ℝ) x)
    have he : (fderiv ℝ X x).toLinearMap =
        f x • (LinearMap.id : E n →ₗ[ℝ] E n) + (fderiv ℝ f x).toLinearMap.smulRight x := by
      rw [show fderiv ℝ X x = _ from der.fderiv]
      ext1 y
      simp
    rw [divergence,he,map_add,map_smul,LinearMap.trace_id,LinearMap.trace_smulRight]
    simp [E,mul_comm]
  simp only [BV.action,hd] at flux
  rw [flux]
  apply integral_eq_zero_of_ae
  filter_upwards [ha',hproj,hp.2.1] with x hx ht hu
  have h := fixed V 0 hm hstat hc (x,T x) (by rw [hmap]; exact hx)
  simp only [sub_zero,ht,sub_eq_self,smul_eq_zero] at h
  have hn := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  change ⟪f x.val • x.val, ν x⟫ = 0
  rw [real_inner_smul_left,real_inner_comm,h.resolve_right hn,mul_zero]

private lemma scales (hs : MeasurableSet s)
    (hz : ∀ f : E n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x in s, (n : ℝ) * f x + fderiv ℝ f x x ∂euclideanVolume n) = 0)
    (a : ℝ) (ha : 0 < a) :
    ∀ᵐ x ∂euclideanVolume n, characteristic s (a • x) = characteristic s x := by
  have hL : LocallyIntegrable (fun x => characteristic s (a • x)) (euclideanVolume n) :=
    (locallyIntegrable_const (1 : ℝ)).indicator ((measurable_const_smul a) hs)
  apply ae_eq_of_integral_contDiff_smul_eq hL ((locallyIntegrable_const (1 : ℝ)).indicator hs)
  intro f hf' hk
  have hf : ContDiff ℝ 1 f := hf'.of_le (by simp)
  have res (u : ℝ) : (∫ x in s, gen n 0 f (dil 0 u x) ∂euclideanVolume n) = 0 := by
    have hd : ContDiff ℝ 1 (dil (0 : E n) u) := by
      simp only [show ⇑(dil (0 : E n) u) = fun x => Real.exp u • x from
        funext fun x => by simp [dil_apply]]
      exact contDiff_id.const_smul _
    refine Eq.trans ?_ (hz _ (hf.comp hd) (hk.comp_homeomorph _))
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have hd' := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (0 : E n)).const_smul (Real.exp u)).const_add (0 : E n)
    have he := ((hf.differentiable one_ne_zero (dil 0 u x)).hasFDerivAt).comp x
      (show HasFDerivAt (dil 0 u) _ x from hd')
    dsimp only
    rw [he.fderiv]
    simp [gen,dil_apply]
  have H := scale_const ((euclideanVolume n).restrict s) n 0 f hf hk res (Real.log a⁻¹)
  rw [Real.exp_nat_mul,Real.exp_log (inv_pos.mpr ha),inv_pow] at H
  simp only [dil_apply,sub_zero,zero_add,Real.exp_log (inv_pos.mpr ha)] at H
  have cov := Measure.integral_comp_smul_of_nonneg (euclideanVolume n)
    (fun x => f (a⁻¹ • x) * characteristic s x) a (hR := ha.le)
  simp only [inv_smul_smul₀ ha.ne',smul_eq_mul, E, finrank_euclideanSpace_fin] at cov
  have eq (g : E n → ℝ) :
      (∫ x, g x * characteristic s x ∂euclideanVolume n) = ∫ x in s, g x ∂euclideanVolume n := by
    simp only [characteristic,← indicator_mul_right,mul_one,integral_indicator hs]
  simp only [smul_eq_mul]
  rw [cov,eq,H]
  exact (eq f).symm

-- Interchange scale and space, then reparametrize the scale by the radius
-- separately on each ray. A second interchange gives one common slice.
private lemma angular [NeZero n] (hs : MeasurableSet s)
    (h : ∀ a : ℝ, 0 < a → ∀ᵐ x ∂euclideanVolume n, characteristic s (a • x) = characteristic s x) :
    ∃ A : Set (E n), MeasurableSet A ∧ A ⊆ Metric.sphere 0 1 ∧
      ∀ᵐ x ∂euclideanVolume n, characteristic s x = characteristic A (‖x‖⁻¹ • x) := by
  have hm : Measurable (characteristic s) := measurable_const.indicator hs
  have swap (g : E n → E n) (hg : Measurable g) :
      (∀ᵐ a : ℝ, ∀ᵐ x ∂euclideanVolume n, 0 < a →
        characteristic s (a • g x) = characteristic s x) ↔
      ∀ᵐ x ∂euclideanVolume n, ∀ᵐ a : ℝ, 0 < a →
        characteristic s (a • g x) = characteristic s x := by
    apply Measure.ae_ae_comm
    exact (measurableSet_lt measurable_const measurable_fst).imp
      (measurableSet_eq_fun (hm.comp (measurable_fst.smul (hg.comp measurable_snd)))
        (hm.comp measurable_snd))
  have h1 := (swap id measurable_id).mp (Eventually.of_forall fun a => by
    by_cases ha : 0 < a
    · exact (h a ha).mono fun x hx _ => hx
    · exact Eventually.of_forall fun _ ha' => (ha ha').elim)
  let g := fun x : E n => ‖x‖⁻¹ • x
  have h2 : ∀ᵐ a : ℝ, ∀ᵐ x ∂euclideanVolume n, 0 < a →
      characteristic s (a • g x) = characteristic s x := by
    apply (swap g (by unfold g; fun_prop)).mpr
    filter_upwards [h1,(euclideanVolume n).ae_ne 0] with x hx hn
    have hp := inv_pos.mpr (norm_pos_iff.mpr hn)
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume hp.ne').ae hx] with a ha
    intro ha'
    simpa only [g,smul_smul,smul_eq_mul,mul_comm,id_eq] using ha (mul_pos hp ha')
  obtain ⟨a,ha,hax⟩ := (frequently_ae_mem_iff.mpr
    (show volume (Ioi (0 : ℝ)) ≠ 0 by simp) |>.and_eventually h2).exists
  refine ⟨Metric.sphere 0 1 ∩ (fun y => a • y) ⁻¹' s,
    Metric.isClosed_sphere.measurableSet.inter ((measurable_const_smul a) hs),
    inter_subset_left,?_⟩
  filter_upwards [hax,(euclideanVolume n).ae_ne 0] with x hx hn
  rw [← hx ha]
  have hg : ‖g x‖ = 1 := by
    simp [g,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  change characteristic s (a • g x) = characteristic _ (g x)
  by_cases he : a • g x ∈ s <;> simp [characteristic,Set.indicator,hg,he]

end BoundaryCone
open private mass_eq from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
open BoundaryCone

theorem constantRatioBoundaryCone : ConstantRatioBoundaryConeSpec.conclusion := by
  intro m hm s hs hc
  obtain ⟨V,hv⟩ := PerimeterTransport.existence isOpen_univ hs.2.1 hs.2.2.1
  have he (r : ℝ) : V.ballMass 0 r = perimeter s (Metric.ball 0 r) := by
    rw [Varifold.ballMass,Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe
      Metric.isOpen_ball.measurableSet,mass_eq hv Metric.isOpen_ball (subset_univ _)]
  have hr : ∀ r t : ℝ, 0 < r → 0 < t → V.massRatio 0 r = V.massRatio 0 t := by
    simpa only [Varifold.massRatio,he] using hc
  have hz := BoundaryCone.weak hs V hv hm hr
  refine ⟨hz,?_⟩
  obtain ⟨b,_,hb,hbs⟩ := hs.2.1.exists_measurable_superset_ae_eq
  have eq : characteristic b =ᵐ[euclideanVolume (m+1)] characteristic s :=
    indicator_ae_eq_of_ae_eq_set hbs
  have hscale := BoundaryCone.scales hb (by
    intro f hf hk
    refine Eq.trans ?_ (hz f hf hk)
    rw [← integral_indicator hb]
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [← hx]
    by_cases h : x ∈ b <;> simp [characteristic,h])
  obtain ⟨A,hA,hsub,hrep⟩ := BoundaryCone.angular hb hscale
  refine ⟨⟨hs.2.1,?_⟩,A,hA,hsub,eq.symm.trans hrep⟩
  intro a ha
  filter_upwards [eq,(Measure.quasiMeasurePreserving_smul _ ha.ne').ae eq,hscale a ha]
    with x hx hy h using hy.symm.trans (h.trans hx)
end A056
