import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLogConcaveLine
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GInverseMass
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Set MeasureTheory Filter
namespace A056.Geometry
noncomputable section

private abbrev J := Ioo (0 : ℝ) 1

private lemma quantile {f : ℝ → ℝ} (hf : LineDensity f) :
    let F := ∫ x, f x
    0 < F ∧ ∃ x : ℝ → ℝ, StrictMonoOn x J ∧ x '' J = {u | 0 < f u} ∧
      ContinuousOn (fun t => F / f (x t)) J ∧
      ∀ t ∈ J, 0 < f (x t) ∧ HasDerivAt x (F / f (x t)) t := by
  intro F
  obtain ⟨hi,hn,ho,hc,he,ht,_⟩ := hf
  have hF : 0 < F := by
    apply (integral_pos_iff_support_of_nonneg hn hi).mpr
    exact (ho.measure_pos volume he).trans_le (measure_mono fun u hu => ne_of_gt hu)
  have mass : (∫ u in {u | 0 < f u}, f u) = F :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu =>
      le_antisymm (le_of_not_gt hu) (hn u)
  obtain ⟨x,_,xm,_,_,xs,xi,xc,xd,_⟩ :=
    inverseMass _ f F ho hc he ht (fun _ h => h) hi.integrableOn mass hF
  exact ⟨hF,x,xs,xi,continuousOn_const.div (ht.comp xc.continuousOn xm)
    (fun t h => ne_of_gt (xm h)), fun t h => ⟨xm h,xd t h⟩⟩

private lemma point_bound {a b u v F G w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b = 1) (hu : 0 < u) (hv : 0 < v) (hF : 0 < F) (hG : 0 < G)
    (hw : u ^ a * v ^ b ≤ w) :
    F ^ a * G ^ b ≤ (a * (F / u) + b * (G / v)) * w ∧
    (F ^ a * G ^ b = (a * (F / u) + b * (G / v)) * w → F / u = G / v) := by
  have p := div_pos hF hu
  have q := div_pos hG hv
  have r : 0 < u ^ a * v ^ b := by positivity
  have ag := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le p.le q.le hs
  have e : F ^ a * G ^ b = ((F / u) ^ a * (G / v) ^ b) * (u ^ a * v ^ b) := by
    rw [mul_mul_mul_comm, ← Real.mul_rpow p.le hu.le, ← Real.mul_rpow q.le hv.le,
      div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hv.ne']
  have last := mul_le_mul_of_nonneg_left hw (add_nonneg (mul_nonneg ha.le p.le)
    (mul_nonneg hb.le q.le))
  rw [e]
  refine ⟨(mul_le_mul_of_nonneg_right ag r.le).trans last, fun h => ?_⟩
  apply (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos ha hb p.le q.le hs).mp
  exact ag.antisymm ((mul_le_mul_iff_left₀ r).mp (last.trans_eq h.symm))

theorem logConcaveLine : LogConcaveLineSpec := by
  intro f g h b hf hg hh hb hb' hp F G H
  obtain ⟨hF,x,xs,xi,xc,xd⟩ := quantile hf
  obtain ⟨hG,y,ys,yi,yc,yd⟩ := quantile hg
  let a := 1 - b
  have ha : 0 < a := sub_pos.mpr hb'
  have hs : a + b = 1 := sub_add_cancel _ _
  let K := F ^ a * G ^ b
  let X := fun t => F / f (x t)
  let Y := fun t => G / g (y t)
  let z := fun t => a * x t + b * y t
  let D := fun t => a * X t + b * Y t
  have zm : MonotoneOn z J := by
    intro u hu v hv huv
    exact add_le_add (mul_le_mul_of_nonneg_left (xs.monotoneOn hu hv huv) ha.le)
      (mul_le_mul_of_nonneg_left (ys.monotoneOn hu hv huv) hb.le)
  have zd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt z (D t) J t :=
    (((xd t ht).2.const_mul a).add ((yd t ht).2.const_mul b)).hasDerivWithinAt
  have jm : MeasurableSet J := measurableSet_Ioo
  let W := fun t => D t • h (z t)
  have wi : IntegrableOn W J :=
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn jm zd zm h).mp
      hh.1.integrableOn
  have upper : (∫ t in J, W t) ≤ H := by
    rw [show (∫ t in J, W t) = ∫ u in z '' J, h u from
      (integral_image_eq_integral_deriv_smul_of_monotoneOn jm zd zm h).symm]
    exact setIntegral_le_integral hh.1 (Eventually.of_forall hh.2.1)
  have bound (t : ℝ) (ht : t ∈ J) : K ≤ W t ∧ (K = W t → X t = Y t) :=
    point_bound ha hb hs (xd t ht).1 (yd t ht).1 hF hG (hp (x t) (y t))
  have aeBound : (fun _ => K) ≤ᵐ[volume.restrict J] W := by
    filter_upwards [ae_restrict_mem jm] with t ht using (bound t ht).1
  have ki : IntegrableOn (fun _ => K) J := by
    exact integrableOn_const (measure_Ioo_lt_top.ne)
  have ke : (∫ _ in J, K) = K := by
    simp [J, Real.volume_real_Ioo]
  have lower := integral_mono_ae ki wi aeBound
  refine ⟨ke.symm.le.trans (lower.trans upper), fun he => ?_⟩
  have eq : (fun _ => K) =ᵐ[volume.restrict J] W :=
    (integral_eq_iff_of_ae_le ki wi aeBound).mp
      (lower.antisymm (upper.trans_eq (he.trans ke.symm)))
  have dxy : EqOn X Y J := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioo xc yc
    filter_upwards [ae_restrict_mem jm,eq] with t ht et using (bound t ht).2 et
  obtain ⟨m,hm⟩ := (show IsOpen J from isOpen_Ioo).exists_eq_add_of_deriv_eq
    isPreconnected_Ioo
    (show DifferentiableOn ℝ y J from fun t ht =>
      (yd t ht).2.differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ x J from fun t ht =>
      (xd t ht).2.differentiableAt.differentiableWithinAt)
    (fun t ht => (yd t ht).2.deriv.trans ((dxy ht).symm.trans (xd t ht).2.deriv.symm))
  refine ⟨m, fun u => ?_⟩
  by_cases hu : 0 < f u
  · obtain ⟨t,ht,rfl⟩ := (show u ∈ x '' J by rw [xi]; exact hu)
    rw [← show y t = x t + m from hm ht, ← inv_div, ← inv_div F (f (x t))]
    exact congrArg Inv.inv (dxy ht).symm
  · have hv : ¬ 0 < g (u + m) := by
      intro hv
      obtain ⟨t,ht,et⟩ := (show u + m ∈ y '' J by rw [yi]; exact hv)
      have eu : x t = u := add_right_cancel ((hm ht).symm.trans et)
      exact hu (eu ▸ (xd t ht).1)
    rw [le_antisymm (le_of_not_gt hv) (hg.2.1 _), le_antisymm (le_of_not_gt hu) (hf.2.1 _),
      zero_div, zero_div]

end
end A056.Geometry
