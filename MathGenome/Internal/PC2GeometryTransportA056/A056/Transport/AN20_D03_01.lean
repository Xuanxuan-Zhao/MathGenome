import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalGeodesic
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuantileDerivative
import Mathlib.MeasureTheory.Measure.Hausdorff

open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace A056.Transport
open IntervalSpec

/-- A distance bound lets the old parametrization factor through the new
one by a Lipschitz function, even if the latter has repeated values. -/
private theorem ac_of_dist_bound (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hac : uniform01.map g ≪ volume) (K : ℝ≥0)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    uniform01.map f ≪ volume := by
  let U := Ioo (0 : ℝ) 1
  let r := Function.invFunOn f U
  let F := g ∘ r
  have hr (x) (hx : x ∈ f '' U) : r x ∈ U ∧ f (r x) = x :=
    Function.invFunOn_pos hx
  have he (x) (hx : x ∈ U) : F (f x) = g x := by
    obtain ⟨h, e⟩ := hr (f x) ⟨x, hx, rfl⟩
    have l := hd _ h _ hx
    rw [e, dist_self, mul_zero] at l
    exact dist_le_zero.mp l
  have hl : LipschitzOnWith K F (f '' U) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have l := hd _ (hr x hx).1 _ (hr y hy).1
    rw [(hr x hx).2, (hr y hy).2] at l
    exact l
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  have hzero : volume (s ∩ f '' U) = 0 := measure_mono_null inter_subset_left hz
  have l := (hl.mono (inter_subset_right (s := s))).hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hausdorffMeasure_real, hzero, mul_zero] at l
  have hn := Measure.preimage_null_of_map_null hg.aemeasurable
    (hac (nonpos_iff_eq_zero.mp l))
  rw [Measure.map_apply hf hs, uniform01, Measure.restrict_apply' measurableSet_Ioo]
  rw [uniform01, Measure.restrict_apply' measurableSet_Ioo] at hn
  apply measure_mono_null _ hn
  intro x hx
  exact ⟨⟨f x, ⟨hx.1, x, hx.2, rfl⟩, he x hx.2⟩, hx.2⟩

private theorem interp_bound {g h : ℝ → ℝ}
    (hg : MonotoneOn g (Ioo 0 1)) (hh : MonotoneOn h (Ioo 0 1))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    let f := fun x => (1-t)*g x + t*h x
    ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      dist (g x) (g y) ≤ (1-t)⁻¹ * dist (f x) (f y) := by
  intro f
  have ordered (x) (hx : x ∈ Ioo (0 : ℝ) 1) (y) (hy : y ∈ Ioo (0 : ℝ) 1)
      (hxy : x ≤ y) : dist (g x) (g y) ≤ (1-t)⁻¹ * dist (f x) (f y) := by
    rw [le_inv_mul_iff₀ (sub_pos.mpr ht'), dist_comm, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hg hx hy hxy)), dist_comm, Real.dist_eq]
    apply le_trans _ (le_abs_self _)
    unfold f
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (hh hx hy hxy))]
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact ordered x hx y hy hxy
  · rw [dist_comm, dist_comm (f x)]
    exact ordered y hy x hx hyx

theorem compactIntervalQuantiles : IntervalSpec.compactIntervalQuantiles := by
  refine ⟨A056.Transport.intervalGeodesic, ?_⟩
  intro a b hab μ ν γ hγ hμ hν t
  letI lawProb (δ : Laws a b) : IsProbabilityMeasure (intervalLaw δ.law.toMeasure) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hac : intervalLaw (γ t).law.toMeasure ≪ volume := by
    rcases t.property.2.eq_or_lt with ht | ht
    · have e : t = ⟨1, by simp⟩ := Subtype.ext ht
      rw [e, hγ.2.1]
      exact hν
    obtain ⟨δ, _, uniq, _, interp⟩ :=
      (A056.Transport.intervalGeodesic a b hab).2.2.2 μ ν
    rw [uniq γ hγ, (interp t).1]
    have hm (ρ : Laws a b) : Measurable (Q ρ) := measurable_quantile _
    have hmono (ρ : Laws a b) : MonotoneOn (Q ρ) (Ioo 0 1) :=
      quantile_monotoneOn _
    refine ac_of_dist_bound _ (Q μ)
      ((measurable_const.mul (hm μ)).add (measurable_const.mul (hm ν))) (hm μ)
      ?_ ⟨(1-t.val)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr t.property.2)⟩
      (interp_bound (hmono μ) (hmono ν) t.property.1 ht)
    rw [Q, map_quantile]
    exact hμ
  obtain ⟨p, hp, he, _⟩ := OT.density_exists hac
  exact ⟨⟨p, hp, he⟩, quantile_derivative (intervalLaw (γ t).law.toMeasure)⟩

end A056.Transport
