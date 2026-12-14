import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShiftedSupport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus

import MathGenome.Internal.RiemannianGeometry01.Geo0701.ShortenedRegular
set_option autoImplicit false

namespace Geo0701.ShiftedSupport

open Set MeasureTheory
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.ExponentialData P202.ExponentialJacobiData P202.CutTimeData P202.CutPolarData P202.SecondVariationData
open Specs.Geo0701.ShortenedRegular Specs.Geo0701.ShiftedSupport
open Specs.Geo0701.LocalScalar Specs.Geo0701.LocalScalarCalculus
open P202.Geometry

universe u

private theorem length_on_subinterval
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    {a b l r : ℝ} (γ : ℝ → M) (η : PiecewiseC1Curve S l r) (hη : η.toFun = γ)
    (hγ : IsAffineGeodesicSegment C γ a b)
    (hunit : ∀ s ∈ Icc a b, tangentNorm g (γ s) (segmentTangent S γ a b s) = 1)
    (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
    length g η = r - l := by
  have hspeed : ∀ᵐ s ∂volume.restrict (Ioc l r), speed g γ s = 1 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' : s ∈ Ioo a b := ⟨hl.trans_lt hs.1, hs.2.trans_le hr⟩
    have hv := FirstVariation.segmentVelocity_eq_velocity hγ.1 zero_lt_one hs'
    change segmentTangent S γ a b s = velocity S γ s at hv
    simpa only [speed, hv] using hunit s (Ioo_subset_Icc_self hs')
  change (∫ s in l..r, speed g η.toFun s) = r - l
  rw [hη, intervalIntegral.integral_of_le hlr, integral_congr_ae hspeed]
  simp [Real.volume_real_Ioc_of_le hlr]

theorem shifted_support_conditional :
    shortened_regularType.{u} → shifted_supportType.{u} := by
  intro shortened n M _ _ S g hc C hC R hR F hF ε t hε hεt γ hne hγ hmin hunit
  dsimp only
  have ht := hε.trans hεt
  have hn : 0 < n := by
    by_contra! hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    have hx : γ t ∈ connectedComponent (γ 0) := by simp
    rw [LengthDistance.zero_dimension S] at hx
    exact hne hx
  obtain ⟨v, _, hexp, hshort, hcut⟩ :=
    shortened S g hc C hC R hR F hF hε hεt γ hγ hmin hunit
  have hpolar : (t - ε, v) ∈ polarDomain g F (γ ε) := ⟨sub_pos.mpr hεt, hcut⟩
  have hdiffeo := Geo0701.C0210Fixed.polar_diffeomorphism S g hn hc C hC R hR F hF (γ ε)
  have hx : γ t ∈ regularDomain g F (γ ε) := by
    simpa only [polarMap, hexp] using hdiffeo.1.mapsTo hpolar
  have hregular := Geo0701.C0210Fixed.distance_regular S g hn hc C hC R hR F hF (γ ε)
  have hsubdist {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ t) :
      lengthDistance g (γ l) (γ r) ≤ r - l := by
    obtain ⟨η, hη, _⟩ := MetricFoundation.restriction_exists γ l r hl hlr hr
    have hL := length_on_subinterval g C γ η (funext hη) hγ hunit hl hlr hr
    simpa only [hη, hL] using CompleteExponentialMinimizers.lengthDistance_le_length g η
  have hL : length g γ = t := by
    simpa only [sub_zero] using
      length_on_subinterval g C γ γ rfl hγ hunit le_rfl ht.le le_rfl
  have hdist : lengthDistance g (γ 0) (γ t) = t := by
    apply le_antisymm
    · simpa only [hL] using CompleteExponentialMinimizers.lengthDistance_le_length g γ
    · apply le_csInf
      · exact ⟨length g γ, 0, t, γ, rfl, rfl, rfl⟩
      · rintro L ⟨a, b, η, ha, hb, rfl⟩
        simpa only [hL] using hmin η ha hb
  refine ⟨⟨regularDomain g F (γ ε), hdiffeo.2.1, hx, ?_⟩, ?_, ?_, hdist, ?_⟩
  · intro y hy
    exact SmoothManifolds.ScalarContDiffAt.add
      (SmoothManifolds.ScalarContDiffAt.const ⊤ S.smoothStructure.val ε y)
      (hregular y hy).1
  · intro y
    have htri := CompleteExponentialMinimizers.lengthDistance_triangle g (γ 0) (γ ε) y
    have hpre := hsubdist le_rfl hε.le hεt.le
    linarith
  · rw [hshort]
    ring
  · obtain ⟨hsmooth, w, hw, _, _, hvnorm, hpair, _⟩ := hregular (γ t) hx
    let V := (tangentNorm g (γ ε) w)⁻¹ •
      castTangent S hw (fiberDifferential S F (γ ε) w w)
    let T := segmentTangent S γ 0 t t
    have htt : t ∈ Icc ε t := ⟨hεt.le, le_rfl⟩
    have hvel : P202.CurveConnectionData.HasVelocityWithinAt S γ (Icc ε t) t T :=
      ParallelTransport.hasVelocityWithinAt_mono
        (FirstVariation.segmentVelocity_spec hγ.1 zero_lt_one ⟨ht.le, le_rfl⟩)
        (Icc_subset_Icc_left hε.le)
    have hder := Geo0701.LocalScalarCalculus.curve_first_derivative
      (lengthDistance g (γ ε)) γ (Icc ε t) t hsmooth T hvel
    -- The triangle inequality and the length bounds force exact distance
    -- along the shortened segment. Its derivative at the right end is one.
    have htrace : EqOn (lengthDistance g (γ ε) ∘ γ) (fun s => s - ε) (Icc ε t) := by
      intro s hs
      change lengthDistance g (γ ε) (γ s) = s - ε
      have hupper := hsubdist hε.le hs.1 hs.2
      have htail := hsubdist (hε.le.trans hs.1) hs.2 le_rfl
      have htri := CompleteExponentialMinimizers.lengthDistance_triangle g (γ ε) (γ s) (γ t)
      linarith
    have hone : HasDerivWithinAt (fun s : ℝ => s - ε) 1 (Icc ε t) t :=
      ((hasDerivAt_id t).sub_const ε).hasDerivWithinAt
    have hder1 := (uniqueDiffOn_Icc hεt t htt).eq_deriv _
      (hder.congr (fun s hs => (htrace hs).symm) (htrace htt).symm) hone
    have hVT : pairing g (γ t) V T = 1 := (hpair T).trans hder1
    have hTV : pairing g (γ t) T V = 1 := (g.symmetric (γ t) T V).trans hVT
    have hVV := SmoothMetrics.tangentNorm_sq g (γ t) V
    have hTT := SmoothMetrics.tangentNorm_sq g (γ t) T
    change tangentNorm g (γ t) V = 1 at hvnorm
    rw [hvnorm, one_pow] at hVV
    rw [show tangentNorm g (γ t) T = 1 from hunit t ⟨ht.le, le_rfl⟩, one_pow] at hTT
    have heq : V = T := by
      apply sub_eq_zero.mp
      by_contra h
      have hpos := g.positive (γ t) (V - T) h
      change 0 < pairing g (γ t) (V - T) (V - T) at hpos
      let B := pairing g (γ t)
      change 0 < B (V - T) (V - T) at hpos
      rw [LinearMap.BilinForm.sub_left (B₁ := B) V T (V - T),
        LinearMap.BilinForm.sub_right (B₁ := B) V V T,
        LinearMap.BilinForm.sub_right (B₁ := B) T V T] at hpos
      change 0 < pairing g (γ t) V V - pairing g (γ t) V T -
        (pairing g (γ t) T V - pairing g (γ t) T T) at hpos
      linarith
    intro X
    rw [show (fun y => ε + lengthDistance g (γ ε) y) =
      (fun y => lengthDistance g (γ ε) y + ε) from funext fun _ => add_comm _ _,
      (Geo0701.LocalScalarCalculus.add_constant g C _ _ ε hsmooth).1]
    exact (hpair X).symm.trans (congrArg (fun W => pairing g (γ t) W X) heq)

end Geo0701.ShiftedSupport

universe v8_closure_f9981b00e40e1e70_u0
theorem _root_.«Geo0701».«ShiftedSupport».«shifted_support» : _root_.«Specs».«Geo0701».«ShiftedSupport».«shifted_supportType».{v8_closure_f9981b00e40e1e70_u0} :=
  @_root_.«Geo0701».«ShiftedSupport».«shifted_support_conditional».{v8_closure_f9981b00e40e1e70_u0} (@_root_.«Geo0701».«ShortenedRegular».«shortened_regular».{v8_closure_f9981b00e40e1e70_u0})
