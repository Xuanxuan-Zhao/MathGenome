import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.MarcinkiewiczCore
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Interpolation.Marcinkiewicz

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

universe u v w

namespace AN06.Interpolation

open ExpandedFA.Interpolation ExpandedFA.Interpolation.MarcinkiewiczSpec
open MarcinkiewiczCoreSpec

theorem marcinkiewicz_sum : SumInterpolation.{u,v,w} := by
  intro p₀ p₁ p C₀ C₁ hp₀ h₀ h₁
  obtain ⟨_, hpTop, hr₀, hr₀p, hcoord₀, hcoord⟩ :=
    marcinkiewicz_exponent_coordinates p₀ p₁ p hp₀ h₀ h₁
  have hr₀pos : 0 < p₀.toReal := zero_lt_one.trans_le hr₀
  by_cases hp₁Top : p₁ = ∞
  · subst p₁
    obtain ⟨K, hK⟩ := marcinkiewicz_infinity.{u,v,w} p₀.toReal p.toReal C₀ C₁ hr₀ hr₀p
    refine ⟨K, ?_⟩
    intro X Y 𝕜 instX instY inst𝕜 μ ν T hs hw₀ hw₁ f hf
    have hbound := @hK X Y 𝕜 instX instY inst𝕜 μ ν T
    rw [hcoord₀, hcoord] at hbound
    refine ⟨?_, hbound hs hw₀ hw₁ f hf⟩
    have hf' : MemLp f (ENNReal.ofReal p.toReal) μ := hcoord.symm ▸ hf
    simpa only [hcoord₀] using memLp_sumDomain_top hr₀pos hr₀p.le hf'
  · have hpr₁ : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hpTop hp₁Top).2 h₁
    have hcoord₁ := ENNReal.ofReal_toReal hp₁Top
    obtain ⟨K, hK⟩ :=
      marcinkiewicz_finite.{u,v,w} p₀.toReal p₁.toReal p.toReal C₀ C₁ hr₀ hr₀p hpr₁
    refine ⟨K, ?_⟩
    intro X Y 𝕜 instX instY inst𝕜 μ ν T hs hw₀ hw₁ f hf
    have hbound := @hK X Y 𝕜 instX instY inst𝕜 μ ν T
    rw [hcoord₀, hcoord₁, hcoord] at hbound
    refine ⟨?_, hbound hs hw₀ hw₁ f hf⟩
    have hf' : MemLp f (ENNReal.ofReal p.toReal) μ := hcoord.symm ▸ hf
    simpa only [hcoord₀, hcoord₁] using memLp_sumDomain hr₀pos hr₀p.le hpr₁.le hf'

/-- Representatives of the two truncations give the additive decomposition
in the initial subspace, and hence the norm inequality for the images. -/
private theorem norm_image_le_of_truncations
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    {μ : Measure X} {ν : Measure Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {D : Submodule 𝕜 (Lp 𝕜 p μ)} (T : D →ₗ[𝕜] (Y →ₘ[ν] 𝕜))
    {a : ℝ} {f g h : D}
    (hg : (g.1 : X → 𝕜) =ᵐ[μ] highPart a (f.1 : X → 𝕜))
    (hh : (h.1 : X → 𝕜) =ᵐ[μ] lowPart a (f.1 : X → 𝕜)) :
    ∀ᵐ y ∂ν, ‖T f y‖ ≤ ‖T g y‖ + ‖T h y‖ := by
  have hsplit : g + h = f := by
    apply Subtype.ext
    apply Lp.ext
    change ((g.1 + h.1 : Lp 𝕜 p μ) : X → 𝕜) =ᵐ[μ] (f.1 : X → 𝕜)
    have hparts : highPart a (f.1 : X → 𝕜) + lowPart a (f.1 : X → 𝕜) =ᵐ[μ]
        (f.1 : X → 𝕜) := by
      rw [highPart_add_lowPart]
    exact (Lp.coeFn_add g.1 h.1).trans ((hg.add hh).trans hparts)
  have himage : T f = T g + T h := by rw [← map_add, hsplit]
  have hae : (T f : Y → 𝕜) =ᵐ[ν] (T g : Y → 𝕜) + (T h : Y → 𝕜) := by
    rw [himage]
    exact AEEqFun.coeFn_add _ _
  filter_upwards [hae] with y hy
  rw [hy]
  exact norm_add_le _ _

/-- Take the level-set bound from an endpoint estimate, replacing the
representative of the input by an almost-everywhere equal truncation. -/
private theorem distribution_le_of_endpoint_congr
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    {μ : Measure X} {ν : Measure Y} {f g : X → 𝕜} {v : Y → 𝕜}
    {r t : ℝ} {C : ℝ≥0} (hf : AEStronglyMeasurable f μ) (hfg : f =ᵐ[μ] g)
    (hr : 0 < r) (hw : endpointEstimate μ ν (ENNReal.ofReal r) C f v)
    (ht : 0 < t) :
    distribution ν v t ≤ ENNReal.ofReal t ^ (-r) * (C : ℝ≥0∞) ^ r *
      (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) := by
  have hmoment : (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) = ∫⁻ x, ‖g x‖ₑ ^ r ∂μ :=
    lintegral_congr_ae (hfg.fun_comp fun z => ‖z‖ₑ ^ r)
  rw [← hmoment]
  exact distribution_le_of_endpointEstimate hf hr hw ht

theorem marcinkiewicz_initial : InitialDomainInterpolation.{u,v,w} := by
  intro p₀ p₁ p hpFact C₀ C₁ hp₀ h₀ h₁
  obtain ⟨_, hpTop, hr₀, hr₀p, hcoord₀, hcoord⟩ :=
    marcinkiewicz_exponent_coordinates p₀ p₁ p hp₀ h₀ h₁
  have hr₀pos : 0 < p₀.toReal := zero_lt_one.trans_le hr₀
  by_cases hp₁Top : p₁ = ∞
  · subst p₁
    refine ⟨infinityInterpolationConstant p₀.toReal p.toReal C₀ C₁, ?_⟩
    intro X Y 𝕜 _ _ _ μ ν D T hstable hw₀ hw₁ f
    rw [← hcoord₀] at hw₀
    have hf : MemLp (f.1 : X → 𝕜) (ENNReal.ofReal p.toReal) μ := by
      rw [hcoord]
      exact Lp.memLp f.1
    have hstrong := strongType_of_distribution_truncation_bound_top hr₀pos hr₀p
      hf (T f).aestronglyMeasurable C₀ C₁ ?_
    · simpa only [hcoord] using hstrong
    · intro t ht
      let a := infinityTruncationScale C₁ * t
      have ha : 0 < a := mul_pos (infinityTruncationScale_pos C₁) ht
      obtain ⟨g, h, hg, hh⟩ := hstable f a ha
      have hgMem := (memLp_congr_ae hg).2 (highPart_memLp ha hr₀pos hr₀p.le hf)
      have hlowBound : eLpNorm (h.1 : X → 𝕜) ∞ μ ≤ ENNReal.ofReal a := by
        rw [eLpNorm_congr_ae hh]
        exact lowPart_eLpNorm_top_le hf.aestronglyMeasurable ha.le
      have hhMem : MemLp (h.1 : X → 𝕜) ∞ μ :=
        hlowBound.trans_lt ENNReal.ofReal_lt_top
      have hlowImage := ae_norm_le_of_endpointEstimate_top
        (T h).aestronglyMeasurable (hw₁ h hhMem) ha.le hlowBound
      have hsmall := infinityTruncationScale_small C₁ ht
      have hadd := norm_image_le_of_truncations T hg hh
      exact (distribution_le_of_low_bound hadd (hlowImage.mono fun _ hy => hy.trans hsmall)).trans
        (distribution_le_of_endpoint_congr hgMem.aestronglyMeasurable hg
          hr₀pos (hw₀ g hgMem) (half_pos ht))
  · have hpr₁ : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hpTop hp₁Top).2 h₁
    have hcoord₁ := ENNReal.ofReal_toReal hp₁Top
    have hppos := hr₀pos.trans hr₀p
    refine ⟨finiteInterpolationConstant p₀.toReal p₁.toReal p.toReal C₀ C₁, ?_⟩
    intro X Y 𝕜 _ _ _ μ ν D T hstable hw₀ hw₁ f
    rw [← hcoord₀] at hw₀
    rw [← hcoord₁] at hw₁
    have hf : MemLp (f.1 : X → 𝕜) (ENNReal.ofReal p.toReal) μ := by
      rw [hcoord]
      exact Lp.memLp f.1
    have hstrong := strongType_of_distribution_truncation_bound C₀ C₁ hr₀pos hr₀p hpr₁
      hf (T f).aestronglyMeasurable ?_
    · simpa only [hcoord] using hstrong
    · intro t ht
      obtain ⟨g, h, hg, hh⟩ := hstable f t ht
      have hgMem := (memLp_congr_ae hg).2 (highPart_memLp ht hr₀pos hr₀p.le hf)
      have hhMem := (memLp_congr_ae hh).2 (lowPart_memLp ht hppos hpr₁.le hf)
      exact (distribution_le_add (norm_image_le_of_truncations T hg hh) t).trans
        (add_le_add
          (distribution_le_of_endpoint_congr hgMem.aestronglyMeasurable hg
            hr₀pos (hw₀ g hgMem) (half_pos ht))
          (distribution_le_of_endpoint_congr hhMem.aestronglyMeasurable hh
            (hppos.trans hpr₁) (hw₁ h hhMem) (half_pos ht)))

end AN06.Interpolation
