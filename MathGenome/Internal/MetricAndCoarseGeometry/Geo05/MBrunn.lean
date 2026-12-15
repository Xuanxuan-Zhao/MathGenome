import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCDIntegrals
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MUniformSets
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEntropySupport
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MBrunn

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace Geo05

universe u

theorem pairDistance_extrema {X : Type u} [MetricSpace X] {A₀ A₁ : Set X}
    (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁) (hne₀ : A₀.Nonempty) (hne₁ : A₁.Nonempty) :
    let R := (fun z : X × X => dist z.1 z.2) '' (A₀ ×ˢ A₁)
    IsLeast R (sInf R) ∧ IsGreatest R (sSup R) := by
  let f : X × X → ℝ := fun z => dist z.1 z.2
  have hc : IsCompact (f '' (A₀ ×ˢ A₁)) :=
    (hA₀.prod hA₁).image (continuous_fst.dist continuous_snd)
  have hne := (hne₀.prod hne₁).image f
  obtain ⟨a, ha⟩ := hc.exists_isLeast hne
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hne
  change IsLeast (f '' (A₀ ×ˢ A₁)) (sInf (f '' (A₀ ×ˢ A₁))) ∧
    IsGreatest (f '' (A₀ ×ˢ A₁)) (sSup (f '' (A₀ ×ˢ A₁)))
  rw [ha.csInf_eq, hb.csSup_eq]
  exact ⟨ha, hb⟩

private theorem measureReal_rpow_pos {X : Type u} [MeasurableSpace X]
    (m : ProbabilityMeasure X) {A : Set X} (hA : 0 < m.toMeasure A) (p : ℝ) :
    0 < m.toMeasure.real A ^ p :=
  Real.rpow_pos_of_pos (ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)) _

/-- D03.04, the Brunn–Minkowski inequality for compact endpoint sets. -/
theorem brunnMinkowski {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (K N : ℝ) (m : ProbabilityMeasure X) (hCD : CD K N m)
    {A₀ A₁ : Set X} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hm₀ : 0 < m.toMeasure A₀) (hm₁ : 0 < m.toMeasure A₁)
    (N' : ℝ) (hNN' : N ≤ N') (t : I) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    let R := (fun z : X × X => dist z.1 z.2) '' (A₀ ×ˢ A₁)
    let a := sInf R
    let b := sSup R
    (⨅ r : Icc a b, MDistortion.tau K N' (1 - (t : ℝ)) r) *
        ENNReal.ofReal (m.toMeasure.real A₀ ^ (1 / N')) +
      (⨅ r : Icc a b, MDistortion.tau K N' (t : ℝ) r) *
        ENNReal.ofReal (m.toMeasure.real A₁ ^ (1 / N')) ≤
      ENNReal.ofReal (m.toMeasure.real (intermediateSet A₀ A₁ t) ^ (1 / N')) := by
  let R := (fun z : X × X => dist z.1 z.2) '' (A₀ ×ˢ A₁)
  let J := Icc (sInf R) (sSup R)
  let C₀ := ⨅ r : J, MDistortion.tau K N' (1 - (t : ℝ)) r
  let C₁ := ⨅ r : J, MDistortion.tau K N' (t : ℝ) r
  let w₀ := ENNReal.ofReal (m.toMeasure.real A₀ ^ (1 / N'))
  let w₁ := ENNReal.ofReal (m.toMeasure.real A₁ ^ (1 / N'))
  let μ₀ := uniformOn m A₀ hm₀.ne'
  let μ₁ := uniformOn m A₁ hm₁.ne'
  have hac₀ : μ₀.toMeasure ≪ m.toMeasure := uniformOn_absolutelyContinuous m A₀ hm₀.ne'
  have hac₁ : μ₁.toMeasure ≪ m.toMeasure := uniformOn_absolutelyContinuous m A₁ hm₁.ne'
  have hN' : 1 < N' := hCD.2.2.2.1.trans_le hNN'
  obtain ⟨plan, hplan⟩ := hCD.2.2.2.2 μ₀ μ₁ hac₀ hac₁
  let q := endpointLaw plan
  have hq : q ∈ couplings μ₀ μ₁ := hplan.1.1
  have hq₀ : q.map Prod.fst = μ₀ := hq.1
  have hq₁ : q.map Prod.snd = μ₁ := hq.2
  obtain ⟨he₀, he₁⟩ := endpointLaw_marginals plan
  have hμ₀ : timeMarginal 0 plan = μ₀ := he₀.symm.trans hq₀
  have hμ₁ : timeMarginal 1 plan = μ₁ := he₁.symm.trans hq₁
  have hmem := endpointLaw_ae_mem m hm₀.ne' hm₁.ne' hA₀.measurableSet hA₁.measurableSet
    plan hμ₀ hμ₁
  have hpow := endpointLaw_ae_reciprocalDensity m hm₀.ne' hm₁.ne'
    hA₀.measurableSet hA₁.measurableSet plan hμ₀ hμ₁ N' hN'
  rw [hμ₀, hμ₁] at hpow
  have hdensity := endpointDensitiesPosFinite m μ₀ μ₁ q hq hac₀ hac₁
  have hne₀ : A₀.Nonempty := by
    by_contra hn
    exact hm₀.ne' (by rw [not_nonempty_iff_eq_empty.mp hn, measure_empty])
  have hne₁ : A₁.Nonempty := by
    by_contra hn
    exact hm₁.ne' (by rw [not_nonempty_iff_eq_empty.mp hn, measure_empty])
  obtain ⟨ha, hb⟩ := pairDistance_extrema hA₀ hA₁ hne₀ hne₁
  have hlower : C₀ * w₀ + C₁ * w₁ ≤ cdIntegral K N' t m μ₀ μ₁ q := by
    unfold cdIntegral
    calc
      C₀ * w₀ + C₁ * w₁ = ∫⁻ _ : X × X, (C₀ * w₀ + C₁ * w₁) ∂q.toMeasure := by
        rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hmem, hpow, hdensity] with z hz hp hd
        have hzR : dist z.1 z.2 ∈ R := ⟨z, hz, rfl⟩
        let r : J := ⟨dist z.1 z.2, ha.2 hzR, hb.2 hzR⟩
        have hpos₀ : 0 < entropyDensity μ₀.toMeasure m.toMeasure z.1 :=
          ENNReal.toReal_pos hd.1.1.ne' hd.1.2.ne
        have hpos₁ : 0 < entropyDensity μ₁.toMeasure m.toMeasure z.2 :=
          ENNReal.toReal_pos hd.2.1.ne' hd.2.2.ne
        simp only [reciprocalDensity, ite_eq_left hpos₀, ite_eq_left hpos₁, hp.1, hp.2]
        exact add_le_add (mul_le_mul_left (iInf_le _ r) w₀)
          (mul_le_mul_left (iInf_le _ r) w₁)
  have htmem := timeMarginal_ae_mem m hm₀.ne' hm₁.ne' hA₀ hA₁ plan hμ₀ hμ₁ t
  have hnull : (timeMarginal t plan).toMeasure (intermediateSet A₀ A₁ t)ᶜ = 0 :=
    mem_ae_iff.mp htmem
  have hEntropy := powerEntropy_le_measureReal_rpow_of_carried
    (timeMarginal t plan).toMeasure m.toMeasure (intermediateSet A₀ A₁ t)
    (isCompact_intermediateSet hA₀ hA₁ t).measurableSet hnull N' hN'
  exact hlower.trans ((hplan.2 N' hNN' t ht₀ ht₁).trans (ENNReal.ofReal_le_ofReal hEntropy))

private theorem coeff_lt_top_of_mul_le_ofReal {c w : ℝ≥0∞} (hw : w ≠ 0) {M : ℝ}
    (h : c * w ≤ ENNReal.ofReal M) : c < ⊤ := by
  refine lt_top_iff_ne_top.mpr ?_
  intro hc
  rw [hc, ENNReal.top_mul hw] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

/-- In the extended-valued inequality a positive endpoint mass excludes an
infinite coefficient infimum. -/
theorem brunnMinkowski_infima_lt_top : _root_.Specs.Geo05.MBrunn.brunnMinkowski_infima_lt_top := by
  intro X _ _ _ _ K N m hCD A₀ A₁ hA₀ hA₁ hm₀ hm₁ N' hNN' t ht₀ ht₁
  have h := brunnMinkowski K N m hCD hA₀ hA₁ hm₀ hm₁ N' hNN' t ht₀ ht₁
  dsimp only at h ⊢
  refine ⟨coeff_lt_top_of_mul_le_ofReal ?_ (le_self_add.trans h),
    coeff_lt_top_of_mul_le_ofReal ?_ (le_add_self.trans h)⟩
  · exact (ENNReal.ofReal_pos.mpr (measureReal_rpow_pos m hm₀ (1 / N'))).ne'
  · exact (ENNReal.ofReal_pos.mpr (measureReal_rpow_pos m hm₁ (1 / N'))).ne'

end Geo05
