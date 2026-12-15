import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCD
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadon
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCoefficients
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCDIntegrals

open MeasureTheory unitInterval
open scoped ENNReal

namespace Geo05

universe u

private theorem coupling_marginals {X : Type u} [MeasurableSpace X]
    {m₀ m₁ : ProbabilityMeasure X} {q : ProbabilityMeasure (X × X)}
    (hq : q ∈ couplings m₀ m₁) :
    q.toMeasure.map Prod.fst = m₀.toMeasure ∧ q.toMeasure.map Prod.snd = m₁.toMeasure := by
  change q.map Prod.fst = m₀ ∧ q.map Prod.snd = m₁ at hq
  exact ⟨congrArg ProbabilityMeasure.toMeasure hq.1, congrArg ProbabilityMeasure.toMeasure hq.2⟩

theorem endpointDensitiesPosFinite :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    q ∈ couplings μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ᵐ z ∂q.toMeasure,
      (0 < μ₀.toMeasure.rnDeriv m.toMeasure z.1 ∧ μ₀.toMeasure.rnDeriv m.toMeasure z.1 < ⊤) ∧
      (0 < μ₁.toMeasure.rnDeriv m.toMeasure z.2 ∧ μ₁.toMeasure.rnDeriv m.toMeasure z.2 < ⊤) := by
  intro X _ _ _ _ m μ₀ μ₁ q hq hμ₀ hμ₁
  have ⟨h₀, h₁⟩ := coupling_marginals hq
  have hpos (μ : ProbabilityMeasure X) (hμ : μ.toMeasure ≪ m.toMeasure) :
      ∀ᵐ x ∂μ.toMeasure, 0 < μ.toMeasure.rnDeriv m.toMeasure x ∧
        μ.toMeasure.rnDeriv m.toMeasure x < ⊤ :=
    (Measure.rnDeriv_pos hμ).and (hμ.ae_le (μ.toMeasure.rnDeriv_lt_top m.toMeasure))
  exact (ae_of_ae_map measurable_fst.aemeasurable (by rw [h₀]; exact hpos μ₀ hμ₀)).and
    (ae_of_ae_map measurable_snd.aemeasurable (by rw [h₁]; exact hpos μ₁ hμ₁))

theorem cdIntegrandMeasurable :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X),
    Measurable (fun z : X × X =>
      MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2) *
        reciprocalDensity N μ₀.toMeasure m.toMeasure z.1 +
      MDistortion.tau K N (t : ℝ) (dist z.1 z.2) *
        reciprocalDensity N μ₁.toMeasure m.toMeasure z.2) := by
  intro X _ _ _ _ K N t m μ₀ μ₁
  exact (((MCoefficients.tau_measurable K N (1 - (t : ℝ))).comp measurable_dist).mul
    ((reciprocalDensity_measurable N μ₀.toMeasure m.toMeasure).comp measurable_fst)).add
    (((MCoefficients.tau_measurable K N (t : ℝ)).comp measurable_dist).mul
      ((reciprocalDensity_measurable N μ₁.toMeasure m.toMeasure).comp measurable_snd))

theorem cdIntegralVersions :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    q ∈ couplings μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ (ρ₀ ρ₁ g₀ g₁ : X → ℝ≥0∞),
    ρ₀ =ᵐ[m.toMeasure] μ₀.toMeasure.rnDeriv m.toMeasure →
    ρ₁ =ᵐ[m.toMeasure] μ₁.toMeasure.rnDeriv m.toMeasure →
    (∀ x, 0 < ρ₀ x → ρ₀ x < ⊤ → g₀ x = ENNReal.ofReal ((ρ₀ x).toReal ^ (-(1 / N)))) →
    (∀ x, 0 < ρ₁ x → ρ₁ x < ⊤ → g₁ x = ENNReal.ofReal ((ρ₁ x).toReal ^ (-(1 / N)))) →
    let f := fun z : X × X =>
      MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2) * g₀ z.1 +
      MDistortion.tau K N (t : ℝ) (dist z.1 z.2) * g₁ z.2
    AEMeasurable f q.toMeasure ∧ (∫⁻ z, f z ∂q.toMeasure) = cdIntegral K N t m μ₀ μ₁ q := by
  intro X _ _ _ _ K N t m μ₀ μ₁ q hq hμ₀ hμ₁ ρ₀ ρ₁ g₀ g₁ hρ₀ hρ₁ hg₀ hg₁
  have ⟨h₀, h₁⟩ := coupling_marginals hq
  have hversion (μ : ProbabilityMeasure X) (hμ : μ.toMeasure ≪ m.toMeasure)
      (ρ g : X → ℝ≥0∞) (hρ : ρ =ᵐ[m.toMeasure] μ.toMeasure.rnDeriv m.toMeasure)
      (hg : ∀ x, 0 < ρ x → ρ x < ⊤ → g x = ENNReal.ofReal ((ρ x).toReal ^ (-(1 / N)))) :
      g =ᵐ[μ.toMeasure] reciprocalDensity N μ.toMeasure m.toMeasure := by
    filter_upwards [hμ.ae_le hρ, entropyDensity_pos_ae μ.toMeasure m.toMeasure hμ,
      Measure.rnDeriv_pos hμ] with x hx hpos hrn
    rw [hg x (hx.symm ▸ hrn) (hx.symm ▸ hpos.2), hx, reciprocalDensity, ite_eq_left hpos.1]
    rfl
  have heq₀ : g₀ =ᵐ[q.toMeasure.map Prod.fst] reciprocalDensity N μ₀.toMeasure m.toMeasure := by
    rw [h₀]
    exact hversion μ₀ hμ₀ ρ₀ g₀ hρ₀ hg₀
  have heq₁ : g₁ =ᵐ[q.toMeasure.map Prod.snd] reciprocalDensity N μ₁.toMeasure m.toMeasure := by
    rw [h₁]
    exact hversion μ₁ hμ₁ ρ₁ g₁ hρ₁ hg₁
  have heq :
      (fun z : X × X => MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2) * g₀ z.1 +
        MDistortion.tau K N (t : ℝ) (dist z.1 z.2) * g₁ z.2) =ᵐ[q.toMeasure]
      (fun z => MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2) *
        reciprocalDensity N μ₀.toMeasure m.toMeasure z.1 +
        MDistortion.tau K N (t : ℝ) (dist z.1 z.2) *
        reciprocalDensity N μ₁.toMeasure m.toMeasure z.2) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable heq₀,
      ae_of_ae_map measurable_snd.aemeasurable heq₁] with z hz₀ hz₁
    simp only [hz₀, hz₁]
  exact ⟨(cdIntegrandMeasurable K N t m μ₀ μ₁).aemeasurable.congr heq.symm,
    lintegral_congr_ae heq⟩

theorem integralEndpointReciprocal :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (N : ℝ) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    1 < N → q ∈ couplings μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    let f₀ := fun z : X × X => (reciprocalDensity N μ₀.toMeasure m.toMeasure z.1).toReal
    let f₁ := fun z : X × X => (reciprocalDensity N μ₁.toMeasure m.toMeasure z.2).toReal
    (Integrable f₀ q.toMeasure ∧
      (∫ z, f₀ z ∂q.toMeasure) = ∫ x, entropyDensity μ₀.toMeasure m.toMeasure x ^ (1 - 1 / N) ∂m.toMeasure) ∧
    (Integrable f₁ q.toMeasure ∧
      (∫ z, f₁ z ∂q.toMeasure) = ∫ x, entropyDensity μ₁.toMeasure m.toMeasure x ^ (1 - 1 / N) ∂m.toMeasure) := by
  intro X _ _ _ _ N m μ₀ μ₁ q hN hq hμ₀ hμ₁
  have ⟨h₀, h₁⟩ := coupling_marginals hq
  have hterm (μ : ProbabilityMeasure X) (hμ : μ.toMeasure ≪ m.toMeasure)
      (proj : X × X → X) (hproj : Measurable proj)
      (hmap : q.toMeasure.map proj = μ.toMeasure) :
      Integrable (fun z => (reciprocalDensity N μ.toMeasure m.toMeasure (proj z)).toReal) q.toMeasure ∧
      (∫ z, (reciprocalDensity N μ.toMeasure m.toMeasure (proj z)).toReal ∂q.toMeasure) =
        ∫ x, entropyDensity μ.toMeasure m.toMeasure x ^ (1 - 1 / N) ∂m.toMeasure := by
    have hNpos : 0 < N := zero_lt_one.trans hN
    have hp : 0 < 1 - 1 / N := sub_pos.mpr ((div_lt_one hNpos).mpr hN)
    have hp' : 1 - 1 / N < 1 := sub_lt_self _ (one_div_pos.mpr hNpos)
    have hr :
        (fun x => (reciprocalDensity N μ.toMeasure m.toMeasure x).toReal) =ᵐ[μ.toMeasure]
        (fun x => entropyDensity μ.toMeasure m.toMeasure x ^ ((1 - 1 / N) - 1)) := by
      filter_upwards [entropyDensity_pos_ae μ.toMeasure m.toMeasure hμ] with x hx
      have hexp : 1 - 1 / N - 1 = -(1 / N) := by ring
      simp only [reciprocalDensity, ite_eq_left hx.1, hexp,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hx.1.le _)]
    obtain ⟨hi, he⟩ := integral_entropyDensity_rpow_sub_one_congr
      μ.toMeasure m.toMeasure hμ (1 - 1 / N) hp hp' hr
    have hi' : Integrable (fun x => (reciprocalDensity N μ.toMeasure m.toMeasure x).toReal)
        (q.toMeasure.map proj) := by
      rw [hmap]
      exact hi
    exact ⟨hi'.comp_measurable hproj, (integral_map hproj.aemeasurable
      hi'.aestronglyMeasurable).symm.trans (by rw [hmap]; exact he)⟩
  exact ⟨hterm μ₀ hμ₀ Prod.fst measurable_fst h₀,
    hterm μ₁ hμ₁ Prod.snd measurable_snd h₁⟩

theorem cdIntegralBounded :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    1 < N → 0 < (t : ℝ) → (t : ℝ) < 1 →
    q ∈ couplings μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ C₀ C₁ : ℝ≥0∞, C₀ < ⊤ → C₁ < ⊤ →
    (∀ᵐ z ∂q.toMeasure, MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2) ≤ C₀) →
    (∀ᵐ z ∂q.toMeasure, MDistortion.tau K N (t : ℝ) (dist z.1 z.2) ≤ C₁) →
    let f₀ := fun z : X × X => (MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2)).toReal *
      (reciprocalDensity N μ₀.toMeasure m.toMeasure z.1).toReal
    let f₁ := fun z : X × X => (MDistortion.tau K N (t : ℝ) (dist z.1 z.2)).toReal *
      (reciprocalDensity N μ₁.toMeasure m.toMeasure z.2).toReal
    Integrable f₀ q.toMeasure ∧ Integrable f₁ q.toMeasure ∧
      cdIntegral K N t m μ₀ μ₁ q =
        ENNReal.ofReal ((∫ z, f₀ z ∂q.toMeasure) + ∫ z, f₁ z ∂q.toMeasure) := by
  intro X _ _ _ _ K N t m μ₀ μ₁ q hN _ _ hq hμ₀ hμ₁ C₀ C₁ hC₀ hC₁ hle₀ hle₁
  obtain ⟨⟨hi₀, _⟩, ⟨hi₁, _⟩⟩ := integralEndpointReciprocal N m μ₀ μ₁ q hN hq hμ₀ hμ₁
  let a₀ := fun z : X × X => MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2)
  let a₁ := fun z : X × X => MDistortion.tau K N (t : ℝ) (dist z.1 z.2)
  let b₀ := fun z : X × X => reciprocalDensity N μ₀.toMeasure m.toMeasure z.1
  let b₁ := fun z : X × X => reciprocalDensity N μ₁.toMeasure m.toMeasure z.2
  have hbfin (μ : ProbabilityMeasure X) (x : X) :
      reciprocalDensity N μ.toMeasure m.toMeasure x ≠ ⊤ := by
    by_cases hx : 0 < entropyDensity μ.toMeasure m.toMeasure x <;> simp [reciprocalDensity, hx]
  have hweighted {a b : X × X → ℝ≥0∞} (ha : Measurable a)
      (hb : Integrable (fun z => (b z).toReal) q.toMeasure)
      {C : ℝ≥0∞} (hC : C < ⊤) (hle : ∀ᵐ z ∂q.toMeasure, a z ≤ C) :
      Integrable (fun z => (a z).toReal * (b z).toReal) q.toMeasure := by
    apply (hb.const_mul C.toReal).mono_nonneg (ha.ennreal_toReal.aestronglyMeasurable.mul
      hb.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · filter_upwards [hle] with z hz
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC.ne hz) ENNReal.toReal_nonneg
  have hw₀ := hweighted (a := a₀) (b := b₀)
    ((MCoefficients.tau_measurable K N (1 - (t : ℝ))).comp measurable_dist) hi₀ hC₀ hle₀
  have hw₁ := hweighted (a := a₁) (b := b₁)
    ((MCoefficients.tau_measurable K N (t : ℝ)).comp measurable_dist) hi₁ hC₁ hle₁
  refine ⟨hw₀, hw₁, ?_⟩
  let f₀ := fun z => (a₀ z).toReal * (b₀ z).toReal
  let f₁ := fun z => (a₁ z).toReal * (b₁ z).toReal
  change (∫⁻ z, a₀ z * b₀ z + a₁ z * b₁ z ∂q.toMeasure) =
    ENNReal.ofReal ((∫ z, f₀ z ∂q.toMeasure) + ∫ z, f₁ z ∂q.toMeasure)
  have hnon₀ (z) : 0 ≤ f₀ z := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hnon₁ (z) : 0 ≤ f₁ z := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum := ofReal_integral_eq_lintegral_ofReal (hw₀.add hw₁)
    (Filter.Eventually.of_forall fun z => add_nonneg (hnon₀ z) (hnon₁ z))
  simp only [Pi.add_apply] at hsum
  rw [← integral_add hw₀ hw₁, hsum]
  apply lintegral_congr_ae
  filter_upwards [hle₀, hle₁] with z hz₀ hz₁
  rw [ENNReal.ofReal_add (hnon₀ z) (hnon₁ z)]
  change _ = ENNReal.ofReal ((a₀ z).toReal * (b₀ z).toReal) +
    ENNReal.ofReal ((a₁ z).toReal * (b₁ z).toReal)
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (hz₀.trans_lt hC₀).ne (hbfin μ₀ z.1)),
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (hz₁.trans_lt hC₁).ne (hbfin μ₁ z.2))]

theorem cdIntegralContinuous :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    1 < N → 0 < (t : ℝ) → (t : ℝ) < 1 →
    q ∈ couplings μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ (φ₀ φ₁ : X × X → ℝ), Continuous φ₀ → Continuous φ₁ →
    (∀ᵐ z ∂q.toMeasure, 0 ≤ φ₀ z ∧
      ENNReal.ofReal (φ₀ z) = MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2)) →
    (∀ᵐ z ∂q.toMeasure, 0 ≤ φ₁ z ∧
      ENNReal.ofReal (φ₁ z) = MDistortion.tau K N (t : ℝ) (dist z.1 z.2)) →
    let f₀ := fun z : X × X => φ₀ z * (reciprocalDensity N μ₀.toMeasure m.toMeasure z.1).toReal
    let f₁ := fun z : X × X => φ₁ z * (reciprocalDensity N μ₁.toMeasure m.toMeasure z.2).toReal
    Integrable f₀ q.toMeasure ∧ Integrable f₁ q.toMeasure ∧
      cdIntegral K N t m μ₀ μ₁ q =
        ENNReal.ofReal ((∫ z, f₀ z ∂q.toMeasure) + ∫ z, f₁ z ∂q.toMeasure) := by
  intro X _ _ _ _ K N t m μ₀ μ₁ q hN ht ht' hq hμ₀ hμ₁ φ₀ φ₁ hφ₀ hφ₁ heq₀ heq₁
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hφ₀).bddAbove
  obtain ⟨C₁, hC₁⟩ := (isCompact_range hφ₁).bddAbove
  have hle₀ : ∀ᵐ z ∂q.toMeasure,
      MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2) ≤ ENNReal.ofReal C₀ := by
    filter_upwards [heq₀] with z hz
    rw [← hz.2]
    exact ENNReal.ofReal_le_ofReal (hC₀ (Set.mem_range_self z))
  have hle₁ : ∀ᵐ z ∂q.toMeasure,
      MDistortion.tau K N (t : ℝ) (dist z.1 z.2) ≤ ENNReal.ofReal C₁ := by
    filter_upwards [heq₁] with z hz
    rw [← hz.2]
    exact ENNReal.ofReal_le_ofReal (hC₁ (Set.mem_range_self z))
  obtain ⟨hi₀, hi₁, he⟩ := cdIntegralBounded K N t m μ₀ μ₁ q hN ht ht' hq hμ₀ hμ₁
    (ENNReal.ofReal C₀) (ENNReal.ofReal C₁) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hle₀ hle₁
  have hf₀ :
      (fun z : X × X => (MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2)).toReal *
        (reciprocalDensity N μ₀.toMeasure m.toMeasure z.1).toReal) =ᵐ[q.toMeasure]
      (fun z => φ₀ z * (reciprocalDensity N μ₀.toMeasure m.toMeasure z.1).toReal) := by
    filter_upwards [heq₀] with z hz
    rw [← hz.2, ENNReal.toReal_ofReal hz.1]
  have hf₁ :
      (fun z : X × X => (MDistortion.tau K N (t : ℝ) (dist z.1 z.2)).toReal *
        (reciprocalDensity N μ₁.toMeasure m.toMeasure z.2).toReal) =ᵐ[q.toMeasure]
      (fun z => φ₁ z * (reciprocalDensity N μ₁.toMeasure m.toMeasure z.2).toReal) := by
    filter_upwards [heq₁] with z hz
    rw [← hz.2, ENNReal.toReal_ofReal hz.1]
  exact ⟨hi₀.congr hf₀, hi₁.congr hf₁, he.trans (by
    rw [integral_congr_ae hf₀, integral_congr_ae hf₁])⟩

end Geo05
