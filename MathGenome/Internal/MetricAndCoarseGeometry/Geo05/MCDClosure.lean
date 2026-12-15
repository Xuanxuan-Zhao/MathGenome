import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCDIntegrals
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPathLimit
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEntropyLimit
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MReciprocalLimit
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCDClosure

open Filter MeasureTheory unitInterval
open scoped ENNReal Topology BoundedContinuousFunction

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

private theorem density_ae_eq (m μ : ProbabilityMeasure X) {f : X → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hμ : μ.toMeasure = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    entropyDensity μ.toMeasure m.toMeasure =ᵐ[m.toMeasure] f := by
  have h := Measure.rnDeriv_withDensity m.toMeasure (ENNReal.measurable_ofReal.comp hf)
  change (m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))).rnDeriv m.toMeasure
    =ᵐ[m.toMeasure] (fun x ↦ ENNReal.ofReal (f x)) at h
  rw [← hμ] at h
  filter_upwards [h] with x hx
  change (μ.toMeasure.rnDeriv m.toMeasure x).toReal = f x
  rw [hx, ENNReal.toReal_ofReal (hf₀ x)]

private theorem integrable_of_probability_density (m μ : ProbabilityMeasure X)
    {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hμ : μ.toMeasure = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Integrable f m.toMeasure :=
  (integrable_entropyDensity μ.toMeasure m.toMeasure).congr (density_ae_eq m μ hf hf₀ hμ)

private theorem narrow_of_tendsto_densities (m : ProbabilityMeasure X)
    (μk : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X) (fk : ℕ → C(X, ℝ))
    (ρ : X → ℝ) (hfk : ∀ k x, 0 < fk k x) (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hμk : ∀ k, (μk k).toMeasure =
      m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (fk k x)))
    (hμ : μ.toMeasure = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hL : Tendsto (fun k ↦ ∫ x, |fk k x - ρ x| ∂m.toMeasure) atTop (𝓝 0)) :
    Tendsto μk atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hfinite (f : X → ℝ) :
      ∀ᵐ x ∂m.toMeasure, ENNReal.ofReal (f x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have htest (ν : ProbabilityMeasure X) (f : X → ℝ) (hf : Measurable f)
      (hf₀ : ∀ x, 0 ≤ f x)
      (hν : ν.toMeasure = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
      (∫ x, g x ∂ν.toMeasure) = ∫ x, f x * g x ∂m.toMeasure := by
    rw [hν]
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul
        (f := fun x ↦ ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hf) (hfinite f) (g : X → ℝ)
  have htestInt (ν : ProbabilityMeasure X) (f : X → ℝ) (hf : Measurable f)
      (hf₀ : ∀ x, 0 ≤ f x)
      (hν : ν.toMeasure = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
      Integrable (fun x ↦ f x * g x) m.toMeasure := by
    have hg := g.integrable ν.toMeasure
    rw [hν] at hg
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul'
        (ENNReal.measurable_ofReal.comp hf) (hfinite f)).mp hg
  have hbound : Tendsto (fun k ↦ ‖g‖ * ∫ x, |fk k x - ρ x| ∂m.toMeasure)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := ‖g‖)).mul hL
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) ?_ hbound)
  · intro k
    rw [Real.dist_eq, htest (μk k) _ (fk k).continuous.measurable
      (fun x ↦ (hfk k x).le) (hμk k), htest μ ρ hρ hρ₀ hμ,
      ← integral_sub (htestInt (μk k) _ (fk k).continuous.measurable
        (fun x ↦ (hfk k x).le) (hμk k)) (htestInt μ ρ hρ hρ₀ hμ)]
    have hi := ((fk k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).sub (integrable_of_probability_density m μ hρ hρ₀ hμ)
    calc
      _ ≤ ∫ x, |fk k x * g x - ρ x * g x| ∂m.toMeasure :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖g‖ * |fk k x - ρ x| ∂m.toMeasure := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hi.abs.const_mul ‖g‖)
        exact Eventually.of_forall fun x ↦ by
          change |fk k x * g x - ρ x * g x| ≤ ‖g‖ * |fk k x - ρ x|
          rw [← sub_mul, abs_mul, mul_comm ‖g‖]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x) (abs_nonneg _)
      _ = _ := integral_const_mul _ _

private theorem reciprocal_ae_eq_of_density (m μ : ProbabilityMeasure X) (N p : ℝ)
    (hp : p - 1 = -(1 / N)) {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hμ : μ.toMeasure = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (fun x ↦ (reciprocalDensity N μ.toMeasure m.toMeasure x).toReal) =ᵐ[μ.toMeasure]
      (fun x ↦ f x ^ (p - 1)) := by
  have hac : μ.toMeasure ≪ m.toMeasure := hμ ▸ withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (density_ae_eq m μ hf hf₀ hμ),
    entropyDensity_pos_ae μ.toMeasure m.toMeasure hac] with x hx hpos
  rw [reciprocalDensity, ite_eq_left hpos.1, ENNReal.toReal_ofReal
    (Real.rpow_nonneg hpos.1.le _), hx, hp]

private theorem tendsto_cd_coordinate (m : ProbabilityMeasure X) (N p : ℝ)
    (hp : 0 < p) (hp₁ : p < 1) (hpN : p - 1 = -(1 / N))
    (qk : ℕ → ProbabilityMeasure (X × X)) (q : ProbabilityMeasure (X × X))
    (hq : Tendsto qk atTop (𝓝 q)) (c : C(X × X, X))
    (μk : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (fk : ℕ → C(X, ℝ)) (ρ : X → ℝ)
    (hfk : ∀ k x, 0 < fk k x) (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hμk : ∀ k, (μk k).toMeasure =
      m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (fk k x)))
    (hμ : μ.toMeasure = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hck : ∀ k, (qk k).toMeasure.map c = (μk k).toMeasure)
    (hc : q.toMeasure.map c = μ.toMeasure)
    (hL : Tendsto (fun k ↦ ∫ x, |fk k x - ρ x| ∂m.toMeasure) atTop (𝓝 0))
    (φ : (X × X) →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ z, φ z *
        (reciprocalDensity N (μk k).toMeasure m.toMeasure (c z)).toReal ∂(qk k).toMeasure)
      atTop (𝓝 (∫ z, φ z *
        (reciprocalDensity N μ.toMeasure m.toMeasure (c z)).toReal ∂q.toMeasure)) := by
  refine (tendsto_integral_reciprocalDensity m qk q hq c p hp hp₁ fk ρ hfk hρ hρ₀
    (integrable_of_probability_density m μ hρ hρ₀ hμ)
    (fun k ↦ (hck k).trans (hμk k)) (hc.trans hμ) hL
    (fun k x ↦ (reciprocalDensity N (μk k).toMeasure m.toMeasure x).toReal)
    (fun x ↦ (reciprocalDensity N μ.toMeasure m.toMeasure x).toReal) ?_ ?_ φ).2.2
  · intro k
    rw [hck k]
    exact reciprocal_ae_eq_of_density m (μk k) N p hpN (fk k).continuous.measurable
      (fun x ↦ (hfk k x).le) (hμk k)
  · rw [hc]
    exact reciprocal_ae_eq_of_density m μ N p hpN hρ hρ₀ hμ

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_continuous_distortion (K N s : ℝ) (hN : 1 < N)
    (hs : 0 < s) (hs₁ : s < 1)
    (hD : ENNReal.ofReal (Metric.diam (Set.univ : Set X)) < MDistortion.D K N) :
    ∃ φ : (X × X) →ᵇ ℝ, ∀ z, 0 ≤ φ z ∧
      ENNReal.ofReal (φ z) = MDistortion.tau K N s (dist z.1 z.2) := by
  let L := Metric.diam (Set.univ : Set X)
  obtain ⟨hcont, _, heq⟩ := MCoefficients.tau_clamped K N s L hN hs hs₁ Metric.diam_nonneg hD
  refine ⟨BoundedContinuousFunction.mkOfCompact
    ⟨_, hcont.comp (continuous_fst.dist continuous_snd)⟩, ?_⟩
  intro z
  exact ⟨ENNReal.toReal_nonneg, heq _ ⟨dist_nonneg,
    Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (Set.mem_univ _) (Set.mem_univ _)⟩⟩

/-- CD witnesses persist under fixed-space approximation of the two endpoint densities in L¹. -/
theorem exists_isCDPlan_of_tendsto_densities : Specs.MCDClosure.Closure.{u} := by
  intro X _ _ _ _ m K N _ _ _ hN hcut μk μ fk ρ hfk hρ hρ₀ hμk hμ hL hw
  have hw' : ∀ k, ∃ plan : DynamicalPlan X, IsCDPlan K N m (μk 0 k) (μk 1 k) plan := hw
  choose plans hplans using hw'
  have hnarrow (i : Fin 2) : Tendsto (μk i) atTop (𝓝 (μ i)) :=
    narrow_of_tendsto_densities m (μk i) (μ i) (fk i) (ρ i) (hfk i) (hρ i) (hρ₀ i)
      (hμk i) (hμ i) (hL i)
  obtain ⟨sub, plan, hsub, hopt, _, htime, hq⟩ :=
    MPathLimit.intrinsicSubsequence (μk 0) (μk 1) (μ 0) (μ 1) plans
      (fun k ↦ (hplans k).1) (hnarrow 0) (hnarrow 1)
  refine ⟨plan, hopt, ?_⟩
  intro N' hNN' t ht ht₁
  have hN' := hN.trans_le hNN'
  let p := 1 - 1 / N'
  have hdiv := one_div_pos.mpr (zero_lt_one.trans hN')
  have hdiv₁ : 1 / N' < 1 := (div_lt_iff₀ (zero_lt_one.trans hN')).2 (by simpa using hN')
  have hp : 0 < p := sub_pos.mpr hdiv₁
  have hp₁ : p < 1 := sub_lt_self _ hdiv
  have hpN : p - 1 = -(1 / N') := by dsimp [p]; ring
  have hD : ENNReal.ofReal (Metric.diam (Set.univ : Set X)) < MDistortion.D K N' := by
    by_cases hK : 0 < K
    · exact (hcut hK).trans_le (MCoefficients.D_mono K N N' hN hNN')
    · rw [MDistortion.D_eq K N' hN', ite_eq_right hK]
      exact ENNReal.ofReal_lt_top
  obtain ⟨φ₀, hφ₀⟩ := exists_continuous_distortion K N' (1 - (t : ℝ)) hN'
    (sub_pos.mpr ht₁) (sub_lt_self _ ht) hD
  obtain ⟨φ₁, hφ₁⟩ := exists_continuous_distortion K N' (t : ℝ) hN' ht ht₁ hD
  let qk k := endpointLaw (plans (sub k))
  let q := endpointLaw plan
  have hck : ∀ k, qk k ∈ couplings (μk 0 (sub k)) (μk 1 (sub k)) :=
    fun k ↦ (hplans (sub k)).1.1
  have hc : q ∈ couplings (μ 0) (μ 1) := hopt.1
  have hc₀ {ν₀ ν₁ : ProbabilityMeasure X} {π : ProbabilityMeasure (X × X)}
      (hπ : π ∈ couplings ν₀ ν₁) : π.toMeasure.map Prod.fst = ν₀.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure hπ.1
  have hc₁ {ν₀ ν₁ : ProbabilityMeasure X} {π : ProbabilityMeasure (X × X)}
      (hπ : π ∈ couplings ν₀ ν₁) : π.toMeasure.map Prod.snd = ν₁.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure hπ.2
  have hconv₀ := tendsto_cd_coordinate m N' p hp hp₁ hpN qk q hq
    ⟨Prod.fst, continuous_fst⟩ (fun k ↦ μk 0 (sub k)) (μ 0)
    (fun k ↦ fk 0 (sub k)) (ρ 0) (fun k ↦ hfk 0 (sub k)) (hρ 0) (hρ₀ 0)
    (fun k ↦ hμk 0 (sub k)) (hμ 0) (fun k ↦ hc₀ (hck k)) (hc₀ hc)
    ((hL 0).comp hsub.tendsto_atTop) φ₀
  have hconv₁ := tendsto_cd_coordinate m N' p hp hp₁ hpN qk q hq
    ⟨Prod.snd, continuous_snd⟩ (fun k ↦ μk 1 (sub k)) (μ 1)
    (fun k ↦ fk 1 (sub k)) (ρ 1) (fun k ↦ hfk 1 (sub k)) (hρ 1) (hρ₀ 1)
    (fun k ↦ hμk 1 (sub k)) (hμ 1) (fun k ↦ hc₁ (hck k)) (hc₁ hc)
    ((hL 1).comp hsub.tendsto_atTop) φ₁
  have hreal {ν₀ ν₁ : ProbabilityMeasure X} {π : ProbabilityMeasure (X × X)}
      (hπ : π ∈ couplings ν₀ ν₁) (hν₀ : ν₀.toMeasure ≪ m.toMeasure)
      (hν₁ : ν₁.toMeasure ≪ m.toMeasure) :=
    (cdIntegralContinuous K N' t m ν₀ ν₁ π hN' ht ht₁ hπ hν₀ hν₁ φ₀ φ₁
      φ₀.continuous φ₁.continuous (Eventually.of_forall hφ₀)
      (Eventually.of_forall hφ₁)).2.2
  have hack (i : Fin 2) (k : ℕ) : (μk i k).toMeasure ≪ m.toMeasure :=
    hμk i k ▸ withDensity_absolutelyContinuous _ _
  have hac (i : Fin 2) : (μ i).toMeasure ≪ m.toMeasure :=
    hμ i ▸ withDensity_absolutelyContinuous _ _
  have hconv := hconv₀.add hconv₁
  change cdIntegral K N' t m (μ 0) (μ 1) q ≤
    ENNReal.ofReal (powerEntropy p (timeMarginal t plan).toMeasure m.toMeasure)
  rw [hreal hc (hac 0) (hac 1)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hsem := upperSemicontinuous_powerEntropy (X := X) p hp hp₁ (timeMarginal t plan, m)
  have hlt := ((htime t).prodMk_nhds (tendsto_const_nhds (x := m))).eventually (hsem r hr)
  refine le_of_tendsto hconv ?_
  filter_upwards [hlt] with k hk
  have hi := (hplans (sub k)).2 N' hNN' t ht ht₁
  change cdIntegral K N' t m (μk 0 (sub k)) (μk 1 (sub k)) (qk k) ≤
    ENNReal.ofReal (powerEntropy p (timeMarginal t (plans (sub k))).toMeasure m.toMeasure) at hi
  rw [hreal (hck k) (hack 0 (sub k)) (hack 1 (sub k))] at hi
  have hnonneg : 0 ≤
      (∫ z, φ₀ z * (reciprocalDensity N' (μk 0 (sub k)).toMeasure m.toMeasure z.1).toReal
        ∂(qk k).toMeasure) +
      (∫ z, φ₁ z * (reciprocalDensity N' (μk 1 (sub k)).toMeasure m.toMeasure z.2).toReal
        ∂(qk k).toMeasure) :=
    add_nonneg (integral_nonneg fun z ↦ mul_nonneg (hφ₀ z).1 ENNReal.toReal_nonneg)
      (integral_nonneg fun z ↦ mul_nonneg (hφ₁ z).1 ENNReal.toReal_nonneg)
  have hE : 0 ≤ powerEntropy p (timeMarginal t (plans (sub k))).toMeasure m.toMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal hE] at hle
  exact hle.trans hk.le

end Geo05
