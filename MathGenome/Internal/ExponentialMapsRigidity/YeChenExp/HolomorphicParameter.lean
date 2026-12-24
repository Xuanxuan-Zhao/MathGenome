import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.HolomorphicParameter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beltrami
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothParameter
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set D12Complex
open scoped ContDiff ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.HolomorphicParameter
open Specs.YeChenExp.SmoothEnergy (IsSmoothSphereDiffeomorphism)
open Specs.YeChenExp.WeakPass (SphericallyUniformly)
open Specs.YeChenExp.Resolvent (coefficientNorm)

open private mark_nonzero diagonal_domain fixes_marks_of_solution from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beltrami
open private inverse_fixesSphereMarks from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalizedCompactness
open private onePointCongr_smooth onePointCongr_solves smooth_orientation spherical_area_lt_top
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakIntegration
open private chart_uniform_limit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass

private theorem bound_of_coefficientNorm {b : ℂ → ℂ} (hb : IsMeasurableBeltrami b)
    (hbd : ∃ k, BeltramiBound b k) : BeltramiBound b (coefficientNorm b) := by
  obtain ⟨k, hk⟩ := hbd
  have hfin : eLpNormEssSup b planeArea ≠ ⊤ :=
    ((eLpNormEssSup_le_of_ae_bound hk).trans_lt ENNReal.ofReal_lt_top).ne
  unfold BeltramiBound Specs.YeChenExp.WeakData.BeltramiBound coefficientNorm
  rw [eLpNorm_exponent_top hb.aestronglyMeasurable]
  filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := planeArea)] with z hz
  simpa only [toReal_enorm] using ENNReal.toReal_mono hfin hz

private theorem coefficientNorm_le_bound {b : ℂ → ℂ} (hb : IsMeasurableBeltrami b)
    {k : ℝ} (hk : 0 ≤ k) (hbd : BeltramiBound b k) : coefficientNorm b ≤ k := by
  unfold coefficientNorm
  rw [eLpNorm_exponent_top hb.aestronglyMeasurable, ← ENNReal.toReal_ofReal hk]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hbd)

private theorem mul_bound {b : ℂ → ℂ} {k : ℝ} (hb : BeltramiBound b k) (t : ℂ) :
    BeltramiBound (fun z => t * b z) (‖t‖ * k) := by
  filter_upwards [hb] with z hz
  rw [norm_mul]
  gcongr

private theorem scaled_solutions {b : ℂ → ℂ} {k : ℝ}
    (hb : IsMeasurableBeltrami b) (hbd : BeltramiBound b k) :
    ∃ H : ℂ → Sphere ≃ₜ Sphere,
      ∀ t, ‖t‖ * k < 1 → IsNormalizedBeltramiSolution (fun z => t * b z) (H t) := by
  classical
  have hex (t : ℂ) : ∃ H : Sphere ≃ₜ Sphere,
      ‖t‖ * k < 1 → IsNormalizedBeltramiSolution (fun z => t * b z) H := by
    by_cases ht : ‖t‖ * k < 1
    · obtain ⟨H, hH, _⟩ := normalized_beltrami (fun z => t * b z) (‖t‖ * k)
        (aemeasurable_const.mul hb) (mul_bound hbd t) ht
      exact ⟨H, fun _ => hH⟩
    · exact ⟨Homeomorph.refl Sphere, fun h => (ht h).elim⟩
  exact ⟨fun t => (hex t).choose, fun t => (hex t).choose_spec⟩

private theorem scaled_smooth_solutions {b : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hbd : ∀ z, ‖b z‖ ≤ k) :
    ∃ H : ℂ → Sphere ≃ₜ Sphere,
      (∀ z : ℂ, DifferentiableOn ℂ (fun t => finiteCoordinate (H t (sphereFinite z)))
        {t : ℂ | ‖t‖ * k < 1}) ∧
      ∀ t, ‖t‖ * k < 1 → IsNormalizedBeltramiSolution (fun z => t * b z) (H t) := by
  have hkn := coefficientNorm_le_bound hs.continuous.aemeasurable hk (Eventually.of_forall hbd)
  have hsub : {t : ℂ | ‖t‖ * k < 1} ⊆ {t : ℂ | ‖t‖ * coefficientNorm b < 1} :=
    fun t ht => (mul_le_mul_of_nonneg_left hkn (norm_nonneg t)).trans_lt ht
  obtain ⟨u, v, h, H, _, _, hHol, hH⟩ := SmoothParameter.smoothParameter b normalizationMark hs hc mark_nonzero
  refine ⟨fun t => (H t).onePointCongr, fun z => ?_, fun t ht => ?_⟩
  · simpa only [show (fun t : ℂ => finiteCoordinate ((H t).onePointCongr (sphereFinite z))) =
        (fun t => H t z) from funext fun t => finiteCoordinate_sphereFinite (H t z)]
      using (hHol z).mono hsub
  · obtain ⟨_, _, _, _, _, _, _, hSm, _, _, _, _, _, h0, ha, hinfty, _, heq⟩ :=
      hH t (hsub ht)
    have hSi : IsSmoothSphereDiffeomorphism (H t).onePointCongr :=
      ⟨onePointCongr_smooth _ h0 hSm.1 hSm.2.2.1,
        onePointCongr_smooth _ ((H t).symm_apply_eq.mpr h0.symm) hSm.2.1 hSm.2.2.2⟩
    have hBs := onePointCongr_solves h0 hSm heq
    exact ⟨smooth_orientation hSi hBs (mul_bound (Eventually.of_forall hbd) t) ht,
      hinfty, congrArg sphereFinite h0, congrArg sphereFinite ha, hBs⟩

private theorem scaled_tendsto_in_measure {β : ℕ → ℂ → ℂ} {b : ℂ → ℂ}
    {s : ℕ → ℂ} {t : ℂ} (hβ : ∀ n, IsMeasurableBeltrami (β n))
    (ha : ∀ᵐ z ∂planeArea, Tendsto (fun n => β n z) atTop (𝓝 (b z)))
    (hs : Tendsto s atTop (𝓝 t)) :
    TendstoInMeasure sphericalArea (fun n p => s n * β n (finiteCoordinate p)) atTop
      (fun p => t * b (finiteCoordinate p)) := by
  let μ := planeArea.withDensity sphericalAreaDensity
  change TendstoInMeasure (Measure.map sphereFinite μ) _ _ _
  let : IsFiniteMeasure (Measure.map sphereFinite μ) := ⟨spherical_area_lt_top⟩
  let e := OnePoint.isOpenEmbedding_coe (X := ℂ) |>.measurableEmbedding
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply AEMeasurable.aestronglyMeasurable
    apply e.aemeasurable_map_iff.mpr
    change AEMeasurable (fun z => s n * β n z) μ
    exact (aemeasurable_const.mul (hβ n)).mono_ac
      (withDensity_absolutelyContinuous planeArea sphericalAreaDensity)
  · apply e.ae_map_iff.mpr
    change ∀ᵐ z ∂μ, Tendsto (fun n => s n * β n z) atTop (𝓝 (t * b z))
    have haμ : ∀ᵐ z ∂μ, Tendsto (fun n => β n z) atTop (𝓝 (b z)) :=
      (withDensity_absolutelyContinuous planeArea sphericalAreaDensity).ae_le ha
    exact haμ.mono fun z hz => hs.mul hz

private theorem scaled_solution_convergence {β : ℕ → ℂ → ℂ} {b : ℂ → ℂ} {k : ℝ}
    {s : ℕ → ℂ} {t : ℂ} {J : ℕ → Sphere ≃ₜ Sphere} {G : Sphere ≃ₜ Sphere}
    (hβ : ∀ n, IsMeasurableBeltrami (β n)) (hb : IsMeasurableBeltrami b)
    (hβk : ∀ n, BeltramiBound (β n) k) (hbk : BeltramiBound b k)
    (ha : ∀ᵐ z ∂planeArea, Tendsto (fun n => β n z) atTop (𝓝 (b z)))
    (hs : Tendsto s atTop (𝓝 t)) (ht : ‖t‖ * k < 1)
    (hJ : ∀ᶠ n in atTop, IsNormalizedBeltramiSolution (fun z => s n * β n z) (J n))
    (hG : IsNormalizedBeltramiSolution (fun z => t * b z) G) :
    TendstoUniformlyChordal (fun n => J n) G ∧
      TendstoUniformlyChordal (fun n => (J n).symm) G.symm := by
  classical
  obtain ⟨K, htK, hK⟩ := exists_between ht
  have hnear : ∀ᶠ n in atTop, ‖s n‖ * k < K :=
    (hs.norm.mul_const k).eventually_lt_const htK
  let good (n : ℕ) := ‖s n‖ * k < K ∧
    IsNormalizedBeltramiSolution (fun z => s n * β n z) (J n)
  have hgood : ∀ᶠ n in atTop, good n := hnear.and hJ
  let B (n : ℕ) (z : ℂ) := if good n then s n * β n z else t * b z
  let F (n : ℕ) := if good n then J n else G
  have hmeas (n : ℕ) : IsMeasurableBeltrami (B n) := by
    by_cases hn : good n
    · have hm : IsMeasurableBeltrami (fun z => s n * β n z) := aemeasurable_const.mul (hβ n)
      simpa only [B, ite_eq_left hn] using hm
    · have hm : IsMeasurableBeltrami (fun z => t * b z) := aemeasurable_const.mul hb
      simpa only [B, ite_eq_right hn] using hm
  have hbd (n : ℕ) : BeltramiBound (B n) K := by
    by_cases hn : good n
    · have hm : BeltramiBound (fun z => s n * β n z) K :=
        (mul_bound (hβk n) (s n)).mono (fun _ hz => hz.trans hn.1.le)
      simpa only [B, ite_eq_left hn] using hm
    · have hm : BeltramiBound (fun z => t * b z) K :=
        (mul_bound hbk t).mono (fun _ hz => hz.trans htK.le)
      simpa only [B, ite_eq_right hn] using hm
  have hsol (n : ℕ) : IsNormalizedBeltramiSolution (B n) (F n) := by
    by_cases hn : good n
    · simpa [B, F, hn] using hn.2
    · simpa [B, F, hn] using hG
  have hm : TendstoInMeasure sphericalArea (fun n p => B n (finiteCoordinate p)) atTop
      (fun p => t * b (finiteCoordinate p)) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    exact (tendstoInMeasure_iff_dist.mp (scaled_tendsto_in_measure hβ ha hs) ε hε).congr'
      (hgood.mono fun n hn => by simp only [B, ite_eq_left hn])
  obtain ⟨h, h'⟩ := normalized_beltrami_continuity B _ K F G hmeas (aemeasurable_const.mul hb)
    hbd ((mul_bound hbk t).mono fun _ hz => hz.trans htK.le) hK hsol hG hm
  constructor
  · intro ε hε
    filter_upwards [hgood, h ε hε] with n hn hclose
    simpa [F, hn] using hclose
  · intro ε hε
    filter_upwards [hgood, h' ε hε] with n hn hclose
    simpa [F, hn] using hclose

private def finiteMap (H : Sphere → Sphere) (z : ℂ) : ℂ :=
  finiteCoordinate (H (sphereFinite z))

private theorem finite_locallyUniform {ι : Type} {l : Filter ι}
    {F : ι → Sphere → Sphere} {G : Sphere ≃ₜ Sphere}
    (hG : FixesSphereMarks G) (h : SphericallyUniformly l F G) :
    TendstoLocallyUniformly (fun i => finiteMap (F i)) (finiteMap G) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hsub : K ⊆ chartMapDomain G .finite .finite := by
    rw [diagonal_domain G hG]
    exact subset_univ _
  exact (chart_uniform_limit G.continuous h .finite .finite hK hsub).2.1

private theorem compact_parameter_limit {P : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hP : IsOpen P)
    (h : ∀ (r : ℕ → ℕ) (s : ℕ → ℂ) (t : ℂ), Tendsto r atTop atTop →
      (∀ n, s n ∈ P) → t ∈ P → Tendsto s atTop (𝓝 t) →
      Tendsto (fun n => f (r n) (s n)) atTop (𝓝 (g t)) ∧
      Tendsto (fun n => g (s n)) atTop (𝓝 (g t))) :
    TendstoLocallyUniformlyOn f g atTop P := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hP).mpr
  intro K hKP hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hbad
  obtain ⟨r, hr, hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  have hex (n : ℕ) : ∃ s ∈ K, ε ≤ dist (g s) (f (r n) s) := by
    simpa only [not_forall, not_lt, exists_prop] using hf n
  choose s hs hfar using hex
  obtain ⟨t, ht, q, hq, hqt⟩ := hK.isSeqCompact hs
  obtain ⟨h₁, h₂⟩ := h (r ∘ q) (s ∘ q) t
    (hr.tendsto_atTop.comp hq.tendsto_atTop) (fun n => hKP (hs (q n))) (hKP ht) hqt
  have hd : Tendsto (fun n => dist (g (s (q n))) (f (r (q n)) (s (q n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, dist_self] using h₂.dist h₁
  obtain ⟨n, hn⟩ := (hd.eventually_lt_const hε).exists
  exact (not_lt_of_ge (hfar (q n))) hn

theorem holomorphic_parameter : holomorphic_parameter_type := by
  intro ν hν hbounded
  let k := coefficientNorm ν
  let D := {t : ℂ | ‖t‖ * k < 1}
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hνk : BeltramiBound ν k := bound_of_coefficientNorm hν hbounded
  have hD : IsOpen D := isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have h0D : (0 : ℂ) ∈ D := by simp [D]
  obtain ⟨H, hH⟩ := scaled_solutions hν hνk
  obtain ⟨b, hb, hba, _⟩ := smooth_beltrami_approximation ν k hν hνk
  have hbae : ∀ᵐ z ∂planeArea, Tendsto (fun n => b n z) atTop (𝓝 (ν z)) := hba .finite
  have hbmeas (n : ℕ) : IsMeasurableBeltrami (b n) := (hb n).1.continuous.aemeasurable
  have hbk (n : ℕ) : BeltramiBound (b n) k := Eventually.of_forall (hb n).2.2
  choose F hFh hF using fun n => scaled_smooth_solutions hk (hb n).1 (hb n).2.1 (hb n).2.2
  have hH0 : H 0 = Homeomorph.refl Sphere := by
    have hzero : BeltramiBound (fun _ => 0) 0 := Eventually.of_forall fun _ => by simp
    obtain ⟨Z, _, hZ⟩ := normalized_beltrami (fun _ => 0) 0 aemeasurable_const hzero zero_lt_one
    have hz : IsNormalizedBeltramiSolution (fun _ => 0) (H 0) := by
      simpa using hH 0 h0D
    exact (hZ _ hz).trans (hZ _ normalized_beltrami_zero).symm
  have constantLimit (s : ℕ → ℂ) (t : ℂ) (ht : t ∈ D) (hs : Tendsto s atTop (𝓝[D] t)) :
      TendstoUniformlyChordal (fun n => H (s n)) (H t) ∧
      TendstoUniformlyChordal (fun n => (H (s n)).symm) (H t).symm :=
    scaled_solution_convergence (fun _ => hν) hν (fun _ => hνk) hνk
      (Eventually.of_forall fun _ => tendsto_const_nhds) (hs.mono_right nhdsWithin_le_nhds)
      ht ((hs.eventually self_mem_nhdsWithin).mono fun n hn => hH (s n) hn) (hH t ht)
  have chordalLimit (t : ℂ) (ht : t ∈ D) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s in 𝓝[D] t, ∀ p, chordal (H s p) (H t p) < ε ∧
        chordal ((H s).symm p) ((H t).symm p) < ε := by
    let U := {s : ℂ | ∀ p, chordal (H s p) (H t p) < ε ∧
      chordal ((H s).symm p) ((H t).symm p) < ε}
    change ∀ᶠ s in 𝓝[D] t, s ∈ U
    apply tendsto_principal.mp
    apply (tendsto_iff_seq_tendsto (f := id) (l := 𝓟 U)).mpr
    intro s hs
    obtain ⟨h, h'⟩ := constantLimit s t ht hs
    apply tendsto_principal.mpr
    filter_upwards [h ε hε, h' ε hε] with n hn hn' p
    exact ⟨hn p, hn' p⟩
  change ∃ H : ℂ → Sphere ≃ₜ Sphere, _
  refine ⟨H, hH0, fun t ht => hH t ht, ?_, ?_⟩
  · intro z
    change DifferentiableOn ℂ (fun t => finiteMap (H t) z) D
    apply TendstoLocallyUniformlyOn.differentiableOn
      (F := fun n t => finiteMap (F n t) z) (φ := atTop) _ (Eventually.of_forall fun n => hFh n z) hD
    apply compact_parameter_limit hD
    intro r s t hr hs ht hst
    have hs' : Tendsto s atTop (𝓝[D] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hst, Eventually.of_forall hs⟩
    have hfix := fixes_marks_of_solution (hH t ht)
    have hFn := (scaled_solution_convergence (fun n => hbmeas (r n)) hν
      (fun n => hbk (r n)) hνk (hbae.mono fun _ hz => hz.comp hr) hst ht
      (Eventually.of_forall fun n => hF (r n) (s n) (hs n)) (hH t ht)).1
    exact ⟨((finite_locallyUniform hfix hFn).tendstoLocallyUniformlyOn (s := univ)).tendsto_at
      (mem_univ z),
      ((finite_locallyUniform hfix (constantLimit s t ht hs').1).tendstoLocallyUniformlyOn
        (s := univ)).tendsto_at (mem_univ z)⟩
  · intro t ht
    have hfix := fixes_marks_of_solution (hH t ht)
    have hlim := chordalLimit t ht
    refine ⟨hlim, finite_locallyUniform hfix ?_,
      finite_locallyUniform (inverse_fixesSphereMarks hfix) ?_⟩
    · exact fun ε hε => (hlim ε hε).mono fun _ hs p => (hs p).1
    · exact fun ε hε => (hlim ε hε).mono fun _ hs p => (hs p).2

end YeChenExp
