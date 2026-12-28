import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.TransportGauge
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FreeTransport
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open MeasureTheory Filter ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Models.CoordinateMultiplicationModel
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Semigroups.Stone
open scoped Topology ContDiff
namespace FourVolumeAnalysis.AN09
open FreeTransportSpec TransportGaugeSpec
namespace Gauge
variable {v : ℝ → ℝ}

theorem primitive (hv : Continuous v) (hc : HasCompactSupport v) (x : ℝ) :
    HasDerivAt (Q v) (v x) x := by
  have hi : Integrable v volume := hv.integrable_of_hasCompactSupport hc
  have e : Q v = fun y => (∫ z in x..y, v z) + Q v x := by
    ext y
    exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      hi.integrableOn hi.integrableOn))
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable x x)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).add_const _

def D (v : ℝ → ℝ) (x : ℝ) := Complex.I * v x * phase v x

theorem phaseDeriv (hv : Continuous v) (hc : HasCompactSupport v) (x : ℝ) :
    HasDerivAt (phase v) (D v x) x := by
  unfold D phase
  rw [mul_comm]
  exact ((primitive hv hc x).ofReal_comp.const_mul Complex.I).cexp

theorem uniform (hv : Continuous v) (hc : HasCompactSupport v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x : ℝ,
    ‖(t : ℂ)⁻¹ * (phase v (x-t) - phase v x) -
      (-Complex.I * v x * phase v x)‖ ≤ ε := by
  have hp : Continuous (phase v) := continuous_iff_continuousAt.mpr
    fun x => (phaseDeriv hv hc x).continuousAt
  have hd : Continuous (D v) := by unfold D; fun_prop
  have hs : HasCompactSupport (D v) := hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono (by
    intro x
    contrapose!
    simp [Function.mem_support, D]
    aesop))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hd) ε hε
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ < δ from
    ((continuous_norm.tendsto (0:ℝ)).eventually (eventually_lt_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht0
  intro x
  let F := fun y : ℝ => phase v y - (y : ℂ) * D v x
  have hf (y : ℝ) : HasDerivAt F (D v y - D v x) y := by
    simpa [F, Pi.sub_def] using (phaseDeriv hv hc y).sub ((hasDerivAt_id' y).ofReal_comp.mul_const (D v x))
  have hm := (convex_ball x δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun y => D v y - D v x) (C := ε)
    (fun y _ => (hf y).hasDerivWithinAt)
    (fun y hy => by rw [← dist_eq_norm]; exact (h hy).le)
    (Metric.mem_ball_self hδ) (show x-t ∈ Metric.ball x δ by
      simpa [Metric.mem_ball, dist_eq_norm] using ht)
  rw [show x-t-x = -t by ring, norm_neg] at hm
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  rw [show (t : ℂ)⁻¹ * (phase v (x-t) - phase v x) -
      (-Complex.I * v x * phase v x) = (F (x-t) - F x) / t by
        simp only [F, D, Complex.ofReal_sub]; field_simp; ring,
    norm_div, Complex.norm_real, div_le_iff₀ (norm_pos_iff.mpr (show t ≠ 0 from ht0))]
  exact hm

theorem ends (hv : Continuous v) (hc : HasCompactSupport v) :
    Tendsto (Q v) atTop (𝓝 (Qplus v)) ∧ Tendsto (Q v) atBot (𝓝 (Qminus v)) := by
  have hi : Integrable v volume := hv.integrable_of_hasCompactSupport hc
  refine ⟨?_, tendsto_integral_Iic_zero (f := v) tendsto_id⟩
  have ht := (tendsto_integral_Ioi_zero (μ := volume) (f := v) tendsto_id).const_sub (Qplus v)
  rw [sub_zero] at ht
  apply ht.congr
  intro x
  exact sub_eq_of_eq_add (intervalIntegral.integral_Iic_add_Ioi
    (hi.integrableOn (s := Set.Iic x)) hi.integrableOn).symm

theorem mult (a : ℝ → ℂ) (ha : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable a) :
    ∃ T : Space →L[ℂ] Space, ∀ f, ⇑(T f) =ᵐ[volume] fun x => a x * f x := by
  obtain ⟨⟨C⟩, _⟩ := realizationLaws (coordinatePVM (M := ℂ) (volume : Measure ℝ))
  exact ⟨C.integral a, bounded_integral_representative volume C a ha⟩

theorem unit (hv : Continuous v) (hc : HasCompactSupport v) :
    ∃ M : Space ≃ₗᵢ[ℂ] Space,
    (∀ f, ⇑(M f) =ᵐ[volume] fun x => Complex.exp (-Complex.I * Q v x) * f x) ∧
    (∀ f, ⇑(M.symm f) =ᵐ[volume] fun x => phase v x * f x) := by
  have hp : Continuous (Q v) := continuous_iff_continuousAt.mpr
    fun x => (primitive hv hc x).continuousAt
  obtain ⟨T,hT⟩ := mult (fun x => Complex.exp (-Complex.I * Q v x))
    ⟨by fun_prop, 1, by intro x; simp [Complex.norm_exp]⟩
  obtain ⟨S,hS⟩ := mult (phase v)
    ⟨by unfold phase; fun_prop, 1, by intro x; simp [phase, Complex.norm_exp]⟩
  have l (f : Space) : S (T f) = f := by
    apply Lp.ext
    filter_upwards [hS (T f), hT f] with x h k
    rw [h,k,← mul_assoc,phase,← Complex.exp_add]; simp
  have r (f : Space) : T (S f) = f := by
    apply Lp.ext
    filter_upwards [hT (S f), hS f] with x h k
    rw [h,k,← mul_assoc,phase,← Complex.exp_add]; simp
  have n (f : Space) : ‖T f‖ = ‖f‖ := by
    have hn : ∀ᵐ x ∂volume, ‖T f x‖ = ‖f x‖ := by
      filter_upwards [hT f] with x h
      simp [h,Complex.norm_exp]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))
  exact ⟨⟨LinearEquiv.ofLinearMap T.toLinearMap S.toLinearMap
    (LinearMap.ext r) (LinearMap.ext l), n⟩, hT, hS⟩

abbrev T (t : ℝ) := waveEvolution freeTransport freeTransportSelfAdjoint (-t)
abbrev dq (f : Space) (t : ℝ) := (t : ℂ)⁻¹ • (T t f - f)
abbrev E := realResolution freeTransport freeTransportSelfAdjoint

theorem orbit : ∃ U : UnitaryGroup Space, ∀ t f, T t f = U.operators t f := by
  obtain ⟨⟨C⟩,h⟩ := realizationLaws E
  refine ⟨(spectralGroup C).reverse, fun t f => ?_⟩
  change E.spectralIntegral _ f = _
  rw [← (h C).2.1 _ (waveSymbol_bounded (-t))]
  rfl

theorem gen (f g : Space) :
    Tendsto (dq f) (𝓝[≠] 0) (𝓝 ((-Complex.I) • g)) ↔ (f,g) ∈ freeTransport.graph := by
  have a : Tendsto (dq f) (𝓝[≠] 0) (𝓝 ((-Complex.I) • g)) ↔
      Tendsto (dq f) (𝓝[>] 0) (𝓝 ((-Complex.I) • g)) := by
    obtain ⟨U,hU⟩ := orbit
    unfold dq
    simp_rw [hU]
    exact (U.hasDerivative_iff_positive_limit _ _).trans (U.has_positive_limit_iff _ _)
  refine a.trans ((freeTransportGenerator freeTransportSelfAdjoint f _).trans ?_)
  rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  simp only [LinearPMap.smul_apply, smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)]
  rfl

abbrev A (M : Space ≃ₗᵢ[ℂ] Space) := pvmIntegral (E.conjugate M) Complex.ofReal

theorem adj (M : Space ≃ₗᵢ[ℂ] Space) : SymmetricSpec.selfAdjoint (A M) := by
  have L := truncationLaws (E.conjugate M) Complex.ofReal Complex.measurable_ofReal
  have hs : star (Complex.ofReal : ℝ → ℂ) = Complex.ofReal := by ext; simp
  exact ⟨L.2.1, ((L.2.2.2.1).trans
    (congrArg (PVMSpec.pvmIntegralValue (E.conjugate M)) hs)).symm⟩

theorem conj (M : Space ≃ₗᵢ[ℂ] Space) (f g : Space) :
    (f,g) ∈ (A M).graph ↔ (M.symm f,M.symm g) ∈ freeTransport.graph := by
  obtain ⟨⟨C⟩,h⟩ := realizationLaws E
  have e : measurableIntegral C Complex.ofReal = freeTransport :=
    ((h C).2.2 _ Complex.measurable_ofReal).trans
      (realResolution_integral freeTransport freeTransportSelfAdjoint)
  have a : measurableIntegral (C.conjugate M) Complex.ofReal = A M :=
    ((realizationLaws _).2 _).2.2 _ Complex.measurable_ofReal
  rw [← a, ← e, measurableIntegral, measurableIntegral,
    mem_limitOperator_graph_iff, mem_limitOperator_graph_iff]
  constructor
  · intro hl
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (M.symm.continuous.tendsto g).comp (show Tendsto (fun n =>
        M (C.integral (truncation Complex.ofReal n) (M.symm f))) atTop (𝓝 g) from hl)
  · intro hl
    change Tendsto (fun n => M (C.integral (truncation Complex.ofReal n) (M.symm f))) atTop (𝓝 g)
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
      (M.continuous.tendsto _).comp hl

theorem same (M : Space ≃ₗᵢ[ℂ] Space) (B : Set ℝ) (hB : MeasurableSet B) :
    realResolution (A M) (adj M) B = E.conjugate M B := by
  obtain ⟨_, h₁⟩ := stoneRealResolution (A M) _ (realResolution_integral _ (adj M))
  obtain ⟨_, h₂⟩ := stoneRealResolution (A M) (E.conjugate M) rfl
  have he : Complex.ofReal ⁻¹' (Complex.re ⁻¹' B) = B := by ext; simp
  simpa only [he] using (h₁ _ (Complex.measurable_re hB)).trans (h₂ _ (Complex.measurable_re hB)).symm

theorem ac (M : Space ≃ₗᵢ[ℂ] Space) : acSpace (A M) (adj M) = ⊤ := by
  apply eq_top_iff.mpr
  intro f _
  have h : M.symm f ∈ acSpace freeTransport freeTransportSelfAdjoint := by
    rw [show acSpace freeTransport freeTransportSelfAdjoint = ⊤ from freeTransportPureAC _]; trivial
  unfold acSpace WaveSpec.acSpaceValue at *
  rw [Submodule.mem_iInf] at h ⊢
  intro N
  change realResolution (A M) (adj M) N.val f = 0
  rw [same M _ N.property.1]
  change M (E N.val (M.symm f)) = 0
  rw [show E N.val (M.symm f) = 0 from h N, map_zero]

theorem group (M : Space ≃ₗᵢ[ℂ] Space) (t : ℝ) (f : Space) :
    waveEvolution (A M) (adj M) t f =
    M (waveEvolution freeTransport freeTransportSelfAdjoint t (M.symm f)) := by
  obtain ⟨⟨C⟩,hc⟩ := realizationLaws E
  have he : waveEvolution (A M) (adj M) t =
      (E.conjugate M).spectralIntegral (fun r => Complex.exp (Complex.I * t * r)) := by
    obtain ⟨⟨a, ha⟩, hl⟩ := (boundedIntegral (E.conjugate M)).2 _ (waveSymbol_bounded t)
    have hr := ((boundedIntegral (realResolution (A M) (adj M))).2 _ (waveSymbol_bounded t)).2 a ha
    refine tendsto_nhds_unique (hr.congr ?_) (hl a ha)
    intro n
    apply Finset.sum_congr rfl
    intro z _
    rw [same M _ ((a n).measurable (measurableSet_singleton z))]
  rw [he, ← ((realizationLaws _).2 (C.conjugate M)).2.1 _ (waveSymbol_bounded t)]
  change M (C.integral _ (M.symm f)) = M (E.spectralIntegral _ (M.symm f))
  rw [(hc C).2.1 _ (waveSymbol_bounded t)]

variable (M : Space ≃ₗᵢ[ℂ] Space) (V : Space →L[ℂ] Space)
  (hs : ∀ f, ⇑(M.symm f) =ᵐ[volume] fun x => phase v x * f x)
  (hV : ∀ f, ⇑(V f) =ᵐ[volume] fun x => (v x : ℂ) * f x)
include hs in
theorem translated (t : ℝ) (f : Space) :
    ⇑(T t (M.symm f)) =ᵐ[volume] fun x => phase v (x-t) * f (x-t) :=
  (freeTransportTranslation freeTransportSelfAdjoint t _).trans
    ((measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae_eq_comp (hs f))

include hs hV in
theorem comm (hv : Continuous v) (hc : HasCompactSupport v) (f : Space) :
    Tendsto (fun t => dq (M.symm f) t - M.symm (dq f t))
      (𝓝[≠] 0) (𝓝 ((-Complex.I) • M.symm (V f))) := by
  obtain ⟨U,hU⟩ := orbit
  have ht : Tendsto (fun t => T t f) (𝓝[≠] 0) (𝓝 f) := by
    simp_rw [hU]
    have hu := (U.continuous_orbit f).tendsto 0
    rw [U.at_zero] at hu
    exact hu.mono_left nhdsWithin_le_nhds
  let B := fun g => (-Complex.I) • M.symm (V g)
  let R := fun t : ℝ => (t : ℂ)⁻¹ • (T t (M.symm f) - M.symm (T t f))
  have herr : Tendsto (fun t => R t - B (T t f)) (𝓝[≠] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (‖f‖ + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [uniform hv hc δ hδ] with t h
    rw [dist_zero_right]
    calc
      _ ≤ δ * ‖T t f‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        have tr : ⇑(T t f) =ᵐ[volume] fun x => f (x-t) :=
          freeTransportTranslation freeTransportSelfAdjoint t f
        filter_upwards [Lp.coeFn_sub (R t) (B (T t f)),
          Lp.coeFn_smul (t : ℂ)⁻¹ (T t (M.symm f) - M.symm (T t f)),
          Lp.coeFn_sub (T t (M.symm f)) (M.symm (T t f)),
          translated M hs t f, hs (T t f), tr,
          Lp.coeFn_smul (-Complex.I) (M.symm (V (T t f))), hs (V (T t f)),
          hV (T t f)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
        simp only [h1, R, B, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, h5,
          h7, h8, h9, h6, smul_eq_mul]
        convert mul_le_mul_of_nonneg_right (h x) (norm_nonneg (f (x-t))) using 1
        rw [← norm_mul]
        congr 1
        ring
      _ < ε := by
        rw [hU, LinearIsometryEquiv.norm_map]
        exact (mul_lt_mul_of_pos_left (lt_add_one ‖f‖) hδ).trans_eq
          (div_mul_cancel₀ ε (by positivity : ‖f‖ + 1 ≠ 0))
  have hb : Continuous B := by unfold B; fun_prop
  have hl := herr.add ((hb.tendsto f).comp ht)
  simp only [Function.comp_def, sub_add_cancel, zero_add] at hl
  refine hl.congr fun t => ?_
  simp only [R, dq, map_smul, map_sub, ← smul_sub, sub_sub_sub_cancel_right]

include hs hV in
theorem identity (hv : Continuous v) (hc : HasCompactSupport v) (f g : Space) :
    (f,g) ∈ (A M).graph ↔ (f,g - V f) ∈ freeTransport.graph := by
  rw [conj, ← gen, ← gen]
  have h := comm M V hs hV hv hc f
  constructor
  · intro ht
    have hl := (M.continuous.tendsto _).comp (ht.sub h)
    simpa only [Function.comp_def, sub_sub_cancel, map_sub, map_smul,
      LinearIsometryEquiv.apply_symm_apply, ← smul_sub] using hl
  · intro ht
    have hl := h.add ((M.symm.continuous.tendsto _).comp ht)
    simpa only [Function.comp_def, sub_add_cancel, map_smul, ← smul_add,
      ← map_add, add_sub_cancel] using hl

include hs hV in
theorem domain (hv : Continuous v) (hc : HasCompactSupport v) (f : Space) :
    (∃ g, Tendsto (dq (M.symm f)) (𝓝[≠] 0) (𝓝 g)) ↔ f ∈ freeTransport.domain := by
  constructor
  · rintro ⟨g,h⟩
    have hg : (M.symm f,M.symm (M (Complex.I • g))) ∈ freeTransport.graph := by
      rw [LinearIsometryEquiv.symm_apply_apply, ← gen, smul_smul]
      simpa using h
    have hf := (identity M V hs hV hv hc f _).mp ((conj M f _).mpr hg)
    obtain ⟨x,hx,_⟩ := (LinearPMap.mem_graph_iff _).mp hf
    exact (show (x : Space) = f from hx) ▸ x.property
  · intro hf
    let g := freeTransport ⟨f,hf⟩ + V f
    have hg : (f,g - V f) ∈ freeTransport.graph := by
      unfold g
      rw [add_sub_cancel_right]
      exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨f,hf⟩,rfl,rfl⟩
    exact ⟨_, (gen _ _).mpr ((conj M f g).mp ((identity M V hs hV hv hc f g).mpr hg))⟩

end Gauge

theorem transportGauge : TransportGaugeSpec.gauge := by
  intro v hv hc
  obtain ⟨hp,hn⟩ := Gauge.ends hv.continuous hc
  obtain ⟨M,hm,hs⟩ := Gauge.unit hv.continuous hc
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuous hv.continuous
  obtain ⟨V,hV⟩ := Gauge.mult (fun x => (v x : ℂ))
    ⟨Complex.measurable_ofReal.comp hv.continuous.measurable, c,
      fun x => by simpa using hc' x⟩
  exact ⟨hp, hn, Gauge.uniform hv.continuous hc, M, V, Gauge.A M, hm, hs, hV,
    fun _ => Gauge.translated M hs, fun _ => Gauge.domain M V hs hV hv.continuous hc,
    Gauge.conj M, Gauge.identity M V hs hV hv.continuous hc,
    Gauge.adj M, fun _ => Gauge.ac M, fun _ _ => Gauge.group M⟩

end FourVolumeAnalysis.AN09
