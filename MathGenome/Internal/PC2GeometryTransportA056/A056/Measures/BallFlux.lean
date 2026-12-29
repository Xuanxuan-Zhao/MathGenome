import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFlux
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_COAREA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFluxRadialTest
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFluxFubini
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFluxSimultaneous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace A056.BallFlux
variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}

theorem sphere_null (hΩ : IsOpen Ω) (hp : IsOutwardPolar s μ ν) (x : E n) :
    ∀ᵐ r : ℝ, μ (Subtype.val ⁻¹' sphere x r) = 0 := by
  obtain ⟨_, _, D, hD, rfl, _⟩ := hp
  have := ((bvVariation_theorem hΩ hD.1).2.1 D hD).1.2.1
  have h := Measure.countable_meas_level_set_pos (μ := D.variation)
    (g := fun y : Ω => dist y.val x) (by fun_prop)
  exact ae_iff.mpr ((h.mono fun _ hr => pos_of_ne_zero hr).measure_zero volume)

def line : ℝ ≃ₗᵢ[ℝ] E 1 :=
  ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))).repr

def radial (x y : E n) := line (dist y x)

theorem radial_deriv {x y : E n} (h : y ≠ x) :
    HasFDerivAt (fun z => dist z x)
      (‖y - x‖⁻¹ • innerSL ℝ (y - x)) y := by
  have h0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have d := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq
  have d' := d.sqrt (pow_ne_zero 2 h0)
  simp only [id, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at d'
  simp only [dist_eq_norm]
  convert d' using 1
  ext v
  simp
  field_simp

theorem radial_jac {x y : E n} (h : y ≠ x) :
    rowJacobianAtENNReal (radial x) y = 1 := by
  let L := line.toContinuousLinearEquiv.toContinuousLinearMap
  let A := L.comp (‖y - x‖⁻¹ • innerSL ℝ (y - x))
  have d : HasFDerivAt (radial x) A y := L.hasFDerivAt.comp y (radial_deriv h)
  have ha : A.toLinearMap.comp (LinearMap.adjoint A.toLinearMap) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    obtain ⟨t,rfl⟩ := line.surjective v
    have he : LinearMap.adjoint A.toLinearMap (line t) = (t * ‖y-x‖⁻¹) • (y-x) := by
      apply ext_inner_right ℝ
      intro w
      rw [LinearMap.adjoint_inner_left]
      change ⟪line t, line (‖y-x‖⁻¹ * ⟪y-x,w⟫)⟫ = _
      rw [line.inner_map_map, real_inner_smul_left]
      change (‖y-x‖⁻¹ * ⟪y-x,w⟫) * t = _
      ring
    rw [LinearMap.comp_apply, he]
    change line (‖y-x‖⁻¹ * ⟪y-x, (t * ‖y-x‖⁻¹) • (y-x)⟫) = line t
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    congr 1
    have h0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    field_simp
  simp [rowJacobianAtENNReal, rowJacobianAt, d.differentiableAt, d.fderiv, rowJacobian, ha]

theorem radial_density (hn : 1 ≤ n) (x : E n) :
    ((euclideanVolume n).restrict univ).withDensity (rowJacobianAtENNReal (radial x)) =
    euclideanVolume n := by
  let : NeZero n := ⟨by omega⟩
  rw [Measure.restrict_univ, withDensity_congr_ae (g := 1), withDensity_one]
  filter_upwards [show ∀ᵐ y ∂euclideanVolume n, y ≠ x by simp [ae_iff, euclideanVolume]] with y hy using radial_jac hy

theorem radial_lip (x : E n) : LocallyLipschitzOn univ (radial x) := by
  refine fun _ _ => ⟨1, univ, univ_mem, LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_⟩
  simpa [radial, Real.dist_eq] using abs_dist_sub_le y z x

theorem radial_volume (hn : 1 ≤ n) (hs : NullMeasurableSet s (euclideanVolume n)) (x : E n) :
    AEMeasurable (area s x) volume ∧ euclideanVolume n s = ∫⁻ t, area s x t := by
  let g := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hc := (coarea (by decide : 1 ≤ 1) hn isOpen_univ (radial_lip x)).1 g
  rw [radial_density hn] at hc
  obtain ⟨hm, hm', he⟩ := hc ((aemeasurable_indicator_const_iff _).mpr hs)
  have ht : (fun t => sliceLIntegral (↑(n-1) : ℝ) univ (radial x) g (line t))
      =ᵐ[volume] area s x := by
    filter_upwards [line.measurePreserving.quasiMeasurePreserving.ae hm] with t h
    have hF : fiber univ (radial x) (line t) = sphere x t := by
      ext y
      simp [fiber, radial, dist_eq_norm]
    unfold sliceLIntegral g
    rw [lintegral_indicator₀ ((aemeasurable_indicator_const_iff _).mp h), setLIntegral_one,
      hF, Measure.restrict_apply' isClosed_sphere.measurableSet]
    rfl
  refine ⟨(hm'.comp_quasiMeasurePreserving line.measurePreserving.quasiMeasurePreserving).congr ht, ?_⟩
  unfold g at he
  rw [lintegral_indicator₀ hs, setLIntegral_one,
    ← line.measurePreserving.lintegral_comp_emb line.toHomeomorph.measurableEmbedding] at he
  exact he.trans (lintegral_congr_ae ht)

theorem mass_integral (hn : 1 ≤ n) (hs : NullMeasurableSet s (euclideanVolume n))
    (x : E n) (b : ℝ) :
    IntegrableOn (fun t => (area s x t).toReal) (Iio b) volume ∧
    (∀ᵐ t : ℝ, t < b → area s x t < ∞) ∧
    mass s x b = ∫ t in Iio b, (area s x t).toReal := by
  have hm := (radial_volume hn hs x).1
  have he := (radial_volume hn (hs.inter (show NullMeasurableSet (ball x b) _ from
    measurableSet_ball.nullMeasurableSet)) x).2
  have ht : area (s ∩ ball x b) x = (Iio b).indicator (area s x) := by
    funext t
    by_cases h : t < b
    · rw [indicator_of_mem (show t ∈ Iio b from h)]
      unfold area
      congr 1
      rw [inter_assoc, inter_eq_self_of_subset_right (sphere_subset_ball h)]
    · rw [indicator_of_notMem (show t ∉ Iio b from h)]
      have hz : (s ∩ ball x b) ∩ sphere x t = ∅ := by
        exact eq_empty_of_forall_notMem fun y hy =>
          h ((mem_sphere.mp hy.2) ▸ mem_ball.mp hy.1.2)
      simp [area, hz]
  rw [ht, lintegral_indicator measurableSet_Iio] at he
  have hf : (∫⁻ t in Iio b, area s x t) ≠ ∞ := by
    rw [← he]
    exact (measure_mono inter_subset_right |>.trans_lt measure_ball_lt_top).ne
  have ha := ae_lt_top' hm.restrict hf
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.restrict hf,
    (ae_restrict_iff' measurableSet_Iio).mp ha, ?_⟩
  rw [integral_toReal hm.restrict ha, ← he]
  rfl

theorem mass_calculus (hn : 1 ≤ n) (hs : NullMeasurableSet s (euclideanVolume n))
    (x : E n) :
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval (mass s x) a b ∧
      IntervalIntegrable (fun t => (area s x t).toReal) volume a b ∧
      mass s x b - mass s x a = ∫ t in a..b, (area s x t).toReal) ∧
    ∀ᵐ r : ℝ, area s x r < ∞ ∧ HasDerivAt (mass s x) (area s x r).toReal r := by
  have h := mass_integral hn hs x
  have hl : LocallyIntegrable (fun t => (area s x t).toReal) volume :=
    fun t => ⟨Iio (t+1), Iio_mem_nhds (by linarith), (h _).1⟩
  have he (a : ℝ) : mass s x = (fun r => ∫ t in a..r, (area s x t).toReal) +
      (fun _ => mass s x a) := by
    funext r
    rw [Pi.add_apply, ← intervalIntegral.integral_Iio_sub_Iio' (h r).1 (h a).1,
      (h r).2.2, (h a).2.2, sub_add_cancel]
  constructor
  · intro a b
    have hi : IntervalIntegrable (fun t => (area s x t).toReal) volume a b :=
      intervalIntegrable_iff.mpr ((hl.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    refine ⟨?_, hi, ?_⟩
    · rw [he a]
      exact (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    · rw [(h b).2.2, (h a).2.2, intervalIntegral.integral_Iio_sub_Iio' (h b).1 (h a).1]
  · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hl,
      ae_all_iff.mpr (fun k : ℕ => (h k).2.1)] with r hd hr
    obtain ⟨k,hk⟩ := exists_nat_gt r
    refine ⟨hr k hk, ?_⟩
    rw [he 0]
    exact (hd 0).add_const _

theorem radial_signed (hn : 1 ≤ n) (hs : NullMeasurableSet s (euclideanVolume n))
    (x : E n) (g : E n → ℝ) (hg : IntegrableOn g s (euclideanVolume n)) :
    Integrable (fun t => ∫ y in s ∩ sphere x t, g y ∂H (↑(n-1) : ℝ)) volume ∧
    (∫ y in s, g y ∂euclideanVolume n) =
      ∫ t : ℝ, ∫ y in s ∩ sphere x t, g y ∂H (↑(n-1) : ℝ) := by
  have hc := coarea (by decide : 1 ≤ 1) hn isOpen_univ (radial_lip x)
  dsimp only at hc
  rw [radial_density hn] at hc
  have hm := (hc.1 _ ((aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).mpr hs)).1
  obtain ⟨_, hi, he⟩ := hc.2.2 _ ((integrable_indicator_iff₀ hs).mpr hg)
  have ht : (fun t => sliceIntegral (↑(n-1) : ℝ) univ (radial x) (s.indicator g) (line t))
      =ᵐ[volume] (fun t => ∫ y in s ∩ sphere x t, g y ∂H (↑(n-1) : ℝ)) := by
    filter_upwards [line.measurePreserving.quasiMeasurePreserving.ae hm] with t h
    have hF : fiber univ (radial x) (line t) = sphere x t := by
      ext y
      simp [fiber, radial, dist_eq_norm]
    have hs' := (aemeasurable_indicator_const_iff _).mp h
    unfold sliceIntegral
    rw [integral_indicator₀ hs', Measure.restrict_restrict₀ hs', hF]
  refine ⟨(line.measurePreserving.integrable_comp_of_integrable hi).congr ht, ?_⟩
  rw [integral_indicator₀ hs,
    ← line.measurePreserving.integral_comp line.toHomeomorph.measurableEmbedding] at he
  exact he.trans (integral_congr_ae ht)

theorem radial_weighted (hn : 1 ≤ n) (hs : NullMeasurableSet s (euclideanVolume n))
    (x : E n) (g : E n → ℝ) (φ : ℝ → ℝ)
    (hg : IntegrableOn (fun y => φ (dist y x) * g y) s (euclideanVolume n)) :
    (∫ y in s, φ (dist y x) * g y ∂euclideanVolume n) =
      ∫ t : ℝ, φ t * ∫ y in s ∩ sphere x t, g y ∂H (↑(n-1) : ℝ) := by
  rw [(radial_signed hn hs x _ hg).2]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hh : ∀ᵐ y ∂(H (X := E n) (↑(n-1) : ℝ)).restrict (s ∩ sphere x t), y ∈ sphere x t :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (ae_restrict_mem isClosed_sphere.measurableSet)
  filter_upwards [hh] with y hy
  rw [mem_sphere.mp hy]

/-- Spherical flux and the perimeter bound hold on the same full-measure
set of admissible radii, independently of the test field. -/
theorem ballFlux : statement := by
  intro n hn Ω s hΩ hs μ ν hp x hx
  obtain ⟨hinterval, hderiv⟩ := mass_calculus hn hs.2.1 x
  refine ⟨fun a b _ _ => hinterval a b, ?_⟩
  have hfield (X : E n → E n) (hX : IsBVTest Ω X) :
      ∀ᵐ r : ℝ, r ∈ radii Ω x → flux s μ ν x r X :=
    flux_fubini hn hΩ hs hp x hx X hX
      (radialTest hn hΩ hs hp x hx X hX)
      (fun g hg => (radial_signed hn hs.2.1 x g hg).1)
      (radial_weighted hn hs.2.1 x)
  filter_upwards [hderiv, sphere_null hΩ hp x, simultaneous hn hΩ hs hp x hx hfield]
    with r hmass hnull hall
  intro hr
  exact ⟨hmass.1, hmass.2, hnull, hall hr hmass.1⟩

end A056.BallFlux
