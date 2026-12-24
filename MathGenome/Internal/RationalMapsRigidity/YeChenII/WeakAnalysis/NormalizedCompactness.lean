import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.NormalizedCompactness
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.UniformApproximation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

open Filter Set Function
open scoped Topology
open YeChenII.NormalizedCompactnessSpec

noncomputable section

set_option linter.style.haveILetI false

namespace YeChenII

private lemma exists_small_logarithmic_modulus {R M ε : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ M / Real.sqrt (Real.log (R / r)) < ε := by
  let a : ℝ := M / ε + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let b : ℝ := Real.exp (a ^ 2)
  have hb : 0 < b := Real.exp_pos _
  have hb1 : 1 < b := Real.one_lt_exp_iff.mpr (sq_pos_of_pos ha)
  refine ⟨R / b, div_pos hR hb, (div_lt_iff₀ hb).mpr ?_, ?_⟩
  · simpa using mul_lt_mul_of_pos_left hb1 hR
  rw [show R / (R / b) = b by field_simp [hR.ne', hb.ne']]
  change M / Real.sqrt (Real.log (Real.exp (a ^ 2))) < ε
  rw [Real.log_exp, Real.sqrt_sq ha.le, div_lt_iff₀ ha]
  dsimp [a]
  calc
    M = ε * (M / ε) := by field_simp
    _ < ε * (M / ε + 1) := by gcongr; linarith

private lemma uniform_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : ℕ → X → X) (hc : ∀ n, Continuous (F n))
    (he : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n x y, dist x y < δ →
      dist (F n x) (F n y) < ε) :
    ∃ (σ : ℕ → ℕ) (H : X → X), StrictMono σ ∧
      TendstoUniformly (fun n => F (σ n)) H atTop := by
  let B (n : ℕ) : BoundedContinuousFunction X X := BoundedContinuousFunction.mkOfCompact ⟨F n, hc n⟩
  have hEq : Equicontinuous ((↑) : range B → X → X) := by
    intro x
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := he ε hε
    refine ⟨Metric.ball x (δ / 2), Metric.ball_mem_nhds x (half_pos hδ), ?_⟩
    intro y hy z hz i
    obtain ⟨n, hn⟩ := i.property
    rw [← hn]
    apply h n
    have ht := dist_triangle_right y z x
    exact ht.trans_lt (by
      rw [Metric.mem_ball] at hy hz
      linarith)
  have hCompact := BoundedContinuousFunction.arzela_ascoli univ
    (isCompact_univ : IsCompact (univ : Set X)) (range B) (fun _ _ _ => mem_univ _) hEq
  obtain ⟨H, _, σ, hσ, hH⟩ :=
    hCompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨σ, H, hσ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hH⟩

private lemma uniform_inverse_limits {X : Type*} [MetricSpace X]
    (A B : ℕ → X → X) (H G : X → X)
    (hAc : ∀ n, Continuous (A n)) (hBc : ∀ n, Continuous (B n))
    (hBA : ∀ n, LeftInverse (B n) (A n)) (hAB : ∀ n, RightInverse (B n) (A n))
    (hHu : TendstoUniformly A H atTop) (hGu : TendstoUniformly B G atTop) :
    Continuous H ∧ Continuous G ∧ LeftInverse G H ∧ RightInverse G H := by
  have hHc := hHu.continuous (Frequently.of_forall hAc)
  have hGc := hGu.continuous (Frequently.of_forall hBc)
  refine ⟨hHc, hGc, ?_, ?_⟩
  · intro x
    have ht := hGu.tendsto_comp hGc.continuousAt (hHu.tendsto_at x)
    have heq (n : ℕ) : B n (A n x) = x := hBA n x
    simp only [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro x
    have ht := hHu.tendsto_comp hHc.continuousAt (hGu.tendsto_at x)
    have heq (n : ℕ) : A n (B n x) = x := hAB n x
    simp only [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma uniform_limit_eq_of_constant {X Y : Type*} [MetricSpace Y]
    {A : ℕ → X → Y} {H : X → Y} (x : X) (y : Y)
    (h : TendstoUniformly A H atTop) (hconst : ∀ n, A n x = y) : H x = y := by
  have ht := h.tendsto_at x
  simp only [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem compactnessFromLogarithmicOscillation : compactnessFromLogarithmicOscillation_type := by
  intro p q F R M hR hM hnormalized hosc
  obtain ⟨m, htop, hdist, hcompact⟩ := sphericalMetric
  letI : MetricSpace S := m
  have hd (x y : S) : dist x y = DiskSpec.sphericalDist x y := hdist x y
  have hself (x : S) : DiskSpec.sphericalDist x x = 0 := by rw [← hd, dist_self]
  have he (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > (0 : ℝ), ∀ n x y, sphericalDist x y < δ →
        sphericalDist (F n x) (F n y) < ε ∧
        sphericalDist ((F n).symm x) ((F n).symm y) < ε := by
    obtain ⟨r, hr, hrR, hsmall⟩ := exists_small_logarithmic_modulus hR hM hε
    have har := Real.arctan_pos.mpr hr
    refine ⟨Real.arctan r, har, fun n x y hxy => ?_⟩
    have hx : x ∈ sphericalDisk x (Real.arctan r) := by
      change DiskSpec.sphericalDist x x < Real.arctan r
      rwa [hself]
    exact ⟨((hosc n).1 r hr hrR x x y hx hxy).trans_lt hsmall,
      ((hosc n).2 r hr hrR x x y hx hxy).trans_lt hsmall⟩
  have hcont (L : S → S) :
      @Continuous S S m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace L ↔ Continuous L := by
    rw [htop]
  have hc (n : ℕ) : @Continuous S S m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace (F n) := (hcont _).mpr (F n).continuous
  have hci (n : ℕ) : @Continuous S S m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace (F n).symm := (hcont _).mpr (F n).symm.continuous
  have hu (A : ℕ → S → S) (L : S → S) :
      SphericalUniformLimit A L ↔ TendstoUniformly A L atTop := by
    rw [Metric.tendstoUniformly_iff]
    simp only [SphericalUniformLimit, dist_comm (L _) (A _ _), hd]
  have hpass :
      ∀ (σ : ℕ → ℕ) (H G : S → S),
        SphericalUniformLimit (fun n => F (σ n)) H →
        SphericalUniformLimit (fun n => (F (σ n)).symm) G →
        ∃ e : S ≃ₜ S, (⇑e = H) ∧ (⇑e.symm = G) ∧ NormalizedOnTriples p q e ∧
          HasLogarithmicOscillation R M e ∧ HasLogarithmicOscillation R M e.symm := by
    intro σ H G hH hG
    have hHu := (hu _ _).mp hH
    have hGu := (hu _ _).mp hG
    have ⟨hHc, hGc, hGH, hHG⟩ :=
      @uniform_inverse_limits S m (fun n => F (σ n)) (fun n => (F (σ n)).symm)
        H G (fun n => hc (σ n)) (fun n => hci (σ n))
        (fun n => (F (σ n)).symm_apply_apply) (fun n => (F (σ n)).apply_symm_apply) hHu hGu
    let e : S ≃ₜ S :=
      { toFun := H
        invFun := G
        left_inv := hGH
        right_inv := hHG
        continuous_toFun := (hcont _).mp hHc
        continuous_invFun := (hcont _).mp hGc }
    have hn : NormalizedOnTriples p q e := by
      refine ⟨(hnormalized 0).1, (hnormalized 0).2.1, fun i => ?_⟩
      change H (p i) = q i
      exact @uniform_limit_eq_of_constant S S m _ _ (p i) (q i) hHu
        (fun n => (hnormalized (σ n)).2.2 i)
    have closed_bound (A : ℕ → S → S) (L : S → S)
        (hU : TendstoUniformly A L atTop)
        (hA : ∀ n, HasLogarithmicOscillation R M (A n)) :
        HasLogarithmicOscillation R M L := by
      intro r hr hrR x y z hy hz
      rw [← hd]
      exact le_of_tendsto ((hU.tendsto_at y).dist (hU.tendsto_at z))
        (Eventually.of_forall fun n => by rw [hd]; exact hA n r hr hrR x y z hy hz)
    exact ⟨e, rfl, rfl, hn, closed_bound _ _ hHu (fun n => (hosc (σ n)).1),
      closed_bound _ _ hGu (fun n => (hosc (σ n)).2)⟩
  refine ⟨he, fun σ H G _ => hpass σ H G, ?_⟩
  obtain ⟨σ, H, hσ, hH⟩ := @uniform_subsequence S m hcompact (fun n => F n) hc (by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := he ε hε
    exact ⟨δ, hδ, fun n x y hxy => by rw [hd]; exact (h n x y (by change DiskSpec.sphericalDist x y < δ; exact hd x y ▸ hxy)).1⟩)
  obtain ⟨τ, G, hτ, hG⟩ := @uniform_subsequence S m hcompact (fun n => (F (σ n)).symm)
    (fun n => hci (σ n)) (by
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := he ε hε
      exact ⟨δ, hδ, fun n x y hxy => by rw [hd]; exact (h (σ n) x y (by change DiskSpec.sphericalDist x y < δ; exact hd x y ▸ hxy)).2⟩)
  have hH' : TendstoUniformly (fun n => F (σ (τ n))) H atTop := by
    rw [Metric.tendstoUniformly_iff] at hH ⊢
    intro ε hε
    exact hτ.tendsto_atTop.eventually (hH ε hε)
  have hH' := (hu _ _).mpr hH'
  have hG' := (hu _ _).mpr hG
  obtain ⟨e, heH, heG, hen, heo, heio⟩ := hpass (σ ∘ τ) H G hH' hG'
  exact ⟨σ ∘ τ, e, hσ.comp hτ, hen, heH.symm ▸ hH', heG.symm ▸ hG', heo, heio⟩


open D12Complex (SphereCoordinate sphereCoordinate infinityParametrization)
open D12Complex.Chordal (stereographic chordal chordal_half_chord continuous_stereographic)
open private dist_zero_finite dist_zero_infty exists_rotation_center physicalChart_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

private lemma continuous_spherical_distance (x : DiskSpec.S) :
    Continuous (DiskSpec.sphericalDist x) := by
  unfold DiskSpec.sphericalDist
  simp_rw [chordal_half_chord]
  exact Real.continuous_arcsin.comp
    ((continuous_const.dist continuous_stereographic).div_const 2)

private lemma spherical_distance_inverse_param (z : ℂ) :
    DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (infinityParametrization z) =
      Real.pi / 2 - Real.arctan ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    simpa using dist_zero_infty
  · rw [D12Complex.infinityParametrization_ne_zero z hz, dist_zero_finite, norm_inv]
    exact Real.arctan_inv_of_pos (norm_pos_iff.mpr hz)

private lemma preconnected_spherical_exterior (x : DiskSpec.S) {a : ℝ}
    (ha : 0 < a) (hap : a < Real.pi / 2) :
    IsPreconnected {y | a < DiskSpec.sphericalDist x y} := by
  obtain ⟨c, u, _, hcenter⟩ := exists_rotation_center x
  let Rot := DiskSpec.rotationAt c u x
  have hRot : Continuous Rot := by
    have hm := sphericalMetric
    obtain ⟨m, htop, hd, _⟩ := hm
    letI : MetricSpace DiskSpec.S := m
    have hIso : Isometry Rot := Isometry.of_dist_eq (fun p q => by
      rw [hd, hd]; exact (rotationAt_isometry c u x).2 p q)
    have hC := hIso.continuous
    change @Continuous DiskSpec.S DiskSpec.S m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace Rot at hC
    rwa [htop] at hC
  let b := Real.tan (Real.pi / 2 - a)
  have hba : Real.arctan b = Real.pi / 2 - a :=
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)
  have hrule (z : ℂ) : a < DiskSpec.sphericalDist x (Rot (infinityParametrization z)) ↔
      z ∈ Metric.ball (0 : ℂ) b := by
    rw [← hcenter, show DiskSpec.sphericalDist
      (Rot (DiskSpec.sphereFinite 0)) (Rot (infinityParametrization z)) =
      DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (infinityParametrization z)
      from (rotationAt_isometry c u x).2 _ _, spherical_distance_inverse_param]
    rw [Metric.mem_ball, dist_zero_right, ← Real.arctan_strictMono.lt_iff_lt (a := ‖z‖) (b := b), hba]
    constructor <;> intro h <;> linarith
  have himage : (Rot ∘ infinityParametrization) '' Metric.ball (0 : ℂ) b =
      {y | a < DiskSpec.sphericalDist x y} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hrule z).mpr hz
    · intro hy
      obtain ⟨w, rfl⟩ := (rotationAt_isometry c u x).1.surjective y
      have hn : w ≠ DiskSpec.sphereFinite 0 := by
        intro h
        have hy' : a < DiskSpec.sphericalDist x x := by
          simpa only [mem_ofPred_eq, h, hcenter] using hy
        change a < Real.arcsin (chordal x x) at hy'
        simp [D12Complex.Chordal.chordal_self] at hy'
        exact (not_lt_of_ge ha.le) hy'
      have hrep : ∃ z : ℂ, infinityParametrization z = w := by
        induction w using OnePoint.rec with
        | infty => exact ⟨0, D12Complex.infinityParametrization_zero⟩
        | coe w =>
          have hw : w ≠ 0 := fun h => hn (by subst w; rfl)
          exact ⟨w⁻¹, by simp only [D12Complex.infinityParametrization_ne_zero _ (inv_ne_zero hw),
            inv_inv, D12Complex.sphereFinite]⟩
      obtain ⟨z, rfl⟩ := hrep
      exact ⟨z, (hrule z).mp hy, rfl⟩
  rw [← himage]
  exact (convex_ball (0 : ℂ) b).isPreconnected.image _
    (hRot.comp D12Complex.continuous_infinityParametrization).continuousOn

/-- If the image of a concentric circle lies in a ball and some exterior point
maps outside that ball, the whole inner disk maps into the closed ball. -/
private lemma disk_image_inside_small_ball
    (H : DiskSpec.S ≃ₜ DiskSpec.S) (x w : DiskSpec.S) {t a : ℝ}
    (ha : 0 < a) (hap : a < Real.pi / 2)
    (hboundary : ∀ z, DiskSpec.sphericalDist x z = t →
      DiskSpec.sphericalDist w (H z) ≤ a)
    (hext : ∃ z, t < DiskSpec.sphericalDist x z ∧ a < DiskSpec.sphericalDist w (H z))
    {y : DiskSpec.S} (hy : DiskSpec.sphericalDist x y < t) :
    DiskSpec.sphericalDist w (H y) ≤ a := by
  let U := {v | a < DiskSpec.sphericalDist w v}
  let V := H.symm '' U
  have hc : IsPreconnected V := (preconnected_spherical_exterior w ha hap).image _
    H.symm.continuous.continuousOn
  have hne : ∀ z ∈ V, DiskSpec.sphericalDist x z ≠ t := by
    rintro _ ⟨z, hz, rfl⟩ heq
    have hb := hboundary (H.symm z) heq
    rw [H.apply_symm_apply] at hb
    exact (not_lt_of_ge hb) hz
  obtain ⟨z, hz, hz'⟩ := hext
  have hside : ∃ z ∈ V, t < DiskSpec.sphericalDist x z :=
    ⟨z, ⟨H z, hz', H.symm_apply_apply z⟩, hz⟩
  by_contra! hy'
  have hmem : y ∈ V := ⟨H y, hy', H.symm_apply_apply y⟩
  have hsets := hc.mapsTo_Ioi_or_Iio (continuous_spherical_distance x).continuousOn hne
  rcases hsets with h | h
  · exact (not_lt_of_ge hy.le) (h hmem)
  · obtain ⟨v, hv, hv'⟩ := hside
    exact (not_lt_of_ge hv'.le) (h hv)


open MeasureTheory
open scoped ENNReal ContDiff Real

private def polarPoint (r θ : ℝ) : ℂ := Complex.polarCoord.symm (r, θ)

private lemma polarPoint_eq_circleMap (r θ : ℝ) : polarPoint r θ = circleMap 0 r θ := by
  simp [polarPoint, circleMap, Complex.exp_ofReal_mul_I]

private lemma polarPoint_continuous : Continuous (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by
  simp only [polarPoint, Complex.polarCoord_symm_apply]
  fun_prop

private lemma polar_weighted_average
    (E : ℂ → ℝ) (hc : Continuous E) (hn : ∀ z, 0 ≤ E z)
    {C r R : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hrR : r < R)
    (hE : (∫⁻ z, ENNReal.ofReal (E z)) ≤ ENNReal.ofReal C) :
    ∃ t ∈ Ioo r R, (∫ θ in Ioo (-π) π, t ^ 2 * E (polarPoint t θ)) ≤
      (C + 1) / Real.log (R / r) := by
  let B : ℝ × ℝ → ℝ := fun p => p.1 * E (polarPoint p.1 p.2)
  have hB : Continuous B := continuous_fst.mul (hc.comp polarPoint_continuous)
  have hpos : ∀ t ∈ Ioo r R ×ˢ Ioo (-π) π, 0 ≤ B t :=
    fun t ht => mul_nonneg (hr.trans ht.1.1).le (hn _)
  have hBi : IntegrableOn B (Ioo r R ×ˢ Ioo (-π) π) := by
    refine (hB.continuousOn.integrableOn_compact ((isCompact_Icc : IsCompact (Icc r R)).prod (isCompact_Icc : IsCompact (Icc (-π) π)))).mono_set ?_
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hpolar : (∫ p in Ioo r R ×ˢ Ioo (-π) π, B p) ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal hBi (ae_restrict_of_forall_mem
      (measurableSet_Ioo.prod measurableSet_Ioo) hpos)]
    apply le_trans _ hE
    rw [← Complex.lintegral_comp_polarCoord_symm]
    refine le_trans ?_ (lintegral_mono_set (s := Ioo r R ×ˢ Ioo (-π) π) ?_)
    · apply lintegral_mono_ae
      apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      change ENNReal.ofReal (p.1 * E (polarPoint p.1 p.2)) ≤
        ENNReal.ofReal p.1 * ENNReal.ofReal (E (polarPoint p.1 p.2))
      rw [ENNReal.ofReal_mul (hr.trans hp.1.1).le]
    · rw [polarCoord_target]
      exact prod_mono (fun t ht => hr.trans ht.1) (Subset.refl _)
  have hFubini :
      (∫ p in Ioo r R ×ˢ Ioo (-π) π, B p) =
        ∫ t in Ioo r R, ∫ θ in Ioo (-π) π, B (t, θ) := by
    exact setIntegral_prod _ hBi
  let k := (C + 1) / Real.log (R / r)
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hki : IntegrableOn (fun t : ℝ => k * t⁻¹) (Ioo r R) := by
    apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
    exact (continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (hr.trans_le ht.1).ne'))).integrableOn_compact
      isCompact_Icc
  have hki_val : (∫ t in Ioo r R, k * t⁻¹) = C + 1 := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hrR.le,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hr (hr.trans hrR)]
    exact div_mul_cancel₀ (C + 1) hlog.ne'
  by_contra! h
  have hmono : (∫ t in Ioo r R, k * t⁻¹) ≤
      ∫ t in Ioo r R, ∫ θ in Ioo (-π) π, B (t, θ) := by
    have hi : IntegrableOn (fun t => ∫ θ in Ioo (-π) π, B (t, θ)) (Ioo r R) := by
      change Integrable B (((volume : Measure ℝ).prod volume).restrict
        (Ioo r R ×ˢ Ioo (-π) π)) at hBi
      rw [← Measure.prod_restrict] at hBi
      exact hBi.integral_prod_left
    apply setIntegral_mono_on hki hi measurableSet_Ioo
    · intro t ht
      have ht0 : 0 < t := hr.trans ht.1
      have hh := le_of_lt (h t ht)
      have heq :
          (∫ θ in Ioo (-π) π, t ^ 2 * E (polarPoint t θ)) =
          t * (∫ θ in Ioo (-π) π, B (t, θ)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun θ => by dsimp [B]; ring
      rw [heq] at hh
      rw [← div_eq_mul_inv, div_le_iff₀ ht0, mul_comm]
      exact hh
  rw [hki_val, ← hFubini] at hmono
  linarith


open D12Complex.Chordal (Euclidean3 finiteStereographic)
open D12Complex (HolomorphicGermAt finiteCoordinate)
open private coordinate_open coordinate_exists coordinate_inverse_continuous
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private physicalChart_injective physicalChart_scalar_deriv complex_derivative_det
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

private lemma coordinate_target_univ (c : SphereCoordinate) :
    (sphereCoordinate c).target = univ := by cases c <;> rfl

private def stereoCoordinate (c : SphereCoordinate) : ℂ → Euclidean3 :=
  stereographic ∘ (sphereCoordinate c).symm

private lemma stereoCoordinate_smooth (c : SphereCoordinate) :
    ContDiff ℝ ∞ (stereoCoordinate c) := by
  cases c
  · change ContDiff ℝ ∞ finiteStereographic
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> dsimp [finiteStereographic]
    all_goals simp only [Complex.sq_norm, Complex.normSq_apply]
    all_goals
      have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
      have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
      have hne (z : ℂ) : 1 + (z.re * z.re + z.im * z.im) ≠ 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      fun_prop (disch := exact hne _)
  · change ContDiff ℝ ∞ (fun z => stereographic (infinityParametrization z))
    simp_rw [D12Complex.SphericalDerivative.stereographic_infinityParametrization]
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> dsimp
    all_goals simp only [Complex.sq_norm, Complex.normSq_apply]
    all_goals
      have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
      have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
      have hne (z : ℂ) : 1 + (z.re * z.re + z.im * z.im) ≠ 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      fun_prop (disch := exact hne _)

private lemma stereoCoordinate_norm_deriv (c : SphereCoordinate) (w v : ℂ) :
    ‖fderiv ℝ (stereoCoordinate c) w v‖ = 2 * ‖v‖ / (1 + ‖w‖ ^ 2) := by
  cases c
  · exact D12Complex.Marty.norm_fderiv_finiteStereographic w v
  · exact D12Complex.Marty.norm_fderiv_reciprocalStereographic w v

private lemma chart_smooth_at (H : DiskSpec.S ≃ₜ DiskSpec.S)
    (hH : SmoothSphereMap H) (c d : SphereCoordinate) (z : ℂ)
    (hz : H ((sphereCoordinate c).symm z) ∈ (sphereCoordinate d).source) :
    ContDiffAt ℝ ∞ (sphereMapIn H c d) z := by
  have hn : sphereMapCoordinateDomain univ H c d ∈ 𝓝 z := by
    change (sourceCoordinateDomain univ c ∩
      (H ∘ (sphereCoordinate c).symm) ⁻¹' (sphereCoordinate d).source) ∈ 𝓝 z
    refine inter_mem ?_ ((H.continuous.comp (coordinate_inverse_continuous c)).continuousAt
      ((coordinate_open d).mem_nhds hz))
    simp [sourceCoordinateDomain, QcSpec.sourceCoordinateDomain, coordinate_target_univ]
  exact (hH c d).contDiffAt hn

private lemma stereo_homeomorph_chart (H : DiskSpec.S ≃ₜ DiskSpec.S)
    (hH : SmoothSphereMap H) (c d : SphereCoordinate) (z : ℂ)
    (hz : H ((sphereCoordinate c).symm z) ∈ (sphereCoordinate d).source) :
    let G := stereographic ∘ H ∘ (sphereCoordinate c).symm
    ContDiffAt ℝ ∞ G z ∧ ∀ v : ℂ,
      ‖fderiv ℝ G z v‖ = 2 * ‖fderiv ℝ (sphereMapIn H c d) z v‖ /
        (1 + ‖sphereMapIn H c d z‖ ^ 2) := by
  dsimp only
  have hchart := chart_smooth_at H hH c d z hz
  have heq : stereoCoordinate d ∘ sphereMapIn H c d =ᶠ[𝓝 z]
      stereographic ∘ H ∘ (sphereCoordinate c).symm := by
    filter_upwards [(H.continuous.comp (coordinate_inverse_continuous c)).continuousAt
      ((coordinate_open d).mem_nhds hz)] with y hy
    change stereographic ((sphereCoordinate d).symm
      (sphereCoordinate d (H ((sphereCoordinate c).symm y)))) =
      stereographic (H ((sphereCoordinate c).symm y))
    exact congrArg stereographic ((sphereCoordinate d).left_inv hy)
  refine ⟨((stereoCoordinate_smooth d).contDiffAt.comp z hchart).congr_of_eventuallyEq heq.symm, ?_⟩
  intro v
  rw [← heq.fderiv_eq, fderiv_comp z ((stereoCoordinate_smooth d).differentiable
    (by simp)).differentiableAt (hchart.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, stereoCoordinate_norm_deriv]

private lemma norm_complex_real_operator (L : ℂ →L[ℝ] Euclidean3) :
    ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im v).symm
  nth_rw 1 [hv]
  rw [map_add, map_smul, map_smul]
  calc
    ‖v.re • L 1 + v.im • L Complex.I‖ ≤ ‖v.re • L 1‖ + ‖v.im • L Complex.I‖ :=
      norm_add_le _ _
    _ ≤ (‖L 1‖ + ‖L Complex.I‖) * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
      exact add_le_add (by rw [mul_comm ‖L 1‖]; gcongr; exact Complex.abs_re_le_norm v)
        (by rw [mul_comm ‖L Complex.I‖]; gcongr; exact Complex.abs_im_le_norm v)

private lemma norm_chart_energy (H : DiskSpec.S ≃ₜ DiskSpec.S)
    (hH : SmoothSphereMap H) (z : ℂ) :
    let G := stereographic ∘ H ∘ DiskSpec.sphereFinite
    let w := H (DiskSpec.sphereFinite z)
    let d : SphereCoordinate := @ite _ (w = DiskSpec.sphereInfty) (Classical.propDecidable _) .reciprocal .finite
    ‖fderiv ℝ G z‖ ^ 2 ≤ 8 * (DiskSpec.sphericalDensity (sphereCoordinate d w) ^ 2 *
      (‖QcSpec.planePartial 1 (QcSpec.sphereMapIn H .finite d) z‖ ^ 2 +
        ‖QcSpec.planePartial Complex.I (QcSpec.sphereMapIn H .finite d) z‖ ^ 2)) := by
  classical
  dsimp only
  let w := H (DiskSpec.sphereFinite z)
  let d : SphereCoordinate := if w = DiskSpec.sphereInfty then .reciprocal else .finite
  have hw : w ∈ (sphereCoordinate d).source := by
    by_cases hw' : w = DiskSpec.sphereInfty
    · rw [show d = .reciprocal by simp [d, hw'], hw']
      exact OnePoint.infty_ne_coe 0
    · rw [show d = .finite by simp [d, hw']]
      exact hw'
  obtain ⟨_, h⟩ := stereo_homeomorph_chart H hH .finite d z hw
  let L := fderiv ℝ (stereographic ∘ H ∘ DiskSpec.sphereFinite) z
  have hbound := norm_complex_real_operator L
  change ∀ v : ℂ, ‖L v‖ = 2 * ‖fderiv ℝ (sphereMapIn H .finite d) z v‖ /
    (1 + ‖sphereMapIn H .finite d z‖ ^ 2) at h
  have hs : ‖L‖ ^ 2 ≤ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg L) hbound 2
    nlinarith [sq_nonneg (‖L 1‖ - ‖L Complex.I‖)]
  refine hs.trans_eq ?_
  change 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) =
    8 * ((1 + ‖sphereMapIn H .finite d z‖ ^ 2)⁻¹ ^ 2 *
      (‖fderiv ℝ (sphereMapIn H .finite d) z 1‖ ^ 2 +
        ‖fderiv ℝ (sphereMapIn H .finite d) z Complex.I‖ ^ 2))
  rw [h 1, h Complex.I]
  ring


private lemma stereo_rotated_smooth (H : DiskSpec.S ≃ₜ DiskSpec.S)
    (hH : SmoothSphereMap H) (c : SphereCoordinate) (u : DiskSpec.UnitPhase)
    (x : DiskSpec.S) :
    ContDiff ℝ ∞ (stereographic ∘ H ∘ DiskSpec.A c u x 1) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let P := DiskSpec.A c u x 1
  have hp := physicalChart_holomorphic c u x 1 one_pos z
  obtain ⟨hp, d, hd, hF⟩ := hp
  let F := sphereCoordinate d ∘ P
  obtain ⟨U, hzU, hU, hUdiff⟩ := hF
  have hAna : AnalyticAt ℂ F z := by
    apply DifferentiableOn.analyticAt _ (hU.mem_nhds hzU)
    exact fun y hy => (hUdiff y hy).differentiableWithinAt
  have hFc : ContDiffAt ℝ ∞ F z := (hAna.restrictScalars (𝕜 := ℝ)).contDiffAt
  obtain ⟨e, he⟩ := coordinate_exists (H ((sphereCoordinate d).symm (F z)))
  have hg := (stereo_homeomorph_chart H hH d e (F z) he).1
  refine (hg.comp z hFc).congr_of_eventuallyEq ?_
  filter_upwards [hp ((coordinate_open d).mem_nhds hd)] with a ha
  change stereographic (H (P a)) =
    stereographic (H ((sphereCoordinate d).symm (sphereCoordinate d (P a))))
  exact (congrArg (stereographic ∘ H) ((sphereCoordinate d).left_inv ha)).symm

private lemma rotated_energy_bound (H : DiskSpec.S ≃ₜ DiskSpec.S)
    (hH : SmoothSphereMap H) (c : SphereCoordinate) (u : DiskSpec.UnitPhase)
    (x : DiskSpec.S) {C : ℝ}
    (hE : sphericalDirichletEnergy H ≤ ENNReal.ofReal C) :
    (∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (stereographic ∘ H ∘ DiskSpec.A c u x 1) z‖ ^ 2))
      ≤ ENNReal.ofReal (8 * C) := by
  let P := DiskSpec.A c u x 1
  let F := finiteCoordinate ∘ P
  let V := P ⁻¹' ({DiskSpec.sphereInfty}ᶜ)
  let G := stereographic ∘ H ∘ DiskSpec.sphereFinite
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ G z‖ ^ 2)
  have hP : Continuous P := continuous_iff_continuousAt.mpr
    (fun z => (physicalChart_holomorphic c u x 1 one_pos z).1)
  have hV : IsOpen V := isClosed_singleton.isOpen_compl.preimage hP
  have hfin (z : ℂ) (hz : z ∈ V) : DiskSpec.sphereFinite (F z) = P z :=
    (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hz).symm
  have hF : InjOn F V := fun a ha b hb hab =>
    physicalChart_injective c u x 1 one_pos (by change P a = P b; rw [← hfin a ha, ← hfin b hb, hab])
  have hD (z : ℂ) (hz : z ∈ V) :
      HasFDerivAt F ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ) z :=
    (physicalChart_scalar_deriv c u x 1 one_pos z hz).1.hasFDerivAt.restrictScalars ℝ
  have hGe : ∀ z, ContDiffAt ℝ ∞ G z := by
    intro z
    obtain ⟨d, hd⟩ := coordinate_exists (H (DiskSpec.sphereFinite z))
    exact (stereo_homeomorph_chart H hH .finite d z hd).1
  have hnull : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ V := by
    by_cases h : (P ⁻¹' {DiskSpec.sphereInfty}).Nonempty
    · obtain ⟨a, ha⟩ := h
      have heq : P ⁻¹' {DiskSpec.sphereInfty} = {a} := by
        ext b
        exact ⟨fun hb => mem_singleton_iff.mpr (physicalChart_injective c u x 1 one_pos
          ((mem_singleton_iff.mp hb).trans (mem_singleton_iff.mp ha).symm)),
          fun hb => mem_singleton_iff.mp hb ▸ ha⟩
      have hV' : V = {a}ᶜ := by
        change (P ⁻¹' {DiskSpec.sphereInfty})ᶜ = _
        rw [heq]
      rw [hV', ae_iff]
      simp
    · rw [not_nonempty_iff_eq_empty] at h
      change ∀ᵐ z ∂(volume : Measure ℂ), z ∈ (P ⁻¹' {DiskSpec.sphereInfty})ᶜ
      simp [h]
  calc
    _ = ∫⁻ z in V, ENNReal.ofReal (‖fderiv ℝ (stereographic ∘ H ∘ P) z‖ ^ 2) := by
      rw [← setLIntegral_univ]
      apply setLIntegral_congr
      filter_upwards [hnull] with z hz
      simp [hz]
    _ ≤ ∫⁻ z in V, ENNReal.ofReal
        |((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ).det| * g (F z) := by
      apply lintegral_mono_ae
      apply ae_restrict_of_forall_mem hV.measurableSet
      intro z hz
      have heq : G ∘ F =ᶠ[𝓝 z] stereographic ∘ H ∘ P := by
        filter_upwards [hV.mem_nhds hz] with a ha
        exact congrArg (stereographic ∘ H) (hfin a ha)
      rw [← heq.fderiv_eq,
        ((hGe (F z)).differentiableAt (by simp)).hasFDerivAt.comp z (hD z hz) |>.fderiv,
        complex_derivative_det, abs_of_nonneg (sq_nonneg _)]
      change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
        using ContinuousLinearMap.opNorm_comp_le (fderiv ℝ G (F z))
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ)
    _ = ∫⁻ z in F '' V, g z :=
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV.measurableSet
        (fun z hz => (hD z hz).hasFDerivWithinAt) hF g).symm
    _ ≤ ∫⁻ z, g z := by
      simpa only [setLIntegral_univ] using
        (lintegral_mono_set (f := g) (μ := volume) (subset_univ (F '' V)))
    _ ≤ ENNReal.ofReal 8 * sphericalDirichletEnergy H := by
      unfold sphericalDirichletEnergy QcSpec.sphericalDirichletEnergy QcSpec.sphericalDirichletEnergyFrom
      rw [← lintegral_const_mul' _ _ (by simp)]
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      exact ENNReal.ofReal_le_ofReal (norm_chart_energy H hH z)
    _ ≤ ENNReal.ofReal (8 * C) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      gcongr


private lemma integral_sq_le (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ θ in a..b, f θ) ^ 2 ≤ (b - a) * ∫ θ in a..b, f θ ^ 2 := by
  let A := ∫ θ in a..b, f θ
  let m := A / (b - a)
  have he : (∫ θ in a..b, (f θ - m) ^ 2) =
      (∫ θ in a..b, f θ ^ 2) - (2 * m) * A + m ^ 2 * (b - a) := by
    calc
      _ = ∫ θ in a..b, f θ ^ 2 - (2 * m) * f θ + m ^ 2 := by
        apply intervalIntegral.integral_congr
        intro θ _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        · simp [A, smul_eq_mul, mul_comm]
        all_goals
          apply Continuous.intervalIntegrable
          fun_prop
  have hnon := intervalIntegral.integral_nonneg_of_forall (μ := volume) (f := fun θ => (f θ - m) ^ 2)
    hab.le (fun θ => sq_nonneg _)
  rw [he] at hnon
  have hm : m * (b - a) = A := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have h := mul_nonneg hnon (sub_nonneg.mpr hab.le)
  change A ^ 2 ≤ _
  nlinarith [congrArg (fun t : ℝ => m * t) hm, congrArg (fun t : ℝ => A * t) hm]

private lemma small_circle_image (H : DiskSpec.S ≃ₜ DiskSpec.S)
    (hH : SmoothSphereMap H) (c : SphereCoordinate) (u : DiskSpec.UnitPhase)
    (x : DiskSpec.S) (hx : x ∈ (sphereCoordinate c).source) {C r R : ℝ}
    (hC : 0 ≤ C) (hE : sphericalDirichletEnergy H ≤ ENNReal.ofReal C)
    (hr : 0 < r) (hrR : r < R) :
    ∃ t ∈ Ioo r R, ∃ w : DiskSpec.S,
      ∀ z, DiskSpec.sphericalDist x z = Real.arctan t →
        DiskSpec.sphericalDist w (H z) ≤ (π / 4) * Real.sqrt (2 * π * (8 * C + 1)) /
          Real.sqrt (Real.log (R / r)) := by
  let P := DiskSpec.A c u x 1
  let G := stereographic ∘ H ∘ P
  let E : ℂ → ℝ := fun z => ‖fderiv ℝ G z‖ ^ 2
  have hG := stereo_rotated_smooth H hH c u x
  obtain ⟨t, ht, hav⟩ := polar_weighted_average E ((hG.continuous_fderiv (by simp)).norm.pow 2)
    (fun _ => sq_nonneg _) (by positivity : 0 ≤ 8 * C) hr hrR
    (rotated_energy_bound H hH c u x hE)
  let γ := G ∘ circleMap 0 t
  let s : ℝ → ℝ := fun θ => ‖deriv γ θ‖
  have hγ : ContDiff ℝ ∞ γ := hG.comp (by unfold circleMap; fun_prop)
  have hs : Continuous s := (hγ.continuous_deriv (by simp)).norm
  have hti : 0 < t := hr.trans ht.1
  have hspt (θ : ℝ) : s θ ^ 2 ≤ t ^ 2 * E (polarPoint t θ) := by
    rw [polarPoint_eq_circleMap]
    have hder := (hG.differentiable (by simp) (circleMap 0 t θ)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap 0 t θ)
    change ‖deriv γ θ‖ ^ 2 ≤ _
    rw [hder.deriv]
    have hb := (fderiv ℝ G (circleMap 0 t θ)).le_opNorm (circleMap 0 t θ * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hti] at hb
    change _ ≤ t ^ 2 * ‖fderiv ℝ G (circleMap 0 t θ)‖ ^ 2
    rw [← mul_pow]
    simpa only [mul_comm] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hab : -π ≤ π := by linarith [Real.pi_pos]
  have hsq : (∫ θ in -π..π, s θ ^ 2) ≤ (8 * C + 1) / Real.log (R / r) := by
    refine le_trans (intervalIntegral.integral_mono_on hab
      ((hs.pow 2).intervalIntegrable _ _) ?_ (fun θ _ => hspt θ)) ?_
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul ((hG.continuous_fderiv (by simp)).norm.pow 2 |>.comp
        (polarPoint_continuous.comp (continuous_const.prodMk continuous_id)))
    · rw [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
      exact hav
  have hsnn : 0 ≤ ∫ θ in -π..π, s θ :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hsle : (∫ θ in -π..π, s θ) ≤ Real.sqrt (2 * π * (8 * C + 1)) /
      Real.sqrt (Real.log (R / r)) := by
    have h := integral_sq_le s hs (show -π < π by linarith [Real.pi_pos])
    have hb : (∫ θ in -π..π, s θ) ^ 2 ≤ (2 * π * (8 * C + 1)) / Real.log (R / r) := by
      calc
        _ ≤ (π - -π) * ∫ θ in -π..π, s θ ^ 2 := h
        _ ≤ (π - -π) * ((8 * C + 1) / Real.log (R / r)) :=
          mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hab)
        _ = _ := by ring
    simpa only [Real.sqrt_sq hsnn, Real.sqrt_div (by positivity : 0 ≤ 2 * π * (8 * C + 1))]
      using Real.sqrt_le_sqrt hb
  let w := H (P (circleMap 0 t (-π)))
  refine ⟨t, ht, w, ?_⟩
  intro z hz
  obtain ⟨y, rfl⟩ := (rotationAt_isometry c u x).1.surjective z
  have hy : y ≠ DiskSpec.sphereInfty := by
    intro h
    nth_rw 1 [← rotationAt_center c u x hx] at hz
    rw [(rotationAt_isometry c u x).2, h, dist_zero_infty] at hz
    exact (Real.arctan_lt_pi_div_two t).ne hz.symm
  let a := finiteCoordinate y
  have hya : DiskSpec.sphereFinite a = y :=
    (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hy).symm
  rw [← hya] at hz ⊢
  have hai : ‖a‖ = t := by
    nth_rw 1 [← rotationAt_center c u x hx] at hz
    rw [(rotationAt_isometry c u x).2, dist_zero_finite] at hz
    exact Real.arctan_strictMono.injective hz
  let θ := Complex.arg a
  have hθ : θ ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have harg : circleMap 0 t θ = a := by
    rw [← hai]
    simp [circleMap, θ]
  have hPa : P (circleMap 0 t θ) = DiskSpec.rotationAt c u x (DiskSpec.sphereFinite a) := by
    rw [harg]
    simp [P, DiskSpec.A]
  have hn : ‖γ θ - γ (-π)‖ ≤ ∫ ξ in -π..π, s ξ :=
    (norm_sub_le_integral_of_norm_deriv_le_of_le hθ.1 hγ.continuous.continuousOn
      ((hγ.differentiable (by simp)).differentiableOn) (Eventually.of_forall fun _ _ => le_rfl)
      (hs.intervalIntegrable _ _)).trans
        (intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2
          (Eventually.of_forall fun _ => norm_nonneg _) (hs.intervalIntegrable _ _))
  have hh := (sphericalChordalBounds w (H (DiskSpec.rotationAt c u x (DiskSpec.sphereFinite a)))).2.1
  rw [chordal_half_chord, ← hPa, dist_comm, dist_eq_norm] at hh
  change (2 / π) * DiskSpec.sphericalDist w (H (P (circleMap 0 t θ))) ≤
    ‖γ θ - γ (-π)‖ / 2 at hh
  rw [← hPa]
  have hfinal := (mul_le_mul_of_nonneg_left (hh.trans (div_le_div_of_nonneg_right
    (hn.trans hsle) (by norm_num))) (show 0 ≤ π / 2 by positivity))
  have hcancel : π / 2 * (2 / π) = 1 := by field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hcancel, one_mul] at hfinal
  convert hfinal using 1
  ring


open private sphericalDist_triangle sphericalDist_comm sphericalDist_le_half_pi
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

private lemma triple_separation (p : Fin 3 → DiskSpec.S) (hp : Injective p) :
    ∃ δ > (0 : ℝ), ∀ i j, i ≠ j → δ ≤ DiskSpec.sphericalDist (p i) (p j) := by
  let J := {ij : Fin 3 × Fin 3 | ij.1 ≠ ij.2}
  have hJ : J.Nonempty := ⟨(0, 1), by decide⟩
  obtain ⟨ij, hij, hmin⟩ := J.exists_min_image
    (fun ij => DiskSpec.sphericalDist (p ij.1) (p ij.2)) (Set.toFinite _) hJ
  obtain ⟨m, _, hm, _⟩ := sphericalMetric
  have hpos : 0 < DiskSpec.sphericalDist (p ij.1) (p ij.2) := by
    rw [← hm]
    letI : MetricSpace DiskSpec.S := m
    exact dist_pos.mpr (fun h => hij (hp h))
  exact ⟨_, hpos, fun i j h => hmin (i, j) h⟩

private lemma two_marked_points_outside (p : Fin 3 → DiskSpec.S) (x : DiskSpec.S)
    {δ d : ℝ} (hsep : ∀ i j, i ≠ j → δ ≤ DiskSpec.sphericalDist (p i) (p j))
    (hd : 2 * d < δ) :
    ∃ i j, i ≠ j ∧ d < DiskSpec.sphericalDist x (p i) ∧ d < DiskSpec.sphericalDist x (p j) := by
  have aux {i j} (hij : i ≠ j) (hi : DiskSpec.sphericalDist x (p i) ≤ d) :
      d < DiskSpec.sphericalDist x (p j) := by
    by_contra! hj
    have hh := sphericalDist_triangle (p i) x (p j)
    rw [sphericalDist_comm (p i) x] at hh
    linarith [hsep i j hij]
  by_cases h0 : DiskSpec.sphericalDist x (p 0) ≤ d
  · exact ⟨1, 2, by decide, aux (by decide) h0, aux (by decide) h0⟩
  by_cases h1 : DiskSpec.sphericalDist x (p 1) ≤ d
  · exact ⟨0, 2, by decide, lt_of_not_ge h0, aux (by decide) h1⟩
  · exact ⟨0, 1, by decide, lt_of_not_ge h0, lt_of_not_ge h1⟩

private lemma normalized_map_disk_oscillation (p q : Fin 3 → DiskSpec.S)
    (H : DiskSpec.S ≃ₜ DiskSpec.S) (hn : NormalizedOnTriples p q H)
    (hH : SmoothSphereMap H) {C a₀ R δ₁ δ₂ : ℝ} (hC : 0 ≤ C)
    (hE : sphericalDirichletEnergy H ≤ ENNReal.ofReal C)
    (ha : 0 < a₀) (hap : a₀ < π / 2) (hR : Real.arctan R = a₀)
    (hδ₁ : 2 * a₀ < δ₁) (hδ₂ : 2 * a₀ < δ₂)
    (hs₁ : ∀ i j, i ≠ j → δ₁ ≤ DiskSpec.sphericalDist (p i) (p j))
    (hs₂ : ∀ i j, i ≠ j → δ₂ ≤ DiskSpec.sphericalDist (q i) (q j)) :
    HasLogarithmicOscillation R
      (max 2 (π / (2 * a₀)) * ((π / 4) * Real.sqrt (2 * π * (8 * C + 1)))) H := by
  intro r hr hrR x y z hy hz
  obtain ⟨c, u, hx, _⟩ := exists_rotation_center x
  obtain ⟨t, ht, w, hw⟩ := small_circle_image H hH c u x hx hC hE hr hrR
  let b := (π / 4) * Real.sqrt (2 * π * (8 * C + 1))
  let d := Real.sqrt (Real.log (R / r))
  let a := b / d
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div hr).mpr hrR))
  have hb : 0 < b := by dsimp [b]; positivity
  have ha' : 0 < a := div_pos hb hd
  change DiskSpec.sphericalDist (H y) (H z) ≤ max 2 (π / (2 * a₀)) * b / d
  rw [mul_div_assoc]
  have hdist : Real.arctan t < a₀ := hR ▸ Real.arctan_strictMono ht.2
  by_cases hsmall : a < a₀
  · obtain ⟨i, j, hij, hi, hj⟩ :=
      two_marked_points_outside p x hs₁ (show 2 * Real.arctan t < δ₁ by linarith)
    have hfar : ∃ v, Real.arctan t < DiskSpec.sphericalDist x v ∧
        a < DiskSpec.sphericalDist w (H v) := by
      by_cases hi' : a < DiskSpec.sphericalDist w (H (p i))
      · exact ⟨p i, hi, hi'⟩
      · refine ⟨p j, hj, ?_⟩
        by_contra! hj'
        have hh := sphericalDist_triangle (H (p i)) w (H (p j))
        rw [sphericalDist_comm (H (p i)) w, hn.2.2 i, hn.2.2 j] at hh
        rw [hn.2.2 i] at hi'
        rw [hn.2.2 j] at hj'
        linarith [hs₂ i j hij, le_of_not_gt hi']
    have hy' : DiskSpec.sphericalDist x y < Real.arctan t :=
      (show DiskSpec.sphericalDist x y < Real.arctan r from hy).trans (Real.arctan_strictMono ht.1)
    have hz' : DiskSpec.sphericalDist x z < Real.arctan t :=
      (show DiskSpec.sphericalDist x z < Real.arctan r from hz).trans (Real.arctan_strictMono ht.1)
    have hwy := disk_image_inside_small_ball H x w ha' (hsmall.trans hap) hw hfar hy'
    have hwz := disk_image_inside_small_ball H x w ha' (hsmall.trans hap) hw hfar hz'
    have ht := sphericalDist_triangle (H y) w (H z)
    rw [sphericalDist_comm (H y) w] at ht
    exact (show DiskSpec.sphericalDist (H y) (H z) ≤ 2 * a by linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha'.le)
  · have hlarge : a₀ ≤ a := le_of_not_gt hsmall
    refine (sphericalDist_le_half_pi _ _).trans ?_
    calc
      π / 2 = (π / (2 * a₀)) * a₀ := by field_simp
      _ ≤ max 2 (π / (2 * a₀)) * a :=
        mul_le_mul (le_max_right _ _) hlarge ha.le (by positivity)

theorem normalizedEnergyOscillation : normalizedEnergyOscillation_type := by
  intro p q hp hq C hC
  obtain ⟨δ₁, hδ₁, hs₁⟩ := triple_separation p hp
  obtain ⟨δ₂, hδ₂, hs₂⟩ := triple_separation q hq
  let a₀ := min (min δ₁ δ₂ / 4) (π / 8)
  have ha₀ : 0 < a₀ := lt_min (by positivity) (by positivity)
  have hap : a₀ < π / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hsep₁ : 2 * a₀ < δ₁ := by
    have h := (min_le_left (min δ₁ δ₂ / 4) (π / 8)).trans
      (div_le_div_of_nonneg_right (min_le_left δ₁ δ₂) (by norm_num : (0 : ℝ) ≤ 4))
    linarith
  have hsep₂ : 2 * a₀ < δ₂ := by
    have h := (min_le_left (min δ₁ δ₂ / 4) (π / 8)).trans
      (div_le_div_of_nonneg_right (min_le_right δ₁ δ₂) (by norm_num : (0 : ℝ) ≤ 4))
    linarith
  let R := Real.tan a₀
  have har : Real.arctan R = a₀ := Real.arctan_tan (by linarith [Real.pi_pos]) hap
  refine ⟨R, max 2 (π / (2 * a₀)) * ((π / 4) * Real.sqrt (2 * π * (8 * C + 1))),
    Real.arctan_pos.mp (har ▸ ha₀), by positivity, ?_⟩
  intro H hn hH hHi he hei
  have hni : NormalizedOnTriples q p H.symm :=
    ⟨hq, hp, fun i => by rw [← hn.2.2 i, H.symm_apply_apply]⟩
  exact ⟨normalized_map_disk_oscillation p q H hn hH hC he ha₀ hap har hsep₁ hsep₂ hs₁ hs₂,
    normalized_map_disk_oscillation q p H.symm hni hHi hC hei ha₀ hap har hsep₂ hsep₁ hs₂ hs₁⟩

end YeChenII
