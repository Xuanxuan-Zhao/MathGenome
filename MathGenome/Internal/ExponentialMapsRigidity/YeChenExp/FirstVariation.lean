import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FirstVariation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HolomorphicParameter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass
import Mathlib.Analysis.Complex.AbsMax
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Metric Set D12Complex
open scoped ContDiff ENNReal NNReal Topology

namespace YeChenExp

open Specs.YeChenExp.FirstVariation
open Specs.YeChenExp.Resolvent (coefficientNorm)
open Specs.YeChenExp.WeakPass (WeakL2ConvergesOn SphericallyUniformly)
open private fixes_marks_of_solution diagonal_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beltrami
open private chart_uniform_limit chart_map_continuous from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass

private theorem dslope_bound {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hB : ∀ t ∈ sphere 0 R, ‖f t‖ ≤ B) :
    ∀ t ∈ closedBall 0 R, ‖dslope f 0 t‖ ≤ (2 * B) / R := by
  have hd : DifferentiableOn ℂ (dslope f 0) (closedBall 0 R) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds _ hR)).mpr hf
  have hbound : ∀ t ∈ sphere (0 : ℂ) R, ‖dslope f 0 t‖ ≤ (2 * B) / R := by
    intro t ht
    have hnorm : ‖t‖ = R := by simpa [mem_sphere, dist_zero_right] using ht
    have hnt : t ≠ 0 := by intro he; simp [he] at hnorm; linarith
    have h0 : ‖f 0‖ ≤ B := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hf.mono closure_ball_subset_closedBall).diffContOnCl _ (subset_closure (mem_ball_self hR))
      rwa [frontier_ball _ hR.ne']
    rw [dslope_of_ne _ hnt, slope_def_field, sub_zero, norm_div, hnorm]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hB t ht])) hR.le
  intro t ht
  rcases eq_or_lt_of_le (mem_closedBall.mp ht) with he | hl
  · exact hbound t (mem_sphere.mpr he)
  · apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.mono closure_ball_subset_closedBall).diffContOnCl _ (subset_closure (mem_ball.mpr hl))
    rwa [frontier_ball _ hR.ne']

private theorem uniform_variation {F : ℂ → ℂ → ℂ}
    (hbound : ∀ K : Set ℂ, IsCompact K → ∃ R B : ℝ, 0 < R ∧
      ∀ z ∈ K, DifferentiableOn ℂ (fun t => F t z) (closedBall 0 R) ∧
        ∀ t ∈ closedBall 0 R, ‖F t z‖ ≤ B) :
    TendstoLocallyUniformly (fun t z => (F t z - F 0 z) / t)
      (fun z => deriv (fun t => F t z) 0) (𝓝[≠] (0 : ℂ)) := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, B, hR, h⟩ := hbound K hK
  let C := (2 * (2 * B / R)) / R
  have hest (z : ℂ) (hz : z ∈ K) (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) R) (ht0 : t ≠ 0) :
      ‖(F t z - F 0 z) / t - deriv (fun t => F t z) 0‖ ≤ C * ‖t‖ := by
    let g := dslope (fun t => F t z) 0
    have hg : DifferentiableOn ℂ g (closedBall 0 R) :=
      (Complex.differentiableOn_dslope (closedBall_mem_nhds _ hR)).mpr (h z hz).1
    have hgb : ∀ t ∈ sphere (0 : ℂ) R, ‖g t‖ ≤ 2 * B / R :=
      fun s hs => dslope_bound hR (h z hz).1
        (fun w hw => (h z hz).2 w (sphere_subset_closedBall hw)) s (sphere_subset_closedBall hs)
    have he := dslope_bound hR hg hgb t ht
    rw [dslope_of_ne _ ht0, slope_def_field, sub_zero, norm_div] at he
    have heq : g t = (F t z - F 0 z) / t := by
      dsimp [g]
      rw [dslope_of_ne _ ht0, slope_def_field, sub_zero]
    rwa [heq, show g 0 = deriv (fun t => F t z) 0 from dslope_same _ _,
      div_le_iff₀ (norm_pos_iff.mpr ht0)] at he
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), C * ‖t‖ < ε :=
    ((continuous_const.mul continuous_norm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      : Tendsto (fun t : ℂ => C * ‖t‖) _ (𝓝 (C * ‖(0 : ℂ)‖))).eventually_lt_const
        (by simpa using hε)
  filter_upwards [hsmall, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hR),
    self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ))] with t hεt ht ht0 z hz
  rw [dist_comm, dist_eq_norm]
  exact (hest z hz t ht (by simpa using ht0)).trans_lt hεt


private theorem chart_identity (c : SphereChart) (z : ℂ) :
    chartMap (Homeomorph.refl Sphere) c c z = z :=
  (sphereChart c).right_inv (by cases c <;> exact mem_univ z)

private theorem chart_reciprocal {H : Sphere ≃ₜ Sphere}
    (hH : FixesSphereMarks H) {z : ℂ} (hz : z ≠ 0) :
    chartMap H .reciprocal .reciprocal z = (chartMap H .finite .finite z⁻¹)⁻¹ := by
  have hmem : z⁻¹ ∈ chartMapDomain H .finite .finite := by
    rw [diagonal_domain H hH]; trivial
  have hf : H (sphereFinite z⁻¹) = sphereFinite (chartMap H .finite .finite z⁻¹) :=
    ((sphereChart .finite).left_inv hmem.2).symm
  change infinityCoordinate (H (infinityParametrization z)) = _
  rw [infinityParametrization_ne_zero _ hz, hf, infinityCoordinate_sphereFinite]

private theorem chart_zero_reciprocal {H : Sphere ≃ₜ Sphere} (hH : FixesSphereMarks H) :
    chartMap H .reciprocal .reciprocal 0 = 0 := by
  change infinityCoordinate (H (infinityParametrization 0)) = 0
  rw [infinityParametrization_zero, hH.2.2, infinityCoordinate_sphereInfty]

private theorem chart_finite_ne_zero {H : Sphere ≃ₜ Sphere}
    (hH : FixesSphereMarks H) {z : ℂ} (hz : z ≠ 0) :
    chartMap H .finite .finite z ≠ 0 := by
  have hzmem : z ∈ chartMapDomain H .finite .finite := by
    rw [diagonal_domain H hH]; trivial
  intro he
  have hi := (sphereChart .finite).left_inv hzmem.2
  change sphereFinite (chartMap H .finite .finite z) = H (sphereFinite z) at hi
  rw [he, ← hH.1] at hi
  exact hz (OnePoint.coe_injective (H.injective hi.symm))

private theorem chart_parameter_derivative {D : Set ℂ} (hD : IsOpen D) (h0 : (0 : ℂ) ∈ D)
    {H : ℂ → Sphere ≃ₜ Sphere} (hH0 : H 0 = Homeomorph.refl Sphere)
    (hfix : ∀ t ∈ D, FixesSphereMarks (H t))
    (hhol : ∀ z, DifferentiableOn ℂ (fun t => chartMap (H t) .finite .finite z) D) :
    (∀ c z, DifferentiableOn ℂ (fun t => chartMap (H t) c c z) D) ∧
    ∀ c, (fun z => deriv (fun t => chartMap (H t) c c z) 0) =
      vectorInChart c ⟨fun z => deriv (fun t => chartMap (H t) .finite .finite z) 0, 0⟩ := by
  have hrec0 : EqOn (fun t => chartMap (H t) .reciprocal .reciprocal 0) (fun _ => 0) D :=
    fun t ht => chart_zero_reciprocal (hfix t ht)
  have hrec (z : ℂ) (hz : z ≠ 0) :
      EqOn (fun t => chartMap (H t) .reciprocal .reciprocal z)
        (fun t => (chartMap (H t) .finite .finite z⁻¹)⁻¹) D :=
    fun t ht => chart_reciprocal (hfix t ht) hz
  constructor
  · intro c z
    cases c
    · exact hhol z
    · by_cases hz : z = 0
      · subst z
        exact (differentiableOn_const (c := (0 : ℂ))).congr (fun t ht => hrec0 ht)
      · exact ((hhol z⁻¹).inv fun t ht => chart_finite_ne_zero (hfix t ht) (inv_ne_zero hz)).congr
          (hrec z hz)
  · intro c
    cases c
    · rfl
    · funext z
      have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ D := hD.mem_nhds h0
      by_cases hz : z = 0
      · subst z
        have he : (fun t => chartMap (H t) .reciprocal .reciprocal 0) =ᶠ[𝓝 0] (fun _ => 0) :=
          hnear.mono fun t ht => hrec0 ht
        simpa [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart] using he.deriv_eq
      · have he : (fun t => chartMap (H t) .reciprocal .reciprocal z) =ᶠ[𝓝 0]
            (fun t => (chartMap (H t) .finite .finite z⁻¹)⁻¹) :=
          hnear.mono fun t ht => hrec z hz ht
        rw [he.deriv_eq]
        have hinv := ((hhol z⁻¹).differentiableAt hnear).hasDerivAt.inv
          (chart_finite_ne_zero (hfix 0 h0) (inv_ne_zero hz))
        change HasDerivAt (fun t => (chartMap (H t) .finite .finite z⁻¹)⁻¹) _ 0 at hinv
        rw [hinv.deriv, hH0, chart_identity]
        simp [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart, hz, div_eq_mul_inv,
          inv_pow, mul_comm]

private theorem coordinate_variation {D : Set ℂ} (hD : IsOpen D) (h0 : (0 : ℂ) ∈ D)
    {H : ℂ → Sphere ≃ₜ Sphere} (hH0 : H 0 = Homeomorph.refl Sphere)
    (hnear : SphericallyUniformly (𝓝 (0 : ℂ)) (fun t => H t) (H 0))
    (hhol : ∀ c z, DifferentiableOn ℂ (fun t => chartMap (H t) c c z) D)
    (c : SphereChart) :
    TendstoLocallyUniformly (fun t z => (chartMap (H t) c c z - z) / t)
      (fun z => deriv (fun t => chartMap (H t) c c z) 0) (𝓝[≠] (0 : ℂ)) := by
  have hid (z : ℂ) : chartMap (H 0) c c z = z := hH0 ▸ chart_identity c z
  rw [show (fun (t : ℂ) z => (chartMap (H t) c c z - z) / t) =
    (fun (t : ℂ) z => (chartMap (H t) c c z - chartMap (H 0) c c z) / t) from
      funext fun t => funext fun z => by rw [hid]]
  apply uniform_variation
  intro K hK
  have hsub : K ⊆ chartMapDomain (H 0) c c := by
    rw [hH0, diagonal_domain _ ⟨rfl, rfl, rfl⟩]
    exact subset_univ _
  obtain ⟨_, _, B, hB⟩ := chart_uniform_limit (H 0).continuous hnear c c hK hsub
  have hnearD : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ D := hD.mem_nhds h0
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hnearD.and hB)
  refine ⟨r / 2, B, by positivity, ?_⟩
  have hball : closedBall (0 : ℂ) (r / 2) ⊆ ball (0 : ℂ) r :=
    closedBall_subset_ball (by linarith)
  exact fun z hz => ⟨(hhol c z).mono (fun t ht => (hrsub (hball ht)).1),
    fun t ht => (hrsub (hball ht)).2 z hz⟩


open private weak_gradient_mono weak_partial_unique eLpNorm_chart_le memLp_on_open
  pairing_bound pairing_inner uniform_pairing from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass
open private sphere_smooth_gradients spherical_area_lt_top from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakIntegration
open private bound_of_coefficientNorm mul_bound from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HolomorphicParameter
open private gradient_hasWeakDbar from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Transition

private theorem weak_norm_le {ι : Type} {l : Filter ι} [l.NeBot]
    {U : Set ℂ} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (h : WeakL2ConvergesOn l U f g) {C : ℝ≥0}
    (hC : ∀ᶠ i in l, eLpNorm (f i) 2 (planeArea.restrict U) ≤ C) :
    eLpNorm g 2 (planeArea.restrict U) ≤ C := by
  let μ := planeArea.restrict U
  let φ : ℂ → ℂ := fun z => star (g z)
  have hφ : MemLp φ 2 μ := h.1.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hφnorm : eLpNorm φ 2 μ = eLpNorm g 2 μ :=
    eLpNorm_congr_norm_ae hφ.aestronglyMeasurable h.1.aestronglyMeasurable
      (Eventually.of_forall fun z => Complex.norm_conj (g z))
  have hlim := (continuous_enorm.tendsto _).comp (h.2.2 φ hφ)
  have hle : ‖∫ z, g z * φ z ∂μ‖ₑ ≤ (C : ℝ≥0∞) * eLpNorm g 2 μ := by
    apply le_of_tendsto hlim
    filter_upwards [h.2.1, hC] with i hi hiC
    exact (pairing_bound hi hφ).trans (by rw [hφnorm]; gcongr)
  let w := h.1.toLp g
  have hconj : (hφ.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap).toLp _ = w := by
    apply Lp.ext
    filter_upwards [(hφ.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap).coeFn_toLp,
      h.1.coeFn_toLp] with z hz hw
    simpa [φ] using hz.trans (by simpa [φ] using hw.symm)
  rw [pairing_inner h.1 hφ, hconj, inner_self_eq_norm_sq_to_K] at hle
  have hw : ‖w‖ₑ = eLpNorm g 2 μ := Lp.enorm_toLp h.1
  change ‖((‖w‖ : ℝ) : ℂ) ^ 2‖ₑ ≤ _ at hle
  rw [← hw] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)) hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm, toReal_enorm,
    norm_pow, Complex.norm_of_nonneg (norm_nonneg w)] at hreal
  have hnorm : ‖w‖ ≤ (C : ℝ) := by
    rcases (norm_nonneg w).eq_or_lt with hw0 | hw0
    · rw [← hw0]
      exact C.coe_nonneg
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hreal) hw0
  rw [← hw, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hnorm

private theorem bounded_solution_gradient {b : SphereBeltramiCoefficient} {k : ℝ}
    (hb : IsMeasurableBeltrami b) (hbk : BeltramiBound b k) (hk : k < 1)
    {H : Sphere ≃ₜ Sphere} (hH : IsNormalizedBeltramiSolution b H)
    (c : SphereChart) {U : Set ℂ} (hU : IsOpen U) (hK : IsCompact (closure U))
    {B : ℝ} (hB : ∀ z ∈ closure U, ‖chartMap H c c z‖ ≤ B)
    {x y : ℂ → ℂ} (hg : HasWeakGradientOn U (chartMap H c c) x y) :
    let E := ENNReal.ofReal (((1 + k) / (1 - k)) + 1) * sphericalArea univ
    let A := (ENNReal.ofReal ((1 + (max (B + 1) 0) ^ 2) ^ 2) * E) ^ (1 / 2 : ℝ)
    eLpNorm x 2 (planeArea.restrict U) ≤ A ∧ eLpNorm y 2 (planeArea.restrict U) ≤ A := by
  intro E A
  obtain ⟨_, F, G, _, _, _, hF, hG, hlim, _, _, _, _, _, _, hE, _⟩ :=
    weak_integration b k hb hbk hk
  obtain ⟨_, _, huniq⟩ := normalized_beltrami b k hb hbk hk
  have he : G = H := (huniq G hG).trans (huniq H hH).symm
  subst G
  have hsub : closure U ⊆ chartMapDomain H c c := by
    rw [diagonal_domain H (fixes_marks_of_solution hH)]
    exact subset_univ _
  obtain ⟨hdom, hconv, _, _⟩ := chart_uniform_limit H.continuous hlim c c hK hsub
  let dx (n : ℕ) (c d : SphereChart) (z : ℂ) := fderiv ℝ (chartMap (F n) c d) z 1
  let dy (n : ℕ) (c d : SphereChart) (z : ℂ) := fderiv ℝ (chartMap (F n) c d) z Complex.I
  have hgrad : ∀ᶠ n in atTop, HasWeakGradientOn U (chartMap (F n) c c) (dx n c c) (dy n c c) :=
    hdom.mono fun n hn => weak_gradient_mono hU (subset_closure.trans hn)
      (sphere_smooth_gradients (hF n).1.1 c c)
  have hAl : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      spherical_area_lt_top.ne))
  have hbnd : ∀ᶠ n in atTop, eLpNorm (dx n c c) 2 (planeArea.restrict U) ≤ A.toNNReal ∧
      eLpNorm (dy n c c) 2 (planeArea.restrict U) ≤ A.toNNReal := by
    filter_upwards [hdom, Metric.tendstoUniformlyOn_iff.mp hconv 1 zero_lt_one] with n hn hclose
    rw [ENNReal.coe_toNNReal hAl]
    apply eLpNorm_chart_le (F n).continuous (sphere_smooth_gradients (hF n).1.1) hU hK hn
      _ (hE n).1
    intro z hz
    have hc := hclose z (subset_closure hz)
    rw [dist_comm, dist_eq_norm] at hc
    have htri := norm_sub_le (chartMap (F n) c c z - chartMap H c c z) (-chartMap H c c z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    linarith [hB z (subset_closure hz)]
  obtain ⟨x', y', hxy, hx, hy⟩ := weak_gradient_limit hU hK
    ((chart_map_continuous H.continuous c c).mono hsub)
    (hconv.mono subset_closure) hgrad ⟨_, hbnd⟩
  rw [eLpNorm_congr_ae (weak_partial_unique hg.2.2.2.1 hxy.2.2.2.1),
    eLpNorm_congr_ae (weak_partial_unique hg.2.2.2.2 hxy.2.2.2.2), ← ENNReal.coe_toNNReal hAl]
  exact ⟨weak_norm_le hx (hbnd.mono fun _ hn => hn.1),
    weak_norm_le hy (hbnd.mono fun _ hn => hn.2)⟩


open private smooth_weak_gradient from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakIntegration
open private testDbar testDbar_support from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse

private theorem identity_gradient {U : Set ℂ} (hU : IsOpen U) :
    HasWeakGradientOn U id (fun _ => 1) (fun _ => Complex.I) := by
  simpa using smooth_weak_gradient hU (contDiff_id.contDiffOn : ContDiffOn ℝ ∞ (id : ℂ → ℂ) U)

private theorem weak_wirtinger {ι : Type} {l : Filter ι} {U : Set ℂ}
    {dx dy : ι → ℂ → ℂ}
    (hx : WeakL2ConvergesOn l U dx (fun _ => 1))
    (hy : WeakL2ConvergesOn l U dy (fun _ => Complex.I))
    {φ : ℂ → ℂ} (hφ : MemLp φ 2 (planeArea.restrict U)) :
    Tendsto (fun i => ∫ z in U, wirtinger (dx i z) (dy i z) * φ z ∂planeArea) l
      (𝓝 (∫ z in U, φ z ∂planeArea)) := by
  have hpair (x y : ℂ → ℂ) (hx : MemLp x 2 (planeArea.restrict U))
      (hy : MemLp y 2 (planeArea.restrict U)) :
      (∫ z in U, wirtinger (x z) (y z) * φ z ∂planeArea) =
        ((∫ z in U, x z * φ z ∂planeArea) -
          Complex.I * (∫ z in U, y z * φ z ∂planeArea)) / 2 := by
    simp_rw [wirtinger, Specs.YeChenExp.WeakData.wirtinger,
      show ∀ a b p : ℂ, ((a - Complex.I * b) / 2) * p =
        (a * p - Complex.I * (b * p)) / 2 from fun a b p => by ring]
    have hxφ : Integrable (fun z => x z * φ z) (planeArea.restrict U) := hx.integrable_mul hφ
    have hyφ : Integrable (fun z => y z * φ z) (planeArea.restrict U) := hy.integrable_mul hφ
    rw [integral_div, integral_sub hxφ (hyφ.const_mul _), integral_const_mul]
  have h := ((hx.2.2 φ hφ).sub ((tendsto_const_nhds (x := Complex.I)).mul (hy.2.2 φ hφ))).div_const (2 : ℂ)
  rw [← hpair _ _ hx.1 hy.1] at h
  simp only [show wirtinger 1 Complex.I = 1 from by
    simp [wirtinger, Specs.YeChenExp.WeakData.wirtinger, Complex.I_mul_I], one_mul] at h
  exact h.congr' (by filter_upwards [hx.2.1, hy.2.1] with i hi hj; exact (hpair _ _ hi hj).symm)

private theorem coordinate_dbar_test {U : Set ℂ} (hU : IsOpen U)
    (hK : IsCompact (closure U)) {F : ℂ → ℂ → ℂ} {V b : ℂ → ℂ}
    (hV : Continuous V) (hb : MemLp b ⊤ (planeArea.restrict U))
    (hF : TendstoUniformlyOn F id (𝓝[≠] (0 : ℂ)) U)
    (hvar : TendstoUniformlyOn (fun t z => (F t z - z) / t) V (𝓝[≠] (0 : ℂ)) U)
    {dx dy : ℂ → ℂ → ℂ}
    (hcont : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ContinuousOn (F t) (closure U))
    (hgrad : ∀ᶠ t in 𝓝[≠] (0 : ℂ), HasWeakGradientOn U (F t) (dx t) (dy t))
    (hbound : ∃ C : ℝ≥0, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      eLpNorm (dx t) 2 (planeArea.restrict U) ≤ C ∧
        eLpNorm (dy t) 2 (planeArea.restrict U) ≤ C)
    (heq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ᵐ z ∂planeArea.restrict U,
      wirtingerBar (dx t z) (dy t z) = t * b z * wirtinger (dx t z) (dy t z))
    {φ : ℂ → ℂ} (hφ : IsWeakTest U φ) :
    (∫ z in U, b z * φ z ∂planeArea) =
      -(∫ z in U, V z * testDbar φ z ∂planeArea) := by
  let μ := planeArea.restrict U
  have hid := identity_gradient hU
  obtain ⟨x, y, hxy, hx, hy⟩ := weak_gradient_limit hU hK continuous_id.continuousOn hF hgrad hbound
  have hx' : WeakL2ConvergesOn (𝓝[≠] (0 : ℂ)) U dx (fun _ => 1) := by
    have he := weak_partial_unique hxy.2.2.2.1 hid.2.2.2.1
    refine ⟨hx.1.ae_eq he, hx.2.1, fun ψ hψ => ?_⟩
    rw [← integral_congr_ae (he.mono fun z hz => congrArg (· * ψ z) hz)]
    exact hx.2.2 ψ hψ
  have hy' : WeakL2ConvergesOn (𝓝[≠] (0 : ℂ)) U dy (fun _ => Complex.I) := by
    have he := weak_partial_unique hxy.2.2.2.2 hid.2.2.2.2
    refine ⟨hy.1.ae_eq he, hy.2.1, fun ψ hψ => ?_⟩
    rw [← integral_congr_ae (he.mono fun z hz => congrArg (· * ψ z) hz)]
    exact hy.2.2 ψ hψ
  have hφ2 : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have htest : MemLp (b * φ) 2 μ := hb.mul hφ2
  have hl := weak_wirtinger hx' hy' htest
  have htd : Continuous (testDbar φ) := by
    have h := hφ.1.continuous_fderiv (by simp)
    exact (((h.clm_apply (continuous_const (y := (1 : ℂ)))).add
      (continuous_const.mul (h.clm_apply (continuous_const (y := Complex.I))))).div_const 2)
  have hiv : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      AEStronglyMeasurable (fun z => (F t z - z) / t) μ :=
    hgrad.mono fun t ht => by
      simp_rw [div_eq_mul_inv]
      exact (ht.2.2.2.1.2.1.aestronglyMeasurable.sub
        continuous_id.aestronglyMeasurable).mul aestronglyMeasurable_const
  have hr := (uniform_pairing hU hK hV.continuousOn htd hiv hvar).neg
  apply tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [hgrad, heq, hcont, self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ))]
    with t ht hte htc ht0
  have htne : t ≠ 0 := by simpa using ht0
  have hder := (gradient_hasWeakDbar ht).2.2.2 φ hφ
  have hzero := (gradient_hasWeakDbar hid).2.2.2 φ hφ
  change (∫ z, wirtingerBar (dx t z) (dy t z) * φ z ∂μ) = _ at hder
  have hleft : (∫ z, wirtingerBar (dx t z) (dy t z) * φ z ∂μ) =
      t * (∫ z, wirtinger (dx t z) (dy t z) * (b * φ) z ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hte] with z hz
    simp only [Pi.mul_apply, hz]
    ring
  have hF2 : MemLp (F t) 2 μ := memLp_on_open hK htc
  have hI2 : MemLp (id : ℂ → ℂ) 2 μ := memLp_on_open hK continuous_id.continuousOn
  have htd2 : MemLp (testDbar φ) 2 μ := memLp_on_open hK htd.continuousOn
  have hzero' : (∫ z, z * testDbar φ z ∂μ) = 0 := by
    simpa [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar, Complex.I_mul_I, testDbar] using hzero.symm
  rw [hleft] at hder
  change -(∫ z, ((F t z - z) / t) * testDbar φ z ∂μ) = _
  simp_rw [show ∀ a b c : ℂ, ((a - b) / t) * c = (a * c - b * c) / t from fun a b c => by ring]
  have hFprod : Integrable (fun z => F t z * testDbar φ z) μ := hF2.integrable_mul htd2
  have hIprod : Integrable (fun z => z * testDbar φ z) μ := hI2.integrable_mul htd2
  rw [integral_div, integral_sub hFprod hIprod,
    hzero', sub_zero, ← neg_div]
  exact (div_eq_iff htne).mpr (by simpa [testDbar, mul_comm] using hder.symm)


open private ae_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea

private theorem scale_beltrami_chart (c : SphereChart) (b : SphereBeltramiCoefficient) (t : ℂ) :
    beltramiInChart c (fun z => t * b z) =ᵐ[planeArea] fun z => t * beltramiInChart c b z := by
  cases c
  · exact EventuallyEq.rfl
  · filter_upwards [ae_ne_zero] with u hu
    change Specs.YeChenExp.WeakData.beltramiInChart .reciprocal (fun z => t * b z) u =
      t * Specs.YeChenExp.WeakData.beltramiInChart .reciprocal b u
    rw [reciprocal_beltrami _ _ hu, reciprocal_beltrami _ _ hu]
    exact mul_assoc _ _ _

private theorem variation_dbar {D : Set ℂ} (hD : IsOpen D) (h0 : (0 : ℂ) ∈ D)
    {ν : SphereBeltramiCoefficient} {k : ℝ} (hν : IsMeasurableBeltrami ν)
    (hνk : BeltramiBound ν k)
    {H : ℂ → Sphere ≃ₜ Sphere} (hH0 : H 0 = Homeomorph.refl Sphere)
    (hsol : ∀ t ∈ D, IsNormalizedBeltramiSolution (fun z => t * ν z) (H t))
    (hnear : SphericallyUniformly (𝓝 (0 : ℂ)) (fun t => H t) (H 0))
    {V : SphereVectorField} (hV : ContinuousSphereVectorField V)
    (hvar : ∀ c : SphereChart,
      TendstoLocallyUniformly (fun t z => (chartMap (H t) c c z - z) / t)
        (vectorInChart c V) (𝓝[≠] (0 : ℂ))) :
    VectorDbarEquation V ν := by
  classical
  intro c
  let b := beltramiInChart c ν
  have hb : MemLp b ⊤ planeArea := memLp_top_of_bound
    ((beltrami_chart_measurable c ν).mpr hν).aestronglyMeasurable k
    ((beltrami_chart_bound c ν k).mpr hνk)
  have hdom (t : ℂ) (ht : t ∈ D) : chartMapDomain (H t) c c = univ :=
    diagonal_domain _ (fixes_marks_of_solution (hsol t ht)) c
  have hcols (t : ℂ) : ∃ dx dy : ℂ → ℂ, t ∈ D →
      HasWeakGradientOn univ (chartMap (H t) c c) dx dy ∧
        ∀ᵐ z ∂planeArea, wirtingerBar (dx z) (dy z) = t * b z * wirtinger (dx z) (dy z) := by
    by_cases ht : t ∈ D
    · have hcs := (hsol t ht).2.2.2.2 c c
      change SolvesBeltramiOn (chartMapDomain (H t) c c) (chartMap (H t) c c)
        (beltramiInChart c (fun z => t * ν z)) at hcs
      rw [hdom t ht] at hcs
      obtain ⟨x, y, hg, he⟩ := hcs
      rw [Measure.restrict_univ] at he
      refine ⟨x, y, fun _ => ⟨hg, ?_⟩⟩
      filter_upwards [he, scale_beltrami_chart c ν t] with z hz hcz
      rwa [hcz] at hz
    · exact ⟨0, 0, fun hd => (ht hd).elim⟩
  choose dx dy hg using hcols
  refine ⟨isOpen_univ, (hV c).continuousOn.locallyIntegrableOn MeasurableSet.univ,
    locallyIntegrableOn_univ.mpr (hb.locallyIntegrable (by simp)), ?_⟩
  intro φ hφ
  obtain ⟨R, hR, hsupport⟩ := hφ.2.1.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  let U := ball (0 : ℂ) R
  have hU : IsOpen U := isOpen_ball
  have hK : IsCompact (closure U) := by
    rw [show closure U = closedBall (0 : ℂ) R from closure_ball _ hR.ne']
    exact isCompact_closedBall _ _
  have hs0 : closure U ⊆ chartMapDomain (H 0) c c := by
    rw [hdom 0 h0]
    exact subset_univ _
  obtain ⟨_, hconv, B, hB⟩ := chart_uniform_limit (H 0).continuous hnear c c hK hs0
  have hD' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ D :=
    mem_nhdsWithin_of_mem_nhds (hD.mem_nhds h0)
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ * k < (1 / 2 : ℝ) :=
    ((continuous_norm.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      : Tendsto (fun t : ℂ => ‖t‖ * k) _ (𝓝 (‖(0 : ℂ)‖ * k))).eventually_lt_const
        (by norm_num)
  have hgrad : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      HasWeakGradientOn U (chartMap (H t) c c) (dx t) (dy t) :=
    hD'.mono fun t ht => weak_gradient_mono hU (subset_univ _) (hg t ht).1
  have hcont : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ContinuousOn (chartMap (H t) c c) (closure U) :=
    hD'.mono fun t ht => (chart_map_continuous (H t).continuous c c).mono (by
      rw [hdom t ht]; exact subset_univ _)
  let E := ENNReal.ofReal (((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) + 1) * sphericalArea univ
  let A := (ENNReal.ofReal ((1 + (max (B + 1) 0) ^ 2) ^ 2) * E) ^ (1 / 2 : ℝ)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      spherical_area_lt_top.ne))
  have hbound : ∃ C : ℝ≥0, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      eLpNorm (dx t) 2 (planeArea.restrict U) ≤ C ∧
        eLpNorm (dy t) 2 (planeArea.restrict U) ≤ C := by
    refine ⟨A.toNNReal, ?_⟩
    filter_upwards [hD', hsmall, hB.filter_mono nhdsWithin_le_nhds, hgrad] with t ht ht' hb' hg'
    rw [ENNReal.coe_toNNReal hA]
    exact bounded_solution_gradient (aemeasurable_const.mul hν)
      ((mul_bound hνk t).mono fun _ hz => hz.trans ht'.le) (by norm_num)
      (hsol t ht) c hU hK hb' hg'
  have hid : chartMap (H 0) c c = id := funext fun z => by rw [hH0, chart_identity]; rfl
  rw [hid] at hconv
  have hv := (tendstoLocallyUniformly_iff_forall_isCompact.mp (hvar c) (closure U) hK).mono
    subset_closure
  have htest := coordinate_dbar_test hU hK (hV c) (hb.mono_measure Measure.restrict_le_self)
    (((hconv.mono subset_closure).tendstoUniformlyOnFilter.mono_left
      nhdsWithin_le_nhds).tendstoUniformlyOn) hv
    hcont hgrad hbound
    (hD'.mono fun t ht => ae_restrict_of_ae (hg t ht).2) ⟨hφ.1, hφ.2.1, hsupport⟩
  change (∫ z in univ, b z * φ z ∂planeArea) =
    -(∫ z in univ, vectorInChart c V z * testDbar φ z ∂planeArea)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ U)
      (fun z hz => mul_eq_zero_of_right _ (notMem_support.mp
        (fun hs => hz.2 (hsupport (subset_tsupport _ hs))))),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ U)
      (fun z hz => mul_eq_zero_of_right _ (notMem_support.mp
        (fun hs => hz.2 (hsupport (testDbar_support _ hs)))))]
  exact htest

open Specs.YeChenExp.VectorRightInverse (asVectorField)
open private weak_dbar_ae_rhs from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse

theorem first_variation : first_variation_type := by
  intro ν hν hbounded H hH
  let D := {t : ℂ | ‖t‖ * coefficientNorm ν < 1}
  have hD : IsOpen D := isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have h0 : (0 : ℂ) ∈ D := by simp [D]
  obtain ⟨G, hG0, hG, hhol, hlim⟩ := holomorphic_parameter ν hν hbounded
  have hfix : ∀ t ∈ D, FixesSphereMarks (G t) :=
    fun t ht => fixes_marks_of_solution (hG t ht)
  have hnear : SphericallyUniformly (𝓝 (0 : ℂ)) (fun t => G t) (G 0) := by
    intro ε hε
    rw [← nhdsWithin_eq_nhds.mpr (hD.mem_nhds h0)]
    exact ((hlim 0 h0).1 ε hε).mono fun t ht p => (ht p).1
  obtain ⟨hdiff, hder⟩ := chart_parameter_derivative hD h0 hG0 hfix hhol
  let V : SphereVectorField :=
    ⟨fun z => deriv (fun t => chartMap (G t) .finite .finite z) 0, 0⟩
  have hv (c : SphereChart) := coordinate_variation hD h0 hG0 hnear hdiff c
  have hvar (c : SphereChart) : TendstoLocallyUniformly
      (fun t z => (chartMap (G t) c c z - z) / t) (vectorInChart c V)
      (𝓝[≠] (0 : ℂ)) := hder c ▸ hv c
  have hD' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ D :=
    mem_nhdsWithin_of_mem_nhds (hD.mem_nhds h0)
  have hV : ContinuousSphereVectorField V := fun c => (hvar c).continuous
    (hD'.frequently.mono fun t ht => by
      have hc := chart_map_continuous (G t).continuous c c
      rw [diagonal_domain (G t) (hfix t ht) c, continuousOn_univ] at hc
      exact (hc.sub continuous_id).div_const t)
  have heq := variation_dbar hD h0 hν (bound_of_coefficientNorm hν hbounded) hG0 hG hnear hV hvar
  have hn : NormalizedVectorField V := by
    refine ⟨?_, ?_, rfl⟩
    · change deriv (fun t => finiteCoordinate (G t (sphereFinite 0))) 0 = 0
      have h : (fun t => finiteCoordinate (G t (sphereFinite 0))) =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) :=
        (show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ D from hD.mem_nhds h0).mono fun t ht => by
          change finiteCoordinate (G t (sphereFinite 0)) = 0
          rw [(hfix t ht).1, finiteCoordinate_sphereFinite]
      simpa using h.deriv_eq
    · change deriv (fun t => finiteCoordinate (G t (sphereFinite normalizationMark))) 0 = 0
      have h : (fun t => finiteCoordinate (G t (sphereFinite normalizationMark))) =ᶠ[𝓝 (0 : ℂ)]
          (fun _ => normalizationMark) :=
        (show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ D from hD.mem_nhds h0).mono fun t ht => by
          change finiteCoordinate (G t (sphereFinite normalizationMark)) = normalizationMark
          rw [(hfix t ht).2.1, finiteCoordinate_sphereFinite]
      simpa using h.deriv_eq
  have hνLp : MemLp ν ∞ planeArea :=
    memLp_top_of_bound hν.aestronglyMeasurable _ (bound_of_coefficientNorm hν hbounded)
  obtain ⟨R, hR, hRn⟩ := normalized_vector_right_inverse
  obtain ⟨hWc, hWs, hWe⟩ := hR.1 (hνLp.toLp ν)
  have hWe' : VectorDbarEquation (asVectorField (R (hνLp.toLp ν))) ν := by
    intro c
    exact weak_dbar_ae_rhs (hWe c)
      ((beltrami_chart_congr c _ _).mpr hνLp.coeFn_toLp)
  have hVW := normalized_vector_solution_unique ν V _
    hV hWc heq hWe' hn (hRn (hνLp.toLp ν))
  refine ⟨V, hV, hVW.symm ▸ hWs, heq, hn, fun c => ⟨?_, ?_⟩⟩
  · intro K _
    exact hH.mono fun t ht => by
      change K ⊆ chartMapDomain (H t) c c
      rw [diagonal_domain (H t) (fixes_marks_of_solution ht) c]
      exact subset_univ _
  · have hHG : ∀ᶠ t in 𝓝[≠] (0 : ℂ), G t = H t := by
      filter_upwards [hD', hH] with t ht htH
      have hb := bound_of_coefficientNorm hν hbounded
      obtain ⟨_, _, huniq⟩ := normalized_beltrami _ (‖t‖ * coefficientNorm ν)
        (aemeasurable_const.mul hν) (mul_bound hb t) ht
      exact (huniq _ (hG t ht)).trans (huniq _ htH).symm
    exact (hvar c).congr_inseparable (hHG.mono fun t ht z => by
      change Inseparable ((chartMap (G t) c c z - z) / t) ((chartMap (H t) c c z - z) / t)
      rw [ht])

end YeChenExp
