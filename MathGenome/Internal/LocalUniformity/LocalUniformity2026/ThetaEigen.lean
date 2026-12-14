import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ThetaEigen
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Theta
namespace LocalUniformity.Eisenstein.Theta
open Filter Set MeasureTheory
open ZHeightTestSpec
open scoped ComplexConjugate ContDiff Topology ENNReal
open ZSeriesSpec ZFourierSpec ZRecursionSpec
open Hyperbolic Matrix UniqueFactorizationMonoid ZQuotientSpec ZEnergySpec
open CuspSpec (elementNorm representative)
open KubSpec (Group W reduce)
open ZContinuationSpec (continuationDomain convergenceDomain)
open private critical_mem convergence_subset from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
open private smooth_cutoff_on_compact from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Theta
noncomputable section
local instance (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) := borel _
local instance (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩


section ResidueWeak

open ZContinuationSpec (WeakEquation Represents eigenvalue)
open scoped InnerProductSpace

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

/-- A smooth compact test that detects the point in question. -/
theorem residue_test_at {H : Subgroup Group} {m : Integer}
    (hg : Geometry H m) (p : Upper) :
    ∃ φ : OrbitSpace H → ℂ, SmoothTest φ ∧ φ (project H p) ≠ 0 := by
  obtain ⟨φ, hφ, h₁⟩ := smooth_cutoff_on_compact hg (isCompact_singleton (x := project H p))
  exact ⟨φ, hφ, (h₁ (Set.mem_singleton _)).trans_ne one_ne_zero⟩

/-- The cutoff may depend on the test. Take the residue for this one test,
without requiring a global equation for a compactly localized family. -/
private theorem weak_residue_for_test {H : Subgroup Group} {d : VolumeFrame H}
    {F : ℂ → EnergySpace d} {R v : EnergySpace d}
    (hR : WeakSpec.HasResidue F R)
    (hweak : ∀ᶠ z in 𝓝[≠] criticalParameter, WeakEquation z (F z) v 0) :
    WeakEquation criticalParameter R v 0 := by
  let A : EnergySpace d →L[ℂ] ℂ :=
    (innerSL ℂ v.val).comp (energySubmodule d).subtypeL
  let L : EnergySpace d →L[ℂ] ℂ := (innerSL ℂ (scalarMap d v)).comp (scalarMap d)
  have he : Tendsto (fun z => 1 + eigenvalue z) (𝓝[≠] criticalParameter)
      (𝓝 (1 + eigenvalue criticalParameter)) := by
    have hc : Continuous (fun z => 1 + eigenvalue z) := by
      unfold eigenvalue ZContinuationCutoffSpec.eigenvalue
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  unfold WeakSpec.HasResidue at hR
  have hleft := ((A.continuous.tendsto _).comp hR).sub
    (he.mul ((L.continuous.tendsto _).comp hR))
  unfold WeakEquation
  rw [show l2Pair (0 : ScalarL2 d) (scalarMap d v) = 0 by simp [l2Pair]]
  apply tendsto_nhds_unique hleft
  apply tendsto_const_nhds.congr'
  filter_upwards [hweak] with z hz
  change 0 = A ((z - criticalParameter) • F z) -
    (1 + eigenvalue z) * L ((z - criticalParameter) • F z)
  simp only [map_smul, smul_eq_mul]
  change 0 = (z - criticalParameter) * energyPair (F z) v - (1 + eigenvalue z) *
      ((z - criticalParameter) * l2Pair (scalarMap d (F z)) (scalarMap d v))
  unfold WeakEquation at hz
  rw [show l2Pair (0 : ScalarL2 d) (scalarMap d v) = 0 by simp [l2Pair],
    sub_eq_zero] at hz
  rw [hz]
  ring

/-- The local weak equation holds for the very residue used in the
translated expansions, with the cutoff equal to one near the test. -/
theorem residue_weak_equation {ν : Character} {π : PrimaryPrime}
    {H : Subgroup Group} {d : VolumeFrame H} {r : Coordinates → ℂ}
    (hg : Geometry H (KubSpec.level * π.val))
    (hi : ZContinuationSpec.CommonInvariance ν π H)
    (hr : ZTranslatesSpec.RepresentsResidue d ν π r)
    (φ : OrbitSpace H → ℂ) (hφ : SmoothTest φ)
    (v : EnergySpace d) (hv : Represents v φ) :
    ∃ (χ : OrbitSpace H → ℂ) (O : Set (OrbitSpace H)) (R : EnergySpace d)
        (rχ : OrbitSpace H → ℂ),
      SmoothTest χ ∧ IsOpen O ∧ tsupport φ ⊆ O ∧ Set.EqOn χ (fun _ => 1) O ∧
      Represents R rχ ∧ (∀ p : Upper, rχ (project H p) = χ (project H p) * r p.val) ∧
      WeakEquation criticalParameter R v 0 := by
  obtain ⟨e⟩ := ZEnergy.ends H _ hg 2 le_rfl
  obtain ⟨V₀, _, _, U₀, _, _, _, _, hstart, _, htest, hloc⟩ :=
    ZContinuation.local_continuation ν π ![1, 0, 0] H hg hi 2 le_rfl d e
  obtain ⟨χ, O, _, hχ, hO, hsub, hχ₁, _⟩ := htest φ hφ
  obtain ⟨F, hmer, hrep, hweak⟩ := hloc χ hχ
  have hF : WeakSpec.IsLocalContinuation ν π ![1, 0, 0] χ F := by
    refine ⟨hmer, fun s hs => ?_⟩
    filter_upwards [hstart s hs, hrep s (convergence_subset hs)] with z hz hz'
    obtain ⟨f, hf, hrep₀⟩ := hz
    refine ⟨f, hf, hz'.trans ?_⟩
    filter_upwards [hrep₀] with x hx
    change scalarMap d (U₀ z).val x = f x - V₀ z x at hx
    change χ x * (scalarMap d (U₀ z).val x + V₀ z x) = χ x * f x
    rw [hx, sub_add_cancel]
  obtain ⟨R, hR, rχ, hrχ, hp⟩ := (hr χ hχ).2 F hF
  exact ⟨χ, O, R, rχ, hχ, hO, hsub, hχ₁, hrχ, hp, weak_residue_for_test hR
    (hweak φ hφ ⟨O, hO, hsub, hχ₁⟩ v hv _ critical_mem)⟩

end ResidueWeak



section ResidueStrong
open scoped InnerProductSpace
open ZContinuationGreenSpec (quotientGradient quotientLaplacian)
open ZContinuationGreen (quotient_coordinates quotient_operators_congr)
open private smoothTest_representation smoothTest_mul quotient_continuous
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationLocalEnergy
open private compact_green_full laplacian_congr
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationGreen

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

private theorem smooth_quotient_laplacian {H : Subgroup Group} {m : Integer}
    (hg : Geometry H m) (d : VolumeFrame H) {u : OrbitSpace H → ℂ}
    (hu : ContDiffOn ℝ ∞ (liftScalar u) upper) :
    ContDiffOn ℝ ∞ (liftScalar (quotientLaplacian u)) upper := by
  have ho : IsOpen upper := isOpen_lt continuous_const (continuous_apply 2)
  have hp (i : Fin 3) {f : Coordinates → ℂ} (h : ContDiffOn ℝ ∞ f upper) :
      ContDiffOn ℝ ∞ (partialDerivative i f) upper :=
    (h.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  have ht : ContDiffOn ℝ ∞ (fun p : Coordinates => (p 2 : ℂ)) upper := by
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).contDiffOn
  have hl : ContDiffOn ℝ ∞ (laplacian (liftScalar u)) upper :=
    ((ht.pow 2).neg.mul (ContDiffOn.sum (s := Finset.univ) fun i _ => hp i (hp i hu))).add
      (ht.mul (hp 2 hu))
  refine hl.congr ?_
  intro p hp'
  simp only [liftScalar, dite_eq_left hp']
  exact (quotient_coordinates hg.2.2.1 d u hu ⟨p, hp'⟩).2

private theorem test_vanishes_of_ae {H : Subgroup Group} {m : Integer}
    (hg : Geometry H m) (d : VolumeFrame H) {u : OrbitSpace H → ℂ}
    (hu : SmoothTest u) (he : ∀ᵐ x ∂d.measure, u x = 0) (x : OrbitSpace H) :
    u x = 0 := by
  obtain ⟨c, p, rfl⟩ := ZEnergy.chart_cover hg.2.2.1 x
  have hf : liftScalar u =ᵐ[(volume : Measure Coordinates).restrict c.domain] fun _ => 0 := by
    apply ZEnergy.chart_ae_euclidean_of_ae d c (P := fun y => liftScalar u y = 0)
    filter_upwards [he] with y hy
    rintro z rfl
    simpa [liftScalar, c.upper_domain z.property, Chart.chartMap] using hy
  have h := Measure.eqOn_open_of_ae_eq hf c.open_domain
    (hu.2.continuousOn.mono c.upper_domain) continuousOn_const p.property
  simpa [liftScalar, c.upper_domain p.property, Chart.chartMap] using h

/-- A smooth function with zero pairings against compact tests vanishes.
Testing by its product with the squared modulus of a bump gives an exact L² norm. -/
private theorem test_vanishes {H : Subgroup Group} {m : Integer}
    (hg : Geometry H m) (d : VolumeFrame H) {f : OrbitSpace H → ℂ}
    (hf : ContDiffOn ℝ ∞ (liftScalar f) upper)
    (he : ∀ φ : OrbitSpace H → ℂ, SmoothTest φ → (∫ x, f x * star (φ x) ∂d.measure) = 0)
    {ψ : OrbitSpace H → ℂ} (hψ : SmoothTest ψ) (x : OrbitSpace H) (hx : ψ x ≠ 0) :
    f x = 0 := by
  let v := ψ * f
  have hv : SmoothTest v := smoothTest_mul hψ hf
  have hs : ContDiffOn ℝ ∞ (liftScalar (fun y => star (ψ y))) upper := by
    refine (Complex.conjCLE.contDiff.comp_contDiffOn hψ.2).congr ?_
    intro y hy
    simp only [liftScalar, dite_eq_left hy, Function.comp_apply]
    rfl
  let φ := v * (fun y => star (ψ y))
  have hφ : SmoothTest φ := smoothTest_mul hv hs
  have hl := ZEnergy.smoothTest_scalar_memLp hg.2.2.1 d hv
  have hn : hl.toLp v = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    change l2Pair (d := d) (hl.toLp v) (hl.toLp v) = 0
    rw [ZEnergy.l2Pair_eq_integral, ← he φ hφ]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with y hy
    rw [hy]
    simp only [φ, v, Pi.mul_apply, star_mul, star_star]
    ring
  have hv0 : ∀ᵐ y ∂d.measure, v y = 0 := by
    filter_upwards [hl.coeFn_toLp, Lp.coeFn_zero ℂ 2 d.measure] with y hy hy'
    exact hy.symm.trans (hn ▸ hy')
  exact (mul_eq_zero.mp (test_vanishes_of_ae hg d hv hv0 x)).resolve_left hx

/-- Green's identity turns a localized weak solution into a vanishing scalar pairing. -/
private theorem residue_green_pair {H : Subgroup Group} {m : Integer}
    (hg : Geometry H m) (d : VolumeFrame H) {u φ : OrbitSpace H → ℂ}
    (hu : SmoothTest u) (hφ : SmoothTest φ) {R v : EnergySpace d}
    (hR : ZContinuationSpec.Represents R u) (hv : ZContinuationSpec.Represents v φ)
    (hw : ZContinuationSpec.WeakEquation criticalParameter R v 0) :
    (∫ x, (quotientLaplacian u x - (8 / 9 : ℂ) * u x) * star (φ x) ∂d.measure) = 0 := by
  let _ := ZEnergy.volume_locallyFinite hg.2.2.1 d
  have hG {g : OrbitSpace H → ℂ} (h : SmoothTest g) {w : EnergySpace d}
      (hw : ZContinuationSpec.Represents w g) :
      (fun x => gradientMap d w x) =ᵐ[d.measure] quotientGradient d g := by
    obtain ⟨z, hz, hz'⟩ := smoothTest_representation hg d g h
    have hz0 : w = z := (ZEnergy.weak_gradient H m hg d).1 (Lp.ext (hw.trans hz.symm))
    rw [hz0]
    exact hz'
  have hgrad : ⟪gradientMap d v, gradientMap d R⟫_ℂ =
      ∫ x, quotientLaplacian u x * star (φ x) ∂d.measure := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (compact_green_full hg d hu.2 hφ).symm
    apply integral_congr_ae
    filter_upwards [hG hu hR, hG hφ hv] with x hx hy
    change ⟪gradientMap d v x, gradientMap d R x⟫_ℂ = _
    rw [hx, hy]
    rfl
  have hmass : l2Pair (scalarMap d R) (scalarMap d v) =
      ∫ x, u x * star (φ x) ∂d.measure := by
    rw [ZEnergy.l2Pair_eq_integral]
    apply integral_congr_ae
    filter_upwards [hR, hv] with x hx hy
    rw [hx, hy]

  have heig : ZContinuationSpec.eigenvalue criticalParameter = (8 / 9 : ℂ) := by
    norm_num [ZContinuationSpec.eigenvalue, ZContinuationCutoffSpec.eigenvalue, criticalParameter]
  have hzero : l2Pair (d := d) 0 (scalarMap d v) = 0 := by
    simp [l2Pair]
  change l2Pair (scalarMap d R) (scalarMap d v) + ⟪gradientMap d v, gradientMap d R⟫_ℂ -
    (1 + ZContinuationSpec.eigenvalue criticalParameter) *
      l2Pair (scalarMap d R) (scalarMap d v) = l2Pair (d := d) 0 (scalarMap d v) at hw
  rw [hzero, heig, hgrad, hmass] at hw
  have hint (F : OrbitSpace H → ℂ) (hF : Continuous F) :
      Integrable (fun x => F x * star (φ x)) d.measure :=
    (hF.mul (quotient_continuous hφ.2).star).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hφ.1.comp_left (show star (0 : ℂ) = 0 from star_zero _)))
  simp only [sub_mul, mul_assoc]
  rw [integral_sub (hint _ (quotient_continuous (smooth_quotient_laplacian hg d hu.2)))
    ((hint _ (quotient_continuous hu.2)).const_mul _), integral_const_mul]
  linear_combination hw

/-- Descend the smooth residue using arbitrary localizations and apply the weak
equation on each test support. No global L² condition is imposed on the residue. -/
theorem residue_strong_equation {ν : Character} {π : PrimaryPrime}
    {H : Subgroup Group} {d : VolumeFrame H} {r : Coordinates → ℂ}
    (hg : Geometry H (KubSpec.level * π.val))
    (hi : ZContinuationSpec.CommonInvariance ν π H)
    (hr : ZTranslatesSpec.RepresentsResidue d ν π r) (hs : ContDiffOn ℝ ∞ r upper) :
    ∀ p ∈ upper, laplacian r p = (8 / 9 : ℂ) * r p := by
  let u : OrbitSpace H → ℂ := fun x => r x.out.val
  have hu (p : Upper) : u (project H p) = r p.val := by
    obtain ⟨ψ, hψ, hp⟩ := residue_test_at hg p
    obtain ⟨⟨F, hF⟩, hF'⟩ := hr ψ hψ
    obtain ⟨_, _, rψ, _, he⟩ := hF' F hF
    have h := he (project H p).out
    rw [show project H (project H p).out = project H p from Quot.out_eq _, he] at h
    exact mul_left_cancel₀ hp h.symm
  have hlu : Set.EqOn (liftScalar u) r upper := by
    intro q hq
    simpa only [liftScalar, dite_eq_left hq] using hu ⟨q, hq⟩
  have hsu : ContDiffOn ℝ ∞ (liftScalar u) upper := hs.congr hlu
  let f : OrbitSpace H → ℂ := fun x => quotientLaplacian u x - (8 / 9 : ℂ) * u x
  have hf : ContDiffOn ℝ ∞ (liftScalar f) upper := by
    refine ((smooth_quotient_laplacian hg d hsu).sub
      ((contDiffOn_const (c := (8 / 9 : ℂ))).mul hsu)).congr ?_
    intro q hq
    simp only [liftScalar, dite_eq_left hq, f]
  have he (φ : OrbitSpace H → ℂ) (hφ : SmoothTest φ) :
      (∫ x, f x * star (φ x) ∂d.measure) = 0 := by
    obtain ⟨v, hv, _⟩ := smoothTest_representation hg d φ hφ
    obtain ⟨χ, O, R, rχ, hχ, hO, hsub, hχ₁, hR, hrepr, hw⟩ :=
      residue_weak_equation hg hi hr φ hφ v hv
    have hχu : rχ = χ * u := by
      funext x
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      rw [hrepr, Pi.mul_apply, hu]
    have htest : SmoothTest rχ := hχu.symm ▸ smoothTest_mul hχ hsu
    have hEq : Set.EqOn rχ u O := by
      intro x hx
      rw [hχu, Pi.mul_apply, hχ₁ hx, one_mul]
    rw [← residue_green_pair hg d htest hφ hR hv hw]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : φ x = 0
    · simp [hx]
    · have hx' := hsub (subset_tsupport φ hx)
      simp only [f, (quotient_operators_congr d hO hEq hx').2, hEq hx']

  intro p hp
  let q : Upper := ⟨p, hp⟩
  obtain ⟨ψ, hψ, hψp⟩ := residue_test_at hg q
  have hz := test_vanishes hg d hf he hψ _ hψp
  change quotientLaplacian u (project H q) - (8 / 9 : ℂ) * u (project H q) = 0 at hz
  have ho : IsOpen upper := isOpen_lt continuous_const (continuous_apply 2)
  have heq : liftScalar u =ᶠ[𝓝 p] r := hlu.eventuallyEq_of_mem (ho.mem_nhds hp)
  rw [(quotient_coordinates hg.2.2.1 d u hsu q).2, hu] at hz
  exact (laplacian_congr heq).symm.trans (sub_eq_zero.mp hz)

end ResidueStrong


/-- The positive Laplacian commutes with constant real-linear maps of
the range. In particular, both division by the chosen constant and complex
conjugation preserve the real eigenvalue. -/
private theorem normalize_eigen (h₀ : Integer) {r : Coordinates → ℂ}
    (hs : ContDiffOn ℝ ∞ r upper)
    (he : ∀ p ∈ upper, laplacian r p = (8 / 9 : ℂ) * r p) :
    ∀ p ∈ upper, laplacian (ThetaSpec.normalizedResidue h₀ r) p =
      (8 / 9 : ℂ) * ThetaSpec.normalizedResidue h₀ r p := by
  let L : ℂ →L[ℝ] ℂ :=
    (star (ThetaSpec.normalizingFactor h₀))⁻¹ • Complex.conjCLE.toContinuousLinearMap
  have hn : ThetaSpec.normalizedResidue h₀ r = L ∘ r := by
    funext x
    simp [ThetaSpec.normalizedResidue, L, div_eq_mul_inv, star_mul, mul_comm]
  have ho : IsOpen upper := isOpen_lt continuous_const (continuous_apply 2)
  have hd (i : Fin 3) {f : Coordinates → ℂ} (hf : ContDiffOn ℝ ∞ f upper) :
      EqOn (partialDerivative i (L ∘ f)) (L ∘ partialDerivative i f) upper := by
    intro p hp
    have hf' := ((hf p hp).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    exact congrArg (fun D : Coordinates →L[ℝ] ℂ => D (Pi.single i 1))
      (L.hasFDerivAt.comp p hf'.hasFDerivAt).fderiv
  intro p hp
  have hdd (i : Fin 3) :
      partialDerivative i (partialDerivative i (L ∘ r)) p =
        L (partialDerivative i (partialDerivative i r) p) := by
    have hi : ContDiffOn ℝ ∞ (partialDerivative i r) upper :=
      (hs.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
    refine Eq.trans ?_ (hd i hi hp)
    exact congrArg (fun D : Coordinates →L[ℝ] ℂ => D (Pi.single i 1))
      (((hd i hs).eventuallyEq_of_mem (ho.mem_nhds hp)).fderiv_eq (𝕜 := ℝ))
  have hmul (a : ℝ) (z : ℂ) : L ((a : ℂ) * z) = (a : ℂ) * L z := by
    simpa only [Complex.real_smul] using L.map_smul a z
  rw [hn, laplacian, hd 2 hs hp]
  simp only [hdd, ← map_sum, Function.comp_apply]
  have h := congrArg L (he p hp)
  rw [laplacian, map_add, ← Complex.ofReal_pow, ← Complex.ofReal_neg, hmul, hmul,
    show (8 / 9 : ℂ) = ((8 / 9 : ℝ) : ℂ) by norm_num, hmul] at h
  push_cast at h
  exact h

/-- Appendix K, including the eigen-equation for the same witness. -/
theorem construction_eigen : ThetaSpec.eigenConstructionStatement := by
  obtain ⟨u, m, hn, hd, hnorm, hsig, hθ⟩ := construction
  let h₀ := (u : Integer) * ramifiedInteger ^ m
  refine ⟨u, m, hn, hd, hnorm, hsig, ?_⟩
  intro π H hg hi D
  obtain ⟨r, c, hr, hc, hs, hexp, htrans, hcong⟩ := hθ π H hg hi D
  refine ⟨r, c, hr, hc, hs, hexp, htrans, hcong, ?_⟩
  have hs' : ContDiffOn ℝ ∞ r upper := by
    apply ((Complex.conjCLE.contDiff.comp_contDiffOn hs).mul
      (contDiffOn_const (c := ThetaSpec.normalizingFactor h₀))).congr
    intro p _
    change r p = conj (conj (r p / ThetaSpec.normalizingFactor h₀)) *
      ThetaSpec.normalizingFactor h₀
    rw [starRingEnd_self_apply, div_mul_cancel₀ _ hnorm]
  exact normalize_eigen h₀ hs' (residue_strong_equation hg hi hr hs')
end
end LocalUniformity.Eisenstein.Theta
