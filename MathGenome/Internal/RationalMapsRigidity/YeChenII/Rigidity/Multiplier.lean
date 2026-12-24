import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Multiplier
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQratio
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWinding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Function
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology ENNReal

noncomputable section

namespace YeChenII

open MultiplierSpec ClQuadSpec ClQratioSpec ClWindingSpec
open CoefficientSpec CoefficientLawsSpec GermSpec

private def conjugatePhase (z : ℂ) : ℂ := star z / (‖z‖ : ℂ)

private theorem conjugatePhase_mul (z w : ℂ) :
    conjugatePhase (z * w) = conjugatePhase z * conjugatePhase w := by
  simp only [conjugatePhase, star_mul, mul_comm (star w) (star z), norm_mul, Complex.ofReal_mul]
  exact mul_div_mul_comm _ _ _ _

private theorem conjugatePhase_ne {z : ℂ} (hz : z ≠ 0) : conjugatePhase z ≠ 0 :=
  div_ne_zero (by simpa using hz)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private theorem conjugatePhase_sq (z : ℂ) : conjugatePhase (z ^ 2) = star z / z := by
  by_cases hz : z = 0
  · simp [hz, conjugatePhase]
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hnorm : z * star z = (‖z‖ : ℂ) ^ 2 := by
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
  simp only [conjugatePhase, star_pow, norm_pow, Complex.ofReal_pow]
  field_simp
  linear_combination star z * hnorm

theorem quadraticPhase_pullValue : quadraticPhase_pullValue_type := by
  intro D φ
  change conjugatePhase (φ * D ^ 2) = conjugatePhase φ * (star D / D)
  rw [conjugatePhase_mul, conjugatePhase_sq]

open private evalBinaryForm_one_zero natDegree_dehomogenize_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous

theorem rat_exists_fixed_point : rat_exists_fixed_point_type := by
  intro d f
  obtain ⟨M, hf⟩ := f.property.2
  let P := dehomogenize M.val.1
  let Q := dehomogenize M.val.2
  by_cases hinfty : RatdefsSpec.evalBinaryForm M.val.2 1 0 = 0
  · refine ⟨sphereInfty, ?_⟩
    rw [hf]
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.val.1 1 0)
      (RatdefsSpec.evalBinaryForm M.val.2 1 0) = sphereInfty
    simp [RatdefsSpec.projectivePoint, hinfty]
  have hcoeff : Q.coeff d ≠ 0 := by simpa only [evalBinaryForm_one_zero] using hinfty
  have hQ : Q ≠ 0 := fun h => hcoeff (by simp [h])
  have hdeg : Q.natDegree = d :=
    le_antisymm (natDegree_dehomogenize_le _) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hXQ : (Polynomial.X * Q).natDegree = d + 1 := by
    rw [Polynomial.natDegree_X_mul hQ, hdeg]
  have hp : P.natDegree < (Polynomial.X * Q).natDegree := by
    rw [hXQ]
    exact Nat.lt_succ_of_le (natDegree_dehomogenize_le _)
  have hpol : (Polynomial.X * Q - P).natDegree = d + 1 :=
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hp).trans hXQ
  -- Dehomogenize the fixed-point equation at Y = 1.
  obtain ⟨z, hz⟩ := Complex.exists_root
    (Polynomial.natDegree_pos_iff_degree_pos.mp (show 0 < (Polynomial.X * Q - P).natDegree by omega))
  have hroot : z * Q.eval z = P.eval z := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hz
  have hn : Q.eval z ≠ 0 := by
    intro hzero
    have hzP : P.eval z = 0 := by simp [← hroot, hzero]
    have hM := M.property z 1 (by simp)
    rw [← eval_dehomogenize, ← eval_dehomogenize] at hM
    exact hM.elim (fun h => h hzP) (fun h => h hzero)
  refine ⟨sphereFinite z, ?_⟩
  rw [hf]
  change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.val.1 z 1)
    (RatdefsSpec.evalBinaryForm M.val.2 z 1) = sphereFinite z
  rw [← eval_dehomogenize, ← eval_dehomogenize]
  change (if Q.eval z = 0 then sphereInfty else sphereFinite (P.eval z / Q.eval z)) = _
  rw [ite_eq_right hn, ← hroot, mul_div_cancel_right₀ _ hn]

private theorem spherical_ae_of_finite_chart {p : S → Prop}
    (h : ∀ᵐ z ∂planeArea, p (sphereFinite z)) : ∀ᵐ x ∂sphericalArea, p x := by
  have he : MeasurableEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  rw [ae_iff] at h ⊢
  unfold sphericalArea DiskSpec.sphericalArea
  rw [he.map_apply]
  exact withDensity_absolutelyContinuous _ _ h

open private differentialIn_smul branch_finite branchPolynomial_ne_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQratio
open private ratPlaneMap rat_nonconstant_component rat_continuous sphereQuadraticPull_in_charts
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

private theorem germEq_ae_finite {q p : SphereQuadraticDifferential (univ : Set S)} {a : ℂ}
    (he : sphereQuadraticGermEq p ⟨fun x => a * q.coefficient x⟩) :
    sphereDifferentialIn .finite p =ᵐ[planeArea] fun z => a * sphereDifferentialIn .finite q z := by
  apply Filter.EventuallyEq.filter_mono _ (l := codiscreteWithin (univ : Set ℂ))
  · change ae (volume : Measure ℂ) ≤ codiscreteWithin univ
    simpa using (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ)
  · change {z | sphereDifferentialIn .finite p z = a * sphereDifferentialIn .finite q z}
      ∈ codiscreteWithin univ
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z _
    simp only [compl_univ, union_empty]
    filter_upwards [he .finite z (mem_univ _)] with w hw
    exact hw.trans (differentialIn_smul a .finite w)

private theorem rat_plane_ae_finite {d : ℕ} (f : Rat d) :
    ∀ᵐ z ∂planeArea, f.val (sphereFinite z) ≠ sphereInfty := by
  rw [ae_iff]
  have hf := (rat_fibers_finite f sphereInfty).preimage
    D12Complex.sphereFinite_injective.injOn
  simp only [not_ne_iff]
  exact hf.countable.measure_zero (volume : Measure ℂ)

private theorem phase_finite_ne_ae (B : Finset ℂ) :
    ∀ᵐ x ∂sphericalArea, sphereQuadraticPhase (branchQuadratic B) x ≠ 0 := by
  apply spherical_ae_of_finite_chart
  have hB : ∀ᵐ z ∂planeArea, z ∉ B := by
    rw [ae_iff]
    simp only [not_not]
    exact B.finite_toSet.countable.measure_zero (volume : Measure ℂ)
  filter_upwards [hB] with z hz
  change conjugatePhase (sphereDifferentialIn .finite (branchQuadratic B) z) ≠ 0
  rw [branch_finite]
  exact conjugatePhase_ne (inv_ne_zero (branchPolynomial_ne_zero hz))

theorem branchQuadratic_phase_pull : branchQuadratic_phase_pull_type := by
  classical
  intro d f B a _ _ h
  apply spherical_ae_of_finite_chart
  filter_upwards [germEq_ae_finite h, rat_plane_ae_finite f] with z hz hfin
  let q := branchQuadratic B
  let F := ratPlaneMap f
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hfin
  have hF : F z = w := by
    change DiskSpec.finiteChart (f.val (sphereFinite z)) = w
    rw [← hw]
    exact D12Complex.finiteCoordinate_sphereFinite w
  have hpull :
      sphereDifferentialIn .finite (sphereQuadraticPull (U := univ) f.val q) z =
        sphereDifferentialIn .finite q w * deriv F z ^ 2 := by
    have hp := sphereQuadraticPull_in_charts (rat_holomorphic f) q .finite .finite z
      (mem_univ _) (show f.val (sphereFinite z) ≠ sphereInfty from hfin)
    change _ = sphereDifferentialIn .finite q (F z) * deriv F z ^ 2 at hp
    rwa [hF] at hp
  have he : sphereDifferentialIn .finite q w * deriv F z ^ 2 =
      a * sphereDifferentialIn .finite q z := hpull.symm.trans hz
  change CoefficientSpec.sphereBeltramiPull f.val (sphereQuadraticPhase q) (sphereFinite z) =
    conjugatePhase a * conjugatePhase (sphereDifferentialIn .finite q z)
  rw [← conjugatePhase_mul, ← he]
  have hphase := quadraticPhase_pullValue (deriv F z) (sphereDifferentialIn .finite q w)
  change conjugatePhase (sphereDifferentialIn .finite q w * deriv F z ^ 2) =
    beltramiPullValue (deriv F z) (conjugatePhase (sphereDifferentialIn .finite q w)) at hphase
  rw [hphase]
  change sphereQuadraticPhase q (f.val (sphereFinite z)) *
    (if f.val (sphereFinite z) = sphereInfty then 0
      else beltramiPullValue (deriv F z) 1) = _
  rw [ite_eq_right hfin, ← hw]
  simp only [CoefficientSpec.beltramiPullValue, one_mul]
  rfl

open private branchPolynomial_analytic branch_reciprocal reciprocalPolynomial
  reciprocalPolynomial_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQratio
open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal inverse_chart_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private chart_target_univ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
open private angularModel_change angularModel_unique exists_angular_chart standard_pull
  representative_of_model_zero nonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWinding
open private finite_chart_ae_of_spherical_ae from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClOnto

private theorem conjugatePhase_inv (z : ℂ) : conjugatePhase z⁻¹ = z / (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [conjugatePhase, hz]
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hc : star z ≠ 0 := by simpa using hz
  have hnorm : z * star z = (‖z‖ : ℂ) ^ 2 := by
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
  simp only [conjugatePhase, star_inv₀, norm_inv, Complex.ofReal_inv, inv_div_inv]
  apply (div_eq_div_iff hc hn).2
  simpa [pow_two] using hnorm.symm

private theorem local_inverted_phase {P : ℂ → ℂ} {z : ℂ}
    (hP : Continuous P) (hn : P z ≠ 0) :
    ∃ r > (0 : ℝ), ContinuousOn (fun w => conjugatePhase (P w)⁻¹) (disk z r) ∧
      ∀ w ∈ disk z r, conjugatePhase (P w)⁻¹ ≠ 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ne_fun hP continuous_const).mem_nhds hn)
  have hn' : ∀ w ∈ disk z r, P w ≠ 0 := hsub
  refine ⟨r, hr, ?_, fun w hw => conjugatePhase_ne (inv_ne_zero (hn' w hw))⟩
  simp only [conjugatePhase_inv]
  exact hP.continuousOn.div (Complex.continuous_ofReal.comp hP.norm).continuousOn
    (fun w hw => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn' w hw)))

private def windingOf (B : Finset ℂ) (x : S) : ℤ := by
  classical
  exact if x ∈ sphereFinite '' (↑B : Set ℂ) then 1 else 0

private theorem branch_phase_model (B : Finset ℂ) (hB : B.card = 4)
    (c : SphereCoordinate) (z : ℂ) (hc : c = .reciprocal → z = 0) :
    ∃ r > (0 : ℝ), AngularModel (quadraticPhase (sphereDifferentialIn c (branchQuadratic B)))
      z r (windingOf B ((sphereCoordinate c).symm z)) := by
  classical
  cases c with
  | finite =>
    have hx : ((sphereCoordinate .finite).symm z ∈ sphereFinite '' (↑B : Set ℂ)) ↔ z ∈ B := by
      change (sphereFinite z ∈ sphereFinite '' (↑B : Set ℂ)) ↔ z ∈ B
      exact D12Complex.sphereFinite_injective.mem_set_image
    simp only [windingOf, hx]
    by_cases hz : z ∈ B
    · rw [ite_eq_left hz]
      obtain ⟨r, hr, hC, hn⟩ := local_inverted_phase
        (P := branchPolynomial (B.erase z))
        (continuous_iff_continuousAt.mpr fun w => (branchPolynomial_analytic _ w).continuousAt)
        (branchPolynomial_ne_zero (Finset.notMem_erase _ _))
      refine ⟨r, hr, _, hC, hn, Eventually.of_forall fun w => ?_⟩
      have hp : branchPolynomial B w = (w - z) * branchPolynomial (B.erase z) w :=
        (Finset.mul_prod_erase B (fun s => w - s) hz).symm
      change conjugatePhase (sphereDifferentialIn .finite (branchQuadratic B) w) = _
      rw [branch_finite, hp, mul_inv_rev, conjugatePhase_mul, conjugatePhase_inv (w - z)]
      simp [mul_comm]
    · rw [ite_eq_right hz]
      obtain ⟨r, hr, hC, hn⟩ := local_inverted_phase
        (P := branchPolynomial B)
        (continuous_iff_continuousAt.mpr fun w => (branchPolynomial_analytic _ w).continuousAt)
        (branchPolynomial_ne_zero hz)
      refine ⟨r, hr, _, hC, hn, Eventually.of_forall fun w => ?_⟩
      change conjugatePhase (sphereDifferentialIn .finite (branchQuadratic B) w) = _
      simp [branch_finite]
  | reciprocal =>
    have hz := hc rfl
    subst z
    have hx : (sphereCoordinate .reciprocal).symm 0 ∉ sphereFinite '' (↑B : Set ℂ) := by
      rintro ⟨w, _, hw⟩
      change sphereFinite w = D12Complex.infinityParametrization 0 at hw
      rw [D12Complex.infinityParametrization_zero] at hw
      exact OnePoint.coe_ne_infty w hw
    simp only [windingOf, ite_eq_right hx]
    obtain ⟨r, hr, hC, hn⟩ := local_inverted_phase
      (z := 0) (P := reciprocalPolynomial B)
      (continuous_iff_continuousAt.mpr fun w => (reciprocalPolynomial_analytic _ w).continuousAt)
      (by simp [reciprocalPolynomial])
    refine ⟨r, hr, _, hC, hn, Eventually.of_forall fun w => ?_⟩
    change conjugatePhase (sphereDifferentialIn .reciprocal (branchQuadratic B) w) = _
    simp [branch_reciprocal B hB]

private theorem div_angularModels {μ ν : ℂ → ℂ} {z : ℂ} {r s : ℝ} {k : ℤ}
    (hm : AngularModel μ z r k) (hn : AngularModel ν z s k) :
    AngularModel (fun w => μ w / ν w) z (min r s) 0 := by
  obtain ⟨g, hg, hgn, hge⟩ := hm
  obtain ⟨h, hh, hhn, hhe⟩ := hn
  have hs (t u : ℝ) (htu : t ≤ u) : disk z t ⊆ disk z u := Metric.ball_subset_ball htu
  have hr' := hs _ _ (min_le_left r s)
  have hs' := hs _ _ (min_le_right r s)
  refine ⟨fun w => g w / h w, (hg.mono hr').div (hh.mono hs') (fun w hw => hhn w (hs' hw)),
    fun w hw => div_ne_zero (hgn w (hr' hw)) (hhn w (hs' hw)), ?_⟩
  have hA := ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left hr') hge
  have hB := ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left hs') hhe
  filter_upwards [hA, hB, ae_restrict_mem (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
    with w hwg hwh hw
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr (by simpa using hw.2)
  have hrad : ((w - z) / (‖w - z‖ : ℂ)) ^ k ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hwz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwz)))
  rw [hwg, hwh, zpow_zero, one_mul, mul_div_mul_left _ _ hrad]

private theorem phase_quotient_coordinates (q : SphereQuadraticDifferential (univ : Set S))
    (v : S → ℂ) (c : SphereCoordinate) :
    (fun z => v ((sphereCoordinate c).symm z) /
      sphereQuadraticPhase q ((sphereCoordinate c).symm z)) =ᵐ[planeArea]
      fun z => sphereCoefficientIn c v z / quadraticPhase (sphereDifferentialIn c q) z := by
  cases c with
  | finite => rfl
  | reciprocal =>
    have h : ∀ᵐ z ∂planeArea, z ≠ (0 : ℂ) := by
      rw [ae_iff]
      simp only [not_ne_iff]
      exact (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
    filter_upwards [h] with z hz
    have hD : deriv (fun w : ℂ => w⁻¹) z = -(z ^ 2)⁻¹ := by
      simpa only [inv_pow] using (hasDerivAt_inv hz).deriv
    have hparam : (sphereCoordinate .reciprocal).symm z = sphereFinite z⁻¹ := by
      change D12Complex.infinityParametrization z = _
      simp [D12Complex.infinityParametrization, hz]
    rw [hparam]
    change v (sphereFinite z⁻¹) / _ = _ /
      conjugatePhase (ClQuadSpec.sphereDifferentialIn .reciprocal q z)
    have hrec : ClQuadSpec.sphereDifferentialIn .reciprocal q z =
        ClQuadSpec.sphereDifferentialIn .finite q z⁻¹ * deriv (fun w : ℂ => w⁻¹) z ^ 2 :=
      sphereQuadratic_reciprocal q hz
    rw [hrec]
    let D : ℂ := -(z ^ 2)⁻¹
    have hphase := quadraticPhase_pullValue D (sphereDifferentialIn .finite q z⁻¹)
    change conjugatePhase (sphereDifferentialIn .finite q z⁻¹ * D ^ 2) =
      conjugatePhase (sphereDifferentialIn .finite q z⁻¹) * (star D / D) at hphase
    change v (sphereFinite z⁻¹) / conjugatePhase (sphereDifferentialIn .finite q z⁻¹) =
      (v (sphereFinite z⁻¹) * (star D / D)) /
        conjugatePhase (sphereDifferentialIn .finite q z⁻¹ * deriv (fun w : ℂ => w⁻¹) z ^ 2)
    rw [hD, hphase]
    have hn : D ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz))
    exact (mul_div_mul_right _ _ (div_ne_zero (by simpa using hn) hn)).symm

private theorem spherical_area_openPos : Measure.IsOpenPosMeasure sphericalArea := by
  constructor
  intro U hU hn hzero
  let W := sphereFinite ⁻¹' U
  have ho : IsOpen W := hU.preimage D12Complex.continuous_sphereFinite
  have hW : W.Nonempty := by
    obtain ⟨_, hx, z, rfl⟩ := (dense_iff_inter_open.mp D12Complex.sphereFinite_denseRange) U hU hn
    exact ⟨z, hx⟩
  have hbad : ∀ᵐ x ∂sphericalArea, x ∉ U := by simpa [ae_iff] using hzero
  have hzero' : planeArea W = 0 := by
    have h := finite_chart_ae_of_spherical_ae hbad
    rw [ae_iff] at h
    change planeArea {a : ℂ | sphereFinite a ∈ U} = 0
    simpa only [not_not] using h
  let : Measure.IsOpenPosMeasure planeArea := inferInstanceAs
    (Measure.IsOpenPosMeasure (volume : Measure ℂ))
  exact ho.measure_ne_zero planeArea hW hzero'

private theorem ratio_representative {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {v : SphereCoefficient univ} {U : Set S} (hv : JuliaField hd f v)
    (hU : IsOpen U) (hUn : U.Nonempty) (hrep : ClOntoSpec.HasContinuousNonvanishingRepresentative v U)
    {B : Finset ℂ} (hB : B.card = 4) (hwind : IsWindingSet B v) :
    ∃ H : S → ℂ, Continuous H ∧ (∀ x, H x ≠ 0) ∧
      H =ᵐ[sphericalArea] (fun x => v x / sphereQuadraticPhase (branchQuadratic B) x) := by
  classical
  let : Measure.IsOpenPosMeasure sphericalArea := spherical_area_openPos
  let raw (x : S) := v x / sphereQuadraticPhase (branchQuadratic B) x
  -- In each chart the two angular factors cancel before taking the central value.
  have localRep (x : S) : ∃ (V : Set S) (g : S → ℂ),
      IsOpen V ∧ x ∈ V ∧ ContinuousOn g V ∧ (∀ y ∈ V, g y ≠ 0) ∧
      raw =ᵐ[sphericalArea.restrict V] g := by
    let c := chosenChart .sphere x
    let e := homeChart (M := .sphere) c
    have he : e.toPartialEquiv = sphereCoordinate c := homeChart_equiv c
    have hx : x ∈ e.source := by
      rw [he]
      exact Germs.chart_valid .sphere x
    let z := e x
    have ht : e.target = univ := by
      rw [he]
      exact chart_target_univ (M := .sphere) c
    have hz : e.symm z = x := e.left_inv hx
    have hc : c = .reciprocal → z = 0 := by
      intro hc
      have hi : x = sphereInfty := by
        change (if x = sphereInfty then SphereCoordinate.reciprocal else .finite) = .reciprocal at hc
        split at hc <;> simp_all
      change e.toPartialEquiv x = 0
      rw [he, hc, hi]
      rfl
    obtain ⟨b, R, k, hR, hb0, hb, _, _⟩ := exists_angular_chart hv hU hUn hrep x
    obtain ⟨s, hs, hsR, hm⟩ := hwind x b R hR hb0 hb
    change AngularModel _ 0 s (windingOf B x) at hm
    have hhol := inverse_chart_holomorphic e (fun _ hp => standard_conformal (M := .sphere) c hp)
    obtain ⟨r, hr, -, hμ⟩ := angularModel_change hhol e.symm.injOn (e.map_source hx)
      ⟨⟨Metric.isOpen_ball, fun w hw => hb.1.2 w (Metric.ball_subset_ball hsR hw)⟩,
        hb.2.mono (Metric.ball_subset_ball hsR)⟩
      hs (hz.trans hb0.symm) hm
    rw [show e = homeChart c from rfl, standard_pull c] at hμ
    obtain ⟨t, ht', hν⟩ := branch_phase_model B hB c z hc
    have hzx : (sphereCoordinate c).symm z = x := by
      rw [← he]
      exact hz
    rw [hzx] at hν
    obtain ⟨g, hg, hgn, hge⟩ := representative_of_model_zero (div_angularModels hμ hν)
    let D := disk z (min r t)
    let V := e.symm '' D
    have hD : D ⊆ e.target := by simp [ht]
    have hV : IsOpen V := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hD
    have hVo : V ⊆ e.source := by
      rintro _ ⟨w, hw, rfl⟩
      exact e.map_target (hD hw)
    have hmap : MapsTo e V D := by
      rintro _ ⟨w, hw, rfl⟩
      rwa [e.right_inv (hD hw)]
    refine ⟨V, g ∘ e, hV, ⟨z, Metric.mem_ball_self (lt_min hr ht'), hz⟩,
      hg.comp (e.continuousOn.mono hVo) hmap, fun y hy => hgn (e y) (hmap hy), ?_⟩
    have hraw : (fun w => raw (e.symm w)) =ᵐ[planeArea.restrict D] g := by
      have hp := phase_quotient_coordinates (branchQuadratic B) (v : S → ℂ) c
      rw [← he] at hp
      exact (show (fun w => raw (e.symm w)) =ᵐ[planeArea.restrict D] _ from
        ae_restrict_of_ae hp).trans hge
    change ∀ᵐ y ∂sphericalArea.restrict V, raw y = g (e y)
    rw [ae_restrict_iff' hV.measurableSet, ae_iff]
    have hzero : planeArea {w | w ∈ D ∧ raw (e.symm w) ≠ g w} = 0 := by
      change ∀ᵐ w ∂planeArea.restrict D, raw (e.symm w) = g w at hraw
      rw [ae_restrict_iff' (show MeasurableSet D from Metric.isOpen_ball.measurableSet), ae_iff] at hraw
      simpa only [not_imp] using hraw
    have him := Null.image_null (M := .plane) (N := .sphere) hhol
      (nonconstant_of_injOn e.open_target (fun w => not_isOpen_singleton w) e.symm.injOn)
      (show {w | w ∈ D ∧ raw (e.symm w) ≠ g w} ⊆ e.target from fun w hw => hD hw.1) hzero
    apply measure_mono_null _ him
    intro y hy
    push Not at hy
    obtain ⟨w, hw, rfl⟩ := hy.1
    exact ⟨w, ⟨hw, by simpa only [Function.comp_apply, e.right_inv (hD hw)] using hy.2⟩, rfl⟩
  -- Continuous local quotients agree on overlaps because spherical area has full support.
  choose V g hVo hxV hg hgn hae using localRep
  let H (x : S) := g x x
  have hH (i : S) : EqOn H (g i) (V i) := by
    intro x hx
    have hx' : raw =ᵐ[sphericalArea.restrict (V x ∩ V i)] g x :=
      (hae x).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    have hi' : raw =ᵐ[sphericalArea.restrict (V x ∩ V i)] g i :=
      (hae i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
    exact Measure.eqOn_open_of_ae_eq (hx'.symm.trans hi')
      ((hVo x).inter (hVo i)) ((hg x).mono inter_subset_left) ((hg i).mono inter_subset_right)
      ⟨hxV x, hx⟩
  refine ⟨H, continuous_iff_continuousAt.mpr fun x =>
    ((hg x).congr (hH x)).continuousAt ((hVo x).mem_nhds (hxV x)),
    fun x => hgn x x (hxV x), ?_⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hVo
    (show (univ : Set S) ⊆ ⋃ x, V x from fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  have hcover : (univ : Set S) = ⋃ i : ↥J, V i := by
    apply Subset.antisymm _ (subset_univ _)
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ hx)
    obtain ⟨hjJ, hxj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjJ⟩, hxj⟩
  apply EventuallyEq.symm
  change raw =ᵐ[sphericalArea] H
  rw [← Measure.restrict_univ (μ := sphericalArea), hcover]
  change ∀ᵐ x ∂sphericalArea.restrict (⋃ i : ↥J, V i), raw x = H x
  rw [ae_restrict_iUnion_iff]
  intro i
  exact (hae i).trans ((ae_restrict_mem (hVo i).measurableSet).mono fun x hx => (hH i hx).symm)

set_option maxHeartbeats 800000 in
theorem cl_multiplier : cl_multiplier_type := by
  classical
  intro d hd f v U B hv hU hUn hrep hB hwind
  obtain ⟨k, -, hk, -, -, -, hidx⟩ := cl_winding hd f v U hv hU hUn hrep
  have hkB (x : S) : k x = windingOf B x := by
    obtain ⟨b, R, _, hR, hb0, hb, _, _⟩ := exists_angular_chart hv hU hUn hrep x
    obtain ⟨s, hs, -, hm⟩ := hk x b R hR hb0 hb
    obtain ⟨t, ht, -, hn⟩ := hwind x b R hR hb0 hb
    exact angularModel_unique hs ht hm hn
  have hr (x : S) : (branchIndex B x : ℚ) = 2 / (2 - (k x : ℚ)) := by
    rw [hkB]
    simp only [ClQratioSpec.branchIndex, windingOf]
    split <;> norm_num
  have hidx' (x : S) : branchIndex B (f.val x) = localDegree f.val x * branchIndex B x := by
    have hh := hidx x
    dsimp only at hh
    rw [← hr, ← hr] at hh
    exact_mod_cast hh
  obtain ⟨a, ha, hnorm, hmult⟩ := branchQuadratic_multiplier f B hB hidx'
  obtain ⟨H, hH, hHn, hHae⟩ := ratio_representative hv hU hUn hrep hB hwind
  let ν := sphereQuadraticPhase (branchQuadratic B)
  have hνn : ∀ᵐ x ∂sphericalArea, ν x ≠ 0 := phase_finite_ne_ae B
  have hvH : (v : S → ℂ) =ᵐ[sphericalArea] fun x => H x * ν x := by
    filter_upwards [hHae, hνn] with x hx hn
    exact (eq_div_iff hn).mp hx |>.symm
  have hqmp : QuasiMeasurePreserving f.val sphericalArea sphericalArea := by
    simpa [Set.piecewise, Measure.restrict_univ, ChangeSpec.area] using
      (Null.pullback_area (M := .sphere) (N := .sphere) (rat_holomorphic f)
        (rat_nonconstant_component f) sphereInfty)
  have hvHf := hqmp.ae hvH
  have hinv : CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[sphericalArea] (v : S → ℂ) := by
    simpa only [CoefficientSpec.sphereCoefficientInvariant, Measure.restrict_univ] using hv.2.1
  have hphase := branchQuadratic_phase_pull f B a hB ha hmult
  have ht : H =ᵐ[sphericalArea] fun x => conjugatePhase a * H (f.val x) := by
    filter_upwards [hvH, hvHf, hνn, hinv, hphase] with x hx hxf hn hi hp
    change v (f.val x) = H (f.val x) * ν (f.val x) at hxf
    change ν (f.val x) * CoefficientSpec.sphereBeltramiFactor f.val x =
      conjugatePhase a * ν x at hp
    change v (f.val x) * CoefficientSpec.sphereBeltramiFactor f.val x = v x at hi
    apply mul_right_cancel₀ hn
    rw [hx, hxf, mul_assoc, hp] at hi
    rw [← hi]
    ring
  let : Measure.IsOpenPosMeasure sphericalArea := spherical_area_openPos
  have ht' : ∀ x, H x = conjugatePhase a * H (f.val x) :=
    congrFun (Measure.eq_of_ae_eq ht hH (continuous_const.mul (hH.comp (rat_continuous f))))
  obtain ⟨p, hp⟩ := rat_exists_fixed_point f
  have hunit : conjugatePhase a = 1 := by
    have he := ht' p
    rw [hp] at he
    exact mul_right_cancel₀ (hHn p) (by simpa using he.symm)
  have had : a = (d : ℂ) := by
    change star a / (‖a‖ : ℂ) = 1 at hunit
    have h := (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))).mp hunit
    simpa [hnorm] using congrArg star h
  have hiff (x : S) : H x = H (f.val x) := by simpa [hunit] using ht' x
  have hit (n : ℕ) (x : S) : H (ratIterate f n x) = H x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change H ((f.val^[n + 1]) x) = H x
      rw [Function.iterate_succ_apply', ← hiff]
      exact ih
  have hconst (x : S) : H x = H p := by
    by_contra hne
    let V := {y : S | H y ≠ H p}
    have hV : IsOpen V := isOpen_ne_fun hH continuous_const
    have hVn : V.Nonempty := ⟨x, hne⟩
    have hcover := (cl_onto hd f v U hv hU hUn hrep).2.2 V hV hVn
    obtain ⟨n, y, hy, hny⟩ := mem_iUnion.mp (hcover ▸ mem_univ p)
    exact hy ((hit n y).symm.trans (congrArg H hny))
  exact ⟨a, H, ha, hnorm, hmult, hH, hHn, hHae, ht', had, H p, hHn p, hconst⟩

end YeChenII
