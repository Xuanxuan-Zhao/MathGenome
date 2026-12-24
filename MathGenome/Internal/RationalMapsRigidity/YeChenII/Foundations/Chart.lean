import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Chart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Mobius
open D12Complex.Chordal (chordal chordal_finite)
open YeChenII.ChartSpec

noncomputable section

namespace YeChenII

open private coordinate_open coordinate_exists coordinate_continuousAt from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private phaseRotation_mobius from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk

private def phaseMatrix (u : UnitPhase) : Coefficients := !![(u : ℂ), 0; 0, 1]

private theorem phaseMatrix_regular (u : UnitPhase) : Regular (phaseMatrix u) := by
  have hu : (u : ℂ) ≠ 0 := by
    intro h
    simpa [h] using u.property
  simpa [Regular, phaseMatrix, Matrix.det_fin_two] using hu

private def rotationMatrix (c : SphereCoordinate) (u : UnitPhase) (a : ℂ) : Coefficients :=
  let M : Coefficients := !![1, a; star (-a), 1] * phaseMatrix u
  match c with
  | .finite => M
  | .reciprocal => !![0, 1; 1, 0] * M

private theorem rotationMatrix_regular (c : SphereCoordinate) (u : UnitPhase) (a : ℂ) :
    Regular (rotationMatrix c u a) := by
  have hM : Regular (!![1, a; star (-a), 1] : Coefficients) := by
    rw [Regular, Matrix.det_fin_two]
    change 1 * 1 - a * star (-a) ≠ 0
    rw [star_neg, mul_neg, sub_neg_eq_add, one_mul]
    change 1 + a * (starRingEnd ℂ) a ≠ 0
    rw [Complex.mul_conj']
    exact_mod_cast (show (1 : ℝ) + ‖a‖ ^ 2 ≠ 0 by positivity)
  have h := regular_mul _ _ hM (phaseMatrix_regular u)
  cases c with
  | finite => exact h
  | reciprocal => exact regular_mul _ _ (by simp [Regular, Matrix.det_fin_two]) h

private theorem rotationMatrix_map (c : SphereCoordinate) (u : UnitPhase) (x : S) :
    mobiusMap (rotationMatrix c u (sphereCoordinate c x)) = rotationAt c u x := by
  have step (a : ℂ) : mobiusMap (!![1, a; star (-a), 1] * phaseMatrix u) =
      D12Complex.Chordal.chartRotation (-a) ∘ phaseRotation u := by
    rw [mobiusMap_mul _ _ ?_ (phaseMatrix_regular u), phaseRotation_mobius]
    · simp only [D12Complex.Chordal.chartRotation, neg_neg, phaseMatrix]
    · intro h
      have hr := rotationMatrix_regular .finite u a
      apply hr
      change ((!![1, a; star (-a), 1] : Coefficients) * phaseMatrix u).det = 0
      rw [Matrix.det_mul, h, zero_mul]
  cases c with
  | finite => exact step _
  | reciprocal =>
    let a := sphereCoordinate .reciprocal x
    change mobiusMap ((!![0, 1; 1, 0] : Coefficients) *
      ((!![1, a; star (-a), 1] : Coefficients) * phaseMatrix u)) = _
    have hm : Regular ((!![1, a; star (-a), 1] : Coefficients) * phaseMatrix u) :=
      rotationMatrix_regular .finite u a
    rw [mobiusMap_mul (!![0, 1; 1, 0] : Coefficients) _ (by simp [Regular, Matrix.det_fin_two])
      hm, step]
    rfl

private theorem rotationMatrix_continuous (c : SphereCoordinate) (u : UnitPhase) :
    Continuous (rotationMatrix c u) := by
  have h : Continuous (fun a : ℂ => (!![1, a; star (-a), 1] : Coefficients)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  cases c
  · exact h.mul continuous_const
  · exact continuous_const.mul (h.mul continuous_const)

private theorem continuousAt_spherePair {X : Type*} [TopologicalSpace X] {a : X}
    {f g : X → ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : f a ≠ 0 ∨ g a ≠ 0) :
    ContinuousAt (fun x => spherePair (f x) (g x)) a := by
  by_cases hga : g a = 0
  · have hfa := h.resolve_right (not_not_intro hga)
    apply (D12Complex.continuous_infinityParametrization.continuousAt.comp
      (hg.div hf hfa)).congr_of_eventuallyEq
    filter_upwards [hf.eventually_ne hfa] with x hx
    exact spherePair_eq_infinityParametrization _ _ hx
  · apply (D12Complex.continuous_sphereFinite.continuousAt.comp
      (hf.div hg hga)).congr_of_eventuallyEq
    filter_upwards [hg.eventually_ne hga] with x hx
    simp [spherePair, hx]

private theorem continuousAt_mobius_eval {X : Type*} [TopologicalSpace X] {a : X}
    {M : X → Coefficients} (hM : ContinuousAt M a) (hreg : Regular (M a)) (p : S) :
    ContinuousAt (fun x => mobiusMap (M x) p) a := by
  have he (i j : Fin 2) : ContinuousAt (fun x => M x i j) a :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hM)
  rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨z, rfl⟩
  · apply continuousAt_spherePair (he 0 0) (he 1 0)
    simpa using image_pair_nonzero (M a) hreg 1 0 (Or.inl one_ne_zero)
  · apply continuousAt_spherePair
      (((he 0 0).mul continuousAt_const).add (he 0 1))
      (((he 1 0).mul continuousAt_const).add (he 1 1))
    simpa using image_pair_nonzero (M a) hreg z 1 (Or.inr one_ne_zero)

theorem localPhysicalRotations : localPhysicalRotations_type := by
  refine ⟨coordinate_exists, fun c u => ⟨coordinate_open c, ?_, rotationAt_center c u, ?_⟩⟩
  · intro p x hx
    have hc := (rotationMatrix_continuous c u).continuousAt.comp
      (coordinate_continuousAt c x hx)
    simpa only [Function.comp_apply, rotationMatrix_map] using
      (continuousAt_mobius_eval hc (rotationMatrix_regular c u _) p).continuousWithinAt
  · intro x _
    exact ⟨rotationAt_mobius c u x, rotationAt_isometry c u x⟩

theorem physicalChart_pullbackLength : physicalChart_pullbackLength_type :=
  physicalChart_lineElement

private theorem chordal_from_zero_eq_one (p : S) :
    chordal (sphereFinite 0) p = 1 ↔ p = sphereInfty := by
  rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨z, rfl⟩
  · simp [D12Complex.Chordal.chordal_infty]
  · rw [chordal_finite]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one,
      one_mul, zero_sub, norm_neg]
    constructor
    · intro h
      have hpos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := by positivity
      have he := (div_eq_iff hpos.ne').mp h
      rw [one_mul] at he
      have := Real.sq_sqrt (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity)
      rw [← he] at this
      linarith
    · exact fun h => (OnePoint.coe_ne_infty z h).elim

theorem rotationsDifferByPhase : rotationsDifferByPhase_type := by
  intro M N hM hN hMi hNi hcenter
  let J := inverseCoefficients M * N
  have hJ : Regular J := regular_mul _ _ (regular_inverseCoefficients M hM) hN
  have hrel (p : S) : mobiusMap M (mobiusMap J p) = mobiusMap N p := by
    change mobiusMap M (mobiusMap (inverseCoefficients M * N) p) = _
    rw [mobiusMap_mul _ _ (regular_inverseCoefficients M hM) hN]
    exact (mobiusMap_inverse M hM).2 _
  have hfix : mobiusMap J (sphereFinite 0) = sphereFinite 0 :=
    (mobiusMap_bijective M hM).1 ((hrel _).trans hcenter.symm)
  have hiso (p q : S) : chordal (mobiusMap J p) (mobiusMap J q) = chordal p q := by
    have hs := (hMi (mobiusMap J p) (mobiusMap J q)).symm.trans
      (by rw [hrel, hrel]; exact hNi p q : sphericalDist (mobiusMap M (mobiusMap J p))
        (mobiusMap M (mobiusMap J q)) = sphericalDist p q)
    rw [(sphericalChordalBounds _ _).1, (sphericalChordalBounds p q).1, hs]
  have hfixInfty : mobiusMap J sphereInfty = sphereInfty := by
    apply (chordal_from_zero_eq_one _).mp
    rw [← hfix, hiso]
    exact (chordal_from_zero_eq_one _).mpr rfl
  have hc : J 1 0 = 0 := (spherePair_eq_infty_iff _ _).mp hfixInfty
  have hd : J 1 1 ≠ 0 := by
    intro hd
    exact hJ (by simp [Matrix.det_fin_two, hc, hd])
  have hb : J 0 1 = 0 := by
    rw [mobiusMap_finite _ _ (by simpa using hd)] at hfix
    have := OnePoint.coe_injective hfix
    simpa [div_eq_zero_iff, hd] using this
  let a := J 0 0 / J 1 1
  have hfinite (z : ℂ) : mobiusMap J (sphereFinite z) = sphereFinite (a * z) := by
    rw [mobiusMap_finite _ _ (by simpa [hc] using hd)]
    simp only [hc, hb, zero_mul, zero_add, add_zero, a, div_mul_eq_mul_div]
  have ha : ‖a‖ = 1 := by
    have h := hiso (sphereFinite 1) sphereInfty
    rw [hfinite, mul_one, hfixInfty] at h
    simp only [D12Complex.Chordal.chordal_infty, norm_one] at h
    have hh := inv_injective (by simpa only [one_div] using h :
      (Real.sqrt (1 + ‖a‖ ^ 2))⁻¹ = (Real.sqrt (1 + (1 : ℝ) ^ 2))⁻¹)
    have hh' := congrArg (fun t : ℝ => t ^ 2) hh
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hh'
    nlinarith [norm_nonneg a]
  refine ⟨⟨a, ha⟩, funext fun p => ?_⟩
  rw [← hrel p]
  congr 1
  rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨z, rfl⟩
  · exact hfixInfty
  · exact hfinite z

theorem physicalChart_scaledDist : physicalChart_scaledDist_type := by
  intro K hK ε hε
  let q (p : ℝ × (ℂ × ℂ)) : ℝ :=
    ‖p.2.1 - p.2.2‖ /
      (Real.sqrt (1 + ‖(p.1 : ℂ) * p.2.1‖ ^ 2) * Real.sqrt (1 + ‖(p.1 : ℂ) * p.2.2‖ ^ 2))
  have cq : Continuous q := by
    unfold q
    exact (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ) => ‖p.2.1 - p.2.2‖).div
      (by fun_prop) (fun _ => by positivity)
  have hq (p : ℂ × ℂ) : q (0, p) = dist p.1 p.2 := by
    simp [q, dist_eq_norm]
  have hd : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hd₀ : dslope Real.arcsin 0 0 = 1 := by simp [dslope, hd.deriv]
  let F (p : ℝ × (ℂ × ℂ)) := dslope Real.arcsin 0 (p.1 * q p) * q p - dist p.2.1 p.2.2
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ K ×ˢ K, |F (r, p)| < ε := by
    apply (hK.prod hK).eventually_forall_of_forall_eventually
    intro p _
    have hh : ContinuousAt F (0, p) := by
      have harg : ContinuousAt (fun t : ℝ × (ℂ × ℂ) => t.1 * q t) (0, p) :=
        continuous_fst.continuousAt.mul cq.continuousAt
      have hsl := continuousAt_dslope_same.mpr hd.differentiableAt
      have hsl' : ContinuousAt (fun t : ℝ × (ℂ × ℂ) => dslope Real.arcsin 0 (t.1 * q t)) (0, p) :=
        hsl.comp_of_eq harg (by simp)
      exact (hsl'.mul cq.continuousAt).sub (by fun_prop)
    have hzero : F (0, p) = 0 := by simp only [F, zero_mul, hd₀, one_mul, hq, sub_self]
    apply hh.abs.eventually_lt continuousAt_const
    simpa [hzero] using hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro c u x r hr hrd z hz w hw
  have hball : r ∈ Metric.ball (0 : ℝ) δ := by simpa [Real.dist_eq, abs_of_pos hr] using hrd
  have he := hsmall hball (z, w) ⟨hz, hw⟩
  change |DiskSpec.sphericalDist (DiskSpec.rotationAt c u x (DiskSpec.sphereFinite ((r : ℂ) * z)))
      (DiskSpec.rotationAt c u x (DiskSpec.sphereFinite ((r : ℂ) * w))) / r - dist z w| < ε
  rw [(rotationAt_isometry c u x).2]
  have hc : chordal (sphereFinite ((r : ℂ) * z)) (sphereFinite ((r : ℂ) * w)) =
      r * q (r, (z, w)) := by
    rw [chordal_finite, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simp only [q]
    ring
  change |Real.arcsin (chordal (sphereFinite ((r : ℂ) * z)) (sphereFinite ((r : ℂ) * w))) / r
    - dist z w| < ε
  rw [hc]
  have ha : Real.arcsin (r * q (r, (z, w))) / r =
      dslope Real.arcsin 0 (r * q (r, (z, w))) * q (r, (z, w)) := by
    by_cases hq₀ : q (r, (z, w)) = 0
    · simp [hq₀]
    · rw [dslope_of_ne _ (mul_ne_zero hr.ne' hq₀)]
      simp only [slope, vsub_eq_sub, sub_zero, Real.arcsin_zero, smul_eq_mul]
      field_simp
  rw [ha]
  exact he

private def translationMatrix (a : ℂ) : Coefficients := !![1, a; 0, 1]

private theorem translationMatrix_regular (a : ℂ) : Regular (translationMatrix a) := by
  simp [translationMatrix, Regular, Matrix.det_fin_two]

private theorem translationMatrix_continuous : Continuous translationMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [translationMatrix] <;> fun_prop

private theorem translationMatrix_map (a z : ℂ) :
    mobiusMap (translationMatrix a) (DiskSpec.sphereFinite z) = DiskSpec.sphereFinite (a + z) := by
  rw [mobiusMap_finite _ _ (by simp [translationMatrix])]
  simp [translationMatrix, add_comm]

private theorem shrinking_matrix_representation {ι : Type*} {l : Filter ι} {x : S}
    {U : ι → Set ℂ} {P : ι → ℂ → S} (h : DiskSpec.ShrinkingPhysicalCharts l x U P) :
    ∃ (M : ι → Coefficients) (M₀ : Coefficients) (b : ι → ℂ),
      Tendsto M l (𝓝 M₀) ∧ Regular M₀ ∧ mobiusMap M₀ (DiskSpec.sphereFinite 0) = x ∧
      Tendsto b l (𝓝 0) ∧
      ∀ᶠ i in l, Regular (M i) ∧ b i ≠ 0 ∧ IsOpen (U i) ∧ 0 ∈ U i ∧
        Set.EqOn (P i) (fun z => mobiusMap (M i) (DiskSpec.sphereFinite (b i * z))) (U i) := by
  rcases h with ⟨hU, ⟨c, u, y, r, hx, hy, hr, he⟩ | ⟨N, a₀, a, b, hN, hx, ha, hb, he⟩⟩
  · refine ⟨fun i => rotationMatrix c u (sphereCoordinate c (y i)),
      rotationMatrix c u (sphereCoordinate c x), fun i => (r i : ℂ), ?_,
      rotationMatrix_regular c u _, ?_, ?_, ?_⟩
    · exact (rotationMatrix_continuous c u).continuousAt.tendsto.comp
        ((coordinate_continuousAt c x hx).tendsto.comp hy)
    · rw [rotationMatrix_map]
      exact rotationAt_center c u x hx
    · simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    · filter_upwards [hU, he] with i hUi hi
      refine ⟨rotationMatrix_regular c u _, by exact_mod_cast hi.2.1.ne', hUi.1, hUi.2, ?_⟩
      intro z hz
      rw [hi.2.2 hz, rotationMatrix_map]
      rfl
  · refine ⟨fun i => N * translationMatrix (a i), N * translationMatrix a₀, b, ?_,
      regular_mul _ _ hN (translationMatrix_regular _), ?_, hb, ?_⟩
    · exact tendsto_const_nhds.mul (translationMatrix_continuous.continuousAt.tendsto.comp ha)
    · rw [mobiusMap_mul _ _ hN (translationMatrix_regular _), Function.comp_apply,
        translationMatrix_map, add_zero, ← hx]
    · filter_upwards [hU, he] with i hUi hi
      refine ⟨regular_mul _ _ hN (translationMatrix_regular _), hi.1, hUi.1, hUi.2, ?_⟩
      intro z hz
      rw [hi.2 hz, mobiusMap_mul _ _ hN (translationMatrix_regular _)]
      change _ = mobiusMap N (mobiusMap (translationMatrix (a i)) (DiskSpec.sphereFinite (b i * z)))
      rw [translationMatrix_map]
      rfl

private def fractionalCore (k z : ℂ) : ℂ := z / (1 + k * z)

private theorem fractionalCore_analytic (k z : ℂ) (h : 1 + k * z ≠ 0) :
    AnalyticAt ℂ (fractionalCore k) z := by
  exact analyticAt_id.div (by fun_prop) h

private theorem fractionalCore_derivative_zero (k : ℂ) :
    HasDerivAt (fractionalCore k) 1 0 := by
  have hd : HasDerivAt (fun z : ℂ => 1 + k * z) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul k).const_add 1
  unfold fractionalCore
  simpa [Pi.div_def, id_def] using (hasDerivAt_id (0 : ℂ)).div hd (by simp)

private theorem eventually_denominator {ι : Type*} {l : Filter ι} {k : ι → ℂ}
    (hk : Tendsto k l (𝓝 0)) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ i in l, ∀ z ∈ K, 1 + k i * z ≠ 0 := by
  apply hk.eventually (p := fun t => ∀ z ∈ K, 1 + t * z ≠ 0)
  apply hK.eventually_forall_of_forall_eventually
  intro z _
  have hc : Continuous fun p : ℂ × ℂ => 1 + p.1 * p.2 := by fun_prop
  exact hc.continuousAt.eventually_ne (by simp : 1 + (0 : ℂ) * z ≠ 0)

private theorem fractionalCore_uniform {ι : Type*} {l : Filter ι} {k : ι → ℂ}
    (hk : Tendsto k l (𝓝 0)) {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    TendstoUniformlyOn (fun i => iteratedDeriv n (fractionalCore (k i)))
      (iteratedDeriv n id) l K := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  let B := Metric.ball (0 : ℂ) R
  have hB : IsOpen B := Metric.isOpen_ball
  have hc : ∀ᶠ i in l, AnalyticOnNhd ℂ (fractionalCore (k i)) B := by
    filter_upwards [eventually_denominator hk (isCompact_closedBall (0 : ℂ) R)] with i hi z hz
    exact fractionalCore_analytic _ _ (hi z (Metric.ball_subset_closedBall hz))
  suffices all : ∀ m : ℕ, TendstoLocallyUniformlyOn
      (fun i => iteratedDeriv m (fractionalCore (k i))) (iteratedDeriv m id) l B by
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hB).mp (all n) _ hR hK
  intro m
  induction m with
  | zero =>
    simp only [iteratedDeriv_zero]
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hB]
    intro C _ hC
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply hk.eventually (p := fun t => ∀ z ∈ C, dist (id z) (fractionalCore t z) < ε)
    apply hC.eventually_forall_of_forall_eventually
    intro z _
    have hd : ContinuousAt (fun p : ℂ × ℂ => fractionalCore p.1 p.2) (0, z) :=
      continuous_snd.continuousAt.div (by fun_prop) (by simp)
    have he : ContinuousAt (fun p : ℂ × ℂ => dist p.2 (fractionalCore p.1 p.2)) (0, z) :=
      continuous_snd.continuousAt.dist hd
    apply he.eventually_lt continuousAt_const
    simpa [fractionalCore, Pi.div_def, id] using hε
  | succ m hm =>
    have hd : ∀ᶠ i in l, DifferentiableOn ℂ (iteratedDeriv m (fractionalCore (k i))) B := by
      filter_upwards [hc] with i hi
      have aux (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j (fractionalCore (k i))) B := by
        induction j with
        | zero => simpa using hi
        | succ j hj =>
          rw [iteratedDeriv_succ]
          exact fun z hz => (hj z hz).deriv
      exact fun z hz => ((aux m) z hz).differentiableAt.differentiableWithinAt
    simpa only [iteratedDeriv_succ, Function.comp_def] using hm.deriv hd hB

private theorem finiteChart_finite (z : ℂ) :
    DiskSpec.finiteChart (DiskSpec.sphereFinite z) = z :=
  rfl

private theorem normalized_chart {ι : Type*} {l : Filter ι} {x : S}
    {U : ι → Set ℂ} {P : ι → ℂ → S} (hP : DiskSpec.ShrinkingPhysicalCharts l x U P)
    {H : Coefficients} (hH : Regular H) (hx : mobiusMap H x ≠ DiskSpec.sphereInfty) :
    ∃ (a d k : ι → ℂ), Tendsto k l (𝓝 0) ∧
      ∀ᶠ i in l, d i ≠ 0 ∧
        HasDerivAt (fun z => DiskSpec.finiteChart (mobiusMap H (P i z))) (d i) 0 ∧
        mobiusMap H (P i 0) = DiskSpec.sphereFinite (a i) ∧
        ∀ z ∈ U i, 1 + k i * z ≠ 0 →
          mobiusMap H (P i z) = DiskSpec.sphereFinite (a i + d i * fractionalCore (k i) z) := by
  obtain ⟨M, M₀, b, hM, hreg₀, hMx, hb, hrep⟩ := shrinking_matrix_representation hP
  let N : ι → Coefficients := fun i => H * M i
  let N₀ := H * M₀
  have hN : Tendsto N l (𝓝 N₀) := tendsto_const_nhds.mul hM
  have hn (j k : Fin 2) : Tendsto (fun i => N i j k) l (𝓝 (N₀ j k)) :=
    (continuous_apply k).continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hN)
  have hd₀ : N₀ 1 1 ≠ 0 := by
    intro hz
    apply hx
    rw [← hMx, ← Function.comp_apply (f := mobiusMap H), ← mobiusMap_mul _ _ hH hreg₀]
    apply (spherePair_eq_infty_iff _ _).mpr
    change N₀ 1 0 * 0 + N₀ 1 1 = 0
    simp [hz]
  let a : ι → ℂ := fun i => N i 0 1 / N i 1 1
  let d : ι → ℂ := fun i => b i * (N i).det / (N i 1 1) ^ 2
  let k : ι → ℂ := fun i => N i 1 0 * b i / N i 1 1
  refine ⟨a, d, k, ?_, ?_⟩
  · simpa only [k, Pi.div_def, mul_zero, zero_div] using ((hn 1 0).mul hb).div (hn 1 1) hd₀
  filter_upwards [hrep, (hn 1 1).eventually_ne hd₀] with i hi hd
  have hreg : Regular (N i) := regular_mul _ _ hH hi.1
  have hd' : d i ≠ 0 := div_ne_zero (mul_ne_zero hi.2.1 hreg) (pow_ne_zero _ hd)
  have he (z : ℂ) (hz : z ∈ U i) (hp : 1 + k i * z ≠ 0) :
      mobiusMap H (P i z) = DiskSpec.sphereFinite (a i + d i * fractionalCore (k i) z) := by
    have hden : N i 1 0 * (b i * z) + N i 1 1 = N i 1 1 * (1 + k i * z) := by
      dsimp [k]
      field_simp
      ring
    have hn' : N i 1 0 * (b i * z) + N i 1 1 ≠ 0 := by
      rw [hden]
      exact mul_ne_zero hd hp
    rw [hi.2.2.2.2 hz]
    change mobiusMap H (mobiusMap (M i) (DiskSpec.sphereFinite (b i * z))) = _
    rw [← Function.comp_apply (f := mobiusMap H), ← mobiusMap_mul _ _ hH hi.1]
    change mobiusMap (N i) (DiskSpec.sphereFinite (b i * z)) = _
    rw [mobiusMap_finite _ _ hn']
    congr 1
    rw [hden]
    simp only [a, d, fractionalCore, Matrix.det_fin_two]
    generalize hτ : 1 + k i * z = τ at hp ⊢
    field_simp [hd, hp]
    rw [← hτ]
    dsimp [k]
    field_simp [hd]
    ring
  refine ⟨hd', ?_, ?_, he⟩
  · have hdz : HasDerivAt (fun z => a i + d i * fractionalCore (k i) z) (d i) 0 := by
      simpa only [mul_one] using ((fractionalCore_derivative_zero (k i)).const_mul (d i)).const_add (a i)
    apply hdz.congr_of_eventuallyEq
    have hcont : ContinuousAt (fun z : ℂ => 1 + k i * z) 0 := by fun_prop
    filter_upwards [hi.2.2.1.mem_nhds hi.2.2.2.1, hcont.eventually_ne (y := 0) (by simp)] with z hz hnz
    rw [he z hz hnz, finiteChart_finite]
  · simpa [fractionalCore] using he 0 hi.2.2.2.1 (by simp)

private theorem tendsto_mul_unit {ι : Type*} {l : Filter ι} {k u : ι → ℂ}
    (hk : Tendsto k l (𝓝 0)) (hu : ∀ i, ‖u i‖ = 1) :
    Tendsto (fun i => k i * u i) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hk ⊢
  simpa only [norm_mul, hu, mul_one] using hk

private theorem fractionalTransition_uniform {ι : Type*} {l : Filter ι} {k u : ι → ℂ}
    (hk : Tendsto k l (𝓝 0)) (hu : ∀ i, ‖u i‖ = 1) {K : Set ℂ}
    (hK : IsCompact K) (n : ℕ) :
    TendstoUniformlyOn
      (fun i z => iteratedDeriv n (fun w => u i * fractionalCore (k i) w) z -
        iteratedDeriv n (fun w => u i * w) z) (fun _ => 0) l K := by
  have ht := fractionalCore_uniform hk hK n
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with i hi z hz
  rw [dist_comm, dist_zero_right]
  change ‖iteratedDeriv n (fun w => u i * fractionalCore (k i) w) z -
    iteratedDeriv n (fun w => u i * id w) z‖ < ε
  rw [iteratedDeriv_const_mul_field (u i) (fractionalCore (k i)),
      iteratedDeriv_const_mul_field (u i) id, ← mul_sub, norm_mul, hu, one_mul,
      ← dist_eq_norm, dist_comm]
  exact hi z hz

private theorem fractionalTransition_dom {ι : Type*} {l : Filter ι} {k u : ι → ℂ}
    (hk : Tendsto k l (𝓝 0)) (hu : ∀ i, ‖u i‖ = 1) {K : Set ℂ} (hK : IsCompact K)
    {U : ι → Set ℂ} (hU : ∀ L : Set ℂ, IsCompact L → ∀ᶠ i in l, L ⊆ U i) :
    ∀ᶠ i in l, ∀ z ∈ K, u i * fractionalCore (k i) z ∈ U i := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hconv := Metric.tendstoUniformlyOn_iff.mp (fractionalCore_uniform hk hK 0) 1 zero_lt_one
  filter_upwards [hU _ (isCompact_closedBall (0 : ℂ) (R + 1)), hconv] with i hi hc z hz
  apply hi
  have hzn : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hz
  have hcn : ‖fractionalCore (k i) z - z‖ < 1 := by
    simpa [iteratedDeriv_zero, dist_comm z, dist_eq_norm] using hc z hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hu, one_mul]
  have hn := norm_add_le (fractionalCore (k i) z - z) z
  rw [sub_add_cancel] at hn
  linarith

private theorem fractionalTransition_equation (kP kQ dP dQ u z : ℂ)
    (hmul : dP * u = dQ) (hQ : 1 + kQ * z ≠ 0)
    (hT : 1 + (kQ - kP * u) * z ≠ 0) :
    let w := u * fractionalCore (kQ - kP * u) z
    1 + kP * w ≠ 0 ∧ dP * fractionalCore kP w = dQ * fractionalCore kQ z := by
  dsimp
  have he : 1 + kP * (u * fractionalCore (kQ - kP * u) z) =
      (1 + kQ * z) / (1 + (kQ - kP * u) * z) := by
    unfold fractionalCore
    generalize hD : 1 + (kQ - kP * u) * z = D at hT ⊢
    field_simp [hT]
    rw [← hD]
    ring
  refine ⟨he.symm ▸ div_ne_zero hQ hT, ?_⟩
  simp only [fractionalCore]
  rw [show 1 + kP * (u * (z / (1 + (kQ - kP * u) * z))) =
      (1 + kQ * z) / (1 + (kQ - kP * u) * z) from he, ← hmul]
  generalize 1 + (kQ - kP * u) * z = D at hT ⊢
  generalize 1 + kQ * z = E at hQ ⊢
  field_simp [hT, hQ]

theorem shrinkingChartChanges : shrinkingChartChanges_type := by
  classical
  intro ι l x U V P Q H dP dQ hP hQ hdom hH hx hnorm
  obtain ⟨a, e, k, hk, hPe⟩ := normalized_chart hP hH hx
  obtain ⟨b, f, m, hm, hQe⟩ := normalized_chart hQ hH hx
  let u : ι → UnitPhase := fun i =>
    if h : ‖dQ i / dP i‖ = 1 then ⟨dQ i / dP i, h⟩ else ⟨1, norm_one⟩
  let phase (i : ι) : ℂ := (u i : ℂ)
  let invPhase (i : ι) : ℂ := (u i : ℂ)⁻¹
  have hphase (i : ι) : ‖phase i‖ = 1 := (u i).property
  have hinvPhase (i : ι) : ‖invPhase i‖ = 1 := by simp [invPhase, (u i).property]
  let κ (i : ι) := m i - k i * phase i
  let ν (i : ι) := k i - m i * invPhase i
  have hκ : Tendsto κ l (𝓝 0) := by
    simpa only [sub_zero] using hm.sub (tendsto_mul_unit hk hphase)
  have hν : Tendsto ν l (𝓝 0) := by
    simpa only [sub_zero] using hk.sub (tendsto_mul_unit hm hinvPhase)
  let T (i : ι) (z : ℂ) := phase i * fractionalCore (κ i) z
  let I (i : ι) (z : ℂ) := invPhase i * fractionalCore (ν i) z
  have hmatch : ∀ᶠ i in l, phase i = dQ i / dP i ∧
      e i * phase i = f i ∧ f i * invPhase i = e i ∧ a i = b i := by
    filter_upwards [hPe, hQe, hnorm] with i hp hq hi
    have hep : e i = dP i := hp.2.1.unique hi.2.1
    have hfq : f i = dQ i := hq.2.1.unique hi.2.2.1
    have hd : dP i ≠ 0 := hep ▸ hp.1
    have hphase₀ : ‖dQ i / dP i‖ = 1 := by
      rw [norm_div, ← hi.2.2.2, div_self (norm_ne_zero_iff.mpr hd)]
    have hphasei : phase i = dQ i / dP i := by
      unfold phase u
      rw [dite_eq_left hphase₀]
    have hprod : e i * phase i = f i := by rw [hep, hfq, hphasei]; field_simp
    have hphasene : phase i ≠ 0 := by
      intro hz
      simpa [hz] using hphase i
    refine ⟨hphasei, hprod, ?_, ?_⟩
    · change f i * (phase i)⁻¹ = e i
      rw [← hprod, mul_assoc, mul_inv_cancel₀ hphasene, mul_one]
    · apply OnePoint.coe_injective
      change DiskSpec.sphereFinite (a i) = DiskSpec.sphereFinite (b i)
      rw [← hp.2.2.1, ← hq.2.2.1, hi.1]
  refine ⟨T, I, u, ?_, ?_⟩
  · filter_upwards [hmatch] with i hi
    exact ⟨by simp [T, fractionalCore], by simp [I, fractionalCore], hi.1⟩
  · intro K hK
    have hu : ∀ L : Set ℂ, IsCompact L → ∀ᶠ i in l, L ⊆ U i :=
      fun L hL => (hdom L hL).mono fun _ h => h.1
    have hv : ∀ L : Set ℂ, IsCompact L → ∀ᶠ i in l, L ⊆ V i :=
      fun L hL => (hdom L hL).mono fun _ h => h.2
    refine ⟨?_, fun n => ⟨fractionalTransition_uniform hκ hphase hK n,
      fractionalTransition_uniform hν hinvPhase hK n⟩⟩
    filter_upwards [hPe, hQe, hmatch, hdom K hK, eventually_denominator hκ hK,
      eventually_denominator hν hK, eventually_denominator hk hK, eventually_denominator hm hK,
      fractionalTransition_dom hκ hphase hK hu, fractionalTransition_dom hν hinvPhase hK hv]
      with i hp hq hi hKi hTi hIi hki hmi hUi hVi
    have hHinj := (mobiusMap_bijective H hH).1
    refine ⟨fun z hz => analyticAt_const.mul (fractionalCore_analytic _ _ (hTi z hz)),
      fun z hz => analyticAt_const.mul (fractionalCore_analytic _ _ (hIi z hz)), ?_, ?_⟩
    · intro z hz
      have ht := fractionalTransition_equation (k i) (m i) (e i) (f i)
        (phase i) z hi.2.1 (hmi z hz) (hTi z hz)
      refine ⟨hKi.2 hz, hUi z hz, hHinj ?_⟩
      rw [hp.2.2.2 _ (hUi z hz) ht.1, hq.2.2.2 _ (hKi.2 hz) (hmi z hz),
        ht.2, hi.2.2.2]
    · intro z hz
      have ht := fractionalTransition_equation (m i) (k i) (f i) (e i)
        (invPhase i) z hi.2.2.1 (hki z hz) (hIi z hz)
      refine ⟨hKi.1 hz, hVi z hz, hHinj ?_⟩
      rw [hq.2.2.2 _ (hVi z hz) ht.1, hp.2.2.2 _ (hKi.1 hz) (hki z hz),
        ht.2, hi.2.2.2]

/-- When the complex derivatives coincide, both chart changes converge to the identity. -/
theorem shrinkingChartChanges_matched {ι : Type*} (l : Filter ι) (x : S)
    (U V : ι → Set ℂ) (P Q : ι → ℂ → S) (H : Coefficients) (d : ι → ℂ)
    (hP : DiskSpec.ShrinkingPhysicalCharts l x U P)
    (hQ : DiskSpec.ShrinkingPhysicalCharts l x V Q)
    (hdom : ∀ K : Set ℂ, IsCompact K → ∀ᶠ i in l, K ⊆ U i ∧ K ⊆ V i)
    (hH : Regular H) (hx : mobiusMap H x ≠ DiskSpec.sphereInfty)
    (hd : ∀ᶠ i in l, P i 0 = Q i 0 ∧
      HasDerivAt (fun z => DiskSpec.finiteChart (mobiusMap H (P i z))) (d i) 0 ∧
      HasDerivAt (fun z => DiskSpec.finiteChart (mobiusMap H (Q i z))) (d i) 0) :
    ∃ T I : ι → ℂ → ℂ,
      ∀ K : Set ℂ, IsCompact K →
        (∀ᶠ i in l, AnalyticOnNhd ℂ (T i) K ∧ AnalyticOnNhd ℂ (I i) K ∧
          (∀ z ∈ K, z ∈ V i ∧ T i z ∈ U i ∧ P i (T i z) = Q i z) ∧
          (∀ z ∈ K, z ∈ U i ∧ I i z ∈ V i ∧ Q i (I i z) = P i z)) ∧
        ∀ n : ℕ,
          TendstoUniformlyOn (fun i => iteratedDeriv n (T i)) (iteratedDeriv n id) l K ∧
          TendstoUniformlyOn (fun i => iteratedDeriv n (I i)) (iteratedDeriv n id) l K := by
  obtain ⟨T, I, u, hu, hK⟩ :=
    shrinkingChartChanges l x U V P Q H d d hP hQ hdom hH hx
      (hd.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2, rfl⟩)
  have hphase : ∀ᶠ i in l, (u i : ℂ) = 1 := by
    filter_upwards [hu] with i hi
    have hn : (u i : ℂ) ≠ 0 := by
      intro hz
      have := (u i).property
      simp [hz] at this
    have hdi : d i ≠ 0 := by
      intro hz
      apply hn
      simp [hi.2.2, hz]
    exact hi.2.2.trans (div_self hdi)
  refine ⟨T, I, fun K hc => ⟨(hK K hc).1, fun n => ?_⟩⟩
  obtain ⟨ht, hi⟩ := (hK K hc).2 n
  simp only [Metric.tendstoUniformlyOn_iff] at ht hi ⊢
  constructor <;> intro ε hε
  · filter_upwards [ht ε hε, hphase] with i h hp z hz
    rw [dist_comm, dist_eq_norm]
    change ‖iteratedDeriv n (T i) z - iteratedDeriv n (fun w : ℂ => w) z‖ < ε
    simpa only [hp, one_mul, dist_comm (0 : ℂ), dist_zero_right] using h z hz
  · filter_upwards [hi ε hε, hphase] with i h hp z hz
    rw [dist_comm, dist_eq_norm]
    change ‖iteratedDeriv n (I i) z - iteratedDeriv n (fun w : ℂ => w) z‖ < ε
    simpa only [hp, inv_one, one_mul, dist_comm (0 : ℂ), dist_zero_right] using h z hz

end YeChenII
