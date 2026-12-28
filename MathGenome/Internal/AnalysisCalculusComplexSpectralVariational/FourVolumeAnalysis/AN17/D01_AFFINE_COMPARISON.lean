import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_AFFINE_COMPARISON
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubeLimit
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubePoincare
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevRestriction
import MathGenome.Internal.FourierSobolev.P102.U4.RegularDerivatives
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open VariationalNotes.Sobolev MeasureTheory TopologicalSpace Filter Set P102.U4
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17.AffineComparison
open CubePoincare
variable {n m : ℕ}

private def row (A : Gradient m n) (i : Fin m) : Domain n →L[ℝ] ℝ :=
  ∑ j, A (i,j) • PiLp.proj 2 (fun _ : Fin n => ℝ) j

private lemma row_apply (A : Gradient m n) (i : Fin m) (z : Domain n) :
    row A i z = linearPart A z i := by
  simp [row, linearPart]

private lemma row_basis (A : Gradient m n) (i : Fin m) (j : Fin n) :
    row A i (coordinateVector n j) = A (i,j) := by
  simp [row_apply, linearPart, coordinateVector]

private lemma pair {ι : Type} [Fintype ι] (V : Opens (Domain n)) (p : Exponent)
    (i : ι) (f : Domain n → EuclideanSpace ℝ ι) (hf : MemLp f p.ennreal (domainMeasure V))
    (φ : TestSpace ℝ V) :
    lpTestPairing V p.ennreal φ (coordinateLp V p i (hf.toLp f)) =
      ∫ y, φ y * f y i := by
  rw [lpTestPairing_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (V : Set (Domain n))) (f := fun y => φ y * f y i)
    (fun y hy => by rw [show φ y = 0 from φ.zero_on_compl hy, zero_mul])]
  apply integral_congr_ae
  filter_upwards [coordinateLp_ae V p i (hf.toLp f), hf.coeFn_toLp] with y hy hz
  rw [hy, hz, mul_comm]

private lemma affine (V : Opens (Domain n)) (p : Exponent) (A : Gradient m n)
    (x : Domain n) [IsFiniteMeasure (domainMeasure V)]
    (hf : MemLp (fun y => linearPart A (y - x)) p.ennreal (domainMeasure V)) :
    ∃ w : W1p V m p, value V m p w =ᵐ[domainMeasure V] (fun y => linearPart A (y - x)) ∧
      gradient V m p w =ᵐ[domainMeasure V] (fun _ => A) := by
  have hg : MemLp (fun _ => A) p.ennreal (domainMeasure V) := memLp_const _
  refine ⟨⟨WithLp.toLp _ (hf.toLp _, hg.toLp _), ?_⟩, hf.coeFn_toLp, hg.coeFn_toLp⟩
  simp only [weakDerivativeGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i j φ
  change lpTestPairing V p.ennreal φ (coordinateLp V p (i,j) (hg.toLp _)) +
    lpTestPairing V p.ennreal (testPartialWord V [j] φ) (coordinateLp V p i (hf.toLp _)) = 0
  rw [pair, pair, ← eq_neg_iff_add_eq_zero]
  let f := fun y => row A i (y - x)
  have hd (y : Domain n) : fderiv ℝ f y = row A i := by
    exact (((row A i).hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const x)).fderiv
  have h := integral_test_mul_partial V (f := f) (by unfold f; fun_prop) j φ
  simp only [hd, row_basis] at h
  simp only [f, row_apply] at h
  exact h

private abbrev Q (x : Domain n) (r : ℝ) : Set (Domain n) :=
  WithLp.ofLp ⁻¹' Metric.ball x.ofLp (r / 2)

private lemma cube_eq (x : Domain n) {r : ℝ} (hr : 0 < r) :
    (cube (WithLp.toLp 2 (fun j => x j - r/2)) r : Set (Domain n)) = Q x r := by
  unfold Q
  rw [ball_pi _ (half_pos hr)]
  ext y
  change (∀ j, y j ∈ Ioo (x j - r/2) (x j - r/2 + r)) ↔ _
  simp [Set.mem_pi, Real.ball_eq_Ioo, show ∀ t : ℝ, t - r/2 + r = t + r/2 by intro t; ring]

private lemma compact_cover (x : Domain n) (r : ℝ) :
    ∃ K : Set (Domain n), IsCompact K ∧ Q x r ⊆ K := by
  refine ⟨_, (isCompact_closedBall x.ofLp (r/2)).image (PiLp.continuous_toLp 2 _), ?_⟩
  exact fun y hy => ⟨y.ofLp, Metric.ball_subset_closedBall hy, rfl⟩

private lemma power {E : Type} [NormedAddCommGroup E] {μ : Measure (Domain n)}
    (p : Exponent) {f : Domain n → E} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f p.ennreal μ).toReal ^ p.real = ∫ y, ‖f y‖ ^ p.real ∂μ := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (p := p.ennreal)
    (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top hf, Exponent.toReal,
    Real.rpow_inv_rpow (integral_nonneg fun y => by positivity) p.pos.ne']

private lemma scaled (a : Domain n) {r : ℝ} (hr : 0 < r) (p : Exponent)
    (v : W1p (cube a r) m p) :
    let μ := domainMeasure (cube a r)
    let f := value (cube a r) m p v
    (⨍ y, ‖f y - average μ f‖ ^ p.real ∂μ) / r ^ p.real ≤
      (n : ℝ) ^ p.real * (⨍ y, ‖gradient (cube a r) m p v y‖ ^ p.real ∂μ) := by
  intro μ f
  let g := gradient (cube a r) m p v
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top)
    (poincare a r hr p v)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hp := Real.rpow_le_rpow ENNReal.toReal_nonneg h p.pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hr.le,
    power p (f := fun y => f y - average μ f) ((Lp.aestronglyMeasurable f).sub aestronglyMeasurable_const),
    power p (Lp.aestronglyMeasurable g)] at hp
  rw [average_eq (E := ℝ), average_eq (E := ℝ), smul_eq_mul, smul_eq_mul, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (μ.real univ)⁻¹)).trans_eq ?_
  ring

private lemma estimate (Ω : Opens (Domain n)) (p : Exponent) (u : W1p Ω m p)
    (x : Domain n) (A : Gradient m n) {r : ℝ} (hr : 0 < r) (hs : Q x r ⊆ Ω) :
    let b := ⨍ y in Q x r, value Ω m p u y - linearPart A (y - x)
    (⨍ y in Q x r, ‖value Ω m p u y - (linearPart A (y - x) + b)‖ ^ p.real) /
      r ^ p.real ≤ (n : ℝ) ^ p.real *
        (⨍ y in Q x r, ‖gradient Ω m p u y - A‖ ^ p.real) := by
  let a : Domain n := WithLp.toLp 2 (fun j => x j - r/2)
  let V := cube a r
  have e : (V : Set (Domain n)) = Q x r := cube_eq x hr
  obtain ⟨K,hK,hsub⟩ := compact_cover x r
  rw [← e] at hs hsub ⊢
  intro b
  have : IsFiniteMeasure (domainMeasure V) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top).ne
  have hc : Continuous (fun y => linearPart A (y - x)) := by
    unfold linearPart
    fun_prop
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨w, hw, dw⟩ := affine V p A x (MemLp.of_bound hc.aestronglyMeasurable C
    ((ae_restrict_mem V.isOpen.measurableSet).mono fun y hy => hC y (hsub hy)))
  obtain ⟨R, hv, hd, -⟩ := SobolevRestriction.exists_restriction (m := m)
    (Ω := Ω) (V := V) hs p
  let v := R u - w
  have fv : value V m p v =ᵐ[domainMeasure V]
      (fun y => value Ω m p u y - linearPart A (y - x)) := by
    rw [show v = R u - w from rfl, map_sub]
    exact (Lp.coeFn_sub _ _).trans ((hv u).sub hw)
  have gv : gradient V m p v =ᵐ[domainMeasure V]
      (fun y => gradient Ω m p u y - A) := by
    rw [show v = R u - w from rfl, map_sub]
    exact (Lp.coeFn_sub _ _).trans ((hd u).sub dw)
  have left : (⨍ y, ‖value V m p v y - average (domainMeasure V) (value V m p v)‖ ^ p.real
      ∂domainMeasure V) =
      (⨍ y in V, ‖value Ω m p u y - (linearPart A (y - x) + b)‖ ^ p.real) := by
    rw [show average (domainMeasure V) (value V m p v) = b from average_congr fv]
    apply average_congr
    filter_upwards [fv] with y hy
    simp only [hy, sub_add_eq_sub_sub]
  have right : (⨍ y, ‖gradient V m p v y‖ ^ p.real ∂domainMeasure V) =
      (⨍ y in V, ‖gradient Ω m p u y - A‖ ^ p.real) := by
    apply average_congr
    filter_upwards [gv] with y hy
    simp only [hy]
  rw [← left, ← right]
  exact scaled a hr p v

theorem comparison : Spec := by
  intro n m Ω p u
  let Z := gradient Ω m p u
  filter_upwards [CubeLimit.ae_cube_limit Ω p Z (Lp.memLp Z),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  refine ⟨fun r => ⨍ y in Q x r, value Ω m p u y - linearPart (Z x) (y - x), ?_⟩
  have h := hx.const_mul ((n : ℝ) ^ p.real)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    exact div_nonneg (integral_nonneg fun y => by positivity) (by positivity)
  · have ho := Ω.isOpen.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho x.ofLp hxΩ
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with r hr hlt
    have hr' : 0 < r := hr
    have hlt' : r < δ := hlt
    exact estimate Ω p u x (Z x) hr' (fun y hy =>
      hsub (Metric.ball_subset_ball (by linarith : r/2 ≤ δ) hy))

end FourVolumeAnalysis.AN17.AffineComparison
