import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HarmonicMaximum
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HalfUnique
noncomputable section
open Set Metric Filter FourVolumes.EQ01.Spatial
open scoped Topology RealInnerProductSpace
namespace FourVolumes.EQ01.HalfUnique
variable {n : ℕ}
open InnerProductSpace
private abbrev height (i : Fin n) : Space n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma linearLap (p : Space n →L[ℝ] ℝ) (x : Space n) :
    Laplacian.laplacian (⇑p) x = 0 := by
  have d : fderiv ℝ p = fun _ => p := funext fun _ => p.hasFDerivAt.fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply, d]

private lemma normLap (x : Space n) :
    Laplacian.laplacian (fun y : Space n => ‖y‖ ^ 2) x = 2 * n := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  have d : fderiv ℝ (fun y : Space n => ‖y‖ ^ 2) =
      ⇑(2 • innerSL ℝ (E := Space n) : Space n →L[ℝ] Space n →L[ℝ] ℝ) := by
    ext y z
    rw [fderiv_norm_sq_apply]
    rfl
  simp only [iteratedFDeriv_two_apply, d, ContinuousLinearMap.fderiv]
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  change (∑ j : Fin n, (2:ℕ) • ⟪e j, e j⟫) = _
  simp [e.norm_eq_one, mul_comm]

private lemma sqLap (i : Fin n) (x : Space n) :
    Laplacian.laplacian (fun y => height i y * height i y) x = 2 := by
  let p := height i
  let L := p.smulRight p + p.smulRight p
  have d : fderiv ℝ (fun y => height i y * height i y) = ⇑L := by
    funext y
    rw [fderiv_fun_mul p.differentiableAt p.differentiableAt, p.hasFDerivAt.fderiv]
    rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply, d, L.hasFDerivAt.fderiv]
  rw [Finset.sum_eq_single i]
  · norm_num [L, p, height, EuclideanSpace.single]
  · intro j _ hj
    simp [L, p, height, EuclideanSpace.single, Ne.symm hj]
  · simp

theorem heightCounterexample : Spec.heightCounterexample := by
  intro n hn i H h
  have hd : ContDiff ℝ 2 h := (height i).contDiff
  refine ⟨hd.contDiffOn, fun x _ => ?_, fun a ha => ?_, ?_, fun M => ?_⟩
  · exact (P201.MeanValues.laplacian_bridge h x hd.contDiffAt).trans (linearLap (height i) x)
  · rw [← show h a = 0 from ha]
    exact hd.continuous.continuousWithinAt
  · exact ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), (zero_lt_one : (0:ℝ) < 1), (one_ne_zero : (1:ℝ) ≠ 0)⟩
  · exact ⟨WithLp.toLp 2 (fun _ => |M| + 1), by change 0 < |M| + 1; positivity,
      lt_of_le_of_lt (le_abs_self M) (lt_add_one _)⟩

private def quad (i : Fin n) : Space n → ℝ :=
  (fun y => ‖y‖ ^ 2) - (n : ℝ) • (fun y => height i y * height i y)

private def barrier (i : Fin n) (t : ℝ) : Space n → ℝ :=
  t ^ 2 • quad i + ((n : ℝ) * t) • (⇑(height i))

private lemma harmonicBarrier (i : Fin n) (t : ℝ) (x : Space n) :
    HarmonicAt (barrier i t) x := by
  have a : ContDiff ℝ 2 (fun y : Space n => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have b : ContDiff ℝ 2 (fun y => height i y * height i y) :=
    (height i).contDiff.mul (height i).contDiff
  have c : ContDiff ℝ 2 ((n : ℝ) • (fun y => height i y * height i y)) := b.const_smul (n : ℝ)
  have hq : HarmonicAt (quad i) x := by
    refine ⟨(a.sub c).contDiffAt, Eventually.of_forall fun y => ?_⟩
    unfold quad
    rw [a.contDiffAt.laplacian_sub c.contDiffAt, laplacian_smul _ b.contDiffAt,
      normLap, sqLap]
    change 2 * (n : ℝ) - n * 2 = 0
    ring
  have hp : HarmonicAt (⇑(height i)) x :=
    ⟨(height i).contDiff.contDiffAt, Eventually.of_forall (linearLap _)⟩
  exact hq.const_smul.add hp.const_smul

private lemma barrierValue (i : Fin n) (t : ℝ) (x : Space n) :
    barrier i t x = t^2 * (‖x‖^2 - n * (x i * x i)) + n * t * x i := rfl

private lemma sphereBound (i : Fin n) (R : ℝ) (hp : 0 < R)
    (a : Space n) (ha : 0 < a i) (he : ‖a‖ = R) : 1 ≤ barrier i R⁻¹ a := by
  have hl : a i ≤ R := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs, he] using PiLp.norm_apply_le a i)
  rw [barrierValue, he]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le) (sub_nonneg.mpr hl)]

private lemma decay (i : Fin n) (x : Space n) :
    Tendsto (fun R : ℝ => barrier i R⁻¹ x) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => barrier i t x) (𝓝 0) (𝓝 (barrier i 0 x)) := by
    simp only [barrierValue]
    exact Continuous.tendsto (by fun_prop) _
  simpa [Function.comp_def, barrierValue] using h.comp tendsto_inv_atTop_zero

private lemma upperBound (hn : 1 ≤ n) (i : Fin n) (u : Space n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hu : HarmonicOnNhd u {x | 0 < x i})
    (hc : ∀ a : Space n, 0 ≤ a i → ContinuousAt u a)
    (hz : ∀ a : Space n, a i = 0 → u a = 0)
    (hb : ∀ a : Space n, 0 < a i → u a ≤ M) (x : Space n) (hx : 0 < x i) :
    u x ≤ 0 := by
  have ht : Tendsto (fun R : ℝ => M * barrier i R⁻¹ x) atTop (𝓝 0) := by
    simpa using (decay i x).const_mul M
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop ‖x‖] with R hR
  have hp := (norm_nonneg x).trans_lt hR
  have ho : IsOpen {y : Space n | 0 < y i} :=
    isOpen_lt continuous_const (height i).continuous
  let D : Domain n := ⟨{y : Space n | 0 < y i} ∩ ball 0 R, ho.inter isOpen_ball⟩
  have hsub : (D : Set (Space n)) ⊆ ball 0 R := inter_subset_right
  have hcl : closure (D : Set (Space n)) ⊆ {y : Space n | 0 ≤ y i} :=
    closure_minimal (fun y hy => (show 0 < y i from hy.1).le)
      (isClosed_le continuous_const (height i).continuous)
  have hxb : x ∈ D := ⟨hx, mem_ball_zero_iff.mpr hR⟩
  let v := u - M • barrier i R⁻¹
  have hv : HarmonicOnNhd v D :=
    fun y hy => (hu y hy.1).sub (harmonicBarrier i R⁻¹ y).const_smul
  have cv : ContinuousOn v (closure (D : Set _)) := by
    intro y hy
    exact ((hc y (hcl hy)).sub ((harmonicBarrier i R⁻¹ y).1.continuousAt.const_smul M)).continuousWithinAt
  obtain ⟨a, ha, hm⟩ := HarmonicMaximum.boundaryMaximum hn D v
    (isBounded_ball.subset hsub) ⟨x,hxb⟩ ((P201.MeanValues.harmonic_bridge D v).mpr hv) cv
  rw [D.isOpen.frontier_eq] at ha
  change u x ≤ M * barrier i R⁻¹ x
  apply sub_nonpos.mp
  change v x ≤ 0
  refine (hm x (subset_closure hxb)).trans (sub_nonpos.mpr ?_)
  change u a ≤ M * barrier i R⁻¹ a
  rcases (show 0 ≤ a i from hcl ha.1).eq_or_lt with hz' | ha'
  · rw [hz a hz'.symm, barrierValue, ← hz']
    simp only [zero_mul, mul_zero, sub_zero, add_zero]
    positivity
  · have hnorm : ‖a‖ = R := by
      apply le_antisymm
      · exact mem_closedBall_zero_iff.mp
          (closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall ha.1)
      · exact le_of_not_gt fun h => ha.2 ⟨ha', mem_ball_zero_iff.mpr h⟩
    exact (hb a ha').trans (le_mul_of_one_le_right hM (sphereBound i R hp a ha' hnorm))

theorem uniqueness : Spec.uniqueness := by
  intro n hn i w H hd hl hbound htrace x hx
  obtain ⟨M,hb⟩ := hbound
  have hM := (abs_nonneg _).trans (hb x hx)
  have ho : IsOpen H := isOpen_lt continuous_const (height i).continuous
  let U : Domain n := ⟨H,ho⟩
  have hw : HarmonicOnNhd w H :=
    (P201.MeanValues.harmonic_bridge U w).mp ⟨hd,hl⟩
  let u := H.indicator w
  have he : ∀ y ∈ H, u y = w y := fun y hy => indicator_of_mem hy w
  have hz : ∀ a : Space n, a i = 0 → u a = 0 := by
    intro a ha
    exact indicator_of_notMem (show a ∉ H from not_lt.mpr ha.le) w
  have hu : HarmonicOnNhd u H := by
    intro y hy
    exact (harmonicAt_congr_nhds (show u =ᶠ[𝓝 y] w from
      (show ∀ᶠ z in 𝓝 y, z ∈ H from ho.mem_nhds hy).mono fun z hz' => he z hz')).mpr (hw y hy)
  have hc : ∀ a : Space n, 0 ≤ a i → ContinuousAt u a := by
    intro a ha
    rcases ha.eq_or_lt with h | h
    · rw [ContinuousAt, hz a h.symm, ← nhdsWithin_univ a,
        ← union_compl_self H, nhdsWithin_union, tendsto_sup]
      constructor
      · exact (htrace a h.symm).congr' (eventually_mem_nhdsWithin.mono fun y hy => (he y hy).symm)
      · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy =>
          (indicator_of_notMem (show y ∉ H from hy) w).symm)
    · exact (hu a h).1.continuousAt
  rw [← he x hx]
  apply le_antisymm
  · exact upperBound (by omega) i u M hM hu hc hz (fun a ha =>
      (he a ha).le.trans ((le_abs_self _).trans (hb a ha))) x hx
  · exact neg_nonpos.mp (upperBound (by omega) i (-u) M hM hu.neg
      (fun a ha => (hc a ha).neg) (fun a ha => by simp [hz a ha])
      (fun a ha => by rw [Pi.neg_apply, he a ha]; exact (neg_le_abs _).trans (hb a ha)) x hx)

end FourVolumes.EQ01.HalfUnique
