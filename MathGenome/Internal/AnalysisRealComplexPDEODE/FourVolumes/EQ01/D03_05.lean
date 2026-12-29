import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D03_06
import Mathlib.Topology.ContinuousMap.Compact

open ExpandedFA.Semigroups MeasureTheory Set Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.D03_05
open InhomogeneousEvolution InhomogeneousEvolutionSpec SpaceComparison

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private noncomputable def path (S : C0Semigroup 𝕜 X) (b : ℝ≥0) :
    X →L[𝕜] C(Icc 0 b, X) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => S.operators t.val x,
        (S.continuous_orbit x).comp continuous_subtype_val⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    (intervalBound S b) (by
      intro x
      apply (ContinuousMap.norm_le _ (mul_nonneg (intervalBound_nonneg S b) (norm_nonneg x))).mpr
      intro t
      exact ((S.operators t.val).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (norm_le_intervalBound S b _ t.property.2) (norm_nonneg x)))

private theorem path_limit (T : C0Semigroup 𝕜 X) (U : ℕ → C0Semigroup 𝕜 X)
    {M ω lam : ℝ} (h : CommonBoundAt (Y := fun _ => X) T U M ω lam)
    (hr : ∀ y : X, Tendsto (fun n => R (U n) lam y) atTop (𝓝 (R T lam y)))
    (b : ℝ≥0) (hb : 0 < b) (x : X) :
    Tendsto (fun n => ‖(path (U n) b - path T b) x‖) atTop (𝓝 0) := by
  let P := fun _ : ℕ => ContinuousLinearMap.id 𝕜 X
  have hp : ComparisonMaps (Y := fun _ => X) P P :=
    ⟨⟨‖P 0‖, fun _ => ⟨le_rfl, le_rfl⟩⟩, fun _ => rfl, fun _ => tendsto_const_nhds⟩
  have hs : StrongResolventComparison (Y := fun _ => X) T U P lam := by
    intro y
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hr y)
  have ho := (D03_06.approximation (Y := fun _ => X) T U P P M ω lam h hp).2.1.mp hs x b hb
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ho ε he] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_norm, ContinuousMap.norm_lt_iff _ he]
  intro t
  specialize hn t.val t.property
  simp only [dist_zero_left, Real.norm_eq_abs, abs_norm] at hn
  exact hn

private theorem fixed_error (T S : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X)
    {f : ℝ → X} (hf : IntegrableOn f (Icc 0 (b : ℝ))) {t : ℝ} (ht : t ∈ Icc 0 (b : ℝ)) :
    ‖solution S x f t - solution T x f t‖ ≤
      ‖(path S b - path T b) x‖ + ∫ s in (0 : ℝ)..(b : ℝ), ‖(path S b - path T b) (f s)‖ := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let A := path S b - path T b
  have hi : IntervalIntegrable (fun s => ‖A (f s)‖) volume 0 (b : ℝ) :=
    forcing_intervalIntegrable (A.integrable_comp hf).norm
  have hval (r : ℝ) (hr : r ≤ b) (z : X) :
      ‖S.operators r.toNNReal z - T.operators r.toNNReal z‖ ≤ ‖A z‖ :=
    (A z).norm_coe_le_norm ⟨r.toNNReal, zero_le, by
      simpa using Real.toNNReal_le_toNNReal hr⟩
  unfold solution
  rw [add_sub_add_comm, ← intervalIntegral.integral_sub
    (kernel_intervalIntegrable S b hf ht) (kernel_intervalIntegrable T b hf ht)]
  refine (norm_add_le _ _).trans (add_le_add (hval t ht.2 x) ?_)
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall (fun _ => norm_nonneg _)) hi)
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1
  · exact Eventually.of_forall fun s hs => hval (t-s) ((sub_le_self _ hs.1.le).trans ht.2) _
  · exact hi.mono_set (by
      simpa only [uIcc_of_le ht.1, uIcc_of_le b.coe_nonneg] using Icc_subset_Icc le_rfl ht.2)

theorem stability : Expected.stability := by
  intro 𝕜 X _ _ _ _ T U M ω lam h hr b hb x y f g hy hf hg hg'
  refine ⟨fun n => (D02_02.primitive_equation (U n) b hb (y n) (g n) (hg n)).1.1,
    (D02_02.primitive_equation T b hb x f hf).1.1, ?_⟩
  let K := M * Real.exp (max ω 0 * b)
  have hm : 0 ≤ M := by simpa using (norm_nonneg _).trans (h.2.1 0)
  have bound (S : C0Semigroup 𝕜 X) (hs : ∀ t, ‖S.operators t‖ ≤ M * Real.exp (ω * t)) :
      intervalBound S b ≤ K := by
    apply csSup_le
    · exact ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    rintro _ ⟨r, hr', rfl⟩
    exact (hs r).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul (le_max_left _ _) hr'.2 r.coe_nonneg (le_max_right _ _))) hm)
  have pb (S : C0Semigroup 𝕜 X) (hs : ∀ t, ‖S.operators t‖ ≤ M * Real.exp (ω * t))
      (z : X) : ‖path S b z‖ ≤ K * ‖z‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg ((intervalBound_nonneg S b).trans
      (bound S hs)) (norm_nonneg _))).mpr
    intro t
    exact ((S.operators t.val).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((norm_le_intervalBound S b _ t.property.2).trans (bound S hs)) (norm_nonneg _))
  let A := fun n => path (U n) b - path T b
  have ha (z : X) : Tendsto (fun n => ‖A n z‖) atTop (𝓝 0) := path_limit T U h hr b hb z
  have hi : Tendsto (fun n => ∫ s in (0 : ℝ)..(b : ℝ), ‖A n (f s)‖) atTop (𝓝 0) := by
    have hi' : IntegrableOn f (Ioc 0 (b : ℝ)) := hf.mono_set Ioc_subset_Icc_self
    simp only [intervalIntegral.integral_of_le b.coe_nonneg]
    have hd := tendsto_integral_of_dominated_convergence
      (F := fun n s => ‖A n (f s)‖) (f := fun _ => (0 : ℝ))
      (fun s => (K + K) * ‖f s‖)
      (fun n => ((A n).integrable_comp hi').norm.aestronglyMeasurable)
      (hi'.norm.const_mul (K + K))
      (fun n => Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_norm, add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (pb (U n) (h.2.2 n) _) (pb T h.2.1 _)))
      (Eventually.of_forall fun s => ha (f s))
    simpa using hd
  have hy' := tendsto_iff_norm_sub_tendsto_zero.mp hy
  have hall := ((tendsto_const_nhds (x := K)).mul (hy'.add hg')).add ((ha x).add hi)
  simp only [add_zero, mul_zero] at hall
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [hall.eventually (gt_mem_nhds he)] with n hn t ht
  rw [dist_comm]
  refine (dist_triangle _ (solution (U n) x f t) _).trans_lt ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine lt_of_le_of_lt (add_le_add ?_ (fixed_error T (U n) b x hf ht)) hn
  change ‖solution (U n) (y n) (g n) t - solution (U n) x f t‖ ≤ _
  rw [solution_sub (U n) b _ _ (hg n) hf ht]
  have hd : IntegrableOn (fun s => g n s - f s) (Icc 0 (b : ℝ)) := (hg n).sub hf
  refine (solution_norm_le (U n) b _ hd ht).trans ?_
  apply mul_le_mul_of_nonneg_right (bound (U n) (h.2.2 n))
  exact add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg b.coe_nonneg
    (fun _ _ => norm_nonneg _))

end FourVolumes.EQ01.D03_05
