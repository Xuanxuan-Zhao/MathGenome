import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Eigen
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Modes
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletScale
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
namespace FourVolumes.EQ01.Eigen
open Spatial.Spec Modes Filter
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

section
variable {𝕜 V W : Type} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  (A : V →L[𝕜] W) (e : ℕ → V)

private theorem extend_zero (s : Set V) (x : W)
    (h : ∀ z ∈ s, inner 𝕜 (A z) x = 0) :
    ∀ z ∈ Submodule.span 𝕜 s, inner 𝕜 (A z) x = 0 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, inner_add_left, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, inner_smul_left, hy, mul_zero]

private theorem shorter {x y : W} (h : inner 𝕜 y (x - y) = 0) : ‖y‖ ≤ ‖x‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (x - y) h
  rw [add_sub_cancel] at he
  nlinarith [sq_nonneg ‖x - y‖, norm_nonneg x]

private theorem convergence (x : W) (p : ℕ → V)
    (hd : (Submodule.span 𝕜 (Set.range fun j => A (e j))).topologicalClosure = ⊤)
    (hp : ∀ m, p m ∈ Submodule.span 𝕜 (e '' Set.Iio m))
    (ho : ∀ m, ∀ z ∈ Submodule.span 𝕜 (e '' Set.Iio m), inner 𝕜 (A z) (x - A (p m)) = 0) :
    Tendsto (fun m => A (p m)) atTop (nhds x) := by
  have hx : x ∈ (Submodule.span 𝕜 (Set.range fun j => A (e j))).topologicalClosure := by
    rw [hd]; trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  have he : ∀ᶠ m in atTop, ∃ z ∈ Submodule.span 𝕜 (e '' Set.Iio m), A z = y := by
    change y ∈ Submodule.span 𝕜 (Set.range fun j => A (e j)) at hy
    clear hxy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      filter_upwards [eventually_gt_atTop j] with m hm
      exact ⟨e j, Submodule.subset_span ⟨j, hm, rfl⟩, rfl⟩
    | zero => exact Eventually.of_forall fun m => ⟨0, Submodule.zero_mem _, map_zero A⟩
    | add a b _ _ ha hb =>
      filter_upwards [ha, hb] with m ha hb
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨v, hv, rfl⟩ := hb
      exact ⟨u + v, Submodule.add_mem _ hu hv, map_add A u v⟩
    | smul c a _ ha =>
      filter_upwards [ha] with m ha
      obtain ⟨u, hu, rfl⟩ := ha
      exact ⟨c • u, Submodule.smul_mem _ c hu, map_smul A c u⟩
  filter_upwards [he] with m hm
  obtain ⟨z, hz, rfl⟩ := hm
  rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hxy
  apply lt_of_le_of_lt _ hxy
  apply shorter (𝕜 := 𝕜)
  rw [sub_sub_sub_cancel_left, inner_eq_zero_symm, ← map_sub]
  exact ho m _ (Submodule.sub_mem _ (hp m) hz)

private theorem energy (v : V) (c : ℕ → 𝕜) (ev : ℕ → ℝ)
    (hpos : ∀ j, 0 < ev j)
    (h : ∀ j, inner 𝕜 (A (e j)) (A v) = (ev j : 𝕜) * c j)
    (ht : Tendsto (fun m => A (∑ j ∈ Finset.range m, c j • e j)) atTop (nhds (A v))) :
    HasSum (fun j => ev j * ‖c j‖ ^ 2) (‖A v‖ ^ 2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (hpos j).le (sq_nonneg _)) _).2
  have hi := ht.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := A v))
  have hr := (RCLike.continuous_re.tendsto _).comp hi
  rw [inner_self_eq_norm_sq] at hr
  apply hr.congr'
  refine Eventually.of_forall fun m => ?_
  simp only [Function.comp_apply, map_sum, map_smul, sum_inner, inner_smul_left, h]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, RCLike.conj_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_pow]

private theorem vanishes [CompleteSpace W] (w : ℕ → W)
    (hd : (Submodule.span 𝕜 (Set.range w)).topologicalClosure = ⊤)
    (x : W) (hx : ∀ j, inner 𝕜 (w j) x = 0) : x = 0 := by
  have hm : x ∈ (Submodule.span 𝕜 (Set.range w))ᗮ := by
    apply extend_zero (ContinuousLinearMap.id 𝕜 W) (Set.range w) x
    rintro _ ⟨j, rfl⟩
    exact hx j
  rw [Submodule.topologicalClosure_eq_top_iff.mp hd] at hm
  exact hm
end

theorem eigenExpansion : Spec.EigenExpansion := by
  intro d 𝕜 inst Ω e ev hb
  obtain ⟨_, hΩ, hon, hd, hpos, he⟩ := hb
  obtain ⟨hc, E, _, hn, hi⟩ := GradientNorm.gradientEquivalence
    (Nat.succ_pos d) 𝕜 Ω (P201.Dirichlet.lipschitz_isBounded Ω hΩ)
  obtain ⟨_, _, _, _, hinj, _⟩ := DirichletEmbedding.embedding 𝕜 Ω
  let i := P201.hZeroUnderlying (𝕜 := 𝕜) Ω
  let A := E.toContinuousLinearMap
  have eig (j : ℕ) (v : H10 𝕜 Ω) :
      inner 𝕜 (A (e j)) (A v) = (ev j : 𝕜) * inner 𝕜 (i (e j)) (i v) :=
    (hi v (e j)).trans (he j v)
  have hdA : (Submodule.span 𝕜 (Set.range fun j => A (e j))).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨v, rfl⟩ := E.surjective y
    have hv : i v = 0 := by
      apply vanishes (𝕜 := 𝕜) _ hd
      intro j
      have hz := hy (A (e j)) (Submodule.subset_span (Set.mem_range_self j))
      exact (mul_eq_zero.mp ((eig j v).symm.trans hz)).resolve_left
        (RCLike.ofReal_ne_zero.mpr (hpos j).ne')
    have hv0 : v = 0 := hinj (hv.trans (map_zero i).symm)
    rw [hv0, map_zero]
  have hp (m : ℕ) (x : Lp 𝕜 Ω 2) : projectToV e m x ∈ modeSpan e m := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_range.mp hj, rfl⟩)
  have ho (m : ℕ) (x : Lp 𝕜 Ω 2) :
      ∀ z ∈ modeSpan e m, inner 𝕜 (i z) (x - i (projectToV e m x)) = 0 := by
    apply extend_zero i
    rintro _ ⟨j, hj, rfl⟩
    change j < m at hj
    have hδ : ∀ k, inner 𝕜 (i (e j)) (i (e k)) = if j = k then 1 else 0 :=
      orthonormal_iff_ite.mp hon j
    rw [inner_sub_right, sub_eq_zero]
    unfold projectToV Modes.Spec.projectToV
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, hδ, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hj)]
  have hv (m : ℕ) (v : H10 𝕜 Ω) :
      ∀ z ∈ modeSpan e m, inner 𝕜 (A z) (A v - A (projectToV e m (i v))) = 0 := by
    apply extend_zero A
    rintro _ ⟨j, hj, rfl⟩
    rw [← map_sub, eig, map_sub, ho m _ _ (Submodule.subset_span ⟨j, hj, rfl⟩), mul_zero]
  have ht (v : H10 𝕜 Ω) :
      Tendsto (fun m => A (projectToV e m (i v))) atTop (nhds (A v)) :=
    convergence A e (A v) _ hdA (fun m => hp m _) (fun m => hv m v)
  have ht' (v : H10 𝕜 Ω) : Tendsto (fun m => projectToV e m (i v)) atTop (nhds v) := by
    simpa only [Function.comp_def, A, ContinuousLinearEquiv.coe_coe, E.symm_apply_apply]
      using (E.symm.continuous.tendsto (A v)).comp (ht v)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [← hn]
    exact energy A e v (coefficient e (i v)) ev hpos (fun j => eig j v) (ht v)
  · apply top_unique
    intro v _
    apply mem_closure_of_tendsto (ht' v)
    refine Eventually.of_forall fun m => ?_
    exact Submodule.span_mono (Set.image_subset_range e (Set.Iio m)) (hp m _)
  · intro m x
    exact ⟨hp m x, ho m x, shorter (ho m x _ (hp m x))⟩
  · intro m v
    constructor
    · intro z hz
      rw [← hi]
      exact (map_sub A v _ ▸ hv m v z hz : inner 𝕜 (A z) (A (v - projectToV e m (i v))) = 0)
    · rw [← hn, ← hn]
      exact shorter (hv m v _ (hp m _))
  · intro x
    exact convergence i e x _ hd (fun m => hp m x) (fun m => ho m x)
  · intro v
    refine ⟨ht' v, ?_⟩
    simp only [← GradientNorm.gradMap_apply]
    exact ((GradientNorm.Spec.gradMap 𝕜 Ω).continuous.tendsto v).comp (ht' v)

end FourVolumes.EQ01.Eigen
