import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_WEAK_METRIC
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Weak
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.HahnBanach
open Filter Topology TopologicalSpace
noncomputable section
universe u
namespace FourVolumeAnalysis.AN17

theorem denseDualBallSeq (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeparableSpace (X →L[ℝ] ℝ)] : ∃ e : ℕ → DualBall X, DenseRange e := by
  let : Nonempty (DualBall X) := ⟨⟨0, by simp⟩⟩
  exact ⟨_, denseRange_denseSeq _⟩

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (e : ℕ → DualBall X)

private def wt (n : ℕ) := (1 / 2 : ℝ) ^ (n+1)
private def squash (a : ℝ) := a / (1+a)
private def term (x y : X) (n : ℕ) := wt n * squash |(e n).val (x-y)|

private lemma wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity
private lemma wt_sum : Summable wt :=
  (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma sq_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : squash a ≤ squash b := by
  have hb := ha.trans h
  rw [squash, squash, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squash (a+b) ≤ squash a + squash b := by
  unfold squash
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by positivity) (by linarith))
    (div_le_div_of_nonneg_left hb (by positivity) (by linarith))

private lemma term_nn (x y : X) (n : ℕ) : 0 ≤ term e x y n := by
  unfold term wt squash
  positivity

private lemma term_le (x y : X) (n : ℕ) : term e x y n ≤ wt n := by
  apply mul_le_of_le_one_right (wt_pos n).le
  unfold squash
  exact (div_le_one (by positivity)).2 (by linarith)

private lemma term_sum (x y : X) : Summable (term e x y) :=
  wt_sum.of_nonneg_of_le (term_nn e x y) (term_le e x y)

private lemma coord_small (x y : X) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (h : weakDist e x y < wt n * squash r) : dist ((e n).val x) ((e n).val y) < r := by
  rw [Real.dist_eq, ← map_sub]
  by_contra! hn
  exact h.not_ge ((mul_le_mul_of_nonneg_left (sq_mono hr.le hn) (wt_pos n).le).trans
    ((term_sum e x y).le_tsum n fun j _ => term_nn e x y j))

private lemma separate (he : DenseRange e) (x y : X)
    (h : ∀ n, (e n).val x = (e n).val y) : x = y := by
  obtain ⟨g, hg, hval⟩ := exists_dual_vector'' ℝ (x-y)
  let b : DualBall X := ⟨g, by simpa using hg⟩
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp he b 1 zero_lt_one
  change dist g (e n).val < 1 at hn
  rw [dist_eq_norm] at hn
  have H := (g - (e n).val).le_opNorm (x-y)
  rw [sub_apply, hval, map_sub, h n, sub_self, sub_zero] at H
  have H' : ‖x-y‖ ≤ ‖g - (e n).val‖ * ‖x-y‖ := by simpa using H
  by_contra hxy
  exact (mul_lt_mul_of_pos_right hn (norm_sub_pos_iff.mpr hxy)).not_ge (by simpa using H')

theorem weakDist_metric (he : DenseRange e) :
    ∃ m : MetricSpace X, ∀ x y : X, @dist X m.toDist x y = weakDist e x y := by
  refine ⟨{ dist := weakDist e
            dist_self := ?_
            dist_comm := ?_
            dist_triangle := ?_
            eq_of_dist_eq_zero := ?_ }, fun _ _ => rfl⟩
  · intro x
    simp [weakDist]
  · intro x y
    unfold weakDist
    simp only [map_sub, abs_sub_comm ((e _).val x)]
  · intro x y z
    change (∑' n, term e x z n) ≤ (∑' n, term e x y n) + ∑' n, term e y z n
    rw [← (term_sum e x y).tsum_add (term_sum e y z)]
    refine (term_sum e x z).tsum_le_tsum (fun n => ?_) ((term_sum e x y).add (term_sum e y z))
    unfold term
    rw [← mul_add, map_sub, map_sub, map_sub]
    exact mul_le_mul_of_nonneg_left ((sq_mono (abs_nonneg _) (abs_sub_le _ _ _)).trans
      (sq_sub (abs_nonneg _) (abs_nonneg _))) (wt_pos n).le
  · intro x y h
    apply separate e he x y
    intro n
    apply dist_le_zero.mp
    apply le_of_forall_pos_lt_add
    intro r hr
    rw [zero_add]
    exact coord_small e x y n hr (by rw [h]; unfold wt squash; positivity)

private lemma inducing_of_filters {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (h : ∀ (x : A) (l : Filter A), Tendsto id l (𝓝 x) ↔
      Tendsto f l (𝓝 (f x))) : IsInducing f := by
  apply isInducing_iff_nhds.mpr
  intro x
  exact le_antisymm ((h x _).mp tendsto_id).le_comap
    (tendsto_id'.mp ((h x _).mpr tendsto_comap))

private lemma metric_inducing {A : Type*} [MetricSpace A] (a : A → X)
    (hd : ∀ x y, dist x y = weakDist e (a x) (a y)) :
    IsInducing (fun x n => (e n).val (a x)) := by
  apply inducing_of_filters
  intro x l
  rw [tendsto_pi_nhds]
  constructor
  · intro h n
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [Metric.tendsto_nhds.mp h (wt n * squash r)
      (by unfold wt squash; positivity)] with y hy
    exact coord_small e (a y) (a x) n hr (by rw [← hd]; exact hy)
  · intro h
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [id_eq, hd]
    have ht : ∀ n, Tendsto (fun y => term e (a y) (a x) n) l (𝓝 (0 : ℝ)) := by
      intro n
      have hn := tendsto_iff_dist_tendsto_zero.mp (h n)
      simp only [Real.dist_eq, ← map_sub] at hn
      have hc : ContinuousAt (fun t : ℝ => wt n * (t / (1+t))) 0 := by
        fun_prop (disch := norm_num)
      simpa [Function.comp_def, term, squash] using hc.tendsto.comp hn
    have hs := tendsto_tsum_of_dominated_convergence (f := fun y => term e (a y) (a x))
      (g := fun _ => 0) wt_sum ht (Eventually.of_forall fun y n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (term_nn _ _ _ _)]
        exact term_le e _ _ _)
    rw [tsum_zero] at hs
    exact hs

private lemma eval_limit (he : DenseRange e) (K : Set X) (hb : Bornology.IsBounded K)
    (x : K) (l : Filter K)
    (h : ∀ n, Tendsto (fun y : K => (e n).val y.val) l (𝓝 ((e n).val x.val)))
    (f : X →L[ℝ] ℝ) : Tendsto (fun y : K => f y.val) l (𝓝 (f x.val)) := by
  obtain ⟨C,hC,hb'⟩ := (Metric.isBounded_iff_exists_ge 1).mp hb
  have hpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have unit : ∀ g : DualBall X, Tendsto (fun y : K => g.val y.val) l (𝓝 (g.val x.val)) := by
    intro g
    apply Metric.tendsto_nhds.mpr
    intro r hr
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp he g (r / 2 / C) (by positivity)
    change dist g.val (e n).val < _ at hn
    rw [dist_eq_norm, lt_div_iff₀ hpos] at hn
    filter_upwards [Metric.tendsto_nhds.mp (h n) (r/2) (by positivity)] with y hy
    have hbxy := hb' y.property x.property
    rw [dist_eq_norm] at hbxy
    have heval := ((g.val - (e n).val).le_opNorm (y.val-x.val)).trans_lt
      ((mul_le_mul_of_nonneg_left hbxy (norm_nonneg _)).trans_lt hn)
    rw [sub_apply] at heval
    rw [dist_eq_norm, ← map_sub] at hy ⊢
    exact (norm_le_norm_sub_add _ ((e n).val (y.val-x.val))).trans_lt
      (by linarith)
  by_cases hf : f = 0
  · simp [hf, tendsto_const_nhds]
  have hnorm : ‖(‖f‖)⁻¹ • f‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hf
  have ht := (unit ⟨(‖f‖)⁻¹ • f, by simpa using hnorm.le⟩).const_mul ‖f‖
  simpa [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hf)] using ht

private lemma weak_embedding (he : DenseRange e) (K : Set X) (hb : Bornology.IsBounded K) :
    @IsEmbedding K (ℕ → ℝ) (weakOn K) inferInstance (fun x n => (e n).val x.val) := by
  let : TopologicalSpace K := weakOn K
  refine ⟨inducing_of_filters _ ?_, ?_⟩
  · intro x l
    have hi : IsInducing (fun y : K => toWeakSpace ℝ X y.val) := IsInducing.induced _
    rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
    exact (weakTendsto_iff (fun y : K => y.val) x.val).trans
      ⟨fun h n => h (e n).val, fun h => eval_limit e he K hb x l h⟩
  · intro x y h
    exact Subtype.ext (separate e he x.val y.val (fun n => congrFun h n))

private lemma restricted_inducing (K : Set X) (m : MetricSpace K)
    (hd : ∀ x y : K, @dist K m.toDist x y = weakDist e x.val y.val) :
    @IsInducing K (ℕ → ℝ) m.toUniformSpace.toTopologicalSpace inferInstance
      (fun x n => (e n).val x.val) := by
  let : MetricSpace K := m
  exact metric_inducing e (fun x : K => x.val) hd

theorem weakDist_bounded (he : DenseRange e) (K : Set X) (hb : Bornology.IsBounded K) :
    (∃ m : MetricSpace K, m.toUniformSpace.toTopologicalSpace = weakOn K ∧
      ∀ x y : K, @dist K m.toDist x y = weakDist e x.val y.val) ∧
    @IsEmbedding K (ℕ → ℝ) (weakOn K) inferInstance (fun x n => (e n).val x.val) ∧
    @SecondCountableTopology K (weakOn K) ∧ @SeparableSpace K (weakOn K) := by
  have hw := weak_embedding e he K hb
  have hc := @IsEmbedding.secondCountableTopology K (ℕ → ℝ) (weakOn K) _ _ _ hw
  refine ⟨?_, hw, hc, @SecondCountableTopology.to_separableSpace K (weakOn K) hc⟩
  obtain ⟨m, hm⟩ := weakDist_metric e he
  let d := MetricSpace.induced (fun x : K => x.val) Subtype.val_injective m
  have hd : ∀ x y : K, @dist K d.toDist x y = weakDist e x.val y.val :=
    fun x y => hm x.val y.val
  exact ⟨d, (@IsInducing.eq_induced K (ℕ → ℝ) d.toUniformSpace.toTopologicalSpace _ _ (restricted_inducing e K d hd)).trans
    (@IsInducing.eq_induced K (ℕ → ℝ) (weakOn K) _ _ (@IsEmbedding.toIsInducing K (ℕ → ℝ) (weakOn K) _ _ hw)).symm, hd⟩

end FourVolumeAnalysis.AN17
