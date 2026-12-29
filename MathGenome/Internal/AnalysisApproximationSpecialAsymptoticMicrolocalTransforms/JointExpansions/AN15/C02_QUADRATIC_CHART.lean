import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_QUADRATIC_CHART
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.HessianCongruence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.UniformInverse

open Metric Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN15
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem actionBounds [ProperSpace E] {B : ι → E → Op E} {r : ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (B i) (ball 0 r))
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ i z, z ∈ ball (0 : E) r →
      ‖iteratedFDeriv ℝ n (B i) z‖ ≤ C)
    (n : ℕ) : ∃ C : ℝ, ∀ i z, z ∈ ball (0 : E) r →
      ‖iteratedFDeriv ℝ n (fun x => B i x x) z‖ ≤ C := by
  have hi : ∀ k : ℕ, ∃ D : ℝ, ∀ z ∈ closedBall (0 : E) r,
      ‖iteratedFDeriv ℝ k (id : E → E) z‖ ≤ D :=
    fun k => (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
      ((contDiff_id : ContDiff ℝ ∞ (id : E → E)).continuous_iteratedFDeriv (by simp)).continuousOn
  choose C hC using hb
  choose D hD using hi
  refine ⟨∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * C k * D (n-k), fun i z hz => ?_⟩
  have h := norm_iteratedFDerivWithin_clm_apply (hs i) contDiffOn_id
    isOpen_ball.uniqueDiffOn hz (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hz] at h
  refine h.trans (Finset.sum_le_sum fun k _ => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC k i z hz) (by positivity))
    (hD (n-k) z (ball_subset_closedBall hz)) (norm_nonneg _)
    (mul_nonneg (by positivity) ((norm_nonneg _).trans (hC k i z hz)))

private theorem actionCenter {B : E → Op E} (hs : ContDiffAt ℝ ∞ B 0) (h : B 0 = 1) :
    fderiv ℝ (fun x => B x x) 0 = ContinuousLinearMap.id ℝ E := by
  refine ((hs.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) 0)).fderiv.trans ?_
  simp [h]
  rfl

private theorem derivativeRadius {Y : ι → E → E} {r : ℝ} (hr : 0 < r)
    (h0 : ∀ i, fderiv ℝ (Y i) 0 = ContinuousLinearMap.id ℝ E)
    (hs : ∀ i, ContDiffOn ℝ ∞ (Y i) (ball 0 r))
    (hb : ∃ C : ℝ, ∀ i z, z ∈ ball (0 : E) r → ‖iteratedFDeriv ℝ 2 (Y i) z‖ ≤ C) :
    ∃ b > 0, b < r ∧ ∀ i z, z ∈ closedBall (0 : E) b →
      ‖fderiv ℝ (Y i) z - ContinuousLinearMap.id ℝ E‖ ≤ 1/2 := by
  have hd : ∀ i, ContDiffOn ℝ ∞ (fderiv ℝ (Y i)) (ball 0 r) := by
    intro i z hz
    exact (((hs i).contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt
  obtain ⟨C,hC⟩ := hb
  obtain ⟨s,hp,hle,hm⟩ := uniformRadius (A := fun i => fderiv ℝ (Y i)) hr
    (show (0 : ℝ) < 1/2 by norm_num) h0 hd ⟨C,fun i z hz => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hC i z hz⟩
  refine ⟨s/2,half_pos hp,(half_lt_self hp).trans_le hle,fun i z hz => ?_⟩
  simpa only [dist_eq_norm] using
    (mem_ball.mp (hm i (closedBall_subset_ball (half_lt_self hp) hz))).le

theorem quadraticFamily : ExpectedQuadraticFamily := by
  intro d I E φ c a ha f hf hb hi
  obtain ⟨R,_,_,_,_,family,_⟩ := hessianCongruence E
  obtain ⟨r,hr,hra,hw,hB⟩ := family I f a ha hf hb hi
  let B := fun i => factor R (f i)
  let Y := fun i (z : E) => B i z z
  have hs : ∀ i, ContDiffOn ℝ ∞ (B i) (ball 0 r) := fun i => (hw i).2.2.1
  have hY : ∀ i, ContDiffOn ℝ ∞ (Y i) (ball 0 r) :=
    fun i => (hs i).clm_apply contDiffOn_id
  have h0 : ∀ i, fderiv ℝ (Y i) 0 = ContinuousLinearMap.id ℝ E :=
    fun i => actionCenter ((hs i).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
      (hw i).2.1
  have hbounds := actionBounds hs hB
  obtain ⟨b,hp,hl,hd⟩ := derivativeRadius (Y := Y) hr h0 hY (hbounds 2)
  have sub : closedBall (0 : E) b ⊆ ball 0 r := closedBall_subset_ball hl
  have smooth : ∀ i z, z ∈ closedBall (0 : E) b → ContDiffAt ℝ ∞ (Y i) z :=
    fun i _ hz => (hY i).contDiffAt (isOpen_ball.mem_nhds (sub hz))
  have zero : ∀ i, Y i 0 = 0 := fun i => map_zero (B i 0)
  obtain ⟨inj,Z,hZ,hboundZ⟩ := uniformInverse hp Y zero smooth hd
  have bound : ∀ n : ℕ, ∃ C : ℝ, ∀ i z, z ∈ closedBall (0 : E) b →
      ‖iteratedFDeriv ℝ n (Y i) z‖ ≤ C := by
    intro n
    obtain ⟨C,hC⟩ := hbounds n
    exact ⟨C,fun i z hz => hC i z (sub hz)⟩
  refine ⟨b,hp,hl.trans_le hra,Y,Z,fun i => ⟨zero i,h0 i,inj i⟩,
    fun i z hz => ⟨smooth i z hz,hd i z hz,?_⟩,hZ,bound,hboundZ (fun n _ => bound n)⟩
  obtain ⟨ht,hcon⟩ := (hw i).2.2.2 z (sub hz)
  unfold Y B
  rw [hcon z z, ← ht, add_sub_cancel]

theorem quadraticChart : ExpectedQuadraticChart := by
  intro d E φ x₀ f hs hc
  obtain ⟨a,ha,hm⟩ := Metric.mem_nhds_iff.mp hs
  have smooth : ∀ z ∈ closedBall (0 : E) (a/2), ContDiffAt ℝ ∞ f z :=
    fun _ hz => hm (closedBall_subset_ball (half_lt_self ha) hz)
  have h : ContDiffOn ℝ ∞ f (ball 0 (a/2)) :=
    fun z hz => (smooth z (ball_subset_closedBall hz)).contDiffWithinAt
  have bound : ∀ n : ℕ, ∃ C : ℝ, ∀ z ∈ closedBall (0 : E) (a/2),
      ‖iteratedFDeriv ℝ n f z‖ ≤ C :=
    fun n => (isCompact_closedBall (0 : E) (a/2)).exists_bound_of_continuousOn
      (fun z hz => ((smooth z hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  obtain ⟨b,hb,_,hchart⟩ := quadraticFamily (d := d) Unit (fun _ => φ) (fun _ => x₀)
    (a/2) (half_pos ha) (fun _ => ⟨h,hc⟩) (fun n _ => by
      obtain ⟨C,hC⟩ := bound n
      exact ⟨C,fun _ z hz => hC z (ball_subset_closedBall hz)⟩)
    ⟨‖(hess f 0).inverse‖,fun _ => le_rfl⟩
  exact ⟨b,hb,hchart⟩

end JointExpansions.AN15
