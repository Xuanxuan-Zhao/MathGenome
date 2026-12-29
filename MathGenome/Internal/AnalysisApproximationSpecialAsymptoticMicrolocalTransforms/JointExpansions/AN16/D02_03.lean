import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ExteriorMeans
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SphereMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RapidMollification
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ConvexSeparation
import Batteries.Tactic.OpenPrivate

open MeasureTheory JointExpansions.AN19 Filter Metric Set
open scoped Topology
namespace JointExpansions.AN16
open RapidMollification
open private weight translate from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RapidMollification
variable {n : ℕ} {f : E n → ℂ}

private lemma schwartzExterior (hn : 2 ≤ n) (g : SchwartzMap (E n) ℂ)
    {A : ℝ} (ha : 0 ≤ A) (hz : ∀ w s, A < |s| → R g w s = 0)
    (x : E n) (hx : A < ‖x‖) : g x = 0 := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hfin, _, hp⟩ := PolarVolume.sphere n
  refine (sphereMoments g ha ?_ 0 ‖x‖ (by simpa using hx)).2 x (by simp)
  intro z r hr
  have hm := ExteriorMeans.vanish hn g A ha hz z r hr
  rw [RotationMeasure.normalized, integral_smul_measure, ENNReal.toReal_inv] at hm
  have hpos := ENNReal.toReal_pos hp.ne' (measure_ne_top (surfaceMeasure n) univ)
  exact (smul_eq_zero.mp hm).resolve_left (inv_ne_zero hpos.ne')

private lemma rapidExterior (hn : 2 ≤ n) (hf : Rapid f)
    {A : ℝ} (ha : 0 ≤ A) (hz : ∀ w s, A < |s| → R f w s = 0)
    (x : E n) (hx : A < ‖x‖) : f x = 0 := by
  have hk : ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ, Kernel ε φ :=
    fun _ h => kernels n h
  choose! φ hφ using hk
  have ht := (tendstoLocallyUniformlyOn_univ.mpr (convergence hf hφ)).tendsto_at
    (mem_univ x)
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hx))] with ε hε hsmall
  change 0 < ε at hε
  change ε < ‖x‖ - A at hsmall
  obtain ⟨g, hg⟩ := schwartz hf (hφ ε hε)
  change mollify (φ ε) f x = 0
  rw [← hg]
  refine schwartzExterior hn g (add_nonneg ha hε.le) ?_ x (by linarith)
  intro w s hs
  rw [hg, (commute hf (hφ ε hε) w s).2]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases hy : φ ε y = 0
  · simp [hy]
  have hball := (hφ ε hε).2.2.1 (subset_tsupport _ (show y ∈ Function.support (φ ε) from hy))
  have hy' : ‖y‖ < ε := by simpa using hball
  have hb : |dot y w.val| ≤ ‖y‖ := by
    simpa [dot] using abs_real_inner_le_norm y w.val
  have h := abs_add_le (s - dot y w.val) (dot y w.val)
  rw [sub_add_cancel] at h
  have hshift : A < |s - dot y w.val| := by linarith
  exact (congrArg (fun a : ℂ => φ ε y • a) (hz w _ hshift)).trans (smul_zero _)

theorem exteriorSupport : JointExpansions.AN16.Expected.exteriorSupport := by
  intro n hn f hf A hz
  let : NeZero n := ⟨by omega⟩
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro x hx
  change ‖x‖ ≤ A
  by_cases ha : 0 ≤ A
  · exact le_of_not_gt fun h => hx (rapidExterior hn hf ha hz x h)
  have h0 : ∀ y : E n, y ≠ 0 → f y = 0 :=
    fun y hy => rapidExterior hn hf le_rfl
      (fun w s hs => hz w s ((lt_of_not_ge ha).trans hs)) y (norm_pos_iff.mpr hy)
  exfalso
  apply hx
  by_cases he : x = 0
  · subst x
    have ht : Tendsto f (𝓝[≠] (0 : E n)) (𝓝 (f 0)) :=
      hf.1.continuousAt.continuousWithinAt
    refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h0 y hy
  exact h0 x he

theorem convexSupport : JointExpansions.AN16.Expected.convexSupport := by
  intro n hn f hf K hK hz
  apply closure_minimal _ hK.2.1.isClosed
  intro x hx
  rw [ConvexSeparation.closedBallIntersection hK]
  apply mem_sInter.mpr
  rintro B ⟨c, r, rfl, hB⟩
  let g : E n → ℂ := fun y => f (y - -c)
  have hg : Rapid g := by
    refine ⟨hf.1.comp (continuous_id.sub continuous_const), ?_⟩
    intro k
    obtain ⟨C, hC⟩ := hf.2 k
    exact ⟨_, fun y => weight hC y (-c)⟩
  have he : ∀ w s, r < |s| → R g w s = 0 := by
    intro w s hs
    change (∫ z : perp w, f (s • w.val + z.val - -c)) = 0
    rw [translate]
    apply hz
    apply Set.disjoint_left.mpr
    intro p hp hpK
    change dot p w.val = s - dot (-c) w.val at hp
    have hpc : ‖p - c‖ ≤ r := by simpa [dist_eq_norm] using hB hpK
    have heq : dot (p - c) w.val = s := by
      unfold dot at *
      rw [inner_neg_left] at hp
      rw [inner_sub_left, hp]
      ring
    have hb : |dot (p - c) w.val| ≤ ‖p - c‖ := by
      simpa [dot] using abs_real_inner_le_norm (p - c) w.val
    rw [heq] at hb
    exact hs.not_ge (hb.trans hpc)
  have hmem : x - c ∈ Function.support g := by
    simpa [Function.mem_support, g] using (show f x ≠ 0 from hx)
  have h := exteriorSupport hn hg r he (subset_tsupport _ hmem)
  rw [mem_closedBall, dist_eq_norm]
  exact h

end JointExpansions.AN16
