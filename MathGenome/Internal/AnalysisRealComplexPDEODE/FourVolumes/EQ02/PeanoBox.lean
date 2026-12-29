import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import MathGenome.ODEDynamics.Topics.D13Unified.Ch03

open Set Metric
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E → E} {s : ℝ} {ξ : E} {a b M h : ℝ}

private theorem enlarge {U V : Set (ℝ × E)} {I : Set ℝ} {x : ℝ → E}
    (sub : U ⊆ V) (hx : ClassicalSolution U f I x) : ClassicalSolution V f I x :=
  ⟨hx.1, fun t ht => sub (hx.2.1 t ht), hx.2.2⟩

private theorem interval {l r : ℝ} (hlt : l < r) : SolutionInterval (Icc l r) :=
  ⟨ordConnected_Icc, l, left_mem_Icc.mpr hlt.le, r, right_mem_Icc.mpr hlt.le, hlt.ne⟩

theorem peano_right (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hle : h ≤ a) (hm : M*h ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc s (s+a) ×ˢ closedBall ξ b))
    (bound : ∀ p ∈ (Icc s (s+a) ×ˢ closedBall ξ b), ‖f p.1 p.2‖ ≤ M) :
    ∃ x, ClassicalIVP (Icc s (s+a) ×ˢ closedBall ξ b) f (Icc s (s+h)) x s ξ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (bound (s, ξ)
    ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, mem_closedBall_self hb.le⟩)
  obtain ⟨x, hc, hs, hball, hd⟩ := D13Unified.Ch03.peano_right
    (Function.uncurry f) s a b M h ξ hf bound hM hh hle hm
  have hg : GraphIn (Icc s (s+a) ×ˢ closedBall ξ b) (Icc s (s+h)) x := by
    intro t ht
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hball t ht⟩
  exact ⟨x, ⟨interval (by linarith), hg, hc, hf.comp (continuousOn_id.prodMk hc) hg, hd⟩,
    ⟨by linarith, by linarith⟩, hs⟩

theorem peano_left (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hle : h ≤ a) (hm : M*h ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc (s-a) s ×ˢ closedBall ξ b))
    (bound : ∀ p ∈ (Icc (s-a) s ×ˢ closedBall ξ b), ‖f p.1 p.2‖ ≤ M) :
    ∃ x, ClassicalIVP (Icc (s-a) s ×ˢ closedBall ξ b) f (Icc (s-h) s) x s ξ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (bound (s, ξ)
    ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, mem_closedBall_self hb.le⟩)
  obtain ⟨x, hc, hs, hball, hd⟩ := D13Unified.Ch03.peano_left
    (Function.uncurry f) s a b M h ξ hf bound hM hh hle hm
  have hg : GraphIn (Icc (s-a) s ×ˢ closedBall ξ b) (Icc (s-h) s) x := by
    intro t ht
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hball t ht⟩
  exact ⟨x, ⟨interval (by linarith), hg, hc, hf.comp (continuousOn_id.prodMk hc) hg, hd⟩,
    ⟨by linarith, by linarith⟩, hs⟩

theorem peano_box (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hle : h ≤ a) (hm : M*h ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc (s-a) (s+a) ×ˢ closedBall ξ b))
    (bound : ∀ p ∈ (Icc (s-a) (s+a) ×ˢ closedBall ξ b), ‖f p.1 p.2‖ ≤ M) :
    ∃ x, ClassicalIVP (Icc (s-a) (s+a) ×ˢ closedBall ξ b) f (Icc (s-h) (s+h)) x s ξ := by
  let Q := Icc (s-a) (s+a) ×ˢ closedBall ξ b
  have L : Icc (s-a) s ×ˢ closedBall ξ b ⊆ Q :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans (by linarith)⟩, hp.2⟩
  have R : Icc s (s+a) ×ˢ closedBall ξ b ⊆ Q :=
    fun _ hp => ⟨⟨le_trans (by linarith) hp.1.1, hp.1.2⟩, hp.2⟩
  obtain ⟨x, hx, sx, ex⟩ := peano_left ha hb hh hle hm (hf.mono L) (fun p hp => bound p (L hp))
  obtain ⟨y, hy, sy, ey⟩ := peano_right ha hb hh hle hm (hf.mono R) (fun p hp => bound p (R hp))
  have eq : EqOn x y (Icc (s-h) s ∩ Icc s (s+h)) := by
    intro t ht
    rw [le_antisymm ht.1.2 ht.2.1, ex, ey]
  obtain ⟨z, hz, ez, _⟩ := (enlarge L hx).glue (enlarge R hy) ⟨s, sx, sy⟩ eq
  rw [Icc_union_Icc_eq_Icc sx.1 sy.2] at hz
  exact ⟨z, hz, ⟨sx.1, sy.2⟩, (ez sx).trans ex⟩

theorem peano_local {U : Set (ℝ × E)} (hs : (s, ξ) ∈ interior U)
    (hf : ContinuousOn (Function.uncurry f) U) :
    ∃ h : ℝ, 0 < h ∧ ∃ x, ClassicalIVP U f (Icc (s-h) (s+h)) x s ξ := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  have box : Icc (s-r) (s+r) ×ˢ closedBall ξ r ⊆ U := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    apply sub
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨?_, hy⟩
    rw [Real.dist_eq, abs_le]
    change s-r ≤ t ∧ t ≤ s+r at ht
    dsimp
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall ξ r)).exists_bound_of_continuousOn
    (hf.mono box)
  let K := max C 1
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let d := min r (r / K)
  have hd : 0 < d := lt_min hr (div_pos hr hk)
  have hkd : K*d ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (min_le_right _ _)
  obtain ⟨x, hx, base⟩ := peano_box hr hr hd (min_le_left _ _) hkd (hf.mono box)
    (fun p hp => (hC p hp).trans (le_max_left _ _))
  exact ⟨d, hd, x, enlarge box hx, base⟩

end FourVolumes.EQ02
