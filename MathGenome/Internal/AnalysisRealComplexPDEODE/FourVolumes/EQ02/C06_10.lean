import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C06_01
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter Metric
open scoped Topology RealInnerProductSpace
namespace FourVolumes.EQ02.C06

private lemma dini_of_support {u v : ℝ → ℝ} {t d : ℝ}
    (h : ∀ s, u s ≤ v s) (he : u t = v t)
    (hd : HasDerivAt v d t) (hn : d ≤ 0) : diniUpperRight u t ≤ 0 := by
  have ht : Tendsto (fun h : ℝ => (( (v (t+h) - v t) / h : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (d : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa only [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  refine le_trans (limsup_le_limsup ?_) (ht.limsup_eq.le.trans (by exact_mod_cast hn))
  filter_upwards [self_mem_nhdsWithin] with k hk
  apply EReal.coe_le_coe_iff.mpr
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_sub (h _) le_rfl) (le_of_lt hk)

private lemma weightedDist_dini {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t L : ℝ} {v z : EuclideanSpace ℝ (Fin n)}
    (hd : HasDerivAt x v t) (hz : z ∈ K) (he : infDist (x t) K = dist (x t) z)
    (hv : ⟪x t - z, v⟫ ≤ L * ‖x t - z‖ ^ 2) :
    diniUpperRight (fun s => Real.exp (-2 * L * s) * infDist (x s) K ^ 2) t ≤ 0 := by
  have hw := ((hasDerivAt_id' t).const_mul (-2 * L)).exp
  have hg := (hd.sub_const z).norm_sq
  refine dini_of_support (v := fun s => Real.exp (-2 * L * s) * ‖x s - z‖ ^ 2)
    ?_ ?_ (hw.mul hg) ?_
  · intro s
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply pow_le_pow_left₀ infDist_nonneg _ 2
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hz
  · rw [he, dist_eq_norm]
  · linarith only [mul_le_mul_of_nonneg_left hv (Real.exp_pos (-2 * L * t)).le]

theorem exteriorInvariance : Specs.FourVolumes.EQ02.C06.exteriorInvariance := by
  intro n T U f K hne hc hfield hdom hlocal hnormal I x hx s hs hxs b hb hsb
  have sub := hx.1.1.out hs hb
  have time (t : ℝ) (ht : t ∈ I) : t ∈ T := (hfield.2.1.1 (hx.2.1 t ht)).1
  let S := Icc s b ∩ x ⁻¹' K
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hx.2.2.1.mono sub).preimage_isClosed_of_isClosed isClosed_Icc hc) inter_subset_left
  obtain ⟨a, ha⟩ := hS.exists_isGreatest ⟨s, ⟨le_rfl, hsb⟩, hxs⟩
  have haI := sub ha.1.1
  have hxa : x a ∈ K := ha.1.2
  rcases ha.1.1.2.eq_or_lt with e | hab
  · rwa [← e]
  obtain ⟨r, hr, L, hL⟩ := hlocal a (time a haI) (x a) hxa
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hx.2.2.1 a haI)
    (r / 2) (half_pos hr)
  obtain ⟨c, hac, hcmin⟩ := exists_between
    (lt_min hab (lt_min (lt_add_of_pos_right a hr) (lt_add_of_pos_right a hδ)))
  obtain ⟨hcb, hcr, hcd⟩ := (lt_min_iff.mp hcmin).imp_right lt_min_iff.mp
  have sub' : Icc a c ⊆ Icc s b := Icc_subset_Icc ha.1.1.1 hcb.le
  have outside (t : ℝ) (ht : t ∈ Ioc a c) : x t ∉ K :=
    fun h => ht.1.not_ge (ha.2 (show t ∈ S from ⟨sub' ⟨ht.1.le,ht.2⟩,h⟩))
  let u := fun t => Real.exp (-2 * L * t) * infDist (x t) K ^ 2
  have hu : ContinuousOn u (Icc a c) := by
    apply ContinuousOn.mul
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn
    · exact ((continuous_infDist_pt K).comp_continuousOn
        (hx.2.2.1.mono (sub'.trans sub))).pow 2
  have anti : AntitoneOn u (Icc a c) := by
    apply antitone diniUpperRight (Or.inl rfl) _ ∅ _ ordConnected_Icc countable_empty hu
    intro t ht _
    have hi := interior_subset ht
    have htI := sub (sub' hi)
    have htT := time t htI
    have hdt : dist t a < r ∧ dist t a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1)]
      constructor <;> linarith [hi.2]
    have hxt := hclose htI hdt.2
    obtain ⟨z,hz,he⟩ := hc.exists_infDist_eq_dist hne (x t)
    have hzt : dist z (x a) < r := by
      have hle : dist z (x t) ≤ dist (x t) (x a) := by
        rw [dist_comm, ← he]
        exact infDist_le_dist_of_mem hxa
      linarith [dist_triangle z (x t) (x a)]
    have hd := (hx.2.2.2.2 t htI).hasDerivAt
      (mem_of_superset (mem_interior_iff_mem_nhds.mp ht) (sub'.trans sub))
    apply weightedDist_dini hd hz he
    have hball : ExteriorBallAt K z (x t) := by
      refine ⟨hz, ?_, ?_⟩
      · rw [interior_Icc] at ht
        exact fun e => outside t ⟨ht.1,ht.2.le⟩ (e.symm ▸ hz)
      · rw [← he]
        exact disjoint_ball_infDist
    have hdiff := hL t htT hdt.1 (x t) z (by linarith) hzt (hx.2.1 t htI) (hdom ⟨htT,hz⟩)
    rw [inner_sub_right] at hdiff
    linarith only [hdiff, hnormal t htT z (x t) hball]
  have hle := anti (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac.le
  have hp := (hc.notMem_iff_infDist_pos hne).mp (outside c ⟨hac, le_rfl⟩)
  dsimp [u] at hle
  rw [infDist_zero_of_mem hxa, zero_pow (by decide : 2 ≠ 0), mul_zero] at hle
  exact False.elim ((mul_pos (Real.exp_pos _) (pow_pos hp 2)).not_ge hle)

end FourVolumes.EQ02.C06
