import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_05
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate

open Set Filter Metric
open scoped Topology
namespace FourVolumes.EQ02
open private compactTube from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_04

theorem primitiveDefectExample : Specs.FourVolumes.EQ02.primitiveDefectExampleType := by
  unfold Specs.FourVolumes.EQ02.primitiveDefectExampleType
  intro y
  have hd (j : ℕ) (hj : 0 < j) (t : ℝ) :
      HasDerivAt (y j) (Real.cos (j * t)) t := by
    have hn : (j : ℝ) ≠ 0 := by positivity
    simpa [y, hn] using (((hasDerivAt_id' t).const_mul (j : ℝ)).sin.div_const (j : ℝ))
  have eq (j : ℕ) (hj : 0 < j) : deriv (y j) = fun t => Real.cos (j * t) :=
    funext fun t => (hd j hj t).deriv
  have hc (j : ℕ) (hj : 0 < j) : Continuous (deriv (y j)) := by
    rw [eq j hj]
    fun_prop
  refine ⟨fun j hj => ⟨hc j hj, by simp [eq j hj]⟩, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε he
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds he)] with j hj hε
  intro t
  simp only [sub_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := y j) (fun r _ => by rw [eq j hj]; exact hd j hj r)
    ((hc j hj).intervalIntegrable _ _)]
  simp only [y, mul_zero, Real.sin_zero, zero_div, sub_zero, Real.dist_eq, zero_sub,
    abs_neg, abs_div, Nat.abs_cast]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) hε

private lemma largerSegment {I J : Set ℝ} {s : ℝ} (ho : IsOpen I) (hs : s ∈ I)
    (hi : OrdConnected I) (hj : J ⊆ I) (hc : IsCompact J) :
    ∃ a b, SolutionInterval (Icc a b) ∧ Icc a b ⊆ I ∧ J ⊆ Icc a b ∧ Icc a b ∈ 𝓝 s := by
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hs)
  obtain ⟨u,lu,us⟩ := exists_between hl
  obtain ⟨v,sv,vr⟩ := exists_between hr
  have uv := us.trans sv
  let A := J ∪ Icc u v
  have ca : IsCompact A := hc.union isCompact_Icc
  have ne : A.Nonempty := ⟨s,Or.inr ⟨us.le,sv.le⟩⟩
  have ai : A ⊆ I := union_subset hj (fun _ h => sub ⟨lu.trans_le h.1,h.2.trans_lt vr⟩)
  obtain ⟨a,ha⟩ := ca.exists_isLeast ne
  obtain ⟨b,hb⟩ := ca.exists_isGreatest ne
  have ab : A ⊆ Icc a b := fun _ h => ⟨ha.2 h,hb.2 h⟩
  exact ⟨a,b,⟨ordConnected_Icc,u,ab (Or.inr (left_mem_Icc.mpr uv.le)),
    v,ab (Or.inr (right_mem_Icc.mpr uv.le)),uv.ne⟩,hi.out (ai ha.1) (ai hb.1),
    subset_union_left.trans ab,mem_of_superset (Icc_mem_nhds us sv) (subset_union_right.trans ab)⟩

theorem pathVelocityConvergence : Specs.FourVolumes.EQ02.pathVelocityConvergenceType := by
  intro E _ _ _ U f g s ξ σ η I x ho hf hg hu hl hσ hη hx base J hJ cJ ε he
  have oi := hx.isOpen ho hf
  obtain ⟨a,b,seg,si,js,ns⟩ := largerSegment oi base.1 hx.1.1.1 hJ cJ
  have sol := hx.1.restrict seg si
  have sm : s ∈ Icc a b := mem_of_mem_nhds ns
  let graph := fun t => (t,x t)
  have cg : IsCompact (graph '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk sol.2.2.1)
  obtain ⟨ρ,hρ,th⟩ := cg.exists_cthickening_subset_open ho
    (image_subset_iff.mpr sol.2.1)
  let K := {p : ℝ × E | p.1 ∈ Icc a b ∧ ‖p.2 - x p.1‖ ≤ ρ}
  have sub : K ⊆ U := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    apply th
    apply closedBall_subset_cthickening (mem_image_of_mem graph ht) ρ
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (by simpa [graph] using hρ.le) (by simpa [graph,dist_eq_norm] using hz)
  have ck : IsCompact K := compactTube sol.2.2.1
  have center : ∀ t ∈ Icc a b, (t,x t) ∈ K :=
    fun t ht => ⟨ht,by simpa using hρ.le⟩
  obtain ⟨L,hL,lip⟩ := C01_05.compactBound
    {z : (ℝ × E) × Unit | z.1 ∈ U} (fun t z _ => f t z)
    (ho.preimage continuous_fst) (hf.comp continuousOn_fst (fun _ h => h))
    hl (K ×ˢ (univ : Set Unit)) (fun _ h => sub h.1) (ck.prod isCompact_univ)
  have lk : ∀ t z w, (t,z) ∈ K → (t,w) ∈ K → ‖f t z - f t w‖ ≤ L * ‖z-w‖ :=
    fun t z w hz hw => lip t z w () ⟨hz,trivial⟩ ⟨hw,trivial⟩
  let err := fun j (p : ℝ × E) => ‖g j p.1 p.2 - f p.1 p.2‖
  let δ := fun j => sSup (err j '' K)
  have bound (j) (p) (hp : p ∈ K) : err j p ≤ δ j := by
    have ce : IsCompact (err j '' K) :=
      ck.image_of_continuousOn ((((hg j).mono sub).sub (hf.mono sub)).norm)
    exact le_csSup ce.bddAbove (mem_image_of_mem _ hp)
  have td : Tendsto δ atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu K sub ck) (r/2) (half_pos hr)]
      with j hj
    have nonneg : 0 ≤ δ j := (norm_nonneg _).trans (bound j _ (center s sm))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg nonneg]
    apply lt_of_le_of_lt _ (half_lt_self hr)
    apply csSup_le ⟨_,mem_image_of_mem (err j) (center s sm)⟩
    rintro _ ⟨p,hp,rfl⟩
    have h := hj p hp
    rw [dist_comm, dist_eq_norm] at h
    exact h.le
  let B := fun j => Real.exp (L * (b-a)) * (‖η j - x (σ j)‖ + (b-a) * δ j)
  have tx : Tendsto (fun j => x (σ j)) atTop (𝓝 ξ) := by
    rw [← base.2]
    exact ((hx.1.2.2.1.continuousAt (oi.mem_nhds base.1)).tendsto.comp hσ)
  have tb : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (((hη.sub tx).norm.add (td.const_mul (b-a))).const_mul
      (Real.exp (L * (b-a))))
  have tv : Tendsto (fun j => δ j + L * B j) atTop (𝓝 0) := by
    simpa using td.add (tb.const_mul L)
  filter_upwards [hσ.eventually ns,tb.eventually (gt_mem_nhds (half_pos hρ)),
    tb.eventually (gt_mem_nhds he),tv.eventually (gt_mem_nhds he)] with j sj small bj vj
  have persist := tubePersistence (η := η j) ho hf (hg j) sol hρ hL sj sub lk small
  refine ⟨persist.1, ?_⟩
  intro D y hy byj
  obtain ⟨cover,est⟩ := persist.2 D y hy byj
  refine ⟨js.trans cover,?_⟩
  intro t ht
  have tm := js ht
  have path : ‖y t - x t‖ ≤ B j := est t tm
  have ky : (t,y t) ∈ K := ⟨tm,path.trans (small.trans (half_lt_self hρ)).le⟩
  refine ⟨path.trans_lt bj,?_⟩
  rw [((hy.1.2.2.2.2 t (cover tm)).hasDerivAt
        ((hy.isOpen ho (hg j)).mem_nhds (cover tm))).deriv,
      ((hx.1.2.2.2.2 t (si tm)).hasDerivAt (oi.mem_nhds (si tm))).deriv]
  exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ (f t (y t)) _).trans
    (add_le_add (bound j _ ky) ((lk t _ _ ky (center t tm)).trans
      (mul_le_mul_of_nonneg_left path hL)))) vj

end FourVolumes.EQ02
