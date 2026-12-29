import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ViableInclusion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ViablePolygons
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.InclusionLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D03_08
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

open Set Filter Metric
open scoped Topology NNReal
namespace FourVolumes.EQ02
open private average from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.InclusionLimit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} {L : ℝ≥0}

private lemma polygonLip (p : PolygonData E 0 T) (h : ∀ i, ‖p.velocity i‖ ≤ L) :
    LipschitzOnWith L p.path (Icc 0 T) := by
  have step (j : Fin (p.n+1)) : ∀ s t, 0 ≤ s → s ≤ t → t ≤ p.node j →
      dist (p.path s) (p.path t) ≤ L * (t - s) := by
    induction j using Fin.induction with
    | zero =>
      intro s t hs hst ht
      rw [p.first] at ht
      obtain rfl : s = t := le_antisymm hst (ht.trans hs)
      simp
    | succ i ih =>
      intro s t hs hst ht
      by_cases ht' : t ≤ p.node i.castSucc
      · exact ih s t hs hst ht'
      have he (r : ℝ) (hr : p.node i.castSucc ≤ r) (hrt : r ≤ t) :
          dist (p.path r) (p.path t) ≤ L * (t - r) := by
        rw [dist_comm, dist_eq_norm, p.edge i r ⟨hr, hrt.trans ht⟩,
          p.edge i t ⟨hr.trans hrt, ht⟩, add_sub_add_left_eq_sub, ← sub_smul,
          sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hrt),
          mul_comm (L : ℝ)]
        exact mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr hrt)
      rcases le_total (p.node i.castSucc) s with hr | hr
      · exact he s hr hst
      exact (dist_triangle _ (p.path (p.node i.castSucc)) _).trans
        ((add_le_add (ih s _ hs hr le_rfl) (he _ le_rfl (le_of_not_ge ht'))).trans
          (by rw [← mul_add, sub_add_sub_cancel' ]))
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have last := step (Fin.last p.n)
  rw [p.last] at last
  rcases le_total s t with hl | hl
  · rw [dist_comm s, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    exact last _ _ hs.1 hl ht.2
  · rw [dist_comm (p.path s), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    exact last _ _ ht.1 hl hs.2

private lemma extractPaths [ProperSpace E] (hT : 0 < T) (p : ℕ → ℝ → E)
    {z : E} (hz : ∀ m, p m 0 = z) (hl : ∀ m, LipschitzOnWith L (p m) (Icc 0 T)) :
    ∃ x : ℝ → E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (p ∘ φ) x atTop (Icc 0 T) := by
  classical
  let I := Icc (0 : ℝ) T
  let q : ℕ → BoundedContinuousFunction I E := fun m =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => p m t, continuousOn_iff_continuous_restrict.mp (hl m).continuousOn⟩
  have hc : IsCompact (closure (range q)) := by
    apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall z (L * T))
    · rintro _ t ⟨m, rfl⟩
      change dist (p m t) z ≤ _
      rw [← hz m]
      apply ((hl m).dist_le_mul t t.property 0 (left_mem_Icc.mpr hT.le)).trans
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_mul_of_nonneg_left t.property.2 L.coe_nonneg
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ L
      rintro ⟨_, m, rfl⟩
      exact LipschitzWith.of_dist_le_mul fun s t =>
        (hl m).dist_le_mul s s.property t t.property
  obtain ⟨y, _, φ, hφ, hy⟩ := hc.tendsto_subseq (x := q) fun m => subset_closure (mem_range_self m)
  refine ⟨fun t => if h : t ∈ I then y ⟨t,h⟩ else z, φ, hφ, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with m hm
  intro t ht
  rw [dite_eq_left (show t ∈ I from ht), dist_comm]
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := q (φ m)) (g := y) ⟨t,ht⟩) hm

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {K : Set (Vec n)} {F : Vec n → Set (Vec n)}

private lemma necessary (hc : CompactValuesOn K F) (hv : ConvexValuesOn K F)
    (hu : InclusionUSCOn K F) (hT : 0 < T) {x : ℝ → Vec n}
    (hp : InclusionPath K F (Icc 0 T) x) :
    (F (x 0) ∩ nagumoCone K (x 0)).Nonempty := by
  have h0 := left_mem_Icc.mpr hT.le
  have hx := hp.2.2.1 h0
  obtain ⟨M, hM⟩ := ((D03_08.closingGraph hc).mp hu).2 _ hx
  have hac := hp.2.2.2.1
  have hcont := (hac 0 T (by rw [uIcc_of_le hT.le])).continuousOn
  rw [uIcc_of_le hT.le] at hcont
  have htend := (hcont 0 h0).tendsto_nhdsWithin hp.2.2.1
  obtain ⟨δ, hd, hb⟩ := Metric.mem_nhdsWithin_iff.mp (htend.eventually hM)
  let q := fun t : ℝ => t⁻¹ • (x t - x 0)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T ∧ t < δ := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hT]
    exact Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd))
  have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ closedBall (0 : Vec n) M := by
    filter_upwards [he] with t ht
    have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.1.2
    have ha := hac 0 t (by rw [uIcc_of_le ht.1.1.le]; exact hs)
    have hav := average ht.1.1 ha (convex_closedBall (0 : Vec n) M) isClosed_closedBall
    suffices (t - 0)⁻¹ • (x t - x 0) ∈ closedBall (0 : Vec n) M by simpa [q]
    apply hav
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hs)
        hp.2.2.2.2] with s hs' hder
    obtain ⟨v, hv, hdv⟩ := hder
    have hbs : s ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs'.1]
      exact hs'.2.trans_lt ht.2
    have hbs' : s ∈ ball (0 : ℝ) δ ∩ Icc 0 T := ⟨hbs, hs (Ioc_subset_Icc_self hs')⟩
    have hw : ‖v‖ ≤ M := hb hbs' v hv
    exact ⟨v, mem_closedBall.mpr (by simpa using hw), hdv⟩
  obtain ⟨v, _, hcl⟩ := (isCompact_closedBall (0 : Vec n) M).exists_mapClusterPt
    (u := q) (f := 𝓝[>] 0) (le_principal_iff.mpr hq)
  refine ⟨v, InclusionLimit.initialCluster hc hv hu hp (by
    rw [nhdsWithin_Ioc_eq_nhdsGT hT]; exact hcl), hx, le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨ε, hε, he'⟩ := EReal.exists_between_coe_real h
    have hf := hcl.frequently (p := fun w => dist w v < ε)
      (ball_mem_nhds _ (by exact_mod_cast hε))
    obtain ⟨t, ht, ht', hlt⟩ :=
      (hf.and_eventually (he.and (eventually_lt_of_lt_liminf he'))).exists
    have hpos := ht'.1.1
    apply (not_le.mpr hlt)
    apply EReal.coe_le_coe_iff.mpr
    apply (div_le_iff₀ hpos).mpr
    apply (infDist_le_dist_of_mem (hp.2.2.1 (Ioc_subset_Icc_self ht'.1))).trans
    have eq : x 0 + t • v - x t = t • (v - q t) := by
      rw [smul_sub, show t • q t = x t - x 0 from smul_inv_smul₀ hpos.ne' _]
      abel
    rw [dist_eq_norm, eq, norm_smul, Real.norm_of_nonneg hpos.le,
      ← dist_eq_norm, dist_comm, mul_comm ε]
    exact mul_le_mul_of_nonneg_left ht.le hpos.le
  · refine le_liminf_of_le (h := ?_)
    filter_upwards [he] with t ht
    exact_mod_cast div_nonneg (infDist_nonneg (x := x 0 + t • v) (s := K)) ht.1.1.le

theorem viableInclusion : Specs.viableInclusion := by
  classical
  intro n K F hK hc hv hu
  constructor
  · intro h z hz
    obtain ⟨T, hT, x, rfl, hp⟩ := h z hz
    exact necessary hc hv hu hT hp
  intro h z hz
  obtain ⟨M, hM⟩ := ((D03_08.closingGraph hc).mp hu).2 z hz
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp hM
  let v : Vec n → Vec n := fun y => if hy : y ∈ K then (h y hy).choose else 0
  have hv' (y) (hy : y ∈ K) : v y ∈ F y ∩ nagumoCone K y := by
    simp only [v, dite_eq_left hy]
    exact (h y hy).choose_spec
  have hbound (y) (hy : y ∈ K ∩ closedBall z (r/2)) :
      v y ∈ nagumoCone K y ∧ ‖v y‖ ≤ M := by
    refine ⟨(hv' y hy.1).2, ?_⟩
    have hy' : y ∈ ball z r ∩ K :=
      ⟨mem_ball.mpr ((mem_closedBall.mp hy.2).trans_lt (half_lt_self hr)), hy.1⟩
    exact hb hy' _ (hv' y hy.1).1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hbound z ⟨hz, mem_closedBall_self (half_pos hr).le⟩).2
  obtain ⟨T, hT, hT'⟩ := exists_between (show 0 < r / 2 / (M + 1) by positivity)
  let e := fun m : ℕ => (1 : ℝ) / (m + 1) / 2
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have ep (m : ℕ) : 0 < e m := by unfold e; positivity
  have es (m : ℕ) : e m < 1 := by
    unfold e
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  choose p hp using fun m => viablePolygons v hK hz (half_pos hr) hbound hT hT' (ep m) (es m)
  let L : ℝ≥0 := ⟨M+1, by positivity⟩
  have hl (m) : LipschitzOnWith L (p m).path (Icc 0 T) :=
    polygonLip _ fun i => ((hp m).2.2 i).1
  obtain ⟨x, φ, hφ, hx⟩ := extractPaths hT (fun m => (p m).path) (fun m => (hp m).1) hl
  have heφ := he.comp hφ.tendsto_atTop
  have hzero : x 0 = z :=
    tendsto_nhds_unique (hx.tendsto_at (left_mem_Icc.mpr hT.le))
      (tendsto_const_nhds.congr fun m => (hp (φ m)).1.symm)
  have hmaps : MapsTo x (Icc 0 T) K := by
    intro t ht
    rw [hK.mem_iff_infDist_zero ⟨z,hz⟩]
    refine le_antisymm ?_ infDist_nonneg
    have he1 := heφ.const_mul (M+1)
    rw [mul_zero] at he1
    exact le_of_tendsto_of_tendsto
      (((continuous_infDist_pt K).tendsto _).comp (hx.tendsto_at ht)) he1
      (Eventually.of_forall fun m => (hp (φ m)).2.1 t ht)
  have he2 := heφ.const_mul (M+2)
  rw [mul_zero] at he2
  refine ⟨T, hT, x, hzero, (InclusionLimit.polygonLimit hc hv hu
    (fun m => p (φ m)) he2 ?_ (fun m => hl (φ m)) hx hmaps).1⟩
  intro m i t ht
  obtain ⟨y, hy, hi, hd⟩ := ((hp (φ m)).2.2 i).2
  refine ⟨y, hy.1, ?_, v y, (hv' y hy.1).1, ?_⟩
  · rw [dist_comm]
    exact hd t (Ioo_subset_Icc_self ht)
  · rw [dist_eq_norm]
    exact hi.le.trans (le_mul_of_one_le_left (ep _).le (by linarith))

end FourVolumes.EQ02
