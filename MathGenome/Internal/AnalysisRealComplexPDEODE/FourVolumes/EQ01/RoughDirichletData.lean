import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.RoughDirichletData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.BoundaryCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpatialTrace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open Set MeasureTheory Metric P201 P201Specs.Trace P102.Sobolev.Geometry
open P102.U4.GraphPieces P102.Trace.MeasuredFractional
open scoped ENNReal NNReal ContDiff
namespace FourVolumes.EQ01.RoughDirichletData
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

private def disk : Domain 2 := ⟨ball 0 1, isOpen_ball⟩

private def φ (u : Space 1) := -Real.sqrt (1 - ‖u‖ ^ 2)

private lemma rad {u : Space 1} (hu : u ∈ ball (0 : Space 1) (1/2)) :
    0 < 1 - ‖u‖ ^ 2 := by
  rw [mem_ball, dist_zero_right] at hu
  nlinarith [norm_nonneg u]

private lemma smooth {u : Space 1} (hu : u ∈ ball (0 : Space 1) (1/2)) :
    ContDiffAt ℝ ∞ φ u :=
  ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt)).sqrt (rad hu).ne').neg

private lemma offset (z : Ambient 1) (hz : z ∈ cylinder 0 (1/2) (1/4)) :
    (‖shear φ z‖ < 1 ↔ 0 < z.ofLp.2) ∧
    (‖shear φ z‖ = 1 ↔ z.ofLp.2 = 0) := by
  have h := hz.1
  rw [mem_ball, dist_zero_right] at h
  have hs := Real.sq_sqrt (rad hz.1).le
  have hl : 1/2 < Real.sqrt (1 - ‖z.ofLp.1‖ ^ 2) := by
    nlinarith [Real.sqrt_nonneg (1 - ‖z.ofLp.1‖ ^ 2), norm_nonneg z.ofLp.1]
  have eq : ‖shear φ z‖ ^ 2 = 1 - z.ofLp.2 *
      (2 * Real.sqrt (1 - ‖z.ofLp.1‖ ^ 2) - z.ofLp.2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z.ofLp.1‖ ^ 2 + ‖φ z.ofLp.1 + z.ofLp.2‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, φ]
    nlinarith
  have hp : 0 < 2 * Real.sqrt (1 - ‖z.ofLp.1‖ ^ 2) - z.ofLp.2 := by linarith [hz.2.2]
  have hn := norm_nonneg (shear φ z)
  constructor
  · constructor
    · intro hlt
      by_contra! ht
      nlinarith [mul_nonpos_of_nonpos_of_nonneg ht hp.le]
    · intro ht
      nlinarith [mul_pos ht hp]
  · constructor
    · intro he
      apply (mul_eq_zero.mp (show z.ofLp.2 *
        (2 * Real.sqrt (1 - ‖z.ofLp.1‖ ^ 2) - z.ofLp.2) = 0 by nlinarith)).resolve_right hp.ne'
    · intro he
      rw [he] at eq
      nlinarith

private theorem diskSmooth : HasCkBoundary disk ⊤ := by
  change ∀ p ∈ frontier ((graphFrame 1) ⁻¹' ball 0 1), ∃ C : BoundaryChart
    ((graphFrame 1) ⁻¹' ball 0 1), C.frame (graph C.graphFunction C.center) = p ∧
      ContDiffOn ℝ ∞ C.graphFunction (ball C.center C.radius)
  have pre : (graphFrame 1) ⁻¹' ball 0 1 = ball 0 1 := by
    ext x
    rw [mem_preimage, mem_ball, mem_ball, dist_zero_right, dist_zero_right, (graphFrame 1).norm_map]
  rw [pre, frontier_ball _ one_ne_zero]
  intro p hp
  rw [mem_sphere, dist_zero_right] at hp
  have h0 : ‖graph φ 0‖ = ‖p‖ := by
    rw [hp]
    have h := WithLp.prod_norm_sq_eq_of_L2 (graph φ 0)
    change ‖graph φ 0‖ ^ 2 = ‖(0 : Space 1)‖ ^ 2 + ‖φ 0‖ ^ 2 at h
    simp [φ] at h
    rcases h with h|h <;> nlinarith [norm_nonneg (graph φ 0)]
  let e := (ℝ ∙ (graph φ 0 - p))ᗮ.reflection
  obtain ⟨K,V,hV,hK⟩ := ((smooth (u := 0) (mem_ball_self (by norm_num))).of_le
    (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV
    (ball_mem_nhds (0 : Space 1) (show (0 : ℝ) < 1/2 by norm_num)))
  have aux (z : Ambient 1) (hz : z ∈ cylinder 0 r (1/4)) :=
    offset z ⟨(hs hz.1).2,hz.2⟩
  refine ⟨⟨e.toAffineIsometryEquiv,0,r,1/4,hr,by norm_num,φ,K,
    hK.mono (hs.trans inter_subset_left),?_,?_⟩,Submodule.reflection_sub h0,
    fun x hx => (smooth (hs hx).2).contDiffWithinAt⟩
  · apply Subset.antisymm
    · rintro _ ⟨ha,_,⟨z,hz,rfl⟩,rfl⟩
      change e (shear φ z) ∈ ball 0 1 at ha
      rw [mem_ball, dist_zero_right, e.norm_map] at ha
      exact ⟨_,⟨z,⟨hz.1,((aux z hz).1.mp ha),hz.2.2⟩,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hc : z ∈ cylinder 0 r (1/4) := ⟨hz.1,by linarith [hz.2.1],hz.2.2⟩
      refine ⟨?_,_,⟨z,hc,rfl⟩,rfl⟩
      change e (shear φ z) ∈ ball 0 1
      rw [mem_ball, dist_zero_right, e.norm_map]
      exact (aux z hc).1.mpr hz.2.1
  · rw [frontier_ball _ one_ne_zero]
    apply Subset.antisymm
    · rintro _ ⟨ha,_,⟨z,hz,rfl⟩,rfl⟩
      change e (shear φ z) ∈ sphere 0 1 at ha
      rw [mem_sphere, dist_zero_right, e.norm_map] at ha
      refine ⟨_,⟨z.ofLp.1,hz.1,?_⟩,rfl⟩
      simp [graph, shear]
      exact (aux z hz).2.mp ha
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      let z : Ambient 1 := WithLp.toLp 2 (x,0)
      have hc : z ∈ cylinder 0 r (1/4) := ⟨hx,show (0 : ℝ) ∈ Ioo _ _ by norm_num⟩
      have he : graph φ x = shear φ z := by simp [graph,shear,z]
      rw [he]
      refine ⟨?_,_,⟨z,hc,rfl⟩,rfl⟩
      change e (shear φ z) ∈ sphere 0 1
      rw [mem_sphere, dist_zero_right, e.norm_map]
      exact (aux z hc).2.mpr rfl

private abbrev σ := boundaryMeasure disk
private def arc (a b : ℝ) : Set (Space 2) :=
  {x | ‖x‖ = 1 ∧ 0 ≤ x 0 ∧ x 1 ∈ Ioo a b}

private lemma borelArc (a b : ℝ) : MeasurableSet (arc a b) := by
  have hc (i : Fin 2) : Continuous (fun x : Space 2 => x i) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    ((isClosed_le continuous_const (hc 0)).measurableSet.inter
      (measurableSet_Ioo.preimage (hc 1).measurable))

private lemma norm2 (x : Space 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]

private lemma mass {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    ENNReal.ofReal (b-a) ≤ σ (arc a b) := by
  let π := fun x : Space 2 => x 1
  have hl : LipschitzWith 1 π := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact PiLp.norm_apply_le (x-y) 1
  have hi : Ioo a b ⊆ π '' arc a b := by
    intro t ht
    have ht' : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    let x : Space 2 := !₂[Real.sqrt (1-t^2),t]
    refine ⟨x,⟨?_,Real.sqrt_nonneg _,ht⟩,rfl⟩
    have h := norm2 x
    change ‖x‖ ^ 2 = Real.sqrt (1-t^2) ^ 2 + t ^ 2 at h
    rw [Real.sq_sqrt ht'] at h
    nlinarith [norm_nonneg x]
  have he : (μHE[1] : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  have hs : arc a b ⊆ frontier (disk : Set (Space 2)) := by
    change arc a b ⊆ frontier (ball 0 1)
    rw [frontier_ball _ one_ne_zero]
    intro x hx
    rw [mem_sphere, dist_zero_right]
    exact hx.1
  change _ ≤ ((μHE[1] : Measure (Space 2)).restrict (frontier (disk : Set (Space 2)))) _
  rw [Measure.restrict_apply (borelArc a b), inter_eq_self_of_subset_left hs,
    ← Real.volume_Ioo, ← he]
  apply (measure_mono hi).trans
  simpa using normalized_lipschitz_image_le (hl.lipschitzOnWith (s := arc a b)) 1

private def pole : Space 2 := !₂[1,0]

private lemma nearPole {r : ℝ} {x : Space 2} (hx : ‖x‖ = 1) (hp : 0 ≤ x 0)
    (hl : -r < x 1) (hu : x 1 < r) : dist x pole ≤ 2*r := by
  have h := norm2 x
  rw [hx] at h
  have hd := norm2 (x-pole)
  change ‖x-pole‖ ^ 2 = (x 0 - 1)^2 + (x 1 - 0)^2 at hd
  have h1 : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
  rw [dist_eq_norm]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr h1), mul_pos (sub_pos.mpr hu)
    (show 0 < r + x 1 by linarith)]

private def jump : Space 2 → ℝ := {x : Space 2 | 0 < x 1}.indicator (fun _ => 1)

local instance : DecidableEq (Space 2) := Classical.decEq _

private def kernel (x y : Space 2) : ℝ≥0∞ :=
  if x = y then 0 else ‖jump x - jump y‖ₑ ^ (2 : ℝ≥0∞).toReal /
    ENNReal.ofReal (dist x y) ^ (((1 : ℕ) : ℝ) + 1/2 * (2 : ℝ≥0∞).toReal)

private lemma cross {r : ℝ} (hr : 0 < r) {x y : Space 2}
    (hx : x ∈ arc (r/2) r) (hy : y ∈ arc (-r) (-r/2)) :
    ENNReal.ofReal (1 / (4*r)^2) ≤ kernel x y := by
  have xp : 0 < x 1 := by linarith [hx.2.2.1]
  have yn : y 1 < 0 := by linarith [hy.2.2.2]
  have hne : x ≠ y := fun h => (by rw [h] at xp; exact yn.not_ge xp.le)
  have dx := nearPole hx.1 hx.2.1 (by linarith) hx.2.2.2
  have dy := nearPole hy.1 hy.2.1 hy.2.2.1 (by linarith)
  have hd : dist x y ≤ 4*r := by linarith [dist_triangle_right x y pole]
  have jx : jump x = 1 := by simp [jump, xp]
  have jy : jump y = 0 := by simp [jump, yn.not_gt]
  rw [kernel, ite_eq_right hne, jx, jy, sub_zero, enorm_one, ENNReal.one_rpow,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by positivity), one_div, one_div]
  have he : ((1 : ℕ) : ℝ) + 1/2 * (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [he, ENNReal.rpow_natCast]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hd) _)

private lemma contribution {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal (1/64) ≤ ∫⁻ x in arc (r/2) r, ∫⁻ y, kernel x y ∂σ ∂σ := by
  let c := ENNReal.ofReal (1 / (4*r)^2)
  let d := ENNReal.ofReal (r/2)
  have h₁ : d ≤ σ (arc (r/2) r) := by
    convert mass (a := r/2) (by linarith) hr' using 2
    ring
  have h₂ : d ≤ σ (arc (-r) (-r/2)) := by
    convert mass (a := -r) (b := -r/2) (by linarith) (by linarith) using 2
    ring
  have he : ENNReal.ofReal (1/64) = c*d*d := by
    unfold c d
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [he]
  apply (mul_le_mul_right h₁ (c*d) |>.trans)
  rw [← setLIntegral_const]
  apply setLIntegral_mono' (borelArc _ _)
  intro x hx
  apply (mul_le_mul_right h₂ c |>.trans)
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' (borelArc _ _) (fun _ hy => cross hr hx hy)).trans
    (setLIntegral_le_lintegral _ _)

private lemma infiniteEnergy : metricEnergy 1 σ (1/2) 2 jump = ⊤ := by
  let r (k : ℕ) := (1/2 : ℝ)^k
  let A (k : ℕ) := arc (r k/2) (r k)
  have sep {i j : ℕ} (h : i < j) : Disjoint (A i) (A j) := by
    have hl : r j ≤ r i / 2 := by
      have hh := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/2 by norm_num)
        (show (1/2 : ℝ) ≤ 1 by norm_num) (show i+1 ≤ j from h)
      rw [pow_succ] at hh
      unfold r
      linarith
    exact disjoint_left.mpr fun _ hx hy =>
      (lt_of_le_of_lt hl hx.2.2.1).not_ge hy.2.2.2.le
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact sep h
    · exact (sep h).symm
  change (∫⁻ x, ∫⁻ y, kernel x y ∂σ ∂σ) = ⊤
  apply top_unique
  apply le_trans _ (setLIntegral_le_lintegral (⋃ k, A k) _)
  rw [lintegral_iUnion (fun i => borelArc _ _) hd]
  have ht : (∑' _ : ℕ, ENNReal.ofReal (1/64)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
  rw [← ht]
  exact ENNReal.tsum_le_tsum fun k => contribution (r := r k)
    (by unfold r; positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem roughData : Spec.roughData := by
  have hb : Bornology.IsBounded (disk : Set (Space 2)) := isBounded_ball
  have hc : HasCkBoundary disk 2 := by
    intro p hp
    obtain ⟨C,hp',hs⟩ := diskSmooth p hp
    exact ⟨C,hp',hs.of_le (by simp)⟩
  have hD := (FourVolumes.EQ01.BoundaryCharts.geometry disk hb hc).2
  let : IsFiniteMeasure σ := boundaryFinite disk hD
  have hm : MemLp jump 2 σ :=
    (memLp_const (1 : ℝ)).indicator (measurableSet_lt measurable_const
      (show Measurable (fun x : Space 2 => x 1) by fun_prop)).nullMeasurableSet
  refine ⟨disk,hb,diskSmooth,hD,hm.toLp jump,?_⟩
  intro b he
  have hf : metricSeminorm 1 σ (1/2) 2 (hm.toLp jump : Space 2 → ℝ) < ⊤ :=
    ((P201.Trace.physical_space 0 disk hD).2 _).mp ⟨b,he⟩
  rw [metricSeminorm_congr hm.coeFn_toLp, metricSeminorm, infiniteEnergy,
    ENNReal.top_rpow_of_pos (by norm_num)] at hf
  exact lt_irrefl _ hf

end FourVolumes.EQ01.RoughDirichletData
