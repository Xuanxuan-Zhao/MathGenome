import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.Graph
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SmoothBoundaryDivergence
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! R057-D16-1038. The signed graph construction uses only one derivative. -/
noncomputable section
open Set Filter TopologicalSpace ExpandedFA.Distributions
open ExpandedFA.SmoothBoundaryDivergence
open scoped Topology
namespace NotesR057.D16.U1038

private theorem compactHeight {n : ℕ} {p : Domain n × ℝ} {r : Domain n × ℝ → ℝ}
    (hr : ContDiffAt ℝ 1 r p) (ha : fderiv ℝ r p (0,1) ≠ 0) :
    ∃ g : Domain n → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      g p.1 = p.2 ∧ ∀ᶠ z in 𝓝 p.1, r (z, g z) = r p := by
  have h := invertible_vertical _ ha
  let f := hr.implicitFunction one_ne_zero h
  have hf : ContDiffAt ℝ 1 f p.1 := hr.contDiffAt_implicitFunction one_ne_zero h
  obtain ⟨b, hb, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.eventually (by norm_num))
  let χ : ContDiffBump p.1 := ⟨b/2, b, half_pos hb, half_lt_self hb⟩
  have he : (fun z => χ z * f z) =ᶠ[𝓝 p.1] f := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    simp [hz]
  refine ⟨fun z => χ z * f z, ?_, χ.hasCompactSupport.mul_right, he.self_of_nhds.trans
    (hr.implicitFunction_apply_self one_ne_zero h), ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact χ.contDiffAt.mul (hball (by simpa only [χ.tsupport_eq] using hz))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
      simp only [image_eq_zero_of_notMem_tsupport (f := χ) hw, zero_mul]
  · filter_upwards [he, hr.eventually_apply_implicitFunction one_ne_zero h] with z hz hzero
    exact (congrArg (fun u => r (z,u)) hz).trans hzero

/-- Compare each point to the point immediately above or below it on the graph. -/
private theorem verticalSide {n : ℕ} {p : Domain n × ℝ} {r : Domain n × ℝ → ℝ}
    (hr : ContDiffAt ℝ 1 r p) (hz : r p = 0) (ha : fderiv ℝ r p (0,1) ≠ 0)
    {g : Domain n → ℝ} (hg : Continuous g) (hp : g p.1 = p.2)
    (he : ∀ᶠ z in 𝓝 p.1, r (z,g z) = r p) :
    ∀ᶠ v in 𝓝 p, r v < 0 ↔ fderiv ℝ r p (0,1) * (v.2 - g v.1) < 0 := by
  let q := fun v : Domain n × ℝ => (v.1, g v.1)
  have hq : Tendsto q (𝓝 p) (𝓝 p) := by
    simpa only [hp, Prod.mk.eta] using
      (continuous_fst.prodMk (hg.comp continuous_fst) : Continuous q).tendsto p
  have hbound := ((hr.hasStrictFDerivAt one_ne_zero).isLittleO.comp_tendsto
    (tendsto_id.prodMk_nhds hq)).bound (half_pos (abs_pos.mpr ha))
  filter_upwards [hbound, (continuous_fst.tendsto p).eventually he] with v hv hzero
  have hd : v - q v = (v.2 - g v.1) • ((0,1) : Domain n × ℝ) := by
    ext <;> simp [q]
  have hrv : r (q v) = 0 := hzero.trans hz
  dsimp only [Function.comp_apply, id_eq] at hv
  rw [hrv, sub_zero, hd, map_smul, norm_smul] at hv
  simp only [smul_eq_mul, Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one,
    mul_one, Real.norm_eq_abs] at hv
  apply neg_iff_of_abs_sub_le_half
  rw [abs_mul, mul_comm (fderiv ℝ r p (0,1)), ← div_mul_eq_mul_div]
  exact hv

/-- R057-D16-1038. C¹ defining functions give compactly supported graph heights. -/
theorem coordinate_boundary_graph_patch {n : ℕ} (Ω U : Opens (Domain (n+1)))
    {r : Domain (n+1) → ℝ} {x : Domain (n+1)} (hxU : x ∈ U)
    (hr : ContDiffOn ℝ 1 r U) (hz : r x = 0)
    (hside : ∀ y ∈ U, y ∈ Ω ↔ r y < 0)
    (hpos : 0 < ∑ k : Fin (n+1), (fderiv ℝ r x (coordinateVector k)) ^ 2) :
    ∃ (i : Fin (n+1)) (g : Domain n → ℝ) (σ : ℝ) (W : Opens (Domain (n+1))),
      x ∈ W ∧ g (i.removeNth x) = x i ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      σ ^ 2 = 1 ∧
      (∀ y ∈ W, y ∈ Ω ↔ σ * (y i - g (i.removeNth y)) < 0) ∧
      (∀ y ∈ W, y ∈ frontier (Ω : Set (Domain (n+1))) ↔ g (i.removeNth y) = y i) := by
  obtain ⟨i, hi⟩ := NormalGeometry.nonzero_coordinate_derivative hpos
  let e := insertCoordinate i
  let p := e.symm x
  have hep : e p = x := e.apply_symm_apply x
  have hr' : ContDiffAt ℝ 1 r (e p) := by
    rw [hep]
    exact hr.contDiffAt (U.isOpen.mem_nhds hxU)
  have hc := hr'.comp p e.contDiff.contDiffAt
  have ha : fderiv ℝ (r ∘ e) p (0,1) ≠ 0 := by
    rw [(((hr'.differentiableAt one_ne_zero).hasFDerivAt).comp p e.hasFDerivAt).fderiv]
    change fderiv ℝ r (e p) (e (0,1)) ≠ 0
    rw [hep, insertCoordinate_vertical]
    exact hi
  obtain ⟨g,hg,hgc,hgp,he⟩ := compactHeight hc ha
  have hs := verticalSide hc (show (r ∘ e) p = 0 by rw [Function.comp_apply, hep, hz])
    ha hg.continuous hgp he
  obtain ⟨σ,hσ,hsign⟩ := exists_unit_sign_same_neg ha
  let S := {y : Domain (n+1) | σ * (y i - g (i.removeNth y)) < 0}
  have hlocal : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ y ∈ S := by
    filter_upwards [U.isOpen.mem_nhds hxU, (e.symm.continuous.tendsto x).eventually hs]
      with y hy h
    rw [Function.comp_apply, e.apply_symm_apply] at h
    exact (hside y hy).trans (h.trans (hsign _))
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hlocal
  refine ⟨i,g,σ,⟨W,ho⟩,hx,hgp,hg,hgc,hσ,fun y hy => hw hy,?_⟩
  have hEq : (Ω : Set (Domain (n+1))) ∩ W = S ∩ W :=
    Set.ext fun _ => and_congr_left fun hy => hw hy
  have hne : σ ≠ 0 := by rintro rfl; simp at hσ
  intro y hy
  change y ∈ W at hy
  have hf := Set.ext_iff.mp (inter_frontier_eq_of_inter_eq ho hEq) y
  simp only [mem_inter_iff, hy, and_true] at hf
  exact hf.trans (mem_frontier_coordinate_signed_graph i hg.continuous hne y)

private theorem hasDeriv_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · convert (hasDerivAt_id' t).mul (hasDerivAt_abs_neg h) using 1
    rw [abs_of_neg h]
    ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hl : Tendsto (fun s : ℝ => |s|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : s ≠ 0 := hs
    simp [hn]
  · convert (hasDerivAt_id' t).mul (hasDerivAt_abs_pos h) using 1
    rw [abs_of_pos h]
    ring

/-- R057-D16-1038. Restricting the inverse to the horizontal axis detects
failure of twice continuous differentiability at the origin. -/
theorem shear_example : Specs.NotesR057.D16.U1038.shearExample := by
  unfold Specs.NotesR057.D16.U1038.shearExample
  intro g F G
  have hd : deriv g = fun t => 2 * |t| := funext fun t => (hasDeriv_mul_abs t).deriv
  have hg : ContDiff ℝ 1 g := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hasDeriv_mul_abs t).differentiableAt, ?_⟩
    rw [hd]
    fun_prop
  have hn : ¬ DifferentiableAt ℝ (deriv g) 0 := by
    rw [hd]
    intro h
    apply not_differentiableAt_abs_zero
    simpa using h.div_const 2
  have haxis : ∀ t, (G (t,0)).2 = g t := by simp [G]
  refine ⟨hg, congrFun hd, hn, ?_, ?_, ?_, ?_, haxis, ?_⟩
  · unfold F
    fun_prop
  · unfold G
    fun_prop
  · intro p
    simp [F,G]
  · intro p
    simp [F,G]
  · intro hG
    have ha : ContDiffAt ℝ 2 (fun t : ℝ => (t,(0 : ℝ))) 0 := by fun_prop
    have hcomp : ContDiffAt ℝ 2 (fun t => (G (t,0)).2) 0 := (hG.comp (f := fun t : ℝ => (t,(0 : ℝ))) 0 ha).snd
    rw [funext haxis] at hcomp
    exact hn ((hcomp.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

end NotesR057.D16.U1038
