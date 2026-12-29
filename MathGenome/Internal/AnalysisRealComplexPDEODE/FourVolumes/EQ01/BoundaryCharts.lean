import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.BoundaryCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201.Potential.SmoothHarmonicLift
import MathGenome.Internal.LinearPDE.P201.Elliptic.ChartSchauder
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

noncomputable section
open Set Metric Filter P201 P102.Sobolev.Geometry P102.U4.GraphPieces
open scoped Matrix.Norms.Elementwise NNReal Topology
namespace FourVolumes.EQ01.BoundaryCharts
set_option maxHeartbeats 800000

theorem geometry : Spec.geometry := by
  intro m Ω hb hc
  exact ⟨SmoothHarmonicLift.c2_boundary_is_c11 Ω hc,
    WeakHarmonicBoundary.boundedC2_isLipschitz Ω hb hc⟩

private theorem derivativeBound {n : ℕ} {Ω : Domain n} {u : Space n → ℝ}
    (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (hu : Spatial.CkUpToBoundary Ω 1 u) :
    ∃ M : ℝ≥0, ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M := by
  choose g hg he using fun i : Fin n => hu.2.2 {i} (by simp)
  choose b hb' using fun i => hb.isCompact_closure.exists_bound_of_continuousOn (hg i)
  refine ⟨∑ i, (b i).toNNReal, fun x hx => ?_⟩
  rw [NNReal.coe_sum]
  refine (Elliptic.PoissonSchauder.norm_linearMap_le_sum_coordinates _).trans
    (Finset.sum_le_sum fun i _ => ?_)
  have h := hb' i x (subset_closure hx)
  rw [he i hx] at h
  simpa only [multiPartial, P201Specs.multiPartial, P102.U4.multiPartial,
    Multiset.sort_singleton, P102.U4.partialWord] using h.trans (Real.le_coe_toNNReal _)

private theorem onChart {m : ℕ} (Ω : Domain (m+1))
    (C : BoundaryChart ((graphFrame m) ⁻¹' (Ω : Set (Space (m+1)))))
    (hc : ContDiffOn ℝ 2 C.graphFunction (ball C.center C.radius))
    {u : Space (m+1) → ℝ} (hd : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    {M : ℝ≥0} (hM : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M) :
    ∃ K, LipschitzOnWith K u (((graphFrame m).symm ⁻¹'
      chartImage C.frame C.graphFunction C.center C.radius C.height) ∩
        (Ω : Set (Space (m+1)))) := by
  let T := upperCylinder C.center C.radius C.height
  let F := (graphFrame m) ∘ C.frame ∘ shear C.graphFunction
  have cv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    exact ⟨convex_ball C.center C.radius hx.1 hy.1 ha hb hab,
      convex_Ioo (0 : ℝ) C.height hx.2 hy.2 ha hb hab⟩
  have maps : MapsTo F T (Ω : Set (Space (m+1))) := by
    intro x hx
    have h : C.frame (shear C.graphFunction x) ∈
        C.frame '' (shear C.graphFunction '' T) := ⟨_, ⟨x,hx,rfl⟩,rfl⟩
    rw [← C.side] at h
    exact h.1
  have df : ∀ x ∈ T, DifferentiableAt ℝ F x := by
    intro x hx
    have hfr : ContDiff ℝ 2 C.frame := C.frame.toAffineIsometry.toContinuousAffineMap.contDiff
    have hs := Elliptic.ChartSchauder.contDiffAt_shear (z := x)
      (hc.contDiffAt (isOpen_ball.mem_nhds hx.1))
    exact (graphFrame m).toContinuousLinearEquiv.differentiableAt.comp x
      ((hfr.differentiable (by norm_num) _).comp x (hs.differentiableAt (by norm_num)))
  let L := shearConstant C.constant
  have lip : LipschitzOnWith (1 * (1 * L)) F (strip (ball C.center C.radius)) :=
    (graphFrame m).isometry.lipschitz.comp_lipschitzOnWith
      (C.frame.isometry.lipschitz.comp_lipschitzOnWith (shear_lipschitzOn C.graph_lipschitz))
  have hl : LipschitzOnWith (M * (1 * (1 * L))) (u ∘ F) T := by
    apply cv.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun x hx => (hd _ (maps hx)).comp x (df x hx))
    intro x hx
    rw [fderiv_comp x (hd _ (maps hx)) (df x hx)]
    have ho : IsOpen (strip (ball C.center C.radius)) :=
      isOpen_ball.preimage (horizontal_lipschitz m).continuous
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, NNReal.coe_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hM _ (maps hx))
        (norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds (show x ∈ _ from hx.1)) lip)
        (norm_nonneg _) (NNReal.coe_nonneg _))
  refine ⟨M * (1 * (1 * L)) * L, LipschitzOnWith.of_dist_le_mul ?_⟩
  have rep : ∀ x ∈ ((graphFrame m).symm ⁻¹'
      chartImage C.frame C.graphFunction C.center C.radius C.height) ∩
        (Ω : Set (Space (m+1))), ∃ z ∈ T, F z = x := by
    intro x hx
    have h : (graphFrame m).symm x ∈ ((graphFrame m) ⁻¹' (Ω : Set (Space (m+1)))) ∩
        chartImage C.frame C.graphFunction C.center C.radius C.height :=
      ⟨by rw [mem_preimage, (graphFrame m).apply_symm_apply]; exact hx.2, hx.1⟩
    rw [C.side] at h
    obtain ⟨_, ⟨z,hz,rfl⟩,he⟩ := h
    exact ⟨z,hz,by simp only [F, Function.comp_apply, he, (graphFrame m).apply_symm_apply]⟩
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := rep x hx
  obtain ⟨w,hw,rfl⟩ := rep y hy
  rw [NNReal.coe_mul, mul_assoc]
  apply (hl.dist_le_mul _ hz _ hw).trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  have h := (unshear_lipschitzOn C.graph_lipschitz).dist_le_mul
    (shear C.graphFunction z) hz.1 (shear C.graphFunction w) hw.1
  simpa only [F, Function.comp_apply, (graphFrame m).isometry.dist_eq, C.frame.isometry.dist_eq, unshear_shear] using h

theorem scalarLipschitz {m : ℕ} (Ω : Domain (m+1))
    (hb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (hc : HasCkBoundary Ω 2) {u : Space (m+1) → ℝ}
    (hu : Spatial.CkUpToBoundary Ω 1 u) :
    ∃ L, LipschitzOnWith L u (closure (Ω : Set (Space (m+1)))) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hb.isCompact_closure
  intro x hx
  by_cases h : x ∈ Ω
  · have hd : ContDiffAt ℝ 1 u x := by
      simpa using hu.1.contDiffAt (Ω.isOpen.mem_nhds h)
    obtain ⟨L,V,hV,hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  have hf : x ∈ frontier (Ω : Set (Space (m+1))) :=
    ⟨hx,fun hi => h (interior_subset hi)⟩
  have hp : (graphFrame m).symm x ∈ frontier ((graphFrame m) ⁻¹'
      (Ω : Set (Space (m+1)))) := by
    change (graphFrame m).symm x ∈ frontier ((graphFrame m).toHomeomorph ⁻¹' (Ω : Set (Space (m+1))))
    rw [← (graphFrame m).toHomeomorph.preimage_frontier]
    change (graphFrame m) ((graphFrame m).symm x) ∈ frontier (Ω : Set (Space (m+1)))
    rwa [(graphFrame m).apply_symm_apply]
  obtain ⟨C,he,hC⟩ := hc _ hp
  obtain ⟨M,hM⟩ := derivativeBound hb hu
  obtain ⟨K,hK⟩ := onChart Ω C hC
    (fun y hy => (hu.1.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by simp)) hM
  let V := (graphFrame m).symm ⁻¹'
    chartImage C.frame C.graphFunction C.center C.radius C.height
  have hv : IsOpen V := (chartImage_open C.frame C.graph_lipschitz).preimage
    (graphFrame m).symm.continuous
  have hxv : x ∈ V := by
    unfold V
    rw [mem_preimage, ← he]
    exact chart_center_mem _ _ _ C.radius_pos C.height_pos
  exact ⟨K, V ∩ closure (Ω : Set (Space (m+1))),
    inter_mem (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hxv)) self_mem_nhdsWithin,
    (hK.closure (hu.2.1.mono (closure_mono inter_subset_right))).mono hv.inter_closure⟩

theorem matrixLipschitz : Spec.matrixLipschitz := by
  intro m Ω hb hc A hA
  choose L hL using fun i j => scalarLipschitz Ω hb hc (hA i j)
  let K := ∑ i, ∑ j, L i j
  refine ⟨K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [dist_eq_norm]
  apply (Matrix.norm_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro i j
  have h : L i j ≤ K :=
    (Finset.single_le_sum (f := L i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, L k l)
        (fun _ _ => zero_le) (Finset.mem_univ i))
  have hij := (hL i j).dist_le_mul x hx y hy
  rw [dist_eq_norm] at hij
  exact hij.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) dist_nonneg)

end FourVolumes.EQ01.BoundaryCharts
