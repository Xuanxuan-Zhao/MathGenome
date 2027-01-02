import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SmoothKernelExhaustion
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section
open Set MeasureTheory Filter Topology SmoothManifolds.Ch04
open scoped ContDiff Manifold
namespace IndexGeometry.GEO12.SmoothKernelExhaustion
open DirichletKernels PointedKernel
variable {M : Manifold}

/-- Apply Sard on chart interiors, encoding scalar values in a one-coordinate space. -/
lemma regular_level (hb : M.model.boundary M = ∅) {K : Set M} (hK : IsCompact K)
    {f : M → ℝ} (hf : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ y ∈ K, f y = c → mfderiv M.model 𝓘(ℝ, ℝ) f y ≠ 0 := by
  let := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  let e := extChartAt M.model (M := M)
  let U := fun x : M => interior (e x).target
  let W := fun x : M => (e x).source ∩ (e x) ⁻¹' U x
  have hw (x : M) : W x ∈ 𝓝 x := by
    have hx : e x x ∈ U x :=
      ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
    exact inter_mem (extChartAt_source_mem_nhds x)
      ((contMDiffAt_extChartAt (I := M.model) (x := x) (n := ∞)).continuousAt
        (isOpen_interior.mem_nhds hx))
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover W (fun x _ => hw x)
  let g := fun x : M => f ∘ (e x).symm
  let F := fun (x : M) (z : Fin M.dim → ℝ) (_ : Fin 1) => g x z
  let B := fun x : M => F x '' criticalSet (U x) (F x)
  have hd (x : M) (z) (hz : z ∈ U x) :
      ContMDiffAt 𝓘(ℝ, Fin M.dim → ℝ) M.model ∞ (e x).symm z :=
    (contMDiffOn_extChartAt_symm (I := M.model) x).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hz)
  have hg (x : M) (z) (hz : z ∈ U x) : ContDiffAt ℝ ∞ (g x) z :=
    contMDiffAt_iff_contDiffAt.mp ((hf _).comp z (hd x z hz))
  have null (x : M) : volume (B x) = 0 := by
    apply euclidean_sard M.dim 1 (U x) (F x) isOpen_interior
    intro z hz
    exact (contDiffAt_pi.mpr (fun _ => hg x z hz)).contDiffWithinAt
  have hn : volume (⋃ x : s, B x) = 0 := measure_iUnion_null (fun x => null x)
  let V := {v : Fin 1 → ℝ | v 0 ∈ Ioo (0 : ℝ) 1}
  have hp : 0 < volume V := by
    apply (isOpen_Ioo.preimage (continuous_apply (0 : Fin 1))).measure_pos volume
    exact ⟨fun _ => 1/2, by norm_num⟩
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp (show ¬ V ⊆ ⋃ x : s, B x from
    fun h => hp.ne' (measure_mono_null h hn))
  refine ⟨v 0,hv,?_⟩
  intro y hy heq hzero
  obtain ⟨x,hxs,hxy⟩ := mem_iUnion₂.mp (hs hy)
  let z := e x y
  have hz : z ∈ U x := hxy.2
  have ez : (e x).symm z = y := (e x).left_inv hxy.1
  apply hv'
  refine mem_iUnion.mpr ⟨⟨x,hxs⟩,z,⟨hz,?_⟩,?_⟩
  · have hm : mfderiv 𝓘(ℝ, Fin M.dim → ℝ) 𝓘(ℝ, ℝ) (g x) z = 0 := by
      rw [show g x = f ∘ (e x).symm from rfl,
        mfderiv_comp z ((hf _).mdifferentiableAt (by simp))
          ((hd x z hz).mdifferentiableAt (by simp)), ez, hzero]
      rfl
    have hgz : fderiv ℝ (g x) z = 0 := by
      rw [mfderiv_eq_fderiv] at hm
      exact hm
    have hF := (hasFDerivAt_pi.mpr (fun _ : Fin 1 =>
      ((hg x z hz).differentiableAt (by simp)).hasFDerivAt)).fderiv
    intro hsur
    obtain ⟨u,hu⟩ := hsur (fun _ => 1)
    change fderiv ℝ (fun w (_ : Fin 1) => g x w) z u = _ at hu
    rw [hF, hgz] at hu
    exact zero_ne_one (congrFun hu 0)
  · funext i
    change f ((e x).symm z) = v i
    rw [ez, heq, Subsingleton.elim i 0]

lemma domain_between (hb : M.model.boundary M = ∅) {K L : Set M}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    {q : M} (hq : q ∈ K) :
    ∃ D, Domain D q ∧ K ⊆ D ∧ D ⊆ L := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional M.model
  obtain ⟨f,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left.mono_right hKL)
  obtain ⟨c,⟨hc,hc'⟩,hreg⟩ := regular_level hb hL f.contMDiff
  let D := {x : M | c < f x}
  have hsub : K ⊆ D := by
    intro x hx
    show c < f x
    rw [(h1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds]
    exact hc'
  have hsup : D ⊆ L := by
    intro x hx
    by_contra hn
    have hz : f x = 0 := (h0.filter_mono (nhds_le_nhdsSet
      (show x ∈ (interior L)ᶜ from fun h => hn (interior_subset h)))).self_of_nhds
    exact (lt_irrefl c) (lt_trans (show c < f x from hx) (hz.symm ▸ hc : f x < c))
  have hcl := closure_minimal hsup hL.isClosed
  refine ⟨D, ⟨hb,isOpen_lt continuous_const f.contMDiff.continuous,
    hL.of_isClosed_subset isClosed_closure hcl,hsub hq,?_⟩,hsub,hsup⟩
  intro x hx
  have he : c = f x := frontier_lt_subset_eq continuous_const f.contMDiff.continuous hx
  refine ⟨univ,isOpen_univ,mem_univ _,(fun y => f y - c),
    (f.contMDiff.sub (contMDiff_const (c := c))).contMDiffOn,sub_eq_zero.mpr he.symm,?_,
    fun y _ => (show c < f y ↔ 0 < f y - c from sub_pos.symm)⟩
  change mfderiv M.model 𝓘(ℝ, ℝ) (⇑f - fun _ => c) x ≠ 0
  erw [mfderiv_sub ((f.contMDiff x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const, sub_zero]
  exact hreg x (hcl (frontier_subset_closure hx)) he.symm

theorem exists_exhaustion : result := by
  intro M hb q
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional M.model
  let K := CompactExhaustion.choice M
  obtain ⟨m,hm⟩ := K.exists_mem q
  choose D hd hlo hhi using fun j : ℕ =>
    domain_between hb (K.isCompact (m+j)) (K.isCompact (m+j+1))
      (K.subset_interior_succ _) (K.subset (Nat.le_add_right m j) hm)
  refine ⟨D,hd,monotone_nat_of_le_succ (fun j => (hhi j).trans (hlo (j+1))),?_⟩
  intro S hS
  obtain ⟨i,hi⟩ := K.exists_superset_of_isCompact hS
  filter_upwards [eventually_ge_atTop i] with j hj
  exact hi.trans ((K.subset (hj.trans (Nat.le_add_left j m))).trans (hlo j))

end IndexGeometry.GEO12.SmoothKernelExhaustion
