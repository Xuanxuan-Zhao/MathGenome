import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BoxPartition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.ProductTests
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open TopologicalSpace P102.U4 Set Filter Metric
open scoped ContDiff Topology Manifold
namespace JointAnalysis.AN07

variable {d : ℕ}

private lemma cube_closed_bound (x : Space d) (r : ℝ) :
    closure (coordCube x r) ⊆
      (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' closedBall x.ofLp r :=
  closure_minimal (preimage_mono ball_subset_closedBall)
    (isClosed_closedBall.preimage (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).continuous)

theorem existsCubePartition (U : Opens (Space d)) {K : Set (Space d)}
    (hk : IsCompact K) (hu : K ⊆ (U : Set _)) : Nonempty (CubePartition U K) := by
  classical
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have small : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ e ⁻¹' closedBall (e x) r ⊆ (U : Set _) := by
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((U.isOpen.preimage e.symm.continuous).mem_nhds
        (show e x ∈ e.symm ⁻¹' (U : Set _) by simpa using hu hx))
    exact ⟨r, hr, fun y hy => by simpa using (show e.symm (e y) ∈ (U : Set _) from h hy)⟩
  choose! r hr hU using small
  let B := fun x => coordCube x (r x / 2)
  have op : ∀ x, IsOpen (B x) := fun _ => isOpen_ball.preimage e.continuous
  obtain ⟨s, hs, hf, hc⟩ := hk.elim_finite_subcover_image (b := K) (c := B)
    (fun x _ => op x) (fun x hx => mem_biUnion hx (show x ∈ B x from
      mem_ball_self (half_pos (hr x hx))))
  let F := hf.toFinset
  have hm : ∀ i : ↥F, i.val ∈ K := fun i => hs (hf.mem_toFinset.mp i.property)
  have cover : K ⊆ ⋃ i : ↥F, B i.val := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion.mpr ⟨⟨y, hf.mem_toFinset.mpr hy⟩, hxy⟩
  obtain ⟨L, _, hl, hkl, hL⟩ := exists_compact_closed_between hk
    (isOpen_iUnion fun i : ↥F => op i.val) cover
  obtain ⟨f, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space d)
    hl (fun i : ↥F => B i.val) (fun i => op i.val) hL
  refine ⟨⟨F, fun i => r i.val / 2, fun i => r i.val,
    fun i => half_pos (hr _ (hm i)), fun i => half_lt_self (hr _ (hm i)),
    fun i => (cube_closed_bound _ _).trans (preimage_mono
      (closedBall_subset_ball (half_lt_self (hr _ (hm i))))), ?_,
    fun i => (cube_closed_bound _ _).trans (hU _ (hm i)), cover,
    fun i => f i, fun i => contMDiff_iff_contDiff.mp (f i).contMDiff,
    f.nonneg, hsub, ?_⟩⟩
  · intro i
    exact (e.isCompact_preimage.mpr (isCompact_closedBall (e i.val) (r i.val))).of_isClosed_subset
      isClosed_closure (cube_closed_bound _ _)
  · intro x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (hkl hx)] with y hy
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one hy

variable {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}

private def localTest (h : TestSpace 𝕜 Ω) (w : Space d → ℝ) (hw : ContDiff ℝ ∞ w) :
    TestSpace 𝕜 Ω :=
  ⟨fun z => w z • h z, hw.smul h.contDiff,
    (h.hasCompactSupport.smul_left (f := w)), (tsupport_smul_subset_right w h).trans h.tsupport_subset⟩

private lemma sum_local {I J : Type} [Fintype I] [Fintype J]
    (h : TestSpace 𝕜 Ω) (t : I → J → TestSpace 𝕜 Ω)
    (u : I → Space d → ℝ) (v : J → Space d → ℝ)
    (ht : ∀ i j z, t i j z = (u i z * v j z) • h z)
    (hu : ∀ z ∈ tsupport h, ∑ i, u i z = 1)
    (hv : ∀ z ∈ tsupport h, ∑ j, v j z = 1) :
    h = ∑ i, ∑ j, t i j := by
  apply TestFunction.ext
  intro z
  simp only [FunLike.coe_sum, Finset.sum_apply, ht, ← Finset.sum_smul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  by_cases hz : z ∈ tsupport h
  · rw [hu z hz, hv z hz, one_mul, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]

theorem existsBoxPartition : Expected.BoxPartition := by
  intro a b 𝕜 _ U V h
  have hc : IsCompact (tsupport h) := h.hasCompactSupport
  obtain ⟨P⟩ := existsCubePartition U (hc.image (splitCoords a b).continuous.fst)
    (image_subset_iff.mpr fun _ hz => (h.tsupport_subset hz).1)
  obtain ⟨Q⟩ := existsCubePartition V (hc.image (splitCoords a b).continuous.snd)
    (image_subset_iff.mpr fun _ hz => (h.tsupport_subset hz).2)
  let w := fun (i : ↥P.centers) (j : ↥Q.centers) => outerFun (P.weight i) (Q.weight j)
  let t : ↥P.centers → ↥Q.centers → TestSpace 𝕜 (productOpen U V) := fun i j =>
    localTest h (w i j) (outerFun_smooth (P.smooth i) (Q.smooth j))
  refine ⟨P, Q, t, ?_, fun i j => ⟨fun _ => rfl, ?_⟩⟩
  · exact sum_local h t (fun i z => P.weight i (splitCoords a b z).1)
      (fun j z => Q.weight j (splitCoords a b z).2) (fun _ _ _ => rfl)
      (fun _ hz => (P.unity _ (mem_image_of_mem _ hz)).self_of_nhds)
      (fun _ hz => (Q.unity _ (mem_image_of_mem _ hz)).self_of_nhds)
  · exact (tsupport_smul_subset_left (w i j) h).trans
      ((outerFun_support (P.weight i) (Q.weight j)).trans
        (preimage_mono (Set.prod_mono (P.subordinate i) (Q.subordinate j))))

end JointAnalysis.AN07
