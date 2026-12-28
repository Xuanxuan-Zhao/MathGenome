import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAffineLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.ConstantRankBundles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.SectionExtension

namespace JointTopology.AffineLift
open SmoothManifolds ModelData AtlasData BundleData FrameData ConstantRankBundles
  SectionExtension Set Filter Module
open scoped Topology
universe u v w z t l

/-- In bases adapted to the central kernel and range, J acts by the
chosen maximal block with a complementary identity block. -/
private theorem inverseBlock {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M)
    {V : Type v} {W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (O : Set M) (T : M → V →L[ℝ] W) (p : M)
    (ho : IsOpen O) (hp : p ∈ O) (ht : SmoothOnBase S T O) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ∃ R : M → W →L[ℝ] V, SmoothOnBase S R U ∧
        ∀ q ∈ U, ∀ y, (Function.Surjective (T p) ∨
          finrank ℝ (LinearMap.range (T p).toLinearMap) =
          finrank ℝ (LinearMap.range (T q).toLinearMap) ∧
          y ∈ LinearMap.range (T q).toLinearMap) → T q (R q y) = y := by
  let := FiniteDimensional.complete ℝ W
  obtain ⟨g, hg⟩ := exists_generalized_inverse (T p).toLinearMap
  let G := g.toContinuousLinearMap
  let J : M → W →L[ℝ] W := fun q =>
    ContinuousLinearMap.id ℝ W - (T p).comp G + (T q).comp G
  have hj : ∀ q ∈ O, VectorSmoothAt S.smoothStructure.val J q := by
    intro q hq
    have h : VectorSmoothAt S.smoothStructure.val T q := ht q hq
    exact h.postcomp ((contDiff_const.sub contDiff_const).add
      (contDiff_id.clm_comp contDiff_const))
  have h0 : J p = ContinuousLinearMap.id ℝ W := sub_add_cancel _ _
  have hi : (J p).IsInvertible := h0 ▸ ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.refl ℝ W)
  have ev : ∀ᶠ q in 𝓝 p, q ∈ O ∧ (J q).IsInvertible :=
    Filter.Eventually.and (ho.mem_nhds hp) ((hj p hp).1.tendsto.eventually hi.eventually_nhds)
  obtain ⟨U, hu, hou, hpu⟩ := mem_nhds_iff.mp ev
  refine ⟨U, hou, hpu, fun _ h => (hu h).1, fun q => G.comp (J q).inverse, ?_, ?_⟩
  · intro q hq
    exact ((hj q (hu hq).1).inverse (hu hq).2).postcomp
      (contDiff_const.clm_comp contDiff_id)
  intro q hq y hy
  obtain ⟨e, he⟩ := (hu hq).2
  have hform (w : W) : e w = w - T p (G w) + T q (G w) := by
    change e.toContinuousLinearMap w = J q w
    rw [he]
  have hm : e.symm y ∈ LinearMap.range (T p).toLinearMap := by
    rcases hy with hs | ⟨hd, hy⟩
    · exact hs _
    · exact (image_perturbation (T p).toLinearMap (T q).toLinearMap g hg
        e.toLinearEquiv hform hd y).mp hy
  have heq : T p (G (e.symm y)) = e.symm y := by
    obtain ⟨v, hv⟩ := hm
    rw [← hv]
    exact hg v
  change T q (G ((J q).inverse y)) = y
  rw [← he, ContinuousLinearMap.inverse_equiv]
  have hh := hform (e.symm y)
  rw [e.apply_symm_apply, heq, sub_self, zero_add] at hh
  exact hh.symm

theorem localInverse : localInverseType.{u,v,w} := by
  intro n a M _ S V W _ _ _ _ _ _ O T p ho hp ht hs
  obtain ⟨U, hu, hpu, hsub, R, hr, he⟩ := inverseBlock S O T p ho hp ht
  exact ⟨U, hu, hpu, hsub, R, hr, fun q hq y => he q hq y (.inl hs)⟩

theorem subspaceInverse : subspaceInverseType.{u,v,w} := by
  intro n a M _ S V W _ _ _ _ _ _ O T p K k ho hp ht him hdim
  obtain ⟨U, hu, hpu, hsub, R, hr, he⟩ := inverseBlock S O T p ho hp ht
  refine ⟨U, hu, hpu, hsub, R, hr, ?_⟩
  intro q hq y hy
  apply he q hq y
  right
  rw [him p hp, him q (hsub hq), hdim p hp, hdim q (hsub hq)]
  exact ⟨rfl, hy⟩

theorem glue : glueType.{u,v,w,z,t,l} := by
  classical
  intro n r a M _ S ι E _ _ _ B I U s J F _ _ A b ho hc hs he
  obtain ⟨ρ, hρ, hb, hf, hsum, hsub⟩ := Partition.smoothPartition S U ho hc
  let Y : I → ∀ p, E p := fun i p => ρ i p • s i p
  have hY (i : I) : SectionExtensionData.SmoothSection B (Y i) := by
    apply weighted_section_smooth B (s := s i) (hρ i) _ (hsub i)
    intro p hp
    obtain ⟨c, hc⟩ := B.covers p
    exact smoothAt_of_coordinates B (s := s i) c hc (hs i c p ⟨hp, hc⟩)
  have hsupport (i : I) : ModelData.sectionSupport (Y i) ⊆ tsupport (ρ i) := by
    apply closure_mono
    intro p hp
    by_contra hz
    exact hp (by simp [Y, show ρ i p = 0 from not_ne_iff.mp hz])
  have hX := section_finsum_smooth B Y hY (hf.subset hsupport)
  refine ⟨ρ, ⟨hρ, fun i p => (hb i p).1, hf, hsum⟩, hsub,
    fun p => ∑ᶠ i, Y i p, ?_, fun _ => rfl, ?_⟩
  · intro c p hp
    exact coordinates_smoothAt B (s := fun q => ∑ᶠ i, Y i q) c hp (hX p)
  intro p j
  have fin := hf.point_finite p
  have htot := hsum p
  rw [finsum_eq_sum_of_support_subset _ (s := fin.toFinset)
    (fun i hi => fin.mem_toFinset.mpr (subset_closure hi))] at htot
  change A p j (∑ᶠ i, Y i p) = b p j
  rw [finsum_eq_sum_of_support_subset _ (s := fin.toFinset)
    (fun i hi => fin.mem_toFinset.mpr (hsupport i (subset_closure (show Y i p ≠ 0 from hi)))), map_sum]
  calc
    _ = ∑ i ∈ fin.toFinset, ρ i p • b p j := by
      apply Finset.sum_congr rfl
      intro i hi
      change A p j (ρ i p • s i p) = _
      rw [map_smul, he i p (hsub i (fin.mem_toFinset.mp hi)) j]
    _ = b p j := by rw [← Finset.sum_smul, htot, one_smul]

end JointTopology.AffineLift
