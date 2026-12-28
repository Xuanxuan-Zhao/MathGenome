import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tangent
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics

namespace JointTopology.TangentResults
open TangentContracts SmoothManifolds BundleData BundleOperationsData
  TangentBundleData DifferentialData FrameData Filter Set
open scoped Topology
noncomputable section
universe u v w

theorem tangent : tangentType.{u} :=
  ⟨SmoothManifolds.TangentBundle.exists_bundle, BundleOperations.exists_tangentRealization⟩

theorem cotangent : cotangentType.{u} := BundleOperations.exists_cotangent

theorem normal : normalType.{u} := BundleOperations.exists_normal

theorem metric : metricType.{u,v,w} := BundleMetrics.exists_smoothFiberMetric

private theorem inverseFrame {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {B : TangentBundleStructure S} (R : TangentRealization B)
    (c : TangentIndex S) (p : M) (hp : p ∈ c.val.source) (v : Euclidean m) :
    letI := R.space.topology
    (R.space.bundle.trivialization c).symm p v =
      (B.fiberCoordinates.equiv c.val c.property p hp).symm v := by
  let := R.space.topology
  have h : p ∈ R.space.bundle.baseSet c := by rwa [R.baseSet]
  apply (B.fiberCoordinates.equiv c.val c.property p hp).injective
  rw [LinearEquiv.apply_symm_apply, ← R.coordinates c p hp]
  exact (R.space.bundle.fiberCoordinates c p h).apply_symm_apply v

theorem coordinates : coordinatesType.{u} := by
  intro m a M _ S C
  let := C.realization.space.topology
  let := C.dual.space.topology
  intro c p hp l j
  have h : p ∈ C.realization.space.bundle.baseSet c := by rwa [C.realization.baseSet]
  rw [C.dual.coordinates c p h l j, inverseFrame C.realization c p hp]

theorem interpolate : interpolateType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g h t ht hb
  refine ⟨{ form := fun p => (1 - t p) • g.form p + t p • h.form p
            symmetric := ?_
            positive := ?_
            smooth := ?_ }, fun _ _ _ => rfl⟩
  · intro p x y
    change (1 - t p) * g.form p x y + t p * h.form p x y =
      (1 - t p) * g.form p y x + t p * h.form p y x
    rw [g.symmetric p x y, h.symmetric p x y]
  · intro p x hx
    change 0 < (1 - t p) * g.form p x x + t p * h.form p x x
    rcases (hb p).1.eq_or_lt with he | hl
    · rw [← he, sub_zero, one_mul, zero_mul, add_zero]
      exact g.positive p x hx
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (hb p).2) (g.positive p x hx).le)
      (mul_pos hl (h.positive p x hx))
  · intro i j k p hp
    have ht' : VectorSmoothAt S.smoothStructure.val t p := ht p trivial
    have hg := (scalarContDiffAt_iff (⊤ : ℕ∞) S.smoothStructure.val _ p).mpr (g.smooth i j k p hp)
    have hh := (scalarContDiffAt_iff (⊤ : ℕ∞) S.smoothStructure.val _ p).mpr (h.smooth i j k p hp)
    have hs := (scalarContDiffAt_iff (⊤ : ℕ∞) S.smoothStructure.val _ p).mpr (show ContinuousAt t p ∧ _ from ht p trivial)
    have hsub := ht'.postcomp (h := fun x => 1 - x) (contDiff_const.sub contDiff_id)
    exact (scalarContDiffAt_iff (⊤ : ℕ∞) S.smoothStructure.val _ p).mp
      (ScalarContDiffAt.add (ScalarContDiffAt.mul ((scalarContDiffAt_iff (⊤ : ℕ∞) S.smoothStructure.val _ p).mpr hsub) hg)
        (ScalarContDiffAt.mul hs hh))

theorem differential : differentialType.{u} := by
  intro m n a b M N _ _ S T B D R Q f hf
  let := R.space.topology
  let := Q.space.topology
  let := B.topology
  let := D.topology
  let L := SmoothManifolds.differential S T f hf
  have ht : IsSmooth R.space.bundle.totalManifold Q.space.bundle.totalManifold
      (fun z => ⟨f z.proj, L z.proj z.snd⟩) := by
    have h := SmoothManifolds.TangentBundle.map_smooth S T B D f hf L
      (differential_spec S T f hf)
    have h' := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ B.manifold.smoothStructure.property.1.1
      (fun z : Bundle.TotalSpace (Euclidean m) (TangentSpace S) =>
        (⟨z.proj,z.snd⟩ : TangentBundleData.TotalSpace S))
      (TangentBundleData.totalMap S T f L) R.smooth_to_original h
    exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ D.manifold.smoothStructure.property.1.1
      (fun z : Bundle.TotalSpace (Euclidean m) (TangentSpace S) =>
        (⟨f z.proj,L z.proj z.snd⟩ : TangentBundleData.TotalSpace T))
      (fun z : TangentBundleData.TotalSpace T =>
        (⟨z.1,z.2⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace T)))
      h' Q.smooth_from_original
  refine ⟨L, differential_spec S T f hf, ⟨hf, ?_⟩, ht⟩
  intro i j k p hp
  let A := R.space.bundle
  let z : M → Bundle.TotalSpace (Euclidean m) (TangentSpace S) :=
    fun q => ⟨q, (A.trivialization i).symm q (Pi.single k 1)⟩
  have hz : ManifoldSmoothAt S.smoothStructure.val A.totalManifold.smoothStructure.val z p := by
    apply Frames.smoothAt_from_trivialization A S.smoothStructure.property.1 i hp.1
      (manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1 p)
      (VectorSmoothAt.const _ (Pi.single k 1) p) (fun _ => rfl)
    have ho : IsOpen (A.baseSet i) := (A.trivialization_baseSet i) ▸ (A.trivialization i).open_baseSet
    filter_upwards [ho.mem_nhds hp.1] with q hq
    exact (A.fiberCoordinates i q hq).apply_symm_apply _
  have hv := Frames.trivializationCoordinates_smoothAt Q.space.bundle j
    ⟨f p, L p (z p).snd⟩ hp.2
  exact (hv.comp (g := fun q : Bundle.TotalSpace (Euclidean m) (TangentSpace S) =>
    ⟨f q.proj, L q.proj q.snd⟩) (x := z p) Q.space.bundle.totalManifold.smoothStructure.property.1.1
    (ht (z p))).comp (g := z) (x := p) A.totalManifold.smoothStructure.property.1.1 hz

/-- Evaluation on the germ of f gives a section whose components are the
partial derivatives of any local smooth extension, also at the face. -/
theorem scalar : scalarType.{u} := by
  intro m a M _ S C f hf
  let := C.realization.space.topology
  let := C.dual.space.topology
  let g : ∀ p, SmoothGerm S p := fun p =>
    ⟨Germ.ofFun f, (mem_smoothGermAlgebra_iff S p _).mpr
      ⟨f, (scalarContDiffAt_iff _ _ _ _).mpr (hf p trivial), rfl⟩⟩
  let df : ∀ p, CotangentFiber S p := fun p =>
    { toFun := fun v => v.val (g p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨df, ?_, fun p => ⟨g p, rfl, fun _ => rfl⟩⟩
  intro c p hp
  rw [C.dual.baseSet, C.realization.baseSet] at hp
  obtain ⟨U, hU, hpU, F, hF, he⟩ := (hf p trivial).2 c.val c.property hp
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp he
  apply VectorSmoothAt.pi
  intro j
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen hU (by simp)
  apply BundleOperations.vectorSmoothAt_of_chart S _ p c.val c.property hp U hU hpU
    (fun z => fderiv ℝ F z (Pi.single j 1)) (hd.clm_apply contDiffOn_const)
  filter_upwards [c.val.open_source.mem_nhds hp, hV.mem_nhds hpV,
    (continuous_subtype_val.continuousAt.comp (c.val.continuousAt hp)).preimage_mem_nhds
      (hU.mem_nhds hpU)] with q hq hqV hqU
  rw [coordinates C c q hq (df q) j]
  let E := C.tangent.fiberCoordinates.equiv c.val c.property q hq
  let v := E.symm (Pi.single j 1)
  obtain ⟨xs, _, _, hxs, _, _, hformula⟩ := coordinate_tangent_model S q c.val c.property hq
  obtain ⟨ys, hys, hE⟩ := C.tangent.fiberCoordinates.isCoordinates c.val c.property q hq
  have hv (i : Fin m) : v.val (xs i) = (Pi.single j 1 : Euclidean m) i := by
    have hxy : xs i = ys i := Subtype.ext ((hxs i).trans (hys i).symm)
    rw [hxy, ← hE v i]
    exact congrFun (E.apply_symm_apply _) i
  have hrep : (fun y => F (c.val y).val) =ᶠ[𝓝 q] f :=
    Filter.mem_of_superset (hV.mem_nhds hqV) hVsub
  change fderiv ℝ F (c.val q).val (Pi.single j 1) = v.val (g q)
  rw [hformula v (g q) F ⟨⟨U,hU,hqU,hF⟩, Germ.coe_eq.mpr hrep⟩]
  simp [hv, Pi.single_apply]

end
end JointTopology.TangentResults
