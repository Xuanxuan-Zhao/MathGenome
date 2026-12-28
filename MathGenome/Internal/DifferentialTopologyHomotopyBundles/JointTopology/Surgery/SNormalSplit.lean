import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SNormalSplit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SStableNormal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DSubbundles
import Batteries.Tactic.OpenPrivate

namespace JointTopology.NormalSplit
open SmoothManifolds BundleData BundleOperationsData ConstantRankData
  TangentBundleData MetricSplittingData FrameData StableNormalDefs Filter Set
open scoped Topology
open private tangentChange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DSubbundles
noncomputable section
set_option maxHeartbeats 800000

variable {m n : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
  {S : Manifold m a X}

theorem trivial_exists (S : Manifold m a X) (n : ℕ) : Nonempty (TrivialBundle S n) := by
  let P : BundleOperations.CoordinatePresentation S n Unit (fun _ : X => Euclidean n) :=
    { domain := fun _ => univ
      isOpen_domain := fun _ => isOpen_univ
      covers := fun _ => ⟨(), trivial⟩
      coord := fun _ _ _ => LinearEquiv.refl ℝ _
      transition := fun _ _ _ => ContinuousLinearMap.id ℝ _
      transition_eq := fun _ _ _ _ _ _ => rfl
      smooth := fun _ _ p _ _ => VectorSmoothAt.const _ _ p }
  obtain ⟨D,h,hc⟩ := P.exists_bundle
  exact ⟨⟨D, h (), fun p => hc () p trivial⟩⟩

section
variable {r s : ℕ} {ι κ : Type} {E F : X → Type}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean s) F)]
  (A : BundleData.SmoothVectorBundle S r ι E) (B : BundleData.SmoothVectorBundle S s κ F)

theorem columns (L : SmoothBundleMorphism A B) : BundleDefs.IsMorphism A B L.linearMap := by
  intro i j k p hp
  have h := ConstantRankBundles.morphismMatrix_smoothAt A B L i j p hp.1 hp.2
  apply (h.clm_apply (VectorSmoothAt.const _ (Pi.single k 1) p)).congr
  have hi : IsOpen (A.baseSet i) := A.trivialization_baseSet i ▸ (A.trivialization i).open_baseSet
  have hj : IsOpen (B.baseSet j) := B.trivialization_baseSet j ▸ (B.trivialization j).open_baseSet
  filter_upwards [(hi.inter hj).mem_nhds hp] with x hx
  exact ConstantRankBundles.morphismMatrix_apply A B L i j x hx.1 hx.2 _

/-- Express the target of a smooth isomorphism in one global frame. -/
def inFrame (e : SmoothBundleIso A B) (D : TrivialBundle S s)
    (j : κ) (hj : ∀ p, p ∈ B.baseSet j)
    (C : ∀ p, F p ≃ₗ[ℝ] Euclidean s)
    (hc : ∀ p v, (B.trivialization j ⟨p,v⟩).2 = C p v) :
    letI := D.val.topology
    BundleDefs.Isomorphism A D.val.bundle := by
  letI := D.val.topology
  let L := fun p => (e.equiv p).trans (C p)
  have hf : BundleDefs.IsMorphism A D.val.bundle (fun p => (L p).toLinearMap) := by
    rintro i ⟨⟩ k p hp
    have h := columns A B ⟨fun p => (e.equiv p).toLinearMap, e.smooth⟩ i j k p ⟨hp.1,hj p⟩
    apply VectorSmoothAt.congr h
    filter_upwards with q
    rw [D.property.2, hc]
    rfl
  have hs := MetricSplittings.smooth_of_columns A D.val.bundle (fun p => (L p).toLinearMap)
    (by
      intro p
      obtain ⟨i,hi⟩ := A.covers p
      have hD : p ∈ D.val.bundle.baseSet () := by rw [D.property.1]; trivial
      exact ⟨i,(),hi,hD,fun k => hf i () k p ⟨hi,hD⟩⟩)
  exact ⟨L,hf,columns D.val.bundle A ⟨fun p => (L p).symm.toLinearMap,
    MetricSplittings.inverse_smooth A D.val.bundle L hs⟩⟩

theorem splitQuotient (d : SmoothBundleMorphism A B)
    (hinj : ∀ p, Function.Injective (d.linearMap p))
    (Q : QuotientData.SmoothQuotient.{0,0,0,0,0} B (fun p => (d.linearMap p).range) r)
    (j : κ) (hj : ∀ p, p ∈ B.baseSet j)
    (C : ∀ p, F p ≃ₗ[ℝ] Euclidean s)
    (hc : ∀ p v, (B.trivialization j ⟨p,v⟩).2 = C p v) :
    letI := Q.topology
    ∃ (V : DirectSumBundle A Q.bundle) (D : TrivialBundle S s),
    letI := V.space.topology
    letI := D.val.topology
    ∃ e : BundleDefs.Isomorphism V.space.bundle D.val.bundle,
    ∀ p : X, (∀ v, e.val p (v, 0) = C p (d.linearMap p v)) ∧
      (∀ z, (d.linearMap p).range.mkQ ((C p).symm (e.val p z)) = z.2) := by
  let := Q.topology
  let K := fun p => (d.linearMap p).range
  let q : SmoothBundleMorphism B Q.bundle :=
    ⟨QuotientData.quotientProjection (E := F) K, Q.projection_smooth⟩
  obtain ⟨t, ht, he⟩ := MetricSplittings.shortExact_splitting A B Q.bundle d q hinj
    (fun p => (K p).mkQ_surjective) (fun p => (Submodule.ker_mkQ (K p)).symm)
  obtain ⟨V⟩ := BundleOperations.exists_directSum A Q.bundle
  let := V.space.topology
  obtain ⟨e, heq⟩ := he V
  obtain ⟨D⟩ := trivial_exists S s
  let := D.val.topology
  refine ⟨V,D,inFrame V.space.bundle B e D j hj C hc, ?_⟩
  intro p
  constructor
  · intro v
    change C p (e.equiv p (v,0)) = C p (d.linearMap p v)
    rw [heq, map_zero, add_zero]
  · intro z
    change q.linearMap p ((C p).symm (C p (e.equiv p z))) = z.2
    rw [LinearEquiv.symm_apply_apply, heq, map_add]
    have hz : q.linearMap p (d.linearMap p z.1) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
    rw [hz, zero_add]
    exact LinearMap.congr_fun (ht p) z.2

end

theorem split : NormalSplitContracts.splitType := by
  intro m n a X _ S T std i hi
  have hc : fiberChart n ∈ T.smoothStructure.val := by
    rw [std]
    exact subset_maximalExtension (Frames.fiberAtlas_isContDiffAtlas n) (mem_singleton _)
  refine ⟨BundleOperations.exists_normal S T i hi, hc, ?_⟩
  intro N U R
  let := R.space.topology
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  let A := R.space.bundle
  let B := N.pullback.space.bundle
  let d : SmoothBundleMorphism A B := ⟨N.differential, by
    intro z
    let := N.sourceRealization.space.topology
    exact @manifoldContDiffAt_comp _ _ _ _ _ _ _ _ _ R.space.topology
      N.sourceRealization.space.topology N.pullback.space.topology _ _ _ _
      N.sourceRealization.space.bundle.totalManifold.smoothStructure.property.1.1
      _ _ _ (tangentChange R N.sourceRealization z) (N.differential_smooth _)⟩
  let j : TangentIndex T := ⟨fiberChart n,hc⟩
  have hj (p : X) : i p ∈ N.ambientRealization.space.bundle.baseSet j := by
    rw [N.ambientRealization.baseSet]
    exact mem_univ _
  have hb (p : X) : p ∈ B.baseSet j := by
    unfold B
    rw [N.pullback.baseSet]
    exact hj p
  let C := fun p => N.ambientTangent.fiberCoordinates.equiv (fiberChart n) hc (i p) (mem_univ _)
  have hC (p : X) (v : TangentSpace T (i p)) :
      (B.trivialization j ⟨p,v⟩).2 = C p v :=
    (N.pullback.coordinates j p (hj p) v).trans
      (N.ambientRealization.coordinates j (i p) (mem_univ _) v)
  exact splitQuotient A B d N.injective N.quotient j hb C hC

end
end JointTopology.NormalSplit
