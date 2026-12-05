import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionConormalSequence
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalSequence
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CotangentBundles
import Batteries.Tactic.OpenPrivate

/-! Dualization of the smooth normal sequence. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Geo06.ImmersionConormalSequence

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ConstantRankData SmoothManifolds.CovectorData
open Specs.Geo06.ImmersionNormalSequence Specs.Geo06.ImmersionConormalSequence
open Specs.Geo06.TangentDifferential (differentialValue)
open Set

section PullbackDual

variable {m n r : ℕ} {a b : ModelKind} {P : Type*} {M : Type*}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : SmoothManifold m a P} {S : SmoothManifold n b M}
  {ι : Type*} {E : M → Type*} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {f : P → M}
  (F : PullbackBundle B T f)

private theorem pullback_frame (j : ι) (p : P) (hp : f p ∈ B.baseSet j) (v : Euclidean r) :
    letI := F.space.topology
    (F.space.bundle.trivialization j).symm p v = (B.trivialization j).symm (f p) v := by
  let := F.space.topology
  have hFp : p ∈ F.space.bundle.baseSet j := by
    rw [F.baseSet]
    exact hp
  let Fp := Geo06.SmoothBundleOperations.fiberCoordinates F.space.bundle j p hFp
  let Bp := Geo06.SmoothBundleOperations.fiberCoordinates B j (f p) hp
  change Fp.symm v = Bp.symm v
  apply Bp.injective
  calc
    Bp (Fp.symm v) = Fp (Fp.symm v) := (F.coordinates j p hp (Fp.symm v)).symm
    _ = v := Fp.apply_symm_apply v
    _ = Bp (Bp.symm v) := (Bp.apply_symm_apply v).symm

private def pulledDual (D : DualBundle B) :
    letI := F.space.topology
    letI := D.space.topology
    PullbackBundle D.space.bundle T f → DualBundle F.space.bundle := by
  letI := F.space.topology
  letI := D.space.topology
  intro G
  refine { space := G.space, baseSet := ?_, coordinates := ?_ }
  · intro j
    rw [G.baseSet, D.baseSet, F.baseSet]
  · intro j p hp lam k
    have hf : f p ∈ B.baseSet j := by
      simpa only [F.baseSet, mem_preimage] using hp
    have hD : f p ∈ D.space.bundle.baseSet j := by
      rw [D.baseSet]
      exact hf
    rw [G.coordinates j p hD lam, D.coordinates j (f p) hf lam k, pullback_frame F j p hf]

end PullbackDual

theorem pullback_dual : pullback_dualType := by
  intro m n r a b P M _ _ T S ι E _ _ _ B f F D G
  exact ⟨pulledDual F D G, rfl⟩

section InducedSubbundle

open Bundle SmoothManifolds.FrameData

variable {d r k : ℕ} {a : ModelKind} {P : Type*} [TopologicalSpace P]
  {T : SmoothManifold d a P} {ι κ : Type*} {E F : P → Type*}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (TotalSpace (Euclidean k) E)]
  [TopologicalSpace (TotalSpace (Euclidean r) F)]
  {B : SmoothVectorBundle T k ι E} {D : SmoothVectorBundle T r κ F}
  {K : ∀ p, Submodule ℝ (F p)}

/-- In the induced charts, the factor through the subbundle is obtained by
reading the first k coefficients of the ambient adapted frame. -/
private theorem identify_with_subbundle (A : SmoothBundleMorphism B D)
    (hK : IsSmoothSubbundle D k K) (e : ∀ p, E p ≃ₗ[ℝ] K p)
    (he : ∀ p v, (e p v).val = A.linearMap p v) :
    ∃ V : BundleSpace T k P (fun p => K p),
      letI := V.topology
      IsSmoothMap B.totalManifold V.bundle.totalManifold
        (fun q => (⟨q.proj, e q.proj q.snd⟩ : TotalSpace (Euclidean k) (fun p => K p))) ∧
      IsSmoothMap V.bundle.totalManifold B.totalManifold
        (fun q => (⟨q.proj, (e q.proj).symm q.snd⟩ : TotalSpace (Euclidean k) E)) ∧
      IsSmoothMap V.bundle.totalManifold D.totalManifold
        (fun q => (⟨q.proj, q.snd.val⟩ : TotalSpace (Euclidean r) F)) := by
  let cover := SmoothManifolds.MetricSplittings.subbundleCover D K hK
  obtain ⟨V, hbase, hcoord⟩ :=
    SmoothManifolds.BundleOperations.CoordinatePresentation.exists_bundle cover.presentation
  let := V.topology
  have hforward : IsSmoothMap B.totalManifold V.bundle.totalManifold
      (fun q => (⟨q.proj, e q.proj q.snd⟩ : TotalSpace (Euclidean k) (fun p => K p))) := by
    intro q
    let j := q.proj
    have hj : q.proj ∈ cover.domain j := cover.mem_domain j
    let mapA (y : TotalSpace (Euclidean k) E) : TotalSpace (Euclidean r) F :=
      ⟨y.proj, A.linearMap y.proj y.snd⟩
    have ha := SmoothManifolds.Frames.frameAnalysis_smooth D (cover.domain j)
      (cover.isOpen_domain j) (cover.frame j) (mapA q) hj
    have hc := SmoothManifolds.manifoldContDiffAt_comp D.totalManifold.smoothStructure.property.1.1
      (A.smooth q) ha
    have hv := (SmoothManifolds.Frames.trivialAtlas_snd_smooth D _).comp
      (SmoothManifolds.Frames.trivialAtlas_isContDiffAtlas D).1 hc
    let first : Euclidean r →L[ℝ] Euclidean k :=
      ContinuousLinearMap.pi (fun l : Fin k => ContinuousLinearMap.proj (l.castLE (cover.rank_le j)))
    apply Geo06.SmoothBundleOperations.smoothAt_from_trivialization V.bundle
      B.totalManifold.smoothStructure.property.1 j ((hbase j).symm ▸ hj)
      (B.projection_smooth q)
      (SmoothManifolds.FrameData.VectorSmoothAt.postcomp hv first.contDiff)
      (fun _ => rfl)
    filter_upwards [(B.projection_smooth q).1.preimage_mem_nhds
      ((cover.isOpen_domain j).mem_nhds hj)] with y hy
    rw [hcoord j y.proj hy]
    change cover.coord j y.proj hy (e y.proj y.snd) =
      first (frameAnalysis (cover.frame j) (mapA y)).2
    rw [SmoothManifolds.Frames.frameAnalysis_of_mem D _ _ _ (mapA y) hy]
    funext l
    change ((cover.frame j).basis ⟨y.proj, hy⟩).equivFun
      (e y.proj y.snd).val (l.castLE (cover.rank_le j)) =
      ((cover.frame j).basis ⟨y.proj, hy⟩).equivFun
        (A.linearMap y.proj y.snd) (l.castLE (cover.rank_le j))
    rw [he]
  have hinverse := SmoothManifolds.MetricSplittings.inverse_smooth B V.bundle e hforward
  refine ⟨V, hforward, hinverse, ?_⟩
  intro q
  have hcomp := SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
    (hinverse q) (A.smooth ⟨q.proj, (e q.proj).symm q.snd⟩)
  have heq :
      (fun z : TotalSpace (Euclidean k) (fun p => K p) =>
        (⟨z.proj, A.linearMap z.proj ((e z.proj).symm z.snd)⟩ : TotalSpace (Euclidean r) F)) =
      (fun z => ⟨z.proj, z.snd.val⟩) := by
    funext z
    rw [← he, LinearEquiv.apply_symm_apply]
  exact heq ▸ hcomp

end InducedSubbundle

private theorem dual_quotient_exact {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (d : V →ₗ[ℝ] W) (hd : Function.Injective d) :
    Function.Injective (LinearMap.range d).mkQ.dualMap ∧
      LinearMap.range (LinearMap.range d).mkQ.dualMap = (LinearMap.range d).dualAnnihilator ∧
      LinearMap.ker d.dualMap = (LinearMap.range d).dualAnnihilator ∧ Function.Surjective d.dualMap :=
  ⟨LinearMap.dualMap_injective_of_surjective (LinearMap.range d).mkQ_surjective,
    (LinearMap.range d).range_dualMap_mkQ_eq, LinearMap.ker_dualMap_eq_dualAnnihilator_range d,
    LinearMap.dualMap_surjective_of_injective hd⟩

private theorem surjective_kernel {d r s : ℕ} {a : ModelKind} {P : Type*}
    [TopologicalSpace P] {T : SmoothManifold d a P} {ι κ : Type*} {E F : P → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean s) F)]
    {B : SmoothVectorBundle T r ι E} {D : SmoothVectorBundle T s κ F}
    (A : SmoothBundleMorphism B D) (K : ∀ p, Submodule ℝ (E p))
    (hker : ∀ p, LinearMap.ker (A.linearMap p) = K p)
    (hsurj : ∀ p, Function.Surjective (A.linearMap p)) : IsSmoothSubbundle B (r - s) K := by
  have hrank (p : P) : Module.finrank ℝ (LinearMap.range (A.linearMap p)) = s := by
    obtain ⟨j, hj⟩ := D.covers p
    rw [LinearMap.range_eq_top.mpr (hsurj p), finrank_top]
    exact (Geo06.SmoothBundleOperations.fiberCoordinates D j p hj).finrank_eq.trans
      (Module.finrank_fin_fun ℝ)
  exact funext hker ▸
    (Geo06.ConstantRankBundleMorphisms.kernel_image_subbundles B D A s hrank).1

section QuotientDual

universe u

variable {m n : ℕ} {a b : ModelKind} {P M : Type u}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : SmoothManifold m a P} {S : SmoothManifold n b M} {i : P → M}
  (B : NormalBundle T S i)

private def quotientDualMorphism :
    letI := B.ambientRealization.space.topology
    letI := B.pullback.space.topology
    letI := normalTopology B
    ∀ (C : DualBundle B.ambientRealization.space.bundle) (Q : DualBundle B.quotient.bundle),
      letI := C.space.topology
      letI := Q.space.topology
      ∀ F : PullbackBundle C.space.bundle T i,
        letI := F.space.topology
        SmoothBundleMorphism Q.space.bundle F.space.bundle := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := normalTopology B
  intro C Q F
  let := C.space.topology
  let := Q.space.topology
  let := F.space.topology
  let π : SmoothBundleMorphism B.pullback.space.bundle B.quotient.bundle :=
    ⟨normalProjection B, B.quotient.projection_smooth⟩
  exact ⟨fun p => (normalProjection B p).dualMap,
    SmoothManifolds.MetricSplittings.dual_map_smooth _ _ π (pulledDual B.pullback C F) Q⟩

private theorem normal_fiber_exact (p : P) :
    Function.Injective (normalProjection B p).dualMap ∧
      LinearMap.range (normalProjection B p).dualMap = (normalImage B p).dualAnnihilator ∧
      LinearMap.ker (B.differential p).dualMap = (normalImage B p).dualAnnihilator ∧
      Function.Surjective (B.differential p).dualMap := by
  exact @dual_quotient_exact (TangentSpace T p) (TangentSpace S (i p))
    inferInstance inferInstance inferInstance inferInstance (B.differential p) (B.injective p)

end QuotientDual

open private differential_agrees from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalSequence

theorem conormal_exact : conormal_exactType := by
  intro m n a b P M _ _ T S i _ _ hi himm
  have hNormal : Nonempty (NormalBundle T S i) :=
    Geo06.ImmersionNormalBundle.exists_normal T S i hi himm
  let B := Classical.choice hNormal
  have hdiff (p : P) : B.differential p = differentialValue T S i hi p :=
    differential_agrees T S i hi p _ (B.isDifferential p)
  refine ⟨B, ?_⟩
  let := B.ambientRealization.space.topology
  let := B.sourceRealization.space.topology
  let := B.pullback.space.topology
  let := normalTopology B
  let C₀ : DualBundle B.ambientRealization.space.bundle :=
    Classical.choice (Geo06.SmoothBundleOperations.exists_dual B.ambientRealization.space.bundle)
  let D₀ : DualBundle B.sourceRealization.space.bundle :=
    Classical.choice (Geo06.SmoothBundleOperations.exists_dual B.sourceRealization.space.bundle)
  let Q : DualBundle B.quotient.bundle :=
    Classical.choice (Geo06.SmoothBundleOperations.exists_dual B.quotient.bundle)
  refine ⟨C₀, D₀, Q, ?_⟩
  let C : CotangentBundle S := ⟨B.ambientTangent, B.ambientRealization, C₀⟩
  let D : CotangentBundle T := ⟨B.sourceTangent, B.sourceRealization, D₀⟩
  let := (cotangentSpace C).topology
  let := (cotangentSpace D).topology
  let := Q.space.topology
  let F : Specs.Geo06.CotangentBundles.PulledCotangent S T C i :=
    Classical.choice (Geo06.SmoothBundleOperations.exists_pullback (cotangentSpace C).bundle T i hi)
  refine ⟨F, ?_⟩
  let := F.space.topology
  have hPullback : ∃ R : SmoothBundleMorphism F.space.bundle (cotangentSpace D).bundle,
      ∀ p, R.linearMap p = (differentialValue T S i hi p).dualMap :=
    Geo06.CotangentBundles.pullback_morphism S T C D i hi F
  let R := hPullback.choose
  have hR := hPullback.choose_spec
  let L : SmoothBundleMorphism Q.space.bundle F.space.bundle := quotientDualMorphism B C₀ Q F
  have hL (p : P) : L.linearMap p = (normalProjection B p).dualMap := rfl
  refine ⟨L, R, hdiff, hL, hR, ?_⟩
  have hR' (p : P) : R.linearMap p = (B.differential p).dualMap :=
    (hR p).trans (congrArg LinearMap.dualMap (hdiff p).symm)
  have hExact (p : P) : Function.Injective (L.linearMap p) ∧
      LinearMap.range (L.linearMap p) = (normalImage B p).dualAnnihilator ∧
      LinearMap.ker (R.linearMap p) = (normalImage B p).dualAnnihilator ∧
      Function.Surjective (R.linearMap p) := by
    rw [hL p, hR' p]
    exact normal_fiber_exact B p
  have hK := surjective_kernel R (fun p => (normalImage B p).dualAnnihilator)
    (fun p => (hExact p).2.2.1) (fun p => (hExact p).2.2.2)
  refine ⟨hExact, hK, ?_⟩
  let e (p : P) : Module.Dual ℝ (NormalFiber B p) ≃ₗ[ℝ] (normalImage B p).dualAnnihilator :=
    @Submodule.dualQuotEquivDualAnnihilator ℝ (TangentSpace S (i p))
      inferInstance inferInstance inferInstance (normalImage B p)
  refine (identify_with_subbundle L hK e (fun _ _ => rfl)).elim ?_
  intro V hV
  exact ⟨V, e, fun _ _ => rfl, hV⟩

end Geo06.ImmersionConormalSequence
