import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SNormalSplit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SStabilize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.WeakWhitney
import Batteries.Tactic.OpenPrivate

namespace JointTopology.StableData
open SmoothManifolds BundleOperationsData StableNormalDefs SStabilize
  RegularLevels DifferentialData BundleOperations
open private tangentChange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DSubbundles
noncomputable section
set_option maxHeartbeats 1000000

theorem existence : StableDataContracts.existence := by
  intro m a X _ S
  obtain ⟨i,him,hinj,_,hh⟩ := ProperWhitney.exists_proper_embedding S
  let A := RegularLevels.standardEuclideanManifold (2*m+1)
  have h := WeakWhitney.toSmoothImmersion S A i
    (RegularLevels.standardEuclideanManifold_standard _) him
  have hi : IsSmoothEmbedding S A i := ⟨h.1,hinj,h.2,hh⟩
  exact ⟨_,A,rfl,i,hi,exists_normal S A i hi⟩

theorem splitting : StableDataContracts.splitting := NormalSplit.split

section
variable {m p q : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
  {S : Manifold m a X} {ι κ : Type} {E F : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean q) F)]
  (B : BundleData.SmoothVectorBundle S p ι E)
  (C : BundleData.SmoothVectorBundle S q κ F)

theorem stableOfIso (e : BundleDefs.Isomorphism B C) : StablyEquivalent B C := by
  obtain ⟨R⟩ := trivialExists S 0
  let := R.val.topology
  obtain ⟨L⟩ := exists_directSum B R.val.bundle
  obtain ⟨K⟩ := exists_directSum C R.val.bundle
  let := L.space.topology
  let := K.space.topology
  refine ⟨0,0,R,R,L,K,isoOfRegular L.space.bundle K.space.bundle
    (fun x => (e.val x).prodCongr (LinearEquiv.refl ℝ _)) ?_⟩
  intro x f
  rw [regularSum B R.val.bundle L, regularSum C R.val.bundle K]
  exact and_congr (regularIso B C e x (fun y => (f y).1)) Iff.rfl

theorem stableOfComparison {r s : ℕ} (R : TrivialBundle S r) (U : TrivialBundle S s)
    (L : letI := U.val.topology; DirectSumBundle B U.val.bundle)
    (K : letI := R.val.topology; DirectSumBundle R.val.bundle C) :
    letI := R.val.topology
    letI := U.val.topology
    letI := L.space.topology
    letI := K.space.topology
    BundleDefs.Isomorphism L.space.bundle K.space.bundle → StablyEquivalent B C := by
  let := R.val.topology
  let := U.val.topology
  let := L.space.topology
  let := K.space.topology
  intro e
  obtain ⟨V⟩ := exists_directSum C R.val.bundle
  let := V.space.topology
  refine ⟨s,r,U,R,L,V,isoOfRegular L.space.bundle V.space.bundle
    (fun x => (e.val x).trans (LinearEquiv.prodComm ℝ _ _)) ?_⟩
  intro x f
  rw [← regularIso L.space.bundle K.space.bundle e x f,
    regularSum R.val.bundle C K, regularSum C R.val.bundle V]
  exact and_comm
end

theorem independence : StableDataContracts.independence := by
  intro m r s a X _ S A B ha hb i j hi hj I J
  let := I.ambientRealization.space.topology
  let := I.pullback.space.topology
  let := I.quotient.topology
  let := J.ambientRealization.space.topology
  let := J.pullback.space.topology
  let := J.quotient.topology
  let D := I.sourceRealization
  let := D.space.topology
  obtain ⟨_,_,h⟩ := NormalSplit.split ha hi
  obtain ⟨_,_,g⟩ := NormalSplit.split hb hj
  obtain ⟨L,R,e,_⟩ := h I D
  obtain ⟨K,U,f,_⟩ := g J D
  let := R.val.topology
  let := U.val.topology
  obtain ⟨V,W,⟨t⟩⟩ := compareSplittings I.quotient.bundle J.quotient.bundle
    D.space.bundle R U L K ⟨e⟩ ⟨f⟩
  exact stableOfComparison I.quotient.bundle J.quotient.bundle R U V W t

section
variable {m n s : ℕ} {a b : ModelKind} {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y]
  {S : Manifold m a X} {T : Manifold n b Y} {h : X → Y}
  {B : Manifold s .euclidean (Euclidean s)} {j : Y → Euclidean s}

private theorem tangentEquiv (hh : IsDiffeomorphism S T h) (p : X) :
    ∃ e : TangentSpace S p ≃ₗ[ℝ] TangentSpace T (h p),
      IsDifferential S T h p e.toLinearMap := by
  obtain ⟨hf,g,hg,l,r⟩ := hh
  exact differential_diffeomorph S T ⟨⟨h,g,l,r⟩,hf,hg⟩ p

theorem precomposeEmbedding (hh : IsDiffeomorphism S T h)
    (hj : IsSmoothEmbedding T B j) : IsSmoothEmbedding S B (j ∘ h) := by
  have hs : IsSmooth S B (j ∘ h) :=
    manifoldContDiff_comp ⊤ _ _ _ T.smoothStructure.property.1.1 h j hh.1 hj.1
  obtain ⟨g,hg,l,r⟩ := hh.2
  refine ⟨hs,hj.2.1.comp l.injective,?_,?_⟩
  · intro p
    obtain ⟨e,he⟩ := tangentEquiv hh p
    obtain ⟨d,hd,_⟩ := differential_exists T B j hj.1 (h p)
    have inj := (MapClasses.smooth_tangent_invariants T B j hj.1 _ d hd).2.1.mp
      (hj.2.2.1 (h p))
    have hc := differential_comp S T B h j hh.1 hj.1 p _ _ he hd
    exact (MapClasses.smooth_tangent_invariants S B _ hs p _ hc).2.1.mpr
      (inj.comp e.injective)
  · obtain ⟨u,hu⟩ := hj.2.2.2
    let v : X ≃ₜ Y := ⟨⟨h,g,l,r⟩,smoothMap_continuous S T h hh.1,
      smoothMap_continuous T S g hg⟩
    have eq : Set.range j = Set.range (j ∘ h) := by
      ext z
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨g y,congrArg j (r y)⟩
      · rintro ⟨x,rfl⟩
        exact ⟨h x,rfl⟩
    exact ⟨(v.trans u).trans (Homeomorph.setCongr eq),fun x => hu (h x)⟩

private theorem rangeEq (hh : IsDiffeomorphism S T h)
    (hj : IsSmoothEmbedding T B j) (J : StableNormalDefs.NormalBundle hj)
    (hk : IsSmoothEmbedding S B (j ∘ h)) (K : StableNormalDefs.NormalBundle hk) (p : X) :
    (K.differential p).range = (J.differential (h p)).range := by
  obtain ⟨e,he⟩ := tangentEquiv hh p
  have hc := differential_comp S T B h j hh.1 hj.1 p _ _ he (J.isDifferential (h p))
  rw [(differential_exists S B _ hk.1 p).unique (K.isDifferential p) hc]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e x,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨e.symm y, congrArg (J.differential (h p)) (e.apply_symm_apply y)⟩

private theorem quotientIso {E : Y → Type}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    {ι κ : Type}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean s) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean s) (fun x => E (h x)))]
    (A : BundleData.SmoothVectorBundle S s ι (fun x => E (h x)))
    (C : BundleData.SmoothVectorBundle T s κ E)
    (L : ∀ x, Submodule ℝ (E (h x))) (R : ∀ y, Submodule ℝ (E y))
    (Q : QuotientData.SmoothQuotient.{0,0,0,0,0} A L m)
    (U : QuotientData.SmoothQuotient.{0,0,0,0,0} C R n)
    (eq : ∀ x, L x = R (h x))
    (lift : IsSmooth A.totalManifold C.totalManifold (fun q => ⟨h q.proj,q.snd⟩)) :
    letI := Q.topology
    letI := U.topology
    ∀ P : PullbackBundle U.bundle S h,
      letI := P.space.topology
      Nonempty (BundleDefs.Isomorphism Q.bundle P.space.bundle) := by
  let := Q.topology
  let := U.topology
  intro P
  let := P.space.topology
  let e := fun p => Submodule.quotEquivOfEq (L p) (R (h p)) (eq p)
  have hs : IsSmooth Q.bundle.totalManifold P.space.bundle.totalManifold
      (fun q => ⟨q.proj,e q.proj q.snd⟩) := by
    apply Q.descent_smooth P.space.bundle (fun p => (e p).toLinearMap)
    refine pullback_smooth_lift U.bundle P A.totalManifold Bundle.TotalSpace.proj
      (fun q => QuotientData.quotientProjection (E := E) R (h q.proj) q.snd)
      A.projection_smooth ?_
    intro q
    exact manifoldContDiffAt_comp C.totalManifold.smoothStructure.property.1.1
      (lift q) (U.projection_smooth _)
  exact ⟨e,NormalSplit.columns Q.bundle P.space.bundle ⟨fun p => (e p).toLinearMap,hs⟩,
    NormalSplit.columns P.space.bundle Q.bundle ⟨fun p => (e p).symm.toLinearMap,
      MetricSplittings.inverse_smooth Q.bundle P.space.bundle e hs⟩⟩

/-- Identity on ambient vectors descends along the equality of derivative images. -/
theorem normalPullback (hh : IsDiffeomorphism S T h)
    (hj : IsSmoothEmbedding T B j) (J : StableNormalDefs.NormalBundle hj)
    (hk : IsSmoothEmbedding S B (j ∘ h)) (K : StableNormalDefs.NormalBundle hk) :
    letI := J.ambientRealization.space.topology
    letI := J.pullback.space.topology
    letI := J.quotient.topology
    letI := K.ambientRealization.space.topology
    letI := K.pullback.space.topology
    letI := K.quotient.topology
    ∀ P : PullbackBundle J.quotient.bundle S h,
      letI := P.space.topology
      Nonempty (BundleDefs.Isomorphism K.quotient.bundle P.space.bundle) := by
  let := J.ambientRealization.space.topology
  let := J.pullback.space.topology
  let := J.quotient.topology
  let := K.ambientRealization.space.topology
  let := K.pullback.space.topology
  let := K.quotient.topology
  intro P
  let := P.space.topology
  let D := K.pullback.space.bundle
  have lift : letI := J.ambientRealization.space.topology; IsSmooth D.totalManifold J.pullback.space.bundle.totalManifold
      (fun q => ⟨h q.proj,q.snd⟩) := by
    let := J.ambientRealization.space.topology
    refine pullback_smooth_lift J.ambientRealization.space.bundle J.pullback D.totalManifold
      (h ∘ Bundle.TotalSpace.proj) (fun q => q.snd)
      (manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 _ _
        D.projection_smooth hh.1) ?_
    intro q
    let := K.ambientRealization.space.topology
    exact @manifoldContDiffAt_comp _ _ _ _ _ _ _ _ _ K.pullback.space.topology
      K.ambientRealization.space.topology J.ambientRealization.space.topology _ _ _ _
      K.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1 _ _ _
      (K.pullback.canonical_smooth q) (tangentChange K.ambientRealization J.ambientRealization _)
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean s)
      (fun x => TangentData.TangentSpace B (j (h x)))) := K.pullback.space.topology
  exact quotientIso (h := h) (E := fun y => TangentData.TangentSpace B (j y)) D
    (letI := J.ambientRealization.space.topology; J.pullback.space.bundle)
    (fun p => (K.differential p).range) (fun y => (J.differential y).range)
    K.quotient (letI := J.ambientRealization.space.topology; J.quotient)
    (rangeEq hh hj J hk K) lift P
end

theorem naturality : StableDataContracts.naturality := by
  intro m n r s a b X Y _ _ S T h hh A B ha hb i j hi hj I J
  let := I.ambientRealization.space.topology
  let := I.pullback.space.topology
  let := I.quotient.topology
  let := J.ambientRealization.space.topology
  let := J.pullback.space.topology
  let := J.quotient.topology
  refine ⟨exists_pullback J.quotient.bundle S h hh.1, ?_⟩
  intro P
  let := P.space.topology
  have hk := precomposeEmbedding hh hj
  obtain ⟨K⟩ := (NormalSplit.split hb hk).1
  let := K.ambientRealization.space.topology
  let := K.pullback.space.topology
  let := K.quotient.topology
  obtain ⟨e⟩ := normalPullback hh hj J hk K P
  exact stableTrans I.quotient.bundle K.quotient.bundle P.space.bundle
    (independence (ha := ha) (hb := hb) (hi := hi) (hj := hk) I K)
    (stableOfIso K.quotient.bundle P.space.bundle e)

end
end JointTopology.StableData
