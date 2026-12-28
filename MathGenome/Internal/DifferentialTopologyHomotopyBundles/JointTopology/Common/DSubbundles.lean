import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSubbundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Tangent
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings

namespace JointTopology.SubbundleResults
open SubbundleContracts SmoothManifolds BundleData BundleOperationsData
  ConstantRankData QuotientData MetricSplittingData BundleMetricData TangentData
  TangentBundleData DifferentialData
noncomputable section
universe u v w z t x y

theorem construct {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : BundleData.SmoothVectorBundle S r ι E) (K : ∀ p, Submodule ℝ (E p)) (k : ℕ)
    (h : IsSmoothSubbundle B k K) : Construction.{u,v,w,x,y} B K k := by
  have hf := BundleOperations.smoothSubbundle_of_adapted B K h
  exact ⟨h, hf, (MetricSplittings.subbundleCover B K h).exists_induced_bundle,
    QuotientBundles.exists_smoothQuotient B K k hf⟩

theorem constantRank : constantRankType.{u,v,w,z,t,x,y} := by
  intro n r s a M _ S ι κ E F _ _ _ _ _ _ B D L k h hr
  let A : SmoothBundleMorphism B D := ⟨L, MetricSplittings.smooth_of_columns B D L (by
    intro p
    obtain ⟨i,hi⟩ := B.covers p
    obtain ⟨j,hj⟩ := D.covers p
    exact ⟨i,j,hi,hj,fun l => h i j l p ⟨hi,hj⟩⟩)⟩
  obtain ⟨hk, hi, _⟩ := ConstantRankBundles.kernel_image_subbundles B D A k hr
  exact ⟨construct B _ _ hk, construct D _ _ hi⟩

theorem orthogonal : orthogonalType.{u,v,w,x,y} := by
  intro n r a M _ S ι E _ _ _ B g K k h Q
  let := Q.topology
  let A : SmoothBundleMorphism B Q.bundle := ⟨quotientProjection K, Q.projection_smooth⟩
  have hr (p : M) : Module.finrank ℝ (LinearMap.range (A.linearMap p)) = r-k := by
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective (A.linearMap p) from
      (K p).mkQ_surjective), finrank_top]
    exact (QuotientBundles.quotient_finrank B K k h p).2
  have ha : IsSmoothSubbundle B k K := by
    intro p
    have hk := (QuotientBundles.quotient_finrank B K k h p).1
    have ht := (ConstantRankBundles.kernel_image_subbundles B Q.bundle A (r-k) hr).1
    have he : (fun p => LinearMap.ker (A.linearMap p)) = K :=
      funext (QuotientBundles.quotientProjection_kernel K)
    rw [he, Nat.sub_sub_self hk] at ht
    exact ht p
  obtain ⟨H⟩ := MetricSplittings.orthogonal_splitting B g K k ha
  let := H.right.topology
  let e := fun p => ((K p).quotientEquivOfIsCompl _ (H.complementary p)).symm
  have hs : IsSmooth H.right.bundle.totalManifold Q.bundle.totalManifold
      (fun q => ⟨q.proj, e q.proj q.snd⟩) := by
    intro q
    exact manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (H.right_inclusion q) (Q.projection_smooth _)
  exact ⟨H, ⟨e,hs,MetricSplittings.inverse_smooth H.right.bundle Q.bundle e hs⟩,
    fun _ _ => rfl⟩

theorem immersion : immersionType.{u} := by
  intro m n a b P M _ _ T S i hi
  obtain ⟨U⟩ := SmoothManifolds.TangentBundle.exists_bundle T
  obtain ⟨V⟩ := SmoothManifolds.TangentBundle.exists_bundle S
  obtain ⟨R⟩ := BundleOperations.exists_tangentRealization T U
  obtain ⟨D⟩ := BundleOperations.exists_tangentRealization S V
  let := R.space.topology
  let := D.space.topology
  obtain ⟨W⟩ := BundleOperations.exists_pullback D.space.bundle T i hi.1
  let := W.space.topology
  obtain ⟨L,hL,_,hs⟩ := TangentResults.differential R D i hi.1
  have inj (p : P) : Function.Injective (L p) :=
    (MapClasses.smooth_tangent_invariants T S i hi.1 p (L p) (hL p)).2.1.mp (hi.2 p)
  let A : SmoothBundleMorphism R.space.bundle W.space.bundle :=
    ⟨L, BundleOperations.pullback_smooth_lift D.space.bundle W R.space.bundle.totalManifold
      Bundle.TotalSpace.proj (fun q => L q.proj q.snd) R.space.bundle.projection_smooth hs⟩
  have hr (p : P) : Module.finrank ℝ (LinearMap.range (A.linearMap p)) = m :=
    (LinearMap.finrank_range_of_inj (inj p)).trans (tangent_dimension T p).2
  have h := (ConstantRankBundles.kernel_image_subbundles _ _ A m hr).2.1
  obtain ⟨_,hf,_,⟨Q⟩⟩ := construct.{u,u,u,u,u} W.space.bundle _ m h
  exact ⟨⟨U,V,R,D,W,L,hL,inj,A.smooth,h,hf,Q⟩⟩


section
variable {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m a P} {S : Manifold n b M} {i : P → M}

private theorem tangentChange {U V : TangentBundleStructure S}
    (R : TangentRealization U) (D : TangentRealization V) :
    @IsSmooth _ _ _ R.space.topology _ _ _ D.space.topology
      (letI := R.space.topology; R.space.bundle.totalManifold)
      (letI := D.space.topology; D.space.bundle.totalManifold) id := by
  have hi : IsSmooth S S id := manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1
  obtain ⟨L,hL,_,hs⟩ := TangentResults.differential R D id hi
  have he : L = fun p => LinearMap.id := funext fun p =>
    (differential_exists S S id hi p).unique (hL p) (differential_id S p)
  rw [he] at hs
  exact hs

private def ambientSpace (A : NormalBundle T S i) :=
  letI := A.ambientRealization.space.topology
  A.pullback.space

private theorem changePullback (A B : NormalBundle T S i) :
    @IsSmooth _ _ _ (ambientSpace A).topology _ _ _ (ambientSpace B).topology
      (letI := (ambientSpace A).topology; (ambientSpace A).bundle.totalManifold)
      (letI := (ambientSpace B).topology; (ambientSpace B).bundle.totalManifold) id := by
  let := (ambientSpace A).topology
  let := B.ambientRealization.space.topology
  refine BundleOperations.pullback_smooth_lift B.ambientRealization.space.bundle B.pullback
    (ambientSpace A).bundle.totalManifold Bundle.TotalSpace.proj (fun q => q.snd)
    (ambientSpace A).bundle.projection_smooth ?_
  intro q
  let := A.ambientRealization.space.topology
  exact @manifoldContDiffAt_comp _ _ _ _ _ _ _ _ _ (ambientSpace A).topology
    A.ambientRealization.space.topology B.ambientRealization.space.topology _ _ _ _
    A.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
    _ _ _ (A.pullback.canonical_smooth q) (tangentChange A.ambientRealization B.ambientRealization _)

private def present {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {ι : Type u} (A : BundleSpace T n ι E) (K : ∀ p, Submodule ℝ (E p))
    (Q : @SmoothQuotient.{u,u,u,u,u} m n a P _ T ι E _ _ A.topology A.bundle K m) :
    Presentation T (n-m) E :=
  letI := A.topology
  ⟨K, ⟨Q.topology, Q.bundle⟩⟩

private theorem compareQuotients {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {ι : Type u} (A B : BundleSpace T n ι E) (K L : ∀ p, Submodule ℝ (E p))
    (Q : @SmoothQuotient.{u,u,u,u,u} m n a P _ T ι E _ _ A.topology A.bundle K m)
    (R : @SmoothQuotient.{u,u,u,u,u} m n a P _ T ι E _ _ B.topology B.bundle L m)
    (h : K = L)
    (hs : @IsSmooth _ _ _ A.topology _ _ _ B.topology
      (letI := A.topology; A.bundle.totalManifold)
      (letI := B.topology; B.bundle.totalManifold) id) :
    Comparable (present A K Q) (present B L R) := by
  let := A.topology
  let := Q.topology
  let := (letI := B.topology; R.topology)
  let e := fun p => Submodule.quotEquivOfEq (K p) (L p) (congrFun h p)
  let D := (present B L R).space
  let := D.topology
  have he : IsSmooth Q.bundle.totalManifold D.bundle.totalManifold
      (fun q => ⟨q.proj, e q.proj q.snd⟩) := by
    apply Q.descent_smooth D.bundle (fun p => (e p).toLinearMap)
    intro q
    let := B.topology
    exact @manifoldContDiffAt_comp _ _ _ _ _ _ _ _ _ A.topology B.topology D.topology _ _ _ _
      B.bundle.totalManifold.smoothStructure.property.1.1 _ _ _
      (hs q) (R.projection_smooth _)
  let iso : SmoothBundleIso Q.bundle D.bundle :=
    ⟨e, he, MetricSplittings.inverse_smooth Q.bundle D.bundle e he⟩
  exact ⟨iso, fun _ _ => rfl⟩

theorem comparison : comparisonType.{u} := by
  intro m n a b P M _ _ T S i hi A B
  let := A.ambientRealization.space.topology
  let := (ambientSpace A).topology
  refine compareQuotients (ambientSpace A) (ambientSpace B)
    (fun p => LinearMap.range (A.differential p))
    (fun p => LinearMap.range (B.differential p))
    A.quotient (letI := B.ambientRealization.space.topology
                letI := (ambientSpace B).topology
                B.quotient) ?_ (changePullback A B)
  exact funext fun p => congrArg LinearMap.range
    ((differential_exists T S i hi.1 p).unique (A.isDifferential p) (B.isDifferential p))

end
end
end JointTopology.SubbundleResults
