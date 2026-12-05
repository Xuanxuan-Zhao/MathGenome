import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedEuclideanTangent
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentFunctor
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.EmbeddedComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations

namespace Geo06.EmbeddedEuclideanTangent

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.TangentBundleData (TangentBundleStructure)
open _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.EmbeddedData _root_.SmoothManifolds.FrameData
open Specs.Geo06.EmbeddedEuclideanTangent
open Specs.Geo06.TangentDifferential (differentialValue)
open Bundle Set Filter
open scoped Topology

set_option linter.style.haveILetI false

theorem embedded_tangent_comparison : embedded_tangent_comparisonType :=
  SmoothManifolds.embedded_tangent_comparison

theorem embedded_image_independent : embedded_image_independentType :=
  SmoothManifolds.embedded_image_independent

theorem embedded_boundary_tangent : embedded_boundary_tangentType :=
  SmoothManifolds.embedded_boundary_tangent

theorem exists_euclideanProductBundle : exists_euclideanProductBundleType := by
  intro n a M _ S N
  let C : SmoothManifolds.BundleOperations.CoordinatePresentation S N Unit
      (fun _ => Euclidean N) := {
    domain := fun _ => univ
    isOpen_domain := fun _ => isOpen_univ
    covers := fun p => ⟨(), mem_univ p⟩
    coord := fun _ _ _ => LinearEquiv.refl ℝ _
    transition := fun _ _ _ => ContinuousLinearMap.id ℝ _
    transition_eq := fun _ _ _ _ _ _ => rfl
    smooth := fun _ _ p _ _ => VectorSmoothAt.const _ _ p }
  obtain ⟨B, hbase, hcoords⟩ := C.exists_bundle
  exact ⟨⟨B, hbase (), fun p w => hcoords () p (mem_univ p) w⟩⟩

private theorem smooth_comp
    {n m l : ℕ} {a b c : ModelKind} {M P Q : Type}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q]
    {S : SmoothManifold n a M} {T : SmoothManifold m b P} {U : SmoothManifold l c Q}
    {f : M → P} {g : P → Q}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g) :
    IsSmoothMap S U (g ∘ f) :=
  Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _
    T.smoothStructure.property.1.1 f g hf hg

/-- The canonical tangent functor on the vector-bundle total spaces. -/
private theorem tangentMap_smooth
    {n m : ℕ} {a b : ModelKind} {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
    {S : SmoothManifold n a M} {T : SmoothManifold m b P}
    {B : TangentBundleStructure S} {C : TangentBundleStructure T}
    (R : TangentRealization B) (U : TangentRealization C)
    (f : M → P) (hf : IsSmoothMap S T f) :
    letI := R.space.topology; letI := U.space.topology
    IsSmoothMap R.space.bundle.totalManifold U.space.bundle.totalManifold
      (fun q => ⟨f q.proj, differentialValue S T f hf q.proj q.snd⟩) := by
  letI := R.space.topology
  letI := U.space.topology
  letI : TopologicalSpace (Specs.Geo06.TangentBundleStructure.TotalSpaceValue S) := B.topology
  letI : TopologicalSpace (Specs.Geo06.TangentBundleStructure.TotalSpaceValue T) := C.topology
  letI : TopologicalSpace (SmoothManifolds.TangentBundleData.TotalSpace S) := B.topology
  letI : TopologicalSpace (SmoothManifolds.TangentBundleData.TotalSpace T) := C.topology
  exact smooth_comp (smooth_comp R.smooth_to_original
    (Geo06.TangentFunctor.map_smooth S T B C f hf)) U.smooth_from_original

/-- The global chart of Euclidean space trivializes the tangent fibers in the
target. Pair its vector coordinate of the tangent map with the source projection
to obtain a bundle morphism over the identity. -/
private theorem inclusion_smooth
    {n N : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n a M} {TB : TangentBundleStructure S}
    (R : TangentRealization TB) (D : EuclideanProductBundle S N)
    {T : SmoothManifold N .euclidean (Euclidean N)}
    {TC : TangentBundleStructure T} (U : TangentRealization TC)
    (he : euclideanChart N ∈ T.smoothStructure.val)
    (j : M → Euclidean N) (hj : IsSmoothMap S T j) :
    letI := R.space.topology; letI := D.space.topology
    IsSmoothMap R.space.bundle.totalManifold D.space.bundle.totalManifold
      (fun q => ⟨q.proj, TC.fiberCoordinates.equiv _ he (j q.proj) (mem_univ _)
        (differentialValue S T j hj q.proj q.snd)⟩) := by
  letI := R.space.topology
  letI := D.space.topology
  letI := U.space.topology
  let i : TangentIndex T := ⟨euclideanChart N, he⟩
  let A := R.space.bundle
  let B := U.space.bundle
  let g : TotalSpace (Euclidean n) (TangentSpace S) →
      TotalSpace (Euclidean N) (TangentSpace T) :=
    fun q => ⟨j q.proj, differentialValue S T j hj q.proj q.snd⟩
  have hg : IsSmoothMap A.totalManifold B.totalManifold g := tangentMap_smooth R U j hj
  have hi (p : Euclidean N) : p ∈ B.baseSet i := by
    rw [U.baseSet]
    exact mem_univ _
  intro q
  have hv := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B i (g q)
    (hi (g q).proj)).comp B.totalManifold.smoothStructure.property.1.1 (hg q)
  apply SmoothManifolds.Frames.smoothAt_from_trivialization D.space.bundle
    A.totalManifold.smoothStructure.property.1 () (D.domain.symm ▸ mem_univ q.proj)
    (A.projection_smooth q) hv (fun _ => rfl)
  apply Filter.Eventually.of_forall
  intro y
  exact (D.coordinates y.proj _).trans
    (U.coordinates i (j y.proj) (mem_univ _) (g y).snd).symm

/-- An injective bundle morphism over the identity has the induced topology on
its image. A fixed left inverse at the reference fiber gives nearby left
inverses by inverting its composition with the coordinate matrix. -/
private theorem morphism_isEmbedding
    {n r s : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι κ : Type} {E F : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean s) F)]
    (B : SmoothVectorBundle S r ι E) (D : SmoothVectorBundle S s κ F)
    (A : SmoothBundleMorphism B D) (hinj : ∀ p, Function.Injective (A.linearMap p)) :
    Topology.IsEmbedding (fun q : TotalSpace (Euclidean r) E =>
      (⟨q.proj, A.linearMap q.proj q.snd⟩ : TotalSpace (Euclidean s) F)) := by
  let f : TotalSpace (Euclidean r) E → TotalSpace (Euclidean s) F :=
    fun q => ⟨q.proj, A.linearMap q.proj q.snd⟩
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun q => (A.smooth q).1
  apply Topology.IsEmbedding.mk' f
  · intro ⟨p, v⟩ ⟨p', v'⟩ h
    have hp : p = p' := congrArg TotalSpace.proj h
    subst p'
    injection h with _ hv
    exact congrArg (TotalSpace.mk p) (hinj p hv)
  intro q
  obtain ⟨i, hi⟩ := B.covers q.proj
  obtain ⟨j, hj⟩ := D.covers q.proj
  let c := SmoothManifolds.ConstantRankBundles.morphismMatrix B D A i j
  have hc := SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt B D A i j q.proj hi hj
  have hcinj : Function.Injective (c q.proj) := by
    intro x y h
    change c q.proj x = c q.proj y at h
    rw [SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B D A i j q.proj hi hj x,
      SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B D A i j q.proj hi hj y] at h
    exact (B.fiberCoordinates i q.proj hi).symm.injective
      (hinj q.proj ((D.fiberCoordinates j q.proj hj).injective h))
  obtain ⟨P, hP⟩ := (c q.proj).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hcinj)
  let P' := P.toContinuousLinearMap
  let K (p : M) := P'.comp (c p)
  have hK : VectorSmoothAt S.smoothStructure.val K q.proj :=
    hc.postcomp (contDiff_const.clm_comp contDiff_id)
  have hKp : K q.proj = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun hP
  have hInv : (K q.proj).IsInvertible := by
    rw [hKp]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let t := B.trivialization i
  let e := D.trivialization j
  let v : TotalSpace (Euclidean s) F → Euclidean r := fun y =>
    (K y.proj).inverse (P' (e y).2)
  let g : TotalSpace (Euclidean s) F → TotalSpace (Euclidean r) E :=
    fun y => t.toOpenPartialHomeomorph.symm (y.proj, v y)
  have hproj := (D.projection_smooth (f q)).1
  have hKinv : VectorSmoothAt D.totalManifold.smoothStructure.val
      (fun y : TotalSpace (Euclidean s) F => (K y.proj).inverse) (f q) :=
    (hK.inverse hInv).comp (x := f q) (g := TotalSpace.proj) S.smoothStructure.property.1.1
      (D.projection_smooth (f q))
  have hv := hKinv.clm_apply
    ((SmoothManifolds.Frames.trivializationCoordinates_smoothAt D j (f q) hj).postcomp P'.contDiff)
  have hg : ContinuousAt g (f q) :=
    (t.toOpenPartialHomeomorph.continuousAt_symm
      (t.mem_target.mpr ((B.trivialization_baseSet i).symm ▸ hi))).comp (hproj.prodMk hv.1)
  have hleft (x : TotalSpace (Euclidean r) E) (hxi : x.proj ∈ B.baseSet i)
      (hxj : x.proj ∈ D.baseSet j) (hxK : (K x.proj).IsInvertible) : g (f x) = x := by
    have hx : x ∈ t.source := t.mem_source.mpr ((B.trivialization_baseSet i).symm ▸ hxi)
    have heq : (x.proj, v (f x)) = t x := by
      apply Prod.ext (t.coe_fst hx).symm
      change (K x.proj).inverse (P' ((e (f x)).2)) = (t x).2
      have happ := SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B D A
        i j x.proj hxi hxj ((t x).2)
      change c x.proj ((B.fiberCoordinates i x.proj hxi) x.snd) =
        (D.fiberCoordinates j x.proj hxj)
          (A.linearMap x.proj ((B.fiberCoordinates i x.proj hxi).symm
            ((B.fiberCoordinates i x.proj hxi) x.snd))) at happ
      rw [LinearEquiv.symm_apply_apply] at happ
      change c x.proj ((t x).2) = (e (f x)).2 at happ
      rw [← happ]
      exact hxK.inverse_apply_self ((t x).2)
    change t.toOpenPartialHomeomorph.symm (x.proj, v (f x)) = x
    rw [heq]
    exact t.toOpenPartialHomeomorph.left_inv hx
  have hgf : g (f q) = q := hleft q hi hj hInv
  have hoi : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ t.open_baseSet
  have hoj : IsOpen (D.baseSet j) := D.trivialization_baseSet j ▸ e.open_baseSet
  have hnear : ∀ᶠ y in 𝓝 (f q),
      y.proj ∈ B.baseSet i ∧ y.proj ∈ D.baseSet j ∧ (K y.proj).IsInvertible := by
    have hnearBase : ∀ᶠ p in 𝓝 q.proj,
        p ∈ B.baseSet i ∧ p ∈ D.baseSet j ∧ (K p).IsInvertible := by
      filter_upwards [hoi.mem_nhds hi, hoj.mem_nhds hj, hK.1.eventually hInv.eventually_nhds]
        with p hpi hpj hpK
      exact ⟨hpi, hpj, hpK⟩
    exact hproj.eventually hnearBase
  have hevent : (g ∘ f) =ᶠ[comap f (𝓝 (f q))] id := eventually_comap.mpr
    (hnear.mono fun y hy x hxy => by
      subst y
      exact hleft x hy.1 hy.2.1 hy.2.2)
  have htend := hg.tendsto.comp (tendsto_comap (f := f) (x := 𝓝 (f q)))
  rw [hgf] at htend
  have hid := htend.congr' hevent
  exact le_antisymm (by simpa only [tendsto_id'] using hid)
    (hf.continuousAt.tendsto.le_comap)

theorem exists_imageBundle : exists_imageBundleType := by
  intro n N a M _ S j hj T he TB R D
  letI := R.space.topology
  letI := D.space.topology
  have hs := (SmoothManifolds.embedded_differential_exists S j hj T he).1
  obtain ⟨TC⟩ := Geo06.TangentBundleStructure.exists_bundle T
  obtain ⟨U⟩ := Geo06.TangentBundleRealization.exists_tangentRealization T TC
  let E (p : M) := TC.fiberCoordinates.equiv _ he (j p) (mem_univ _)
  have hE (p : M) : IsChartCoordinates T (j p) (euclideanChart N) (E p) :=
    TC.fiberCoordinates.isCoordinates _ he (j p) (mem_univ _)
  let L := differentialValue S T j hs
  have hL (p : M) : IsDifferential S T j p (L p) :=
    Geo06.TangentDifferential.differential_spec S T j hs p
  let A : SmoothBundleMorphism R.space.bundle D.space.bundle := {
    linearMap := fun p => (E p).toLinearMap.comp (L p)
    smooth := inclusion_smooth R D U he j hs }
  have hinj (p : M) : Function.Injective (A.linearMap p) :=
    (embedded_tangent_comparison S j hj T he p (L p) (E p) (hL p) (hE p)).2.1
  have hrank (p : M) : Module.finrank ℝ (LinearMap.range (A.linearMap p)) = n :=
    (LinearMap.finrank_range_of_inj (hinj p)).trans (SmoothManifolds.tangent_dimension S p).2
  have himage := (Geo06.ConstantRankBundleMorphisms.kernel_image_subbundles
    R.space.bundle D.space.bundle A n hrank).2.1
  let equiv (p : M) := LinearEquiv.ofInjective (A.linearMap p) (hinj p)
  let I : BundleSpace S n (TangentIndex S) (fun p => LinearMap.range (A.linearMap p)) :=
    ⟨SmoothManifolds.QuotientBundles.Transport.topology (r := n) (fun p => (equiv p).symm),
     SmoothManifolds.QuotientBundles.Transport.bundle R.space.bundle (fun p => (equiv p).symm)⟩
  letI := I.topology
  have hmaps := SmoothManifolds.QuotientBundles.Transport.manifold_maps
    R.space.bundle (fun p => (equiv p).symm)
  have hinc_eq : (fun q : TotalSpace (Euclidean n) (fun p => LinearMap.range (A.linearMap p)) =>
      (⟨q.proj, A.linearMap q.proj ((equiv q.proj).symm q.snd)⟩ :
        TotalSpace (Euclidean N) (fun _ : M => Euclidean N))) =
      (fun q => ⟨q.proj, q.snd.val⟩) := by
    funext q
    exact congrArg (fun w => (⟨q.proj, w⟩ : TotalSpace (Euclidean N) (fun _ : M => Euclidean N)))
      (congrArg Subtype.val ((equiv q.proj).apply_symm_apply q.snd))
  have hincl : IsSmoothMap I.bundle.totalManifold D.space.bundle.totalManifold
      (fun q => ⟨q.proj, q.snd.val⟩) := by
    rw [← hinc_eq]
    exact smooth_comp hmaps.1 A.smooth
  have hemb : Topology.IsEmbedding (fun q : TotalSpace (Euclidean n)
      (fun p => LinearMap.range (A.linearMap p)) =>
      (⟨q.proj, q.snd.val⟩ : TotalSpace (Euclidean N) (fun _ : M => Euclidean N))) := by
    rw [← hinc_eq]
    exact (morphism_isEmbedding R.space.bundle D.space.bundle A hinj).comp
      (SmoothManifolds.QuotientBundles.Transport.homeomorph
        (r := n) (fun p => (equiv p).symm)).isEmbedding
  refine ⟨{
    smooth := hs
    ambientCoords := E
    isAmbientCoords := hE
    linearMap := A.linearMap
    isDifferential := fun _ => rfl
    smooth_morphism := A.smooth
    rank := hrank
    adapted := himage
    space := I
    equiv := equiv
    equiv_apply := fun _ _ => rfl
    domain := fun _ => rfl
    coordinates := ?_
    smooth_forward := hmaps.2
    smooth_inverse := hmaps.1
    smooth_inclusion := hincl
    inclusion_embedding := hemb
    parametrization_formula := ?_ }⟩
  · intro i p hp v
    change (R.space.bundle.trivialization i ⟨p, (equiv p).symm (equiv p v)⟩).2 = _
    rw [LinearEquiv.symm_apply_apply]
  · intro i p hp V H hH v
    exact Geo06.TangentDifferential.differential_jacobian S T j hs p (L p) (hL p)
      i.val (euclideanChart N) i.property he hp (mem_univ _)
      (TB.fiberCoordinates.equiv i.val i.property p hp) (E p)
      (TB.fiberCoordinates.isCoordinates i.val i.property p hp) (hE p)
      V H hH.1 hH.2.1 hH.2.2.1 hH.2.2.2 v

theorem transported_differential : transported_differentialType := by
  intro n m N P a b M Q _ _ S U TB TC R C T W j k D E I J f hf
  letI := I.space.topology
  letI := J.space.topology
  letI := R.space.topology
  letI := C.space.topology
  constructor
  · exact smooth_comp (smooth_comp I.smooth_inverse (tangentMap_smooth R C f hf))
      J.smooth_forward
  · intro p i d hp hfp V H hV hpV hH hrep w
    let v := (I.equiv p).symm w
    have hpi : p ∈ R.space.bundle.baseSet i := (R.baseSet i).symm ▸ hp
    have hpd : f p ∈ C.space.bundle.baseSet d := (C.baseSet d).symm ▸ hfp
    dsimp only
    rw [J.coordinates d (f p) hpd, C.coordinates d (f p) hfp]
    have hw := I.coordinates i p hpi v
    change (I.space.bundle.trivialization i ⟨p, I.equiv p ((I.equiv p).symm w)⟩).2 =
      (R.space.bundle.trivialization i ⟨p, v⟩).2 at hw
    rw [LinearEquiv.apply_symm_apply] at hw
    rw [hw, R.coordinates i p hp]
    exact Geo06.TangentDifferential.differential_jacobian S U f hf p _
      (Geo06.TangentDifferential.differential_spec S U f hf p)
      i.val d.val i.property d.property hp hfp
      (TB.fiberCoordinates.equiv i.val i.property p hp)
      (TC.fiberCoordinates.equiv d.val d.property (f p) hfp)
      (TB.fiberCoordinates.isCoordinates i.val i.property p hp)
      (TC.fiberCoordinates.isCoordinates d.val d.property (f p) hfp)
      V H hV hpV hH hrep v

end Geo06.EmbeddedEuclideanTangent
