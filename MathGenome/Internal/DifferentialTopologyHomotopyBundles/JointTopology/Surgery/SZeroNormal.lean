import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SZeroNormal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings

namespace JointTopology.ZeroNormal
open SmoothManifolds BundleData BundleOperationsData
  MetricSplittingData TangentBundleData Filter Set
open scoped Topology
noncomputable section
universe u v
set_option maxHeartbeats 240000
variable {m r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : BundleData.SmoothVectorBundle S r ι E)

private abbrev zeroMap (p : M) : Bundle.TotalSpace (Euclidean r) E := ⟨p, 0⟩

theorem zeroEmbedding : IsSmoothEmbedding S B.totalManifold zeroMap := by
  have hl : Function.LeftInverse Bundle.TotalSpace.proj
      (zeroMap (E := E) (r := r)) := fun _ => rfl
  have h := hl.isEmbedding (continuous_iff_continuousAt.mpr fun x => (B.projection_smooth x).1)
    (continuous_iff_continuousAt.mpr fun x => (B.zero_smooth x).1)
  refine ⟨B.zero_smooth, hl.injective, ?_, h.toHomeomorph, fun _ => rfl⟩
  intro p
  obtain ⟨L,hL,_⟩ := differential_exists S B.totalManifold zeroMap B.zero_smooth p
  obtain ⟨K,hK,_⟩ := differential_exists B.totalManifold S Bundle.TotalSpace.proj
    B.projection_smooth (zeroMap p)
  apply (MapClasses.smooth_tangent_invariants S B.totalManifold zeroMap B.zero_smooth p L hL).2.1.mpr
  have hcomp := differential_comp S B.totalManifold S _ _ B.zero_smooth B.projection_smooth p L K hL hK
  have he : K.comp L = LinearMap.id :=
    (differential_exists S S id (manifoldContDiff_id _ _ S.smoothStructure.property.1) p).unique
      hcomp (differential_id S p)
  exact Function.Injective.of_comp (f := K) (g := L)
    (show Function.Injective (K.comp L) by rw [he]; exact Function.injective_id)

private structure Frame (p : M) where
  i : ι
  hi : p ∈ B.baseSet i
  c : ModelChart m a M
  hc : c ∈ S.smoothStructure.val
  hp : p ∈ c.source

variable {B} {p : M}
private theorem Frame.mem (d : Frame B p) :
    zeroMap p ∈ (bundleChart B.coordinates (B.trivialization d.i) d.c).source :=
  (mem_bundleChart_source _ _ _ _).mpr ⟨(B.trivialization_baseSet d.i).symm ▸ d.hi,d.hp⟩

private def Frame.coord (d : Frame B p) (T : TangentBundleStructure B.totalManifold) :=
  T.fiberCoordinates.equiv _ (B.chart_mem d.i d.c d.hc) (zeroMap p) d.mem

private def Frame.vert (d : Frame B p) : E p →ₗ[ℝ] Euclidean (m+r) :=
  B.coordinates.linearEquiv.toLinearEquiv.toLinearMap.comp
    ((LinearMap.inr ℝ (Euclidean m) (Euclidean r)).comp
      (B.fiberCoordinates d.i p d.hi).toLinearMap)

private abbrev line (v : E p) (t : ℝ) : Bundle.TotalSpace (Euclidean r) E := ⟨p,t • v⟩

private theorem Frame.velocity (d : Frame B p) (v : E p) :
    HasDerivAt (fun t => ((bundleChart B.coordinates (B.trivialization d.i) d.c)
      (line v t)).val) (d.vert v) 0 := by
  let C := B.coordinates.linearEquiv
  let w := B.fiberCoordinates d.i p d.hi v
  have ht : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have h := (hasDerivAt_const (0 : ℝ) (d.c p).val).prodMk ht
  apply (C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_of_eventuallyEq
  filter_upwards with t
  rw [bundleChart_val _ _ _ _ ((B.trivialization_baseSet d.i).symm ▸ d.hi)]
  change C ((d.c p).val,B.fiberCoordinates d.i p d.hi (t • v)) = C ((d.c p).val,t • w)
  rw [map_smul]

private theorem Frame.change (d f : Frame B p) (T : TangentBundleStructure B.totalManifold)
    (v : E p) :
    f.coord T ((d.coord T).symm (d.vert v)) = f.vert v := by
  let b := bundleChart B.coordinates (B.trivialization d.i) d.c
  let b' := bundleChart B.coordinates (B.trivialization f.i) f.c
  have hid : IsSmooth B.totalManifold B.totalManifold id :=
    manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
  obtain ⟨U,hU,hp,F,hF,he⟩ := (hid (zeroMap p)).2 b (B.chart_mem _ _ d.hc)
    b' (B.chart_mem _ _ f.hc) d.mem f.mem
  have hJ := TangentBundle.transition_jacobian B.totalManifold T.fiberCoordinates
    b b' (B.chart_mem _ _ d.hc) (B.chart_mem _ _ f.hc) (zeroMap p) d.mem f.mem
    U F hU hp hF he ((d.coord T).symm (d.vert v))
  change f.coord T _ = fderiv ℝ F (b (zeroMap p)).val
    (d.coord T ((d.coord T).symm (d.vert v))) at hJ
  rw [hJ, LinearEquiv.apply_symm_apply]
  have hz : line (r := r) v 0 = zeroMap p := by simp [line,zeroMap]
  have hc : Continuous (line (r := r) v) := by
    let w := B.fiberCoordinates d.i p d.hi v
    have H : Continuous (fun t : ℝ => (⟨p,(B.fiberCoordinates d.i p d.hi).symm (t • w)⟩ : Bundle.TotalSpace (Euclidean r) E)) :=
      (B.trivialization d.i).continuousOn_symm.comp_continuous
        (show Continuous (fun t : ℝ => (p,t • w)) from continuous_const.prodMk (continuous_id.smul continuous_const))
        (fun _ => ⟨(B.trivialization_baseSet d.i).symm ▸ d.hi,mem_univ _⟩)
    simpa only [w,map_smul,LinearEquiv.symm_apply_apply,line] using H
  have ht := hc.tendsto 0
  rw [hz] at ht
  have hD := ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt F _ (b (zeroMap p)).val at hD
  rw [← hz] at hD ⊢
  exact ((hD.comp_hasDerivAt (0 : ℝ) (d.velocity v)).congr_of_eventuallyEq
    (he.comp_tendsto ht).symm).unique (f.velocity v)

private theorem Frame.horizontal (d : Frame B p)
    (N : NormalBundle S B.totalManifold zeroMap) (v : TangentSpace S p) :
    d.coord N.ambientTangent (N.differential p v) =
    B.coordinates.linearEquiv (N.sourceTangent.fiberCoordinates.equiv d.c d.hc p d.hp v, 0) := by
  let L := B.coordinates.linearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Euclidean m) (Euclidean r))
  have he : (fun x => L (d.c x).val) =ᶠ[𝓝 p]
      (fun x => ((bundleChart B.coordinates (B.trivialization d.i) d.c) (zeroMap x)).val) := by
    have ho : IsOpen (B.baseSet d.i) :=
      B.trivialization_baseSet d.i ▸ (B.trivialization d.i).open_baseSet
    filter_upwards [ho.mem_nhds d.hi] with x hx
    rw [bundleChart_val _ _ _ _ ((B.trivialization_baseSet d.i).symm ▸ hx)]
    change _ = B.coordinates.linearEquiv ((d.c x).val,B.fiberCoordinates d.i x hx 0)
    rw [map_zero]
    rfl
  have h := differential_jacobian S B.totalManifold zeroMap B.zero_smooth p
    (N.differential p) (N.isDifferential p) d.c _ d.hc (B.chart_mem _ _ d.hc) d.hp d.mem
    _ _ (N.sourceTangent.fiberCoordinates.isCoordinates d.c d.hc p d.hp)
    (N.ambientTangent.fiberCoordinates.isCoordinates _ (B.chart_mem _ _ d.hc) _ d.mem)
    univ L isOpen_univ (mem_univ _) L.contDiff.contDiffOn he v
  rw [L.hasFDerivAt.fderiv] at h
  exact h

private theorem splitQuotient {X Y Z : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (A : X →ₗ[ℝ] Y) (V : Z →ₗ[ℝ] Y)
    (C : Y ≃ₗ[ℝ] (Euclidean m × Euclidean r))
    (D : X ≃ₗ[ℝ] Euclidean m) (G : Z ≃ₗ[ℝ] Euclidean r)
    (ha : ∀ x, C (A x) = (D x,0)) (hv : ∀ z, C (V z) = (0,G z)) :
    Function.Bijective ((LinearMap.range A).mkQ.comp V) ∧
    ∀ y, (LinearMap.range A).mkQ (V (G.symm (C y).2)) = (LinearMap.range A).mkQ y := by
  let Q := (LinearMap.range A).mkQ
  have hk : LinearMap.ker Q = LinearMap.range A := Submodule.ker_mkQ _
  have h (y : Y) : Q (V (G.symm (C y).2)) = Q y := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hk]
    refine ⟨D.symm (-(C y).1), C.injective ?_⟩
    rw [ha, map_sub, hv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext <;> simp
  refine ⟨⟨?_,?_⟩,h⟩
  · intro z w he
    change Q (V z) = Q (V w) at he
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hk] at he
    obtain ⟨x,hx⟩ := he
    have ht := congrArg C hx
    rw [ha,map_sub,hv,hv] at ht
    exact G.injective (sub_eq_zero.mp (congrArg Prod.snd ht).symm)
  · intro q
    obtain ⟨y,rfl⟩ := (LinearMap.range A).mkQ_surjective q
    exact ⟨_,h y⟩

variable (B)
private def chosen (p : M) : Frame B p := Classical.choice (by
  obtain ⟨i,hi⟩ := B.covers p
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  exact ⟨⟨i,hi,c,hc,hp⟩⟩)

variable {B} (N : NormalBundle S B.totalManifold zeroMap)
private def lift (p : M) : E p →ₗ[ℝ] TangentSpace B.totalManifold (zeroMap p) :=
  ((chosen B p).coord N.ambientTangent).symm.toLinearMap.comp (chosen B p).vert

private theorem lift_coord (d : Frame B p) (v : E p) :
    d.coord N.ambientTangent (lift N p v) = d.vert v :=
  (chosen B p).change d N.ambientTangent v

private def split (d : Frame B p) :=
  (d.coord N.ambientTangent).trans B.coordinates.linearEquiv.symm.toLinearEquiv

private abbrev projection (p : M) :=
  QuotientData.quotientProjection (E := fun x => TangentSpace B.totalManifold (zeroMap x))
    (fun x => LinearMap.range (N.differential x)) p

private theorem fiber (d : Frame B p) :
    Function.Bijective ((projection N p).comp (lift N p)) ∧
    ∀ y, projection N p (lift N p ((B.fiberCoordinates d.i p d.hi).symm
      (split N d y).2)) = projection N p y := by
  unfold projection QuotientData.quotientProjection
  have hh := splitQuotient (m := m) (r := r) (X := TangentSpace S p)
    (Y := TangentSpace B.totalManifold (zeroMap p)) (Z := E p)
    (N.differential p) (lift N p) (split N d)
    (N.sourceTangent.fiberCoordinates.equiv d.c d.hc p d.hp) (B.fiberCoordinates d.i p d.hi)
  refine hh ?_ ?_
  · intro x
    change B.coordinates.linearEquiv.symm (d.coord N.ambientTangent _) = _
    rw [d.horizontal N, ContinuousLinearEquiv.symm_apply_apply]
  · intro v
    change B.coordinates.linearEquiv.symm (d.coord N.ambientTangent _) = _
    rw [lift_coord]
    exact B.coordinates.linearEquiv.symm_apply_apply _

private theorem lift_smooth :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    IsSmooth B.totalManifold N.pullback.space.bundle.totalManifold
      (fun q => ⟨q.proj, lift N q.proj q.snd⟩) := by
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  apply MetricSplittings.smooth_of_columns B N.pullback.space.bundle (lift N)
  intro p
  obtain ⟨i,hi⟩ := B.covers p
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  let j : TangentIndex B.totalManifold :=
    ⟨bundleChart B.coordinates (B.trivialization i) c,B.chart_mem i c hc⟩
  have hj : p ∈ N.pullback.space.bundle.baseSet j := by
    rw [N.pullback.baseSet,N.ambientRealization.baseSet]
    exact (Frame.mem (B := B) (p := p) ⟨i,hi,c,hc,hp⟩)
  refine ⟨i,j,hi,hj,fun l => ?_⟩
  apply (FrameData.VectorSmoothAt.const S.smoothStructure.val
    (B.coordinates.linearEquiv (0,Pi.single l 1)) p).congr
  have ho : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  filter_upwards [ho.mem_nhds hi,c.open_source.mem_nhds hp] with x hx hxc
  let d : Frame B x := ⟨i,hx,c,hc,hxc⟩
  have hm : zeroMap x ∈ j.val.source := d.mem
  have hmem : zeroMap x ∈ N.ambientRealization.space.bundle.baseSet j := by
    rwa [N.ambientRealization.baseSet]
  rw [N.pullback.coordinates j x hmem, N.ambientRealization.coordinates j _ hm]
  change _ = d.coord N.ambientTangent (lift N x ((B.fiberCoordinates i x hx).symm (Pi.single l 1)))
  rw [lift_coord]
  change _ = B.coordinates.linearEquiv (0,B.fiberCoordinates i x hx
    ((B.fiberCoordinates i x hx).symm (Pi.single l 1)))
  rw [LinearEquiv.apply_symm_apply]

theorem identification : identificationType.{u,v} := by
  intro m r a M _ S ι E _ _ _ B z
  have hz := zeroEmbedding B
  refine ⟨hz, BundleOperations.exists_normal S B.totalManifold z hz, ?_⟩
  intro N
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  let e := fun p => LinearEquiv.ofBijective ((projection N p).comp (lift N p))
    (fiber N (chosen B p)).1
  have hs : IsSmooth B.totalManifold N.quotient.bundle.totalManifold
      (fun q => ⟨q.proj,e q.proj q.snd⟩) :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      N.pullback.space.bundle.totalManifold.smoothStructure.property.1.1 _ _
      (lift_smooth N) N.quotient.projection_smooth
  refine ⟨⟨e,hs,MetricSplittings.inverse_smooth B N.quotient.bundle e hs⟩, ?_⟩
  intro p i hi c hc hp w
  let d : Frame B p := ⟨i,hi,c,hc,((mem_bundleChart_source _ _ _ _).mp hp).2⟩
  change B.fiberCoordinates i p hi ((e p).symm (projection N p w)) = (split N d w).2
  apply (B.fiberCoordinates i p hi).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply (e p).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((fiber N d).2 w).symm

end
end JointTopology.ZeroNormal
