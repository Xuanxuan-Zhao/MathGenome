import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentFunctor
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleQuotients

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
/-! The smooth normal quotient of an immersion of ordinary manifolds. -/

set_option autoImplicit false

namespace Geo06.ImmersionNormalBundle

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ConstantRankData SmoothManifolds.DifferentialData SmoothManifolds.TangentData
open Bundle
open Specs.Geo06.ImmersionNormalBundle
open Specs.Geo06.ManifoldMapClasses (smooth_tangent_invariantsType)
open Specs.Geo06.TangentDifferential (differentialValue)
open scoped Topology

universe u

abbrev NormalBundle_conditional : NormalBundleType.{u} := @NormalBundleValue.{u}

/-- A map into a pullback is smooth if its base map and the induced map into
the original bundle are smooth. The fiber coordinate in each pullback chart
is the original fiber coordinate. -/
private theorem smooth_pullback_lift
    {n m r d : ℕ} {a b c : ModelKind} {M P X : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace X]
    {S : SmoothManifold n a M} {T : SmoothManifold m b P} (R : SmoothManifold d c X)
    {ι : Type u} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {i : P → M} (PB : PullbackBundle B T i)
    {g : X → P} (v : ∀ x, E (i (g x))) (hg : IsSmoothMap R T g)
    (hv : IsSmoothMap R B.totalManifold
      (fun x => (⟨i (g x), v x⟩ : TotalSpace (Euclidean r) E))) :
    letI := PB.space.topology
    IsSmoothMap R PB.space.bundle.totalManifold
      (fun x => (⟨g x, v x⟩ : TotalSpace (Euclidean r) (fun p => E (i p)))) := by
  let := PB.space.topology
  intro x
  obtain ⟨j, hj⟩ := PB.space.bundle.covers (g x)
  have hjB : i (g x) ∈ B.baseSet j := by
    simpa only [PB.baseSet, Set.mem_preimage] using hj
  have hcoord := SmoothBundleOperations.VectorSmoothAt.comp
    (g := fun y : X => (⟨i (g y), v y⟩ : TotalSpace (Euclidean r) E))
    B.totalManifold.smoothStructure.property.1.1
    (SmoothBundleOperations.trivializationCoordinates_smoothAt B j ⟨i (g x), v x⟩ hjB)
    (hv x)
  apply SmoothBundleOperations.smoothAt_from_trivialization PB.space.bundle
    R.smoothStructure.property.1 j hj (hg x) hcoord (fun _ => rfl)
  have hopen : IsOpen (PB.space.bundle.baseSet j) :=
    PB.space.bundle.trivialization_baseSet j ▸ (PB.space.bundle.trivialization j).open_baseSet
  filter_upwards [(hg x).1.preimage_mem_nhds (hopen.mem_nhds hj)] with y hy
  exact PB.coordinates j (g y) (by simpa only [PB.baseSet, Set.mem_preimage] using hy) (v y)

theorem exists_normal_conditional
    (smooth_tangent_invariants : smooth_tangent_invariantsType.{u}) :
    exists_normalType.{u} := by
  intro m n a b P M _ _ T S i hi himm
  obtain ⟨TB⟩ := TangentBundleStructure.exists_bundle T
  obtain ⟨SB⟩ := TangentBundleStructure.exists_bundle S
  obtain ⟨TR⟩ := TangentBundleRealization.exists_tangentRealization T TB
  obtain ⟨SR⟩ := TangentBundleRealization.exists_tangentRealization S SB
  let := TB.topology
  let := SB.topology
  let := TR.space.topology
  let := SR.space.topology
  obtain ⟨PB⟩ := SmoothBundleOperations.exists_pullback SR.space.bundle T i hi
  let := PB.space.topology

  let L := differentialValue T S i hi
  have hL : ∀ p, IsDifferential T S i p (L p) :=
    TangentDifferential.differential_spec T S i hi
  have hInj : ∀ p, Function.Injective (L p) :=
    fun p => (smooth_tangent_invariants T S i hi p).2.1.mp (himm p)
  have hRank : ∀ p, Module.finrank ℝ (LinearMap.range (L p)) = m := fun p =>
    (LinearMap.finrank_range_of_inj (hInj p)).trans (TangentDerivations.tangent_dimension T p).2

  have hAmbient : IsSmoothMap TR.space.bundle.totalManifold SR.space.bundle.totalManifold
      (fun q => (⟨i q.proj, L q.proj q.snd⟩ : TotalSpace (Euclidean n) (TangentSpace S))) := by
    have hTangent : IsSmoothMap TB.manifold SB.manifold
        (fun q : SmoothManifolds.TangentBundleData.TotalSpace T =>
          (⟨i q.1, L q.1 q.2⟩ : SmoothManifolds.TangentBundleData.TotalSpace S)) :=
      TangentFunctor.map_smooth T S TB SB i hi
    have hComp := ManifoldMaps.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      TB.manifold.smoothStructure.property.1.1
      _ _ TR.smooth_to_original hTangent
    exact ManifoldMaps.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      SB.manifold.smoothStructure.property.1.1
      _ _ hComp SR.smooth_from_original
  have hSmooth : IsSmoothMap TR.space.bundle.totalManifold PB.space.bundle.totalManifold
      (fun q => (⟨q.proj, L q.proj q.snd⟩ : TotalSpace (Euclidean n)
        (fun p => TangentSpace S (i p)))) :=
    smooth_pullback_lift TR.space.bundle.totalManifold PB
      (fun q => L q.proj q.snd) TR.space.bundle.projection_smooth hAmbient
  let A : SmoothBundleMorphism TR.space.bundle PB.space.bundle := ⟨L, hSmooth⟩
  have hImage := (ConstantRankBundleMorphisms.kernel_image_subbundles
    TR.space.bundle PB.space.bundle A m hRank).2.1
  have hFrame := (ConstantRankBundleMorphisms.isSmoothSubbundle_iff_localBasis
    PB.space.bundle m (fun p => LinearMap.range (L p))).mp hImage
  obtain ⟨Q, _⟩ := SmoothBundleQuotients.exists_smoothQuotient.{u,u,u,u,u}
    PB.space.bundle m (fun p => LinearMap.range (L p)) hImage
  exact ⟨{
    sourceTangent := TB
    ambientTangent := SB
    sourceRealization := TR
    ambientRealization := SR
    pullback := PB
    differential := L
    isDifferential := hL
    injective := hInj
    differential_smooth := hSmooth
    image_smooth := hImage
    image_frame := hFrame
    quotient := Q }⟩

end Geo06.ImmersionNormalBundle

universe v8_closure_e987fd267835606c_u0
def _root_.«Geo06».«ImmersionNormalBundle».«NormalBundle» : _root_.«Specs».«Geo06».«ImmersionNormalBundle».«NormalBundleType».{v8_closure_e987fd267835606c_u0} :=
  @_root_.«Geo06».«ImmersionNormalBundle».«NormalBundle_conditional».{v8_closure_e987fd267835606c_u0}
theorem _root_.«Geo06».«ImmersionNormalBundle».«exists_normal» : _root_.«Specs».«Geo06».«ImmersionNormalBundle».«exists_normalType».{v8_closure_e987fd267835606c_u0} :=
  @_root_.«Geo06».«ImmersionNormalBundle».«exists_normal_conditional».{v8_closure_e987fd267835606c_u0} (@_root_.«Geo06».«ManifoldMapClasses».«smooth_tangent_invariants».{v8_closure_e987fd267835606c_u0})
