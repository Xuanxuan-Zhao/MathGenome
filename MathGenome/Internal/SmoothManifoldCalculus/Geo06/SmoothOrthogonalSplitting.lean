import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothOrthogonalSplitting
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleMetrics
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleQuotients
set_option autoImplicit false

namespace Geo06.SmoothOrthogonalSplitting

open _root_.SmoothManifolds (ModelKind manifoldContDiff_id manifoldContDiffAt_comp)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.MetricSplittingData _root_.SmoothManifolds.QuotientData Bundle
open _root_.SmoothManifolds.MetricSplittings
  (coprod_smooth inverse_smooth metric_duality restriction_bijective split_coprod_bijective
    orthogonal_splitting_of_metric)

universe u v w z t x y

section Orthogonal

variable {n r s k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {κ : Type t}
  {E : M → Type w} {F : M → Type z}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  [TopologicalSpace (TotalSpace (Euclidean s) F)]
  {B : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric B}
  {K : (p : M) → Submodule ℝ (E p)}

/-- The first component of the inverse sum map is the orthogonal projection.
On the direct sum, the first projection is the sum of identity and zero. -/
private theorem exists_orthogonalProjection (W : OrthogonalSplitting B g K k) :
    let := W.left.topology
    ∃ P : SmoothBundleMorphism B W.left.bundle,
      ∀ p v, v - (P.linearMap p v).val ∈ orthogonal B g K p := by
  let := W.left.topology
  let := W.right.topology
  let := W.sum.space.topology
  let leftId : SmoothBundleMorphism W.left.bundle W.left.bundle :=
    ⟨fun _ => LinearMap.id, manifoldContDiff_id _ _
      W.left.bundle.totalManifold.smoothStructure.property.1⟩
  let rightZero : SmoothBundleMorphism W.right.bundle W.left.bundle :=
    ⟨fun _ => 0, fun v => manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (W.right.bundle.projection_smooth v) (W.left.bundle.zero_smooth v.proj)⟩
  have first_smooth : IsSmoothMap W.sum.space.bundle.totalManifold W.left.bundle.totalManifold
      (fun v => (⟨v.proj, v.snd.1⟩ : TotalSpace (Euclidean k) (fun p => K p))) := by
    simpa only [leftId, rightZero, LinearMap.id_apply, LinearMap.zero_apply, add_zero] using
      coprod_smooth W.left.bundle W.left.bundle W.right.bundle leftId rightZero W.sum
  let projection : SmoothBundleMorphism B W.left.bundle :=
    ⟨fun p => (LinearMap.fst ℝ (K p) (orthogonal B g K p)).comp
        (W.iso.equiv p).symm.toLinearMap,
      fun v => manifoldContDiffAt_comp
        W.sum.space.bundle.totalManifold.smoothStructure.property.1.1
        (W.iso.inverse_smooth v) (first_smooth _)⟩
  refine ⟨projection, fun p v => ?_⟩
  let pair := (W.iso.equiv p).symm v
  have sum_eq : pair.1.val + pair.2.val = v :=
    (W.canonical p pair).symm.trans ((W.iso.equiv p).apply_symm_apply v)
  change v - pair.1.val ∈ orthogonal B g K p
  rw [← sum_eq, add_sub_cancel_left]
  exact pair.2.property

variable {D : SmoothVectorBundle S s κ F}

/-- A smooth surjection with kernel `K` restricts to a smooth isomorphism
from the actual orthogonal complement onto its target. -/
private theorem exists_restrictionIso (W : OrthogonalSplitting B g K k)
    (q : SmoothBundleMorphism B D)
    (surj : ∀ p, Function.Surjective (q.linearMap p))
    (ker_eq : ∀ p, LinearMap.ker (q.linearMap p) = K p) :
    let := W.right.topology
    ∃ e : SmoothBundleIso W.right.bundle D,
      ∀ p v, e.equiv p v = q.linearMap p v.val := by
  let := W.right.topology
  let P := orthogonal B g K
  let e (p : M) : P p ≃ₗ[ℝ] F p :=
    LinearEquiv.ofBijective ((q.linearMap p).comp (P p).subtype)
      (restriction_bijective (q.linearMap p) (surj p) (P p) (by rw [ker_eq p]; exact W.complementary p))
  have smooth_e : IsSmoothMap W.right.bundle.totalManifold D.totalManifold
      (fun v => (⟨v.proj, e v.proj v.snd⟩ : TotalSpace (Euclidean s) F)) :=
    fun v => manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (W.right_inclusion v) (q.smooth _)
  exact ⟨⟨e, smooth_e, inverse_smooth W.right.bundle D e smooth_e⟩, fun _ _ => rfl⟩

end Orthogonal

theorem orthogonal_splitting_conditional.{base, index, fiber, targetFiber, targetIndex}
    (existsQuotient :
      Specs.Geo06.SmoothBundleQuotients.exists_smoothQuotientType.{base,index,fiber,targetFiber,targetIndex}) :
    Specs.Geo06.SmoothOrthogonalSplitting.orthogonal_splittingType.{base,index,fiber,targetFiber,targetIndex} := by
  intro n r a M _ S ι E _ _ _ B g K k hK
  obtain ⟨W⟩ := orthogonal_splitting_of_metric B g K hK
  obtain ⟨Q, _, _⟩ := existsQuotient B k K hK
  refine ⟨W, exists_orthogonalProjection W, ⟨Q⟩, fun Q' => ?_⟩
  let := W.right.topology
  let := Q'.topology
  let q : SmoothBundleMorphism B Q'.bundle := ⟨quotientProjection K, Q'.projection_smooth⟩
  exact exists_restrictionIso W q
    (fun p => Submodule.mkQ_surjective (K p))
    (fun p => Submodule.ker_mkQ (K p))

theorem shortExact_splitting_conditional.{base, middleIndex, middleFiber, leftFiber, leftIndex,
    rightFiber, rightIndex} :
    Specs.Geo06.SmoothOrthogonalSplitting.shortExact_splittingType.{
      base,middleIndex,middleFiber,leftFiber,leftIndex,rightFiber,rightIndex} := by
  intro n l r s a M _ S ι κ τ L E F _ _ _ _ _ _ _ _ _ A B D i q hi hq he
  obtain ⟨g⟩ := Geo06.SmoothBundleMetrics.exists_smoothFiberMetric B
  have rank_eq (p : M) : Module.finrank ℝ (LinearMap.range (q.linearMap p)) = s := by
    rw [LinearMap.range_eq_top.mpr (hq p), finrank_top]
    exact _root_.SmoothManifolds.ConstantRankBundles.finrank_fiber D p
  let K := fun p => LinearMap.ker (q.linearMap p)
  have smooth_K : IsSmoothSubbundle B (r - s) K :=
    (Geo06.ConstantRankBundleMorphisms.kernel_image_subbundles B D q s rank_eq).1
  obtain ⟨W⟩ := orthogonal_splitting_of_metric B g K smooth_K
  let := W.right.topology
  obtain ⟨restriction, restriction_eq⟩ := exists_restrictionIso W q hq (fun _ => rfl)
  let P := orthogonal B g K
  let section_ : SmoothBundleMorphism D B :=
    ⟨fun p => (P p).subtype.comp (restriction.equiv p).symm.toLinearMap,
      fun v => manifoldContDiffAt_comp W.right.bundle.totalManifold.smoothStructure.property.1.1
        (restriction.inverse_smooth v) (W.right_inclusion _)⟩
  have right_inv (p : M) : (q.linearMap p).comp (section_.linearMap p) = LinearMap.id := by
    ext v
    change q.linearMap p ((restriction.equiv p).symm v).val = v
    rw [← restriction_eq, LinearEquiv.apply_symm_apply]
  have mem_complement (p : M) (v : F p) :
      section_.linearMap p v ∈ orthogonal B g (fun p => LinearMap.range (i.linearMap p)) p := by
    change section_.linearMap p v ∈ (g.form p).orthogonal (LinearMap.range (i.linearMap p))
    rw [he p]
    exact ((restriction.equiv p).symm v).property
  obtain ⟨V⟩ := Geo06.SmoothBundleOperations.exists_directSum A D
  let := V.space.topology
  let e (p : M) : (L p × F p) ≃ₗ[ℝ] E p :=
    LinearEquiv.ofBijective ((i.linearMap p).coprod (section_.linearMap p))
      (split_coprod_bijective (i.linearMap p) (q.linearMap p) (section_.linearMap p)
        (hi p) (he p) (right_inv p))
  have smooth_e := coprod_smooth A B D i section_ V
  exact ⟨g, section_, right_inv, mem_complement, V,
    ⟨e, smooth_e, inverse_smooth V.space.bundle B e smooth_e⟩, fun _ _ => rfl⟩

theorem metric_duality_conditional.{base, index, fiber} :
    Specs.Geo06.SmoothOrthogonalSplitting.metric_dualityType.{base,index,fiber} :=
  _root_.SmoothManifolds.MetricSplittings.metric_duality

end Geo06.SmoothOrthogonalSplitting

universe v8_closure_fa21e1975407c852_u0 v8_closure_fa21e1975407c852_u1 v8_closure_fa21e1975407c852_u2 v8_closure_fa21e1975407c852_u3 v8_closure_fa21e1975407c852_u4 v8_closure_fa21e1975407c852_u5 v8_closure_fa21e1975407c852_u6
theorem _root_.«Geo06».«SmoothOrthogonalSplitting».«metric_duality» : _root_.«Specs».«Geo06».«SmoothOrthogonalSplitting».«metric_dualityType».{v8_closure_fa21e1975407c852_u0, v8_closure_fa21e1975407c852_u1, v8_closure_fa21e1975407c852_u2} :=
  @_root_.«Geo06».«SmoothOrthogonalSplitting».«metric_duality_conditional».{v8_closure_fa21e1975407c852_u0, v8_closure_fa21e1975407c852_u1, v8_closure_fa21e1975407c852_u2}
theorem _root_.«Geo06».«SmoothOrthogonalSplitting».«orthogonal_splitting» : _root_.«Specs».«Geo06».«SmoothOrthogonalSplitting».«orthogonal_splittingType».{v8_closure_fa21e1975407c852_u0, v8_closure_fa21e1975407c852_u1, v8_closure_fa21e1975407c852_u2, v8_closure_fa21e1975407c852_u3, v8_closure_fa21e1975407c852_u4} :=
  @_root_.«Geo06».«SmoothOrthogonalSplitting».«orthogonal_splitting_conditional».{v8_closure_fa21e1975407c852_u0, v8_closure_fa21e1975407c852_u1, v8_closure_fa21e1975407c852_u2, v8_closure_fa21e1975407c852_u3, v8_closure_fa21e1975407c852_u4} (@_root_.«Geo06».«SmoothBundleQuotients».«exists_smoothQuotient».{v8_closure_fa21e1975407c852_u0, v8_closure_fa21e1975407c852_u1, v8_closure_fa21e1975407c852_u2, v8_closure_fa21e1975407c852_u3, v8_closure_fa21e1975407c852_u4})
theorem _root_.«Geo06».«SmoothOrthogonalSplitting».«shortExact_splitting» : _root_.«Specs».«Geo06».«SmoothOrthogonalSplitting».«shortExact_splittingType».{v8_closure_fa21e1975407c852_u0, v8_closure_fa21e1975407c852_u1, v8_closure_fa21e1975407c852_u2, v8_closure_fa21e1975407c852_u3, v8_closure_fa21e1975407c852_u4, v8_closure_fa21e1975407c852_u5, v8_closure_fa21e1975407c852_u6} :=
  @_root_.«Geo06».«SmoothOrthogonalSplitting».«shortExact_splitting_conditional».{v8_closure_fa21e1975407c852_u0, v8_closure_fa21e1975407c852_u1, v8_closure_fa21e1975407c852_u2, v8_closure_fa21e1975407c852_u3, v8_closure_fa21e1975407c852_u4, v8_closure_fa21e1975407c852_u5, v8_closure_fa21e1975407c852_u6}
