import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryHorizontalLifts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundarySubmersionFibers
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions

/-! A boundary-tangent splitting of the differential, obtained by averaging
local splittings on the given tangent bundles. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000

namespace Geo06.BoundaryHorizontalLifts

open SmoothManifolds (ModelKind manifoldContDiffAt_comp manifoldContDiff_id
  scalarContDiffAt_iff)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.MapClassData
  SmoothManifolds.BoundaryRegularLevelData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ConstantRankData SmoothManifolds.SectionExtensionData
  SmoothManifolds.FrameData SmoothManifolds.PartitionData
open Specs.Geo06.BoundaryHorizontalLifts
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open Specs.Geo06.TangentDifferential (differentialValue)
open Bundle Set Filter
open scoped Topology BigOperators ContDiff

universe u v w z t

section Bundles

variable {d r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d a M} {ι : Type v} {κ : Type t}
  {E : M → Type w} {F : M → Type z}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  [TopologicalSpace (TotalSpace (Euclidean s) F)]
  (B : SmoothVectorBundle S r ι E) (C : SmoothVectorBundle S s κ F)

private theorem open_baseSet (i : ι) : IsOpen (B.baseSet i) :=
  B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet

/-- Keep a fixed choice of input directions and correct the output by
inverting the nearby matrix on those directions. -/
private theorem local_right_inverse (A : SmoothBundleMorphism B C)
    (K : (p : M) → Submodule ℝ (E p)) (x : M) (W : Set M) (hW : IsOpen W)
    (i : ι) (j : κ) (hxW : x ∈ W) (hi : x ∈ B.baseSet i) (hj : x ∈ C.baseSet j)
    (J : Euclidean s →L[ℝ] Euclidean r)
    (hJ : ∀ v, SmoothManifolds.ConstantRankBundles.morphismMatrix B C A i j x (J v) = v)
    (hK : ∀ y ∈ W, ∀ (hyi : y ∈ B.baseSet i) v,
      (B.fiberCoordinates i y hyi).symm (J v) ∈ K y) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ L : (p : M) → F p →ₗ[ℝ] E p,
        (∀ q : TotalSpace (Euclidean s) F, q.proj ∈ U →
          ManifoldSmoothAt C.totalManifold.smoothStructure.val
            B.totalManifold.smoothStructure.val
            (fun q => (⟨q.proj, L q.proj q.snd⟩ : TotalSpace (Euclidean r) E)) q) ∧
        (∀ y ∈ U, ∀ v, A.linearMap y (L y v) = v ∧ L y v ∈ K y) := by
  classical
  let G := SmoothManifolds.ConstantRankBundles.morphismMatrix B C A i j
  let D := fun y => (G y).comp J
  let U := {y | y ∈ W ∧ y ∈ B.baseSet i ∧ y ∈ C.baseSet j ∧ (D y).IsInvertible}
  have hD (y : M) (hyB : y ∈ B.baseSet i) (hyC : y ∈ C.baseSet j) :
      VectorSmoothAt S.smoothStructure.val D y := by
    have hG := SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt B C A i j y hyB hyC
    exact hG.postcomp ((ContinuousLinearMap.compL ℝ (Euclidean s) (Euclidean r)
      (Euclidean s)).contDiff.clm_apply contDiff_const)
  have hopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyW, hyB, hyC, hyD⟩
    have hDy := (hD y hyB hyC).1.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hyD)
    filter_upwards [hW.mem_nhds hyW, (open_baseSet B i).mem_nhds hyB,
      (open_baseSet C j).mem_nhds hyC, hDy] with z hzW hzB hzC hzD
    exact ⟨hzW, hzB, hzC, hzD⟩
  have hDx : D x = ContinuousLinearMap.id ℝ (Euclidean s) :=
    ContinuousLinearMap.ext hJ
  have hx : x ∈ U := ⟨hxW, hi, hj, by
    rw [hDx]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ _)⟩
  let L (y : M) : F y →ₗ[ℝ] E y :=
    if hy : y ∈ U then
      (B.fiberCoordinates i y hy.2.1).symm.toLinearMap.comp
        (J.toLinearMap.comp ((D y).inverse.toLinearMap.comp
          (C.fiberCoordinates j y hy.2.2.1).toLinearMap))
    else 0
  have happly (y : M) (hy : y ∈ U) (v : F y) :
      L y v = (B.fiberCoordinates i y hy.2.1).symm
        (J ((D y).inverse (C.fiberCoordinates j y hy.2.2.1 v))) := by
    simp [L, dite_eq_left hy]
  refine ⟨U, hopen, hx, L, ?_, ?_⟩
  · intro q hq
    have hInv := (hD q.proj hq.2.1 hq.2.2.1).inverse hq.2.2.2
    have hInv' := hInv.comp S.smoothStructure.property.1.1 (C.projection_smooth q)
    have hv := (hInv'.clm_apply (SmoothManifolds.Frames.trivializationCoordinates_smoothAt
      C j q hq.2.2.1)).postcomp J.contDiff
    apply SmoothManifolds.Frames.smoothAt_from_trivialization B
      C.totalManifold.smoothStructure.property.1 i hq.2.1 (C.projection_smooth q) hv (fun _ => rfl)
    filter_upwards [(C.projection_smooth q).1.preimage_mem_nhds (hopen.mem_nhds hq)] with z hz
    change B.fiberCoordinates i z.proj hz.2.1 (L z.proj z.snd) =
      J ((D z.proj).inverse (C.fiberCoordinates j z.proj hz.2.2.1 z.snd))
    rw [happly _ hz, LinearEquiv.apply_symm_apply]
  · intro y hy v
    rw [happly _ hy]
    refine ⟨?_, hK y hy.1 hy.2.1 _⟩
    apply (C.fiberCoordinates j y hy.2.2.1).injective
    rw [← SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B C A
      i j y hy.2.1 hy.2.2.1]
    change D y ((D y).inverse (C.fiberCoordinates j y hy.2.2.1 v)) = _
    exact hy.2.2.2.self_apply_inverse _

private theorem smooth_finset_sum {X V J : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {b : ModelKind}
    {A : Set (ModelChart n b X)} {x : X} (f : J → X → V) (I : Finset J)
    (h : ∀ j ∈ I, VectorSmoothAt A (f j) x) :
    VectorSmoothAt A (fun y => ∑ j ∈ I, f j y) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using VectorSmoothAt.const A (0 : V) x
  | @insert j I hj ih =>
    have h₁ := h j (Finset.mem_insert_self _ _)
    have h₂ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert hj] using (h₁.prod h₂).postcomp (contDiff_fst.add contDiff_snd)

/-- Locally finite averages of local right inverses preserve a prescribed
fiberwise submodule condition. -/
private theorem patch_right_inverses (A : SmoothBundleMorphism B C)
    (K : (p : M) → Submodule ℝ (E p))
    (hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ L : (p : M) → F p →ₗ[ℝ] E p,
        (∀ q : TotalSpace (Euclidean s) F, q.proj ∈ U →
          ManifoldSmoothAt C.totalManifold.smoothStructure.val
            B.totalManifold.smoothStructure.val
            (fun q => (⟨q.proj, L q.proj q.snd⟩ : TotalSpace (Euclidean r) E)) q) ∧
        (∀ y ∈ U, ∀ v, A.linearMap y (L y v) = v ∧ L y v ∈ K y)) :
    ∃ H : SmoothBundleMorphism C B,
      ∀ x v, A.linearMap x (H.linearMap x v) = v ∧ H.linearMap x v ∈ K x := by
  classical
  choose U hU hx L hs hr using hlocal
  obtain ⟨ρ, ⟨hρ, _, hlf, hsum⟩, hsub⟩ :=
    Geo06.SmoothPartitions.exists_smooth_partition S U hU (fun x => ⟨x, hx x⟩)
  let H (y : M) : F y →ₗ[ℝ] E y := ∑ᶠ k, ρ k y • L k y
  have support_subset (y : M) (I : Finset M)
      (hI : ∀ k, y ∈ sectionSupport (ρ k) → k ∈ I) :
      Function.support (fun k => ρ k y • L k y) ⊆ I := by
    intro k hk
    apply hI
    apply subset_closure
    apply Function.mem_support.mpr
    intro hz
    exact hk (by simp [hz])
  have apply_eq (y : M) (v : F y) (I : Finset M)
      (hI : ∀ k, y ∈ sectionSupport (ρ k) → k ∈ I) :
      H y v = ∑ k ∈ I, ρ k y • L k y v := by
    simp only [H, finsum_eq_sum_of_support_subset _ (support_subset y I hI),
      LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨⟨H, ?_⟩, ?_⟩
  · intro q
    obtain ⟨i, hi⟩ := B.covers q.proj
    obtain ⟨W, hW, hf⟩ := hlf q.proj
    let f (k : M) (z : TotalSpace (Euclidean s) F) :=
      ρ k z.proj • ((B.trivialization i) ⟨z.proj, L k z.proj z.snd⟩).2
    have hterms (k : M) : VectorSmoothAt C.totalManifold.smoothStructure.val (f k) q := by
      by_cases hk : q.proj ∈ sectionSupport (ρ k)
      · have hL := hs k q (hsub k hk)
        have hc := VectorSmoothAt.comp
          (g := fun z : TotalSpace (Euclidean s) F =>
            (⟨z.proj, L k z.proj z.snd⟩ : TotalSpace (Euclidean r) E))
          B.totalManifold.smoothStructure.property.1.1
          (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B i
            ⟨q.proj, L k q.proj q.snd⟩ hi) hL
        have hw : VectorSmoothAt S.smoothStructure.val (ρ k) q.proj :=
          (scalarContDiffAt_iff _ _ _ _).mp (hρ k q.proj)
        have hw' := hw.comp S.smoothStructure.property.1.1 (C.projection_smooth q)
        exact (hw'.prod hc).postcomp (contDiff_fst.smul contDiff_snd)
      · apply (VectorSmoothAt.const _ (0 : Euclidean r) q).congr
        filter_upwards [(C.projection_smooth q).1.preimage_mem_nhds
          (isClosed_closure.compl_mem_nhds hk)] with z hz
        have hz' : ρ k z.proj = 0 :=
          Function.notMem_support.mp (fun h => hz (subset_closure h))
        simp [f, hz']
    have hsum' := smooth_finset_sum f hf.toFinset (fun k _ => hterms k)
    apply SmoothManifolds.Frames.smoothAt_from_trivialization B
      C.totalManifold.smoothStructure.property.1 i hi (C.projection_smooth q) hsum' (fun _ => rfl)
    filter_upwards [(C.projection_smooth q).1.preimage_mem_nhds
      (Filter.Eventually.and hW ((open_baseSet B i).mem_nhds hi))] with z hz
    have hzH := apply_eq z.proj z.snd hf.toFinset (fun k hk =>
      hf.mem_toFinset.mpr ⟨z.proj, hk, hz.1⟩)
    change B.fiberCoordinates i z.proj hz.2 (H z.proj z.snd) = _
    rw [hzH, map_sum]
    simp only [map_smul, f, SmoothVectorBundle.fiberCoordinates_apply]
  · intro y v
    let hf := hlf.point_finite y
    let I := hf.toFinset
    have hI (k : M) (hk : y ∈ sectionSupport (ρ k)) : k ∈ I := hf.mem_toFinset.mpr hk
    rw [apply_eq y v I hI]
    constructor
    · rw [map_sum]
      calc
        _ = ∑ k ∈ I, ρ k y • v := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [map_smul, (hr k y (hsub k (hf.mem_toFinset.mp hk)) v).1]
        _ = v := by
          rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (fun k => ρ k y)
            (fun k hk => hI k (subset_closure hk)), hsum y, one_smul]
    · exact Submodule.sum_mem _ fun k hk =>
        (K y).smul_mem (ρ k y) (hr k y (hsub k (hf.mem_toFinset.mp hk)) v).2

end Bundles

section Boundary

variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold m a M} {TB : SmoothManifolds.TangentBundleData.TangentBundleStructure S}
  {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}

/-- In a fixed tangent chart the boundary directions have constant
coordinates along the entire face. -/
private theorem tangent_range_in_chart (hD : IsNaturalBoundaryStructure S D)
    (R : TangentRealization TB) (i : TangentIndex S)
    (x y : intrinsicBoundary S) :
    letI := R.space.topology
    ∀ (hx : x.val ∈ R.space.bundle.baseSet i) (hy : y.val ∈ R.space.bundle.baseSet i)
      (v : Euclidean m),
    (R.space.bundle.fiberCoordinates i x.val hx).symm v ∈
        LinearMap.range (differentialValue D S Subtype.val hD.1 x) ↔
    (R.space.bundle.fiberCoordinates i y.val hy).symm v ∈
        LinearMap.range (differentialValue D S Subtype.val hD.1 y) := by
  letI := R.space.topology
  intro hx hy v
  cases m with
  | zero =>
    exact False.elim (by simpa [Geo06.IntrinsicBoundary.intrinsicBoundary_zero S] using x.property)
  | succ k =>
    cases a with
    | euclidean =>
      exact False.elim (by simpa [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S] using x.property)
    | halfSpace =>
      have hchart (q : intrinsicBoundary S) (hq : q.val ∈ R.space.bundle.baseSet i) :
          (R.space.bundle.fiberCoordinates i q.val hq).symm v ∈
              LinearMap.range (differentialValue D S Subtype.val hD.1 q) ↔
            v (Fin.last k) = 0 := by
        have hq' : q.val ∈ i.val.source := R.baseSet i ▸ hq
        let e := TB.fiberCoordinates.equiv i.val i.property q.val hq'
        have he : R.space.bundle.fiberCoordinates i q.val hq = e := by
          ext w j
          exact congrFun (R.coordinates i q.val hq' w) j
        rw [he]
        have h := SmoothManifolds.boundary_inclusion_image S D hD
          q i.val i.property hq' _ (Geo06.TangentDifferential.differential_spec D S _ hD.1 q)
          e (TB.fiberCoordinates.isCoordinates i.val i.property q.val hq')
        rw [h.2, LinearEquiv.apply_symm_apply]
      exact (hchart x hx).trans (hchart y hy).symm

end Boundary

theorem exists_boundary_horizontal : exists_boundary_horizontalType.{u} := by
  intro m n a b M N _ _ S T p _ hp _ D hD hsub V
  classical
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  letI := V.source.realization.space.topology
  let B := V.source.realization.space.bundle
  let C := V.pullback.space.bundle
  let A := V.differential
  let K (x : M) : Submodule ℝ (TangentSpace S x) :=
    if hx : x ∈ intrinsicBoundary S then
      LinearMap.range (differentialValue D S Subtype.val hD.1 ⟨x, hx⟩)
    else ⊤
  have hK (x : intrinsicBoundary S) :
      K x.val = LinearMap.range (differentialValue D S Subtype.val hD.1 x) := by
    simp [K, x.property]
  have hsur (x : M) :
      Function.Surjective ((A.linearMap x).comp (K x).subtype) := by
    by_cases hx : x ∈ intrinsicBoundary S
    · let q : intrinsicBoundary S := ⟨x, hx⟩
      obtain ⟨hcomp, hcomp_eq⟩ :=
        Geo06.TangentDifferential.differential_comp_eq D S T Subtype.val p hD.1 hp q
      have hs := (SmoothManifolds.MapClasses.smooth_tangent_invariants D T
        (p ∘ Subtype.val) hcomp q _
        (Geo06.TangentDifferential.differential_spec D T _ hcomp q)).2.2.mp (hsub q)
      intro v
      obtain ⟨z, hz⟩ := hs v
      let I := differentialValue D S Subtype.val hD.1 q
      have hzK : I z ∈ K x := by
        rw [show K x = K q.val from rfl, hK q]
        exact ⟨z, rfl⟩
      refine ⟨⟨I z, hzK⟩, ?_⟩
      change V.differential.linearMap x (I z) = v
      rw [V.differential_eq]
      rw [hcomp_eq] at hz
      exact hz
    · intro v
      obtain ⟨z, hz⟩ := (V.exact x).2.2 v
      exact ⟨⟨z, by simp [K, hx]⟩, hz⟩
  have hExist : ∃ H : HorizontalMorphism V,
      ∀ x v, A.linearMap x (H.linearMap x v) = v ∧ H.linearMap x v ∈ K x := by
    apply patch_right_inverses B C A K
    intro x
    obtain ⟨i, hi⟩ := B.covers x
    obtain ⟨j, hj⟩ := C.covers x
    obtain ⟨L, hL⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr (hsur x))
    let e := B.fiberCoordinates i x hi
    let f := C.fiberCoordinates j x hj
    let J : Euclidean n →L[ℝ] Euclidean m :=
      (e.toLinearMap.comp ((K x).subtype.comp (L.comp f.symm.toLinearMap))).toContinuousLinearMap
    have hJ (v : Euclidean n) :
        SmoothManifolds.ConstantRankBundles.morphismMatrix B C A i j x (J v) = v := by
      rw [SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B C A i j x hi hj]
      change f (A.linearMap x (e.symm (e (L (f.symm v)).val))) = v
      rw [LinearEquiv.symm_apply_apply]
      have heq : A.linearMap x (L (f.symm v)).val = f.symm v :=
        DFunLike.congr_fun hL (f.symm v)
      rw [heq, LinearEquiv.apply_symm_apply]
    have hJmem (v : Euclidean n) : e.symm (J v) ∈ K x := by
      change e.symm (e (L (f.symm v)).val) ∈ K x
      rw [LinearEquiv.symm_apply_apply]
      exact (L (f.symm v)).property
    by_cases hx : x ∈ intrinsicBoundary S
    · apply local_right_inverse B C A K x univ isOpen_univ i j (mem_univ x) hi hj J hJ
      intro y _ hyi v
      by_cases hy : y ∈ intrinsicBoundary S
      · have hxK := hJmem v
        rw [show K x = K (⟨x, hx⟩ : intrinsicBoundary S).val from rfl, hK] at hxK
        rw [show K y = K (⟨y, hy⟩ : intrinsicBoundary S).val from rfl, hK]
        exact (tangent_range_in_chart hD V.source.realization i ⟨x, hx⟩ ⟨y, hy⟩
          hi hyi (J v)).mp hxK
      · simp [K, hy]
    · apply local_right_inverse B C A K x (intrinsicBoundary S)ᶜ
        (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isOpen_compl i j hx hi hj J hJ
      intro y hy _ _
      simp [K, (show y ∉ intrinsicBoundary S from hy)]
  obtain ⟨H, hH⟩ := hExist
  exact ⟨H, ⟨fun x v => (hH x v).1, fun x v => hK x ▸ (hH x.val v).2⟩⟩

theorem lift_smooth_field : lift_smooth_fieldType.{u} := by
  intro m n a b M N _ _ S T p hp V D hD H hH
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  letI := V.source.realization.space.topology
  intro X hX
  let Y := fun x => H.linearMap x (X (p x))
  change SmoothSection V.source.realization.space.bundle Y ∧ _ ∧ _ ∧
    closure {x | Y x ≠ 0} ⊆ p ⁻¹' closure {y | X y ≠ 0}
  have hbase : IsSmoothMap S V.target.realization.space.bundle.totalManifold
      (fun x => ⟨p x, X (p x)⟩) := fun x =>
    manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hp x) (hX (p x))
  have hlift := SmoothManifolds.BundleOperations.pullback_smooth_lift
    V.target.realization.space.bundle V.pullback S id (fun x => X (p x))
    (manifoldContDiff_id ⊤ _ S.smoothStructure.property.1) hbase
  refine ⟨fun x => ?_, fun x => ?_, fun x => hH.2 x _, ?_⟩
  · exact manifoldContDiffAt_comp V.pullback.space.bundle.totalManifold.smoothStructure.property.1.1
      (hlift x) (H.smooth ⟨x, X (p x)⟩)
  · rw [← V.differential_eq]
    exact hH.1 x _
  · apply closure_minimal _ (isClosed_closure.preimage (continuous_iff_continuousAt.mpr
      (fun x => (hp x).1)))
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [Y, hz])

end Geo06.BoundaryHorizontalLifts
