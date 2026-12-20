import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Spinors
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitaryAction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
noncomputable section

namespace Geo0702.Spin

open Set Filter Bundle
open SmoothManifolds (ModelKind subset_maximalExtension manifoldContDiffAt_iff_oneChart
  exists_euclidean_productCoordinates differential_product exists_openSubset_smoothManifold
  exists_product_smoothManifold productAtlas_isContDiffAtlas productChart_val productChart_source)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.ProductData SmoothManifolds.TangentData
open P202.MetricData
open Geo0702.SpinStructureData SpinorBundleSpec Geo0702.BundleData
open Geo0702.CliffordSpec SpinModuleSpec UnitaryActionSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open scoped Topology ContDiff InnerProductSpace Matrix

open private smooth_pair smooth_of_restrictions
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private atlasCompatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
open private chart_decompose localFrameCoordinates sectionFrame_eval from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private mk_eq_chartPoint chartCover from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle

universe u v

private theorem smoothComp {X : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {a b c : ModelKind} {r s t : ℕ} {SX : SmoothManifold r a X}
    {SY : SmoothManifold s b Y} {SZ : SmoothManifold t c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap SX SY f) (hg : IsSmoothMap SY SZ g) :
    IsSmoothMap SX SZ (fun x => g (f x)) :=
  SmoothManifolds.manifoldContDiff_comp _ _ _ _ SY.smoothStructure.property.1.1 f g hf hg

section Smooth

open SmoothManifolds.FrameData (VectorSmooth VectorSmoothAt)

private theorem smooth_to_standard {d r : ℕ} {X : Type u} [TopologicalSpace X]
    {S : SmoothManifold d .euclidean X} {T : SmoothManifold r .euclidean (Euclidean r)}
    (hT : StandardModel T) {f : X → Euclidean r}
    (hf : VectorSmooth S.smoothStructure.val f) : IsSmoothMap S T f := by
  intro x
  obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    T.smoothStructure.property.1 f x).mpr
  exact ⟨(hf x).1, c, hc, fiberChart r, hT, hx, mem_univ _, (hf x).2 c hc hx⟩

private theorem smoothInChartFamily {d : ℕ} {X : Type u} [TopologicalSpace X]
    {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : SmoothManifold d .euclidean X) (chart : X → ModelChart d .euclidean X)
    (hAtlas : S.smoothStructure.val = SmoothManifolds.maximalExtension ⊤ (range chart))
    (center : ∀ x, x ∈ (chart x).source) (f : X → W)
    (hf : ∀ x y, y ∈ (chart x).target →
      ContDiffAt ℝ ∞ (fun z : Euclidean d => f ((chart x).symm ⟨z, mem_univ z⟩)) y.val) :
    VectorSmooth S.smoothStructure.val f := by
  intro x
  let c := chart x
  let U := (fun z : Euclidean d => (⟨z, mem_univ z⟩ : ModelSpace d .euclidean)) ⁻¹' c.target
  have hc : c ∈ S.smoothStructure.val := by
    rw [hAtlas]
    exact subset_maximalExtension (atlasCompatible S chart center hAtlas) (mem_range_self x)
  apply SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart S f x c hc (center x)
    U (c.open_target.preimage (continuous_id.subtype_mk _)) (c.map_source (center x))
    (fun z => f (c.symm ⟨z, mem_univ z⟩))
  · intro z hz
    exact (hf x ⟨z, mem_univ z⟩ hz).contDiffWithinAt
  · filter_upwards [c.open_source.mem_nhds (center x)] with y hy
    exact congrArg f (c.left_inv hy)

private theorem liftedOperatorSmooth {n m : ℕ} {C : SpinCover n} (D : SmoothSpinCover.{u} C)
    {ρ : SpinGroup n →* unitary (Operator m)} (hρ : SmoothInCoverCharts D.spin ρ) :
    VectorSmooth D.manifold.smoothStructure.val
      (fun s : ULift.{u} (SpinGroup n) => (ρ s.down : Operator m)) := by
  have h := smoothInChartFamily D.spin.manifold D.spin.chart D.spin.maximal_eq D.spin.center
    (fun s => (ρ s : Operator m)) (fun x y hy => hρ x y hy)
  intro s
  exact VectorSmoothAt.comp (g := ULift.down) D.spin.manifold.smoothStructure.property.1.1 (h s.down) (D.down_smooth s)

private def liftedRepresentation {n m : ℕ} (ρ : SpinGroup n →* unitary (Operator m))
    (h : Continuous (fun s : ULift.{u} (SpinGroup n) => (ρ s.down : Operator m))) :
    Representation ℂ (ULift.{u} (SpinGroup n)) (SpinFiberModel.{u} m) where
  linear :=
    { toFun := fun s =>
        ((ContinuousLinearEquiv.ulift : SpinFiberModel.{u} m ≃L[ℂ] Spinors m).toLinearEquiv.trans
          (Unitary.linearIsometryEquiv (ρ s.down)).toLinearEquiv).trans
            (ContinuousLinearEquiv.ulift : SpinFiberModel.{u} m ≃L[ℂ] Spinors m).symm.toLinearEquiv
      map_one' := by
        apply LinearEquiv.ext
        intro ψ
        apply ULift.ext
        change (ρ ((1 : ULift.{u} (SpinGroup n)).down) : Operator m) ψ.down = ψ.down
        simp
      map_mul' := by
        intro s t
        apply LinearEquiv.ext
        intro ψ
        apply ULift.ext
        change (ρ (s.down * t.down) : Operator m) ψ.down =
          (ρ s.down : Operator m) ((ρ t.down : Operator m) ψ.down)
        rw [map_mul]
        rfl }
  continuous_apply := by
    let d : SpinFiberModel.{u} m ≃L[ℂ] Spinors m := ContinuousLinearEquiv.ulift
    exact d.symm.continuous.comp ((h.comp continuous_fst).clm_apply (d.continuous.comp continuous_snd))

private theorem liftedActionSmooth {n m r : ℕ} {C : SpinCover n} (D : SmoothSpinCover.{u} C)
    {ρ : SpinGroup n →* unitary (Operator m)}
    (hρ : VectorSmooth D.manifold.smoothStructure.val
      (fun s : ULift.{u} (SpinGroup n) => (ρ s.down : Operator m)))
    (h : Continuous (fun s : ULift.{u} (SpinGroup n) => (ρ s.down : Operator m)))
    (e : SpinFiberModel.{u} m ≃L[ℝ] Euclidean r)
    (T : SmoothManifold r .euclidean (Euclidean r)) (hT : StandardModel T) :
    SmoothAction D.manifold T e (liftedRepresentation ρ h) := by
  obtain ⟨coords⟩ := exists_euclidean_productCoordinates (SpinCoverSpec.MatrixGroup.dim n) r
  obtain ⟨Z, _, hZ⟩ := exists_product_smoothManifold D.manifold T coords
  refine ⟨coords, Z, hZ, smooth_to_standard hT ?_⟩
  let d : SpinFiberModel.{u} m ≃L[ℝ] Spinors m := ContinuousLinearEquiv.ulift
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ (Spinors m) (Spinors m) ℝ ℝ).toContinuousLinearMap
  intro z
  obtain ⟨c, hc, hz⟩ := D.manifold.smoothStructure.property.1.1 z.1
  let cc := productChart coords c (fiberChart r)
  have hcc : cc ∈ Z.smoothStructure.val := by
    rw [hZ]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas coords _ _ _ D.manifold.smoothStructure.property.1
        T.smoothStructure.property.1) ⟨c, hc, fiberChart r, hT, rfl⟩
  have hcz : z ∈ cc.source := by
    rw [show cc = productChart coords c (fiberChart r) from rfl, productChart_source]
    exact ⟨hz, mem_univ _⟩
  obtain ⟨U, hU, hzU, E, hE, hEq⟩ := (hρ z.1).2 c hc hz
  let L := coords.linearEquiv.symm.toContinuousLinearEquiv
  let W := (fun w => (L w).1) ⁻¹' U
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := L.contDiff
  have hW : IsOpen W := hU.preimage L.continuous.fst
  have hzW : (cc z).val ∈ W := by
    change (L (cc z).val).1 ∈ U
    rw [show (cc z).val = coords.linearEquiv ((c z.1).val, z.2) by rfl]
    change (coords.linearEquiv.symm (coords.linearEquiv ((c z.1).val, z.2))).1 ∈ U
    exact (congrArg (fun q => q.1 ∈ U) (coords.linearEquiv.symm_apply_apply ((c z.1).val, z.2))).mpr hzU
  let fn := fun w => e (d.symm (restrict (E (L w).1) (d (e.symm (L w).2))))
  have hfn : ContDiffOn ℝ (⊤ : ℕ∞) fn W := by
    have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => restrict (E (L w).1)) W :=
      restrict.contDiff.comp_contDiffOn (hE.comp hL.fst.contDiffOn (fun _ hw => hw))
    have h₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => d (e.symm (L w).2)) W :=
      (d.contDiff.comp e.symm.contDiff).comp_contDiffOn hL.snd.contDiffOn
    exact (e.contDiff.comp d.symm.contDiff).comp_contDiffOn (h₁.clm_apply h₂)
  apply SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart Z _ z cc hcc hcz W hW hzW fn hfn
  filter_upwards [hEq.comp_tendsto continuous_fst.continuousAt] with y hy
  change E (c y.1).val = _ at hy
  change e (d.symm (restrict (E (L (cc y).val).1) (d (e.symm (L (cc y).val).2)))) = _
  rw [show L (cc y).val = ((c y.1).val, y.2) by
    exact coords.linearEquiv.symm_apply_apply _]
  change e (d.symm (restrict (E (c y.1).val) (d (e.symm y.2)))) = _
  rw [hy]
  rfl

end Smooth

section Fibers

variable {M Q G F : Type u} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace G]
  [Group G] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {n r : ℕ} {S : SmoothManifold n .euclidean M}
  (B : PrincipalBundle G M Q) (R : Representation ℂ G F)
  {e : F ≃L[ℝ] Euclidean r} (A : SmoothRealization B R S e)

attribute [local instance] SmoothRealization.addCommGroup SmoothRealization.module
  SmoothRealization.topology

private def sectionRep (i : ChartIndex B) (x : i.val.baseSet) : F ≃ₗ[ℝ] A.Fiber x.val := by
  let t := A.bundle.trivialization i
  letI := A.bundle.linear i
  exact e.toLinearEquiv.trans
    (t.linearEquivAt ℝ x.val
      ((A.bundle.trivialization_baseSet i).symm ▸ (A.chart_domain i).symm ▸ x.property)).symm

private theorem sectionRep_apply (i : ChartIndex B) (x : i.val.baseSet) (ψ : F) :
    sectionRep B R A i x ψ = (A.bundle.trivialization i).symm x.val (e ψ) := rfl

private def fiberChartIndex (x : M) : ChartIndex B := (chartCover B x).choose

private theorem fiberChart_mem (x : M) : x ∈ (fiberChartIndex B x).val.baseSet :=
  (chartCover B x).choose_spec

private def fiberRep (x : M) (p : Q) (hp : B.proj p = x) : F ≃ₗ[ℝ] A.Fiber x :=
  let i := fiberChartIndex B x
  let hx := fiberChart_mem B x
  ((R.linear (i.val.trivialization ⟨p, by change B.proj p ∈ i.val.baseSet; rw [hp]; exact hx⟩).2).restrictScalars ℝ).trans
    (sectionRep B R A i ⟨x, hx⟩)

private theorem fiberRep_class (x : M) (p : Q) (hp : B.proj p = x) (ψ : F) :
    A.toQuotient ⟨x, fiberRep B R A x p hp ψ⟩ = mk B R p ψ := by
  subst x
  let i := fiberChartIndex B (B.proj p)
  let x : i.val.baseSet := ⟨B.proj p, fiberChart_mem B _⟩
  let w := R.linear (i.val.trivialization ⟨p, x.property⟩).2 ψ
  change A.toQuotient ⟨x.val, sectionRep B R A i x w⟩ = _
  exact (A.chart_rep i x w).trans (mk_eq_chartPoint B R i p x.property ψ).symm

private theorem fiberRep_section (i : ChartIndex B) (x : i.val.baseSet) (ψ : F) :
    fiberRep B R A x.val (i.val.section x) (i.val.section_proj x) ψ =
      sectionRep B R A i x ψ := by
  have h := A.toQuotient.injective ((fiberRep_class B R A x.val (i.val.section x) (i.val.section_proj x) ψ).trans
    (A.chart_rep i x ψ).symm)
  exact eq_of_heq (Bundle.TotalSpace.mk.inj h).2

private theorem fiberRep_act (x : M) (p : Q) (hp : B.proj p = x) (s : G) (ψ : F) :
    fiberRep B R A x (B.action.act p s) ((B.proj_act p s).trans hp) ψ =
      fiberRep B R A x p hp (R.linear s ψ) := by
  have h := A.toQuotient.injective ((fiberRep_class B R A x (B.action.act p s) ((B.proj_act p s).trans hp) ψ).trans
    ((Geo0702.associatedRelation B R.action.rep p s ψ).trans
      (fiberRep_class B R A x p hp (R.linear s ψ)).symm))
  exact eq_of_heq (Bundle.TotalSpace.mk.inj h).2

end Fibers


private theorem chartDecomposition {M Q G : Type u}
    [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace G] [Group G]
    (B : PrincipalBundle G M Q) (i : ChartIndex B) (p : Q) (x : M) (hp : B.proj p = x)
    (hx : x ∈ i.val.baseSet) :
    B.action.act (i.val.section ⟨x, hx⟩) (i.val.trivialization ⟨p, by change B.proj p ∈ i.val.baseSet; rw [hp]; exact hx⟩).2 = p := by
  let z : B.proj ⁻¹' i.val.baseSet := ⟨p, by change B.proj p ∈ i.val.baseSet; rw [hp]; exact hx⟩
  have he : (i.val.trivialization z).1 = ⟨x, hx⟩ := Subtype.ext ((i.val.over_base z).trans hp)
  exact he ▸ chart_decompose i.val z

section MarkedFrame

open Geo0702.FrameData

variable {n : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
  {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
  {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
  (F : OrientedFrames D g o) (P : SpinStructure F Q)


private def vectorCoords (n : ℕ) : V n ≃ₗ[ℝ] Euclidean n := WithLp.linearEquiv 2 ℝ (Euclidean n)

private theorem markedFrame_heq (p : Q) {x : M}
    (hp : letI := F.frames.topology; P.val.bundle.proj p = x) (z : V n) :
    letI := F.frames.topology
    HEq (markedFrame F P p hp z) ((P.val.mark p).val.2.val (vectorCoords n z)) := by
  letI := F.frames.topology
  unfold markedFrame
  generalize ((F.frames.projection (P.val.mark p)).symm.trans ((P.val.over_base p).trans hp)) = h
  cases h
  rfl

private theorem markedFrame_isometry (p : Q) {x : M}
    (hp : letI := F.frames.topology; P.val.bundle.proj p = x) (v w : V n) :
    letI := F.frames.topology
    g.form x (markedFrame F P p hp v) (markedFrame F P p hp w) = ⟪v, w⟫_ℝ := by
  letI := F.frames.topology
  unfold markedFrame
  generalize ((F.frames.projection (P.val.mark p)).symm.trans ((P.val.over_base p).trans hp)) = h
  cases h
  change g.form (P.val.mark p).val.1
    ((P.val.mark p).val.2.val (vectorCoords n v))
    ((P.val.mark p).val.2.val (vectorCoords n w)) = _
  rw [(P.val.mark p).val.2.property]
  simp [dotProduct, PiLp.inner_apply, vectorCoords, mul_comm]

private theorem cover_mulVec {C : SpinCover n} (s : ULift.{u} (SpinGroup n)) (z : V n) :
    ((SpinStructureData.SpinCover.hom C s).down : SpinCoverSpec.MatrixGroup.Mat n) *ᵥ vectorCoords n z =
      vectorCoords n ((SpinActionSpec.q n C.rank s.down).val z) := by
  let a := (SpinActionSpec.q n C.rank s.down).val
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : ((SpinStructureData.SpinCover.hom C s).down).val = LinearMap.toMatrix b b a.toLinearMap := by
    change (C.identification (SpinActionSpec.q n C.rank s.down)).val = _
    rw [C.standardFrame]
    ext i j
    simp [SpinCoverSpec.frameMatrix, SpinCoverSpec.axis, LinearMap.toMatrix_apply,
      b, OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply, a]
  rw [hmat]
  have hrepr (y : V n) : b.repr y = vectorCoords n y := by
    funext j
    rfl
  rw [← hrepr z, LinearMap.toMatrix_mulVec_repr, hrepr]
  rfl

private theorem markedFrame_act (p : Q) {x : M} (hp : letI := F.frames.topology; P.val.bundle.proj p = x)
    (s : ULift.{u} (SpinGroup n)) (v : V n) :
    letI := F.frames.topology
    markedFrame F P (P.val.bundle.action.act p s) ((P.val.bundle.proj_act p s).trans hp) v =
      markedFrame F P p hp ((SpinActionSpec.q n C.rank s.down).val v) := by
  letI := F.frames.topology
  apply eq_of_heq
  have heval := markedFrame_heq F P (P.val.bundle.action.act p s)
    ((P.val.bundle.proj_act p s).trans hp) v
  refine heval.trans ?_
  have hmark := P.val.equivariant p s
  have hcongr (q q' : {p : FrameTotal g // IsPositiveFrame o p}) (hq : q = q') :
      HEq (q.val.2.val (vectorCoords n v)) (q'.val.2.val (vectorCoords n v)) := by
    subst q'
    rfl
  refine (hcongr _ _ hmark).trans ?_
  let r := P.val.mark p
  let t := SpinStructureData.SpinCover.hom C s
  let w := vectorCoords n v
  have hcast := F.frames.action r t w
  have hh : HEq ((F.frames.bundle.action.act r t).val.2.val w)
      (r.val.2.val ((t.down : SpinCoverSpec.MatrixGroup.Mat n) *ᵥ w)) :=
    (cast_heq _ _).symm.trans (heq_of_eq hcast)
  have hw : (t.down : SpinCoverSpec.MatrixGroup.Mat n) *ᵥ w =
      vectorCoords n ((SpinActionSpec.q n C.rank s.down).val v) := cover_mulVec (C := C) s v
  exact hh.trans ((heq_of_eq (congrArg r.val.2.val hw)).trans
    (markedFrame_heq F P p hp ((SpinActionSpec.q n C.rank s.down).val v)).symm)

end MarkedFrame

private def modelPairing (m : ℕ) :
    SpinFiberModel.{u} m →ₗ[ℝ] SpinFiberModel.{u} m →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun ψ φ => hermitianPairing ψ.down φ.down)
    (fun _ _ _ => inner_add_right ..)
    (fun _ _ _ => inner_smul_real_right ..)
    (fun _ _ _ => inner_add_left ..)
    (fun _ _ _ => inner_smul_real_left ..)

private def realAction (n m : ℕ) :
    V n →ₗ[ℝ] Module.End ℝ (SpinFiberModel.{u} m) :=
  LinearMap.mk₂ ℝ (fun v ψ => ⟨action n m v ψ.down⟩)
    (fun v w ψ => ULift.ext (by simp))
    (fun a v ψ => ULift.ext (by simp))
    (fun v ψ φ => ULift.ext (by simp))
    (fun a v ψ => ULift.ext ((action n m v).map_smul_of_tower a ψ.down))

private theorem action_intertwines {n m : ℕ} {C : SpinCover n}
    (ρ : SpinGroup n →* unitary (Operator m))
    (h : Continuous (fun s : ULift.{u} (SpinGroup n) => (ρ s.down : Operator m)))
    (heq : ∀ s v, ((ρ s : Operator m) : End m) * action n m v *
          (((ρ s)⁻¹ : unitary (Operator m)) : Operator m).toLinearMap =
        action n m ((SpinActionSpec.q n C.rank s).val v))
    (s : ULift.{u} (SpinGroup n)) (v : V n) (ψ : SpinFiberModel.{u} m) :
    (liftedRepresentation ρ h).linear s (realAction n m v ψ) =
      realAction n m ((SpinActionSpec.q n C.rank s.down).val v)
        ((liftedRepresentation ρ h).linear s ψ) := by
  apply ULift.ext
  let A := (ρ s.down : Operator m)
  let Ainv := (((ρ s.down)⁻¹ : unitary (Operator m)) : Operator m)
  have hInv : Ainv (A ψ.down) = ψ.down := by
    change (Ainv * A) ψ.down = _
    rw [show Ainv * A = 1 from congrArg Subtype.val (inv_mul_cancel (ρ s.down))]
    rfl
  have hv := LinearMap.congr_fun (heq s.down v) (A ψ.down)
  change A (action n m v (Ainv (A ψ.down))) = _ at hv
  change A (action n m v ψ.down) = _
  rw [hInv] at hv
  exact hv


private theorem exists_act_section {M Q G : Type u}
    [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace G] [Group G]
    (B : PrincipalBundle G M Q) (i : ChartIndex B) (x : i.val.baseSet)
    (p : Q) (hp : B.proj p = x.val) :
    ∃ s, B.action.act (i.val.section x) s = p :=
  ⟨_, chartDecomposition B i p x.val hp x.property⟩

section SmoothFrames

open SmoothManifolds.FrameData (VectorSmooth VectorSmoothAt frameSynthesis trivialAtlas)
open SmoothManifolds.Frames (frame_maps frameSynthesis_of_mem trivialAtlas_isContDiffAtlas)
open SmoothManifolds (manifoldContDiffAt_comp manifoldContDiff_id)
open Geo0702.FrameData (FrameTotal IsPositiveFrame frameBasis)
open Specs.Geo0702.Core.Frames (FramePrincipal)
open scoped Matrix.Norms.Elementwise

private theorem smooth_chartSection {n d : ℕ} {M Q G : Type u}
    [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace G] [Group G]
    {S : SmoothManifold n .euclidean M} {L : SmoothManifold d .euclidean G}
    {K : SmoothManifolds.LieBracketData.LieGroupStructure L}
    (B : SmoothPrincipalBundle S L K Q) (i : ChartIndex B.toPrincipalBundle) :
    IsSmoothMap (openManifold S i.val.baseSet i.val.isOpen_baseSet)
      B.totalManifold i.val.section := by
  let U := openManifold S i.val.baseSet i.val.isOpen_baseSet
  obtain ⟨W, _, hW⟩ := B.smooth_charts i.val i.property
  have hpair := smooth_pair W id (fun _ => (1 : G))
    (manifoldContDiff_id _ _ U.smoothStructure.property.1)
    (SmoothManifolds.LieBrackets.constant_smooth U (1 : G))
  have hinc := (exists_openSubset_smoothManifold B.totalManifold _
    (i.val.isOpen_baseSet.preimage B.continuous_proj)).choose_spec.2.2
  exact smoothComp (g := fun z => (i.val.trivialization.symm z).val) hpair
    (smoothComp (g := Subtype.val) hW hinc)

private theorem smooth_trivialPair {n r d : ℕ} {X M : Type u}
    [TopologicalSpace X] [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean X}
    {I : Type v} {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r I E) {f : X → M} {v : X → Euclidean r}
    (hf : IsSmoothMap T S f) (hv : VectorSmooth T.smoothStructure.val v) :
    SmoothManifolds.ManifoldSmooth T.smoothStructure.val (trivialAtlas B)
      (fun x => (f x, v x)) := by
  intro p
  refine ⟨(hf p).1.prodMk (hv p).1, ?_⟩
  intro c hc e he hp he'
  obtain ⟨b, hb, t, ht, rfl⟩ := he
  have ht' : t = fiberChart r := ht
  subst t
  have hfb : f p ∈ b.source := by
    rw [productChart_source] at he'
    exact he'.1
  obtain ⟨U, hU, hpU, F, hF, heF⟩ := (hf p).2 c hc b hb hp hfb
  obtain ⟨V, hV, hpV, G, hG, heG⟩ := (hv p).2 c hc hp
  refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun z => B.coordinates.linearEquiv (F z, G z),
    B.coordinates.linearEquiv.contDiff.contDiffOn.comp
      ((hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right)) (mapsTo_univ _ _), ?_⟩
  filter_upwards [heF, heG] with q hq hq'
  simp only [productChart_val, hq, hq']
  rfl

private theorem smooth_frameEval {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : Geo0702.FrameData.BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (z : Euclidean n) :
    letI := F.frames.topology
    IsSmoothMap F.frames.bundle.totalManifold (tangentRealization S).space.bundle.totalManifold
      (fun p => (⟨p.val.1, p.val.2.val z⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) := by
  letI := F.frames.topology
  let T := (tangentRealization S).space.bundle
  let B := F.frames.bundle
  let U (i : ChartIndex B.toPrincipalBundle) := B.proj ⁻¹' i.val.baseSet
  let hU (i : ChartIndex B.toPrincipalBundle) := i.val.isOpen_baseSet.preimage B.continuous_proj
  apply smooth_of_restrictions U hU (fun p => chartCover B.toPrincipalBundle (B.proj p))
  intro i
  obtain ⟨W, hW, _⟩ := B.smooth_charts i.val i.property
  obtain ⟨b, hb⟩ := F.frames.local_frames i.val i.property
  let A := D.specialOrthogonal
  have hmat := smoothInChartFamily A.manifold A.chart A.maximal_eq A.center
    (fun s => (s : SpinCoverSpec.MatrixGroup.Mat n)) A.inclusion_smooth
  let V := openManifold S i.val.baseSet i.val.isOpen_baseSet
  have hproj := differential_product V F.manifold W.coordinates W.manifold W.atlas_eq
  have hfst := smoothComp hproj.1
    (exists_openSubset_smoothManifold S i.val.baseSet i.val.isOpen_baseSet).choose_spec.2.2
  have hsnd := smoothComp (g := ULift.down) hproj.2.1 F.down_smooth
  let coeff (p : i.val.baseSet × ULift.{u} (SpinCoverSpec.MatrixGroup.SO n)) :=
    (p.2.down : SpinCoverSpec.MatrixGroup.Mat n) *ᵥ z
  have hc : VectorSmooth W.manifold.smoothStructure.val coeff := by
    intro p
    have h := VectorSmoothAt.comp (g := fun p : i.val.baseSet × ULift.{u} (SpinCoverSpec.MatrixGroup.SO n) => p.2.down) A.manifold.smoothStructure.property.1.1
      (hmat p.2.down) (hsnd p)
    apply h.postcomp (h := fun A : SpinCoverSpec.MatrixGroup.Mat n => A *ᵥ z)
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ (⊤ : ℕ∞) (fun A : SpinCoverSpec.MatrixGroup.Mat n => ∑ k, A j k * z k)
    exact ContDiff.sum (fun k _ =>
      (((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp
        (ContinuousLinearMap.proj j : (Fin n → (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ)).contDiff).mul
        contDiff_const))
  have hpair := smooth_trivialPair T hfst hc
  have hsyn := (frame_maps T i.val.baseSet i.val.isOpen_baseSet b).2.2.1
  have hloc : IsSmoothMap W.manifold T.totalManifold
      (fun p => frameSynthesis b (p.1.val, coeff p)) := by
    intro p
    exact manifoldContDiffAt_comp (trivialAtlas_isContDiffAtlas T).1 (hpair p)
      (hsyn (p.1.val, coeff p) ⟨p.1.property, mem_univ _⟩)
  have hs := smoothComp hW hloc
  convert hs using 1
  funext p
  let q := i.val.trivialization p
  change (⟨p.val.val.1, p.val.val.2.val z⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S)) =
    frameSynthesis b (q.1.val, coeff q)
  rw [frameSynthesis_of_mem T i.val.baseSet i.val.isOpen_baseSet b _ q.1.property]
  have hp : p.val.val.1 = q.1.val :=
    ((i.val.over_base p).trans (F.frames.projection p.val)).symm
  apply Bundle.TotalSpace.ext hp
  exact (localFrameCoordinates F.frames i.val p z).trans
    (heq_of_eq (sectionFrame_eval F.frames i.val b hb q.1 (coeff q)))

end SmoothFrames

private theorem smooth_on_openAtlas {n d : ℕ} {a k : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold d k N} {U : Set M} (hU : IsOpen U)
    {f : U → N} (hf : IsSmoothMap (openManifold S U hU) T f) :
    SmoothManifolds.ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      T.smoothStructure.val f := by
  have hAtlas : (openManifold S U hU).smoothStructure.val =
      SmoothManifolds.maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val U hU) :=
    (exists_openSubset_smoothManifold S U hU).choose_spec.2.1
  have hsub : openSubsetAtlas S.smoothStructure.val U hU ⊆
      (openManifold S U hU).smoothStructure.val := by
    rw [hAtlas]
    exact subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 _ _)
  exact fun x => ⟨(hf x).1, fun c hc => (hf x).2 c (hsub hc)⟩

private def basisFromFrame {n : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : Euclidean n ≃ₗ[ℝ] E) :
    {b : Module.Basis (Fin n) ℝ E //
      b.equivFun.symm = f ∧ ∀ j, b j = f (Pi.single j 1)} := by
  refine ⟨Module.Basis.ofEquivFun f.symm, ?_, ?_⟩
  · rw [Module.Basis.equivFun_ofEquivFun]
    rfl
  · intro j
    exact congrFun (Module.Basis.coe_ofEquivFun f.symm) j

/-- Every principal chart section of the spin structure marks a smooth
orthonormal frame of the actual tangent bundle. -/
private theorem smoothMarkedFrames {n : ℕ} {M Q : Type u}
    [TopologicalSpace M] [TopologicalSpace Q] {S : SmoothManifold n .euclidean M}
    {C : SpinCover n} {D : SmoothSpinCover.{u} C} {g : RiemannianMetric S}
    {o : Geo0702.FrameData.BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q) :
    letI := F.frames.topology
    ∀ i : ChartIndex P.val.bundle.toPrincipalBundle,
      ∃ b : LocalFrame (tangentRealization S).space.bundle i.val.baseSet i.val.isOpen_baseSet,
        ∀ (x : i.val.baseSet) v,
          markedFrame F P (i.val.section x) (i.val.section_proj x) v =
            (b.basis x).equivFun.symm (vectorCoords n v) := by
  letI := F.frames.topology
  intro i
  let fr (x : i.val.baseSet) := (vectorCoords n).symm.trans
    (markedFrame F P (i.val.section x) (i.val.section_proj x))
  let data (x : i.val.baseSet) := basisFromFrame (n := n) (E := TangentSpace S x.val) (fr x)
  let b (x : i.val.baseSet) := (data x).val
  refine ⟨⟨fun j x => b x j, b, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro j
    let z : Euclidean n := Pi.single j 1
    have hs := smoothComp (smooth_chartSection P.val.bundle i)
      (smoothComp P.val.smooth_mark (smooth_frameEval F z))
    have heq : (fun x : i.val.baseSet => (⟨x.val, b x j⟩ :
        Bundle.TotalSpace (Euclidean n) (TangentSpace S))) =
        (fun x => (⟨(P.val.mark (i.val.section x)).val.1,
          (P.val.mark (i.val.section x)).val.2.val z⟩ :
            Bundle.TotalSpace (Euclidean n) (TangentSpace S))) := by
      funext x
      apply Bundle.TotalSpace.ext
      · exact ((F.frames.projection _).symm.trans
          ((P.val.over_base _).trans (i.val.section_proj x))).symm
      · have hb : b x j = fr x z := (data x).property.2 j
        have h := markedFrame_heq F P (i.val.section x) (i.val.section_proj x) ((vectorCoords n).symm z)
        have hz : vectorCoords n ((vectorCoords n).symm z) = z := (vectorCoords n).apply_symm_apply z
        have hEval := congrArg (P.val.mark (i.val.section x)).val.2.val hz
        exact (heq_of_eq hb).trans (h.trans (heq_of_eq hEval))
    exact heq.symm ▸ smooth_on_openAtlas i.val.isOpen_baseSet hs
  · intro x v
    have hb : (b x).equivFun.symm = fr x := (data x).property.1
    have h₁ : markedFrame F P (i.val.section x) (i.val.section_proj x) v =
        fr x (vectorCoords n v) :=
      congrArg (markedFrame F P (i.val.section x) (i.val.section_proj x))
        ((vectorCoords n).symm_apply_apply v).symm
    have h₂ : fr x (vectorCoords n v) = (b x).equivFun.symm (vectorCoords n v) :=
      congrArg (fun e : Euclidean n ≃ₗ[ℝ] TangentSpace S x.val => e (vectorCoords n v)) hb.symm
    exact h₁.trans h₂

set_option maxHeartbeats 5000000 in
theorem spinorBundleConstruction : SpinorBundleSpec.Construction.{u} := by
  intro n m M Q _ _ S C D g o F P hdim
  letI := F.frames.topology
  let B := P.val.bundle.toPrincipalBundle
  obtain ⟨algebraRep, hCliff, ρ, hρval, hρsm, hρeq⟩ := unitaryAction n m C.rank hdim
  have hρ := liftedOperatorSmooth D (hρsm C.identification D.specialOrthogonal D.spin)
  have hcont := continuous_iff_continuousAt.mpr (fun s => (hρ s).1)
  let R := liftedRepresentation ρ hcont
  have hR (s : ULift.{u} (SpinGroup n)) (ψ : SpinFiberModel.{u} m) :
      (R.linear s ψ).down = (ρ s.down : Operator m) ψ.down := rfl
  obtain ⟨coords, hcoords⟩ : ∃ coords : Spinors m ≃L[ℝ] Euclidean (2 ^ m + 2 ^ m),
      ∀ ψ, coords (Complex.I • ψ) = modelI (2 ^ m) (coords ψ) := by
    rw [← spinorDimension m]
    exact Geo0702.AssociatedBundle.complexCoordinates (Spinors m)
  let down : SpinFiberModel.{u} m ≃L[ℝ] SpinModuleSpec.Spinors m := ContinuousLinearEquiv.ulift
  let e := down.trans coords
  have he (ψ : SpinFiberModel.{u} m) : e (Complex.I • ψ) = modelI (2 ^ m) (e ψ) :=
    hcoords ψ.down
  obtain ⟨T, hT⟩ := Geo0702.AssociatedBundle.standardModel (2 ^ m + 2 ^ m)
  obtain ⟨A, ⟨J⟩⟩ :=
    Geo0702.AssociatedBundle.smoothComplex P.val.bundle R e T he hT
      (liftedActionSmooth D hρ hcont e T hT)
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  let rep := fiberRep B R A
  let i₀ (x : M) := fiberChartIndex B x
  let x₀ (x : M) : (i₀ x).val.baseSet := ⟨x, fiberChart_mem B x⟩
  let p₀ (x : M) := (i₀ x).val.section (x₀ x)
  let hp₀ (x : M) : B.proj (p₀ x) = x := (i₀ x).val.section_proj (x₀ x)
  have hinvariant (s : ULift.{u} (SpinGroup n)) (ψ φ : SpinFiberModel.{u} m) :
      modelPairing m (R.linear s ψ) (R.linear s φ) = modelPairing m ψ φ :=
    Unitary.inner_map_map (ρ s.down) φ.down ψ.down
  obtain ⟨form, hformChart, hformSmooth⟩ :=
    Geo0702.AssociatedBundle.smoothBilinearPairing B R A (modelPairing m)
      ((continuous_uliftDown.comp continuous_snd).inner (continuous_uliftDown.comp continuous_fst)) hinvariant
  have hform (x : M) (p : Q) (hp : B.proj p = x) (ψ φ : SpinFiberModel.{u} m) :
      form x (rep x p hp ψ) (rep x p hp φ) = hermitianPairing ψ.down φ.down := by
    obtain ⟨s, hs⟩ := exists_act_section B (i₀ x) (x₀ x) p hp
    subst p
    change form x (fiberRep B R A x (B.action.act (p₀ x) s) _ ψ)
      (fiberRep B R A x (B.action.act (p₀ x) s) _ φ) = _
    rw [fiberRep_act B R A x (p₀ x) (hp₀ x), fiberRep_act B R A x (p₀ x) (hp₀ x),
      fiberRep_section B R A (i₀ x) (x₀ x), fiberRep_section B R A (i₀ x) (x₀ x),
      sectionRep_apply, sectionRep_apply]
    exact (hformChart (i₀ x) (x₀ x) (R.linear s ψ) (R.linear s φ)).trans (hinvariant s ψ φ)
  have hI (x : M) (p : Q) (hp : B.proj p = x) (ψ : SpinFiberModel.{u} m) :
      J.mulI x (rep x p hp ψ) = rep x p hp (Complex.I • ψ) := by
    obtain ⟨s, hs⟩ := exists_act_section B (i₀ x) (x₀ x) p hp
    subst p
    change J.mulI x (fiberRep B R A x (B.action.act (p₀ x) s) _ ψ) =
      fiberRep B R A x (B.action.act (p₀ x) s) _ (Complex.I • ψ)
    rw [fiberRep_act B R A x (p₀ x) (hp₀ x), fiberRep_act B R A x (p₀ x) (hp₀ x),
      fiberRep_section B R A (i₀ x) (x₀ x), fiberRep_section B R A (i₀ x) (x₀ x),
      sectionRep_apply, sectionRep_apply, J.in_chart (i₀ x) x
        ((A.chart_domain (i₀ x)).symm ▸ (x₀ x).property), map_smul, he]
    rfl
  let H : HermitianMetric J :=
    { form := form
      conjugate_symm := by
        intro x a b
        obtain ⟨ψ, rfl⟩ := (rep x (p₀ x) (hp₀ x)).surjective a
        obtain ⟨φ, rfl⟩ := (rep x (p₀ x) (hp₀ x)).surjective b
        rw [hform, hform]
        exact (inner_conj_symm _ _).symm
      positive := by
        intro x a ha
        obtain ⟨ψ, rfl⟩ := (rep x (p₀ x) (hp₀ x)).surjective a
        have hψ : ψ.down ≠ 0 := fun hz => ha (by rw [show ψ = 0 from ULift.ext hz, map_zero])
        rw [hform]
        exact (re_inner_self_pos (𝕜 := ℂ)).mpr hψ
      linear_i := by
        intro x a b
        obtain ⟨ψ, rfl⟩ := (rep x (p₀ x) (hp₀ x)).surjective a
        obtain ⟨φ, rfl⟩ := (rep x (p₀ x) (hp₀ x)).surjective b
        rw [hI, hform, hform]
        exact inner_smul_right _ _ _
      antilinear_i := by
        intro x a b
        obtain ⟨ψ, rfl⟩ := (rep x (p₀ x) (hp₀ x)).surjective a
        obtain ⟨φ, rfl⟩ := (rep x (p₀ x) (hp₀ x)).surjective b
        rw [hI, hform, hform]
        change ⟪Complex.I • φ.down, ψ.down⟫_ℂ = _
        rw [inner_smul_left, Complex.conj_I]
        rfl
      smooth := fun i j l => hformSmooth i _ _ }
  let rep₀ (x : M) := rep x (p₀ x) (hp₀ x)
  let frame₀ (x : M) := markedFrame F P (p₀ x) (hp₀ x)
  let cl (x : M) : TangentSpace S x →ₗ[ℝ] Module.End ℝ (A.Fiber x) :=
    LinearMap.mk₂ ℝ (fun v ψ => rep₀ x (realAction n m ((frame₀ x).symm v) ((rep₀ x).symm ψ)))
      (by intros; simp only [map_add, LinearMap.add_apply])
      (by intros; simp only [map_smul, LinearMap.smul_apply])
      (by intros; simp only [map_add])
      (by intros; simp only [map_smul])
  have hcl (x : M) (p : Q) (hp : B.proj p = x) (v : TangentSpace S x)
      (ψ : SpinFiberModel.{u} m) :
      cl x v (rep x p hp ψ) =
        rep x p hp (realAction n m ((markedFrame F P p hp).symm v) ψ) := by
    obtain ⟨s, hs⟩ := exists_act_section B (i₀ x) (x₀ x) p hp
    subst p
    let p' := B.action.act (p₀ x) s
    let hp' : B.proj p' = x := (B.proj_act (p₀ x) s).trans (hp₀ x)
    let z := (markedFrame F P p' hp').symm v
    have hz : (SpinActionSpec.q n C.rank s.down).val z = (frame₀ x).symm v := by
      apply (frame₀ x).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (markedFrame_act F P (p₀ x) (hp₀ x) s z).symm.trans
        ((markedFrame F P p' hp').apply_symm_apply v)
    change cl x v (fiberRep B R A x p' hp' ψ) = fiberRep B R A x p' hp' (realAction n m z ψ)
    rw [fiberRep_act B R A x (p₀ x) (hp₀ x), fiberRep_act B R A x (p₀ x) (hp₀ x)]
    change rep₀ x (realAction n m ((frame₀ x).symm v)
      ((rep₀ x).symm (rep₀ x (R.linear s ψ)))) =
      rep₀ x (R.linear s (realAction n m z ψ))
    rw [LinearEquiv.symm_apply_apply, action_intertwines (C := C) ρ hcont hρeq, hz]
  refine ⟨algebraRep, hCliff, R, ?_, e, he, A, J, H, rep, cl, fun x => TensorProduct.lift (cl x),
    Geo0702.associatedRelation B R.action.rep, fiberRep_class B R A, hform, hI, hcl,
    ?_, ?_, ?_, fun x v ψ => TensorProduct.lift.tmul (f' := cl x) v ψ, smoothMarkedFrames F P⟩
  · intro s ψ
    rw [hR]
    exact LinearMap.congr_fun (hρval s.down) ψ.down
  · intro x v a
    obtain ⟨ψ, rfl⟩ := (rep₀ x).surjective a
    have hc (η : SpinFiberModel.{u} m) :
        cl x v (rep₀ x η) = rep₀ x (realAction n m ((frame₀ x).symm v) η) :=
      hcl x (p₀ x) (hp₀ x) v η
    have hi (η : SpinFiberModel.{u} m) :
        J.mulI x (rep₀ x η) = rep₀ x (Complex.I • η) := hI x (p₀ x) (hp₀ x) η
    simp only [hi, hc]
    apply congrArg (rep₀ x)
    apply ULift.ext
    exact (action n m ((frame₀ x).symm v)).map_smul Complex.I ψ.down
  · intro x v w a
    obtain ⟨ψ, rfl⟩ := (rep₀ x).surjective a
    obtain ⟨spin, hspin, _⟩ := spinModuleConstruction n m C.rank hdim
    have hc (t : TangentSpace S x) (η : SpinFiberModel.{u} m) :
        cl x t (rep₀ x η) = rep₀ x (realAction n m ((frame₀ x).symm t) η) :=
      hcl x (p₀ x) (hp₀ x) t η
    simp only [hc, ← map_add, ← map_smul]
    apply congrArg (rep₀ x)
    apply ULift.ext
    have h := LinearMap.congr_fun (spin.clifford ((frame₀ x).symm v) ((frame₀ x).symm w)) ψ.down
    rw [hspin] at h
    have hg := markedFrame_isometry F P (p₀ x) (hp₀ x) ((frame₀ x).symm v) ((frame₀ x).symm w)
    change g.form x (frame₀ x ((frame₀ x).symm v)) (frame₀ x ((frame₀ x).symm w)) = _ at hg
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hg
    change action n m ((frame₀ x).symm v) (action n m ((frame₀ x).symm w) ψ.down) +
      action n m ((frame₀ x).symm w) (action n m ((frame₀ x).symm v) ψ.down) =
        (-2 * g.form x v w) • ψ.down
    rw [hg]
    exact h
  · intro x v a b
    obtain ⟨ψ, rfl⟩ := (rep₀ x).surjective a
    obtain ⟨φ, rfl⟩ := (rep₀ x).surjective b
    obtain ⟨spin, hspin, _⟩ := spinModuleConstruction n m C.rank hdim
    have hc (η : SpinFiberModel.{u} m) :
        cl x v (rep₀ x η) = rep₀ x (realAction n m ((frame₀ x).symm v) η) :=
      hcl x (p₀ x) (hp₀ x) v η
    have hf (η θ : SpinFiberModel.{u} m) :
        H.form x (rep₀ x η) (rep₀ x θ) = hermitianPairing η.down θ.down :=
      hform x (p₀ x) (hp₀ x) η θ
    simp only [hc, hf]
    change hermitianPairing (action n m ((frame₀ x).symm v) ψ.down) φ.down =
      -hermitianPairing ψ.down (action n m ((frame₀ x).symm v) φ.down)
    rw [← hspin, Geo0702.Spin.adjoint_pairing, spin.skewAdjoint]
    exact inner_neg_left _ _

end Geo0702.Spin
