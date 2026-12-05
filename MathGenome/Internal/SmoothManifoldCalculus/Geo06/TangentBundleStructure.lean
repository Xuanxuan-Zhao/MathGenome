import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactness.Lindelof

namespace Geo06.TangentBundleStructure

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.ProductData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentBundleData
open Set Filter TopologicalSpace
open scoped Topology
universe u v

open Specs.Geo06.TangentBundleStructure
@[reducible] def TotalSpace_conditional : TotalSpaceType.{u} :=
  TotalSpaceValue.{u}

@[reducible] def projection_conditional : projectionType.{u} :=
  projectionValue.{u}

@[reducible] def zeroSection_conditional : zeroSectionType.{u} :=
  zeroSectionValue.{u}

@[reducible] def FiberCoordinates_conditional : FiberCoordinatesType.{u} :=
  FiberCoordinatesValue.{u}

@[reducible] def TangentBundleStructure_conditional : TangentBundleStructureType.{u} :=
  TangentBundleStructureValue.{u}

@[reducible] def SmoothScalar_conditional : SmoothScalarType.{v} :=
  SmoothScalarValue.{v}

/-- Realize the intrinsic fibers in every base chart by evaluating their coordinate germs. -/
theorem fiberCoordinates_exists_conditional : fiberCoordinates_existsType.{u} := by
  intro n a M _ S
  classical
  have h (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
      (p : M) (hp : p ∈ e.source) :
      ∃ E : TangentSpace S p ≃ₗ[ℝ] Euclidean n, IsChartCoordinates S p e E := by
    obtain ⟨xs, b, E, hxs, hE, _⟩ :=
      Geo06.TangentDerivations.coordinate_tangent_model S p e he hp
    exact ⟨E, xs, hxs, hE⟩
  exact ⟨{
    equiv := fun e he p hp => Classical.choose (h e he p hp)
    isCoordinates := fun e he p hp => Classical.choose_spec (h e he p hp) }⟩

/-- Intrinsic coordinate linear equivalences are unique, since all coordinate
germs are fixed. Thus choices in their existence do not affect tangent charts. -/
theorem chartCoordinates_unique {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {p : M}
    {e : ModelChart n a M} {E F : TangentSpace S p ≃ₗ[ℝ] Euclidean n}
    (hE : IsChartCoordinates S p e E) (hF : IsChartCoordinates S p e F) : E = F := by
  obtain ⟨xs, hxs, hE⟩ := hE
  obtain ⟨ys, hys, hF⟩ := hF
  ext z i
  rw [hE, hF]
  congr 1
  exact Subtype.ext ((hxs i).trans (hys i).symm)

theorem transition_jacobian_conditional : transition_jacobianType.{u} := by
  intro n a M _ S K e d he hd p hp hpd U F hU hpU hF hrep v
  obtain ⟨xs, hxs, hE⟩ := K.isCoordinates e he p hp
  obtain ⟨ys, hys, hJ⟩ := K.isCoordinates d hd p hpd
  have h := Geo06.TangentDerivations.tangent_coordinates_change S p e d he hd hp hpd xs ys
    (K.equiv e he p hp) (K.equiv d hd p hpd) hxs hys hE hJ F
    ⟨⟨U, hU, hpU, hF⟩, hrep⟩ (K.equiv e he p hp v)
  simpa only [LinearEquiv.symm_apply_apply] using h

/-- Derivatives of a single ambient transition give smooth matrix coefficients
on an ambient neighborhood, including when its center is a boundary point. -/
theorem transition_smooth_conditional : transition_smoothType.{u} := by
  intro n a M _ S K e d he hd p hp hpd
  have hc := S.smoothStructure.property.1.2 e he d hd
  have hpt : e p ∈ (e.symm.trans d).source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨e.map_source hp, by simpa only [e.left_inv hp] using hpd⟩
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := hc.1 (e p) hpt
  refine ⟨U, hU, hpU, fderiv ℝ F, hF.fderiv_of_isOpen hU (by simp), ?_⟩
  intro q hq hqd hqU v
  have hrep : (fun y => F (e y).val) =ᶠ[𝓝 q] (fun y => (d y).val) := by
    filter_upwards [e.open_source.mem_nhds hq, d.open_source.mem_nhds hqd,
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hq)).preimage_mem_nhds
        (hU.mem_nhds hqU)] with y hye hyd hyU
    have hyt : e y ∈ (e.symm.trans d).source := by
      simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
      exact ⟨e.map_source hye, by simpa only [e.left_inv hye] using hyd⟩
    simpa only [OpenPartialHomeomorph.trans_apply, e.left_inv hye] using heq (e y) hyt hyU
  have h := transition_jacobian_conditional S K e d he hd q hq hqd U F hU hqU hF hrep
    ((K.equiv e he q hq).symm v)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

theorem operations_coordinates_conditional :
    operations_coordinatesType.{u} := by
  intro n a M _ S K
  refine ⟨contDiff_fst.prodMk (contDiff_snd.fst.add contDiff_snd.snd),
    contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd), ?_⟩
  intro e he p hp v w s
  exact ⟨map_add _ v w, map_smul _ s v⟩

theorem empty_conditional : emptyType.{u} := by
  intro n a M _ _ S
  exact ⟨fun z => isEmptyElim z.1⟩

/-- The prescribed charts belong to the maximal atlas. This follows from
maximality and symmetry of compatibility, not from an extra certificate. -/
theorem chart_mem {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) :
    letI := B.topology
    B.chart e he ∈ B.manifold.smoothStructure.val := by
  letI := B.topology
  let A := B.manifold.smoothStructure.val
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A := B.manifold.smoothStructure.property.1
  have hmax : maximalExtension (⊤ : ℕ∞) A = A :=
    B.manifold.smoothStructure.property.2 _ (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas hA)
      (Geo06.SmoothAtlases.subset_maximalExtension hA)
  change B.chart e he ∈ A
  rw [← hmax]
  intro d hd
  have hd' := hd
  change d ∈ B.manifold.smoothStructure.val at hd'
  rw [B.maximalAtlas] at hd'
  exact Geo06.SmoothAtlases.contDiffCompatible_symm (hd' (B.chart e he) ⟨e, he, rfl⟩)

/-- Decode a tangent chart back into its base and vector coordinates. -/
theorem chart_decode {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (z : TotalSpace S) (hz : z.1 ∈ e.source) :
    B.productCoordinates.homeomorph.symm (B.chart e he z) =
      (e z.1, ⟨B.fiberCoordinates.equiv e he z.1 hz z.2, mem_univ _⟩) := by
  apply B.productCoordinates.homeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (B.chart_apply e he z hz)


private noncomputable def appendCoordinates (n m : ℕ) :
    (Euclidean n × Euclidean m) ≃L[ℝ] Euclidean (n + m) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.trans
    (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin n ⊕ Fin m => ℝ)
      finSumFinEquiv)).toContinuousLinearEquiv

private theorem appendCoordinates_natAdd (n m : ℕ) (z : Euclidean n × Euclidean m)
    (i : Fin m) : appendCoordinates n m z (i.natAdd n) = z.2 i := by
  rcases z with ⟨x, y⟩
  simp [appendCoordinates, LinearEquiv.piCongrLeft', Equiv.piCongrLeft']

theorem tangentProductCoordinates_exists_conditional : tangentProductCoordinates_existsType := by
  intro n a
  cases a with
  | euclidean =>
    exact ⟨⟨appendCoordinates n n, fun _ => by simp [_root_.SmoothManifolds.ModelData.modelSet]⟩⟩
  | halfSpace =>
    cases n with
    | zero =>
      exact ⟨⟨appendCoordinates 0 0, fun _ => by
        simp [_root_.SmoothManifolds.ModelData.modelSet, halfSpaceSet]⟩⟩
    | succ n =>
      let L := (LinearEquiv.prodComm ℝ (Euclidean (n + 1)) (Euclidean (n + 1)))
        |>.toContinuousLinearEquiv |>.trans (appendCoordinates (n + 1) (n + 1))
      refine ⟨⟨L, ?_⟩⟩
      intro z
      change 0 ≤ appendCoordinates (n + 1) (n + 1) z.swap (Fin.last (n + 1 + n)) ↔
        0 ≤ z.1 (Fin.last n) ∧ True
      rw [and_true]
      rw [show Fin.last (n + 1 + n) = (Fin.last n).natAdd (n + 1) by rfl,
        appendCoordinates_natAdd]
      rfl

section Construction
open scoped Classical
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  (S : SmoothManifold n a M) (K : FiberCoordinates S)
  (C : ProductCoordinates n a n .euclidean a)

private noncomputable def rawFiber (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (z : TotalSpace S) : Euclidean n :=
  if hz : z.1 ∈ e.source then K.equiv e he z.1 hz z.2 else 0

private noncomputable def rawInverse (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (y : ModelSpace (n+n) a) : TotalSpace S :=
  let p := e.symm (C.homeomorph.symm y).1
  ⟨p, if hp : p ∈ e.source then
    (K.equiv e he p hp).symm (C.homeomorph.symm y).2.val else 0⟩

private theorem rawInverse_homeomorph (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (x : ModelSpace n a) (v : ModelSpace n .euclidean) (hx : x ∈ e.target) :
    rawInverse S K C e he (C.homeomorph (x, v)) =
      ⟨e.symm x, (K.equiv e he (e.symm x) (e.map_target hx)).symm v.val⟩ := by
  unfold rawInverse
  generalize hq : C.homeomorph.symm (C.homeomorph (x,v)) = q
  simp only [Homeomorph.symm_apply_apply] at hq
  subst q
  simp only [dite_eq_left (e.map_target hx)]

/-- Set theoretic tangent charts before the topology is constructed. -/
private noncomputable def rawChart (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) :
    PartialEquiv (TotalSpace S) (ModelSpace (n+n) a) where
  toFun z := C.homeomorph (e z.1, ⟨rawFiber S K e he z, mem_univ _⟩)
  invFun := rawInverse S K C e he
  source := projection S ⁻¹' e.source
  target := C.homeomorph '' (e.target ×ˢ univ)
  map_source' z hz := ⟨_, ⟨e.map_source hz, mem_univ _⟩, rfl⟩
  map_target' y hy := by
    obtain ⟨⟨x, v⟩, ⟨hx, _⟩, rfl⟩ := hy
    change e.symm (C.homeomorph.symm (C.homeomorph (x, v))).1 ∈ e.source
    simpa only [Homeomorph.symm_apply_apply] using e.map_target hx
  left_inv' z hz := by
    change z.1 ∈ e.source at hz
    rw [rawInverse_homeomorph S K C e he _ _ (e.map_source hz)]
    have hp := e.map_target (e.map_source hz)
    change (⟨e.symm (e z.1), (K.equiv e he (e.symm (e z.1)) hp).symm
      (rawFiber S K e he z)⟩ : TotalSpace S) = z
    generalize hq : e.symm (e z.1) = q at hp ⊢
    simp only [e.left_inv hz] at hq
    subst q
    simp only [rawFiber, dite_eq_left hz, LinearEquiv.symm_apply_apply]
  right_inv' y hy := by
    obtain ⟨⟨x, v⟩, ⟨hx, _⟩, rfl⟩ := hy
    have hp := e.map_target hx
    change C.homeomorph (e (rawInverse S K C e he (C.homeomorph (x, v))).1,
      ⟨rawFiber S K e he (rawInverse S K C e he (C.homeomorph (x, v))), mem_univ _⟩) = _
    rw [rawInverse_homeomorph S K C e he _ _ hx]
    simp only [rawFiber, dite_eq_left hp, e.right_inv hx, LinearEquiv.apply_symm_apply]


private theorem rawChart_apply (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (z : TotalSpace S) (hz : z.1 ∈ e.source) :
    (rawChart S K C e he z).val = C.linearEquiv
      ((e z.1).val, K.equiv e he z.1 hz z.2) := by
  change C.linearEquiv ((e z.1).val, rawFiber S K e he z) = _
  simp only [rawFiber, dite_eq_left hz]

private theorem rawChart_overlap (e d : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val) :
    ((rawChart S K C e he).symm.trans (rawChart S K C d hd)).source =
      C.homeomorph '' ((e.symm.trans d).source ×ˢ univ) := by
  ext y
  obtain ⟨⟨x,v⟩, rfl⟩ := C.homeomorph.surjective y
  simp [PartialEquiv.trans_source, rawChart, rawInverse, _root_.SmoothManifolds.TangentBundleData.projection,
    C.homeomorph.injective.mem_set_image]

private theorem rawChart_overlap_open (e d : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val) :
    IsOpen ((rawChart S K C e he).symm.trans (rawChart S K C d hd)).source := by
  rw [rawChart_overlap]
  exact C.homeomorph.isOpenMap _ ((e.symm.trans d).open_source.prod isOpen_univ)

private theorem rawChart_transition_apply (e d : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (x : ModelSpace n a) (v : ModelSpace n .euclidean)
    (hx : x ∈ e.target) (hxd : e.symm x ∈ d.source) :
    (((rawChart S K C e he).symm.trans (rawChart S K C d hd))
      (C.homeomorph (x,v))).val = C.linearEquiv ((d (e.symm x)).val,
        K.equiv d hd (e.symm x) hxd ((K.equiv e he (e.symm x) (e.map_target hx)).symm v.val)) := by
  change (rawChart S K C d hd (rawInverse S K C e he (C.homeomorph (x,v)))).val = _
  rw [rawInverse_homeomorph S K C e he x v hx, rawChart_apply S K C d hd _ hxd]
private theorem rawChart_transition_smooth (e d : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val) :
    ContDiffOnModel (⊤ : ℕ∞)
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd))
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd)).source := by
  intro y hy
  obtain ⟨⟨x,v⟩, rfl⟩ := C.homeomorph.surjective y
  have hxs : x ∈ (e.symm.trans d).source := by
    rw [rawChart_overlap] at hy
    simpa only [C.homeomorph.injective.mem_set_image, mem_prod, mem_univ, and_true] using hy
  have hx : x ∈ e.target := hxs.1
  have hxd : e.symm x ∈ d.source := hxs.2
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := S.smoothStructure.property.1.2 e he d hd |>.1 x hxs
  obtain ⟨V, hV, hxV, A, hA, hAeq⟩ := transition_smooth_conditional S K e d he hd
    (e.symm x) (e.map_target hx) hxd
  rw [e.right_inv hx] at hxV
  let W : Set (Euclidean (n+n)) := C.linearEquiv.symm ⁻¹' ((U ∩ V) ×ˢ univ)
  refine ⟨W, ((hU.inter hV).prod isOpen_univ).preimage C.linearEquiv.symm.continuous,
    ?_, fun z => C.linearEquiv (F (C.linearEquiv.symm z).1,
      A (C.linearEquiv.symm z).1 (C.linearEquiv.symm z).2), ?_, ?_⟩
  · change C.linearEquiv.symm (C.linearEquiv (x.val, v.val)) ∈ (U ∩ V) ×ˢ univ
    rw [C.linearEquiv.symm_apply_apply]
    exact ⟨⟨hxU,hxV⟩, mem_univ _⟩
  · exact C.linearEquiv.contDiff.contDiffOn.comp
      ((hF.comp C.linearEquiv.symm.contDiff.fst.contDiffOn (fun _ hz => hz.1.1)).prodMk
        ((hA.comp C.linearEquiv.symm.contDiff.fst.contDiffOn (fun _ hz => hz.1.2)).clm_apply
          C.linearEquiv.symm.contDiff.snd.contDiffOn)) (mapsTo_univ _ _)
  · intro y' hy' hy'W
    obtain ⟨⟨x',v'⟩, rfl⟩ := C.homeomorph.surjective y'
    have hxs' : x' ∈ (e.symm.trans d).source := by
      rw [rawChart_overlap] at hy'
      simpa only [C.homeomorph.injective.mem_set_image, mem_prod, mem_univ, and_true] using hy'
    change C.linearEquiv.symm (C.linearEquiv (x'.val,v'.val)) ∈ (U ∩ V) ×ˢ univ at hy'W
    rw [C.linearEquiv.symm_apply_apply] at hy'W
    change C.linearEquiv (F (C.linearEquiv.symm (C.linearEquiv (x'.val,v'.val))).1,
      A (C.linearEquiv.symm (C.linearEquiv (x'.val,v'.val))).1
        (C.linearEquiv.symm (C.linearEquiv (x'.val,v'.val))).2) = _
    rw [C.linearEquiv.symm_apply_apply,
      rawChart_transition_apply S K C e d he hd x' v' hxs'.1 hxs'.2]
    congr 1
    apply Prod.ext
    · exact hFeq x' hxs' hy'W.1.1
    · have hAe := hAeq (e.symm x') (e.map_target hxs'.1) hxs'.2
        (by simpa only [e.right_inv hxs'.1] using hy'W.1.2) v'.val
      simpa only [e.right_inv hxs'.1] using hAe
private theorem contDiffOnModel_continuousOn {k : ℕ} {b : ModelKind}
    {f : ModelSpace k b → ModelSpace k b} {s : Set (ModelSpace k b)}
    (hf : ContDiffOnModel (⊤ : ℕ∞) f s) : ContinuousOn f s := by
  intro x hx
  obtain ⟨U,hU,hxU,F,hF,heq⟩ := hf x hx
  apply tendsto_subtype_rng.mpr
  have hc : ContinuousAt (fun y : ModelSpace k b => F y.val) x :=
    (hF.continuousOn.continuousAt (hU.mem_nhds hxU)).comp continuous_subtype_val.continuousAt
  exact hc.continuousWithinAt.congr_of_eventuallyEq
    (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))] with y hy hyU
      exact (heq y hy hyU).symm)
    (heq x hx hxU).symm

private theorem rawChart_transition_continuousOn (e d : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val) :
    ContinuousOn ((rawChart S K C e he).symm.trans (rawChart S K C d hd))
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd)).source :=
  contDiffOnModel_continuousOn (rawChart_transition_smooth S K C e d he hd)


variable (A : ParametrizationAtlas (n+n) a (TotalSpace S))
    (hA : ∀ e he, rawChart S K C e he ∈ A.atlas)

private noncomputable def madeChart (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) :
    @ModelChart (n+n) a (TotalSpace S) (parametrizationTopology A) :=
  A.openPartialHomeomorph (rawChart S K C e he) (hA e he)

private theorem madeChart_decode (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (z : TotalSpace S) :
    C.homeomorph.symm (madeChart S K C A hA e he z) =
      (e z.1, ⟨rawFiber S K e he z, mem_univ _⟩) := by
  exact C.homeomorph.symm_apply_apply _

include K C hA in
private theorem made_projection_continuous :
    @Continuous (TotalSpace S) M (parametrizationTopology A) _ (projection S) := by
  letI := parametrizationTopology A
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 z.1
  let t := madeChart S K C A hA e he
  have hz : z ∈ t.source := hp
  have htarget : (C.homeomorph.symm (t z)).1 ∈ e.target := by
    rw [madeChart_decode]
    exact e.map_source hp
  have hdec : ContinuousAt
      (fun y : TotalSpace S => (C.homeomorph.symm (t y)).1) z :=
    continuous_fst.continuousAt.comp
      (C.homeomorph.symm.continuous.continuousAt.comp (t.continuousAt hz))
  have hc : ContinuousAt (fun y : TotalSpace S =>
      e.symm ((C.homeomorph.symm (t y)).1)) z :=
    (e.symm.continuousAt htarget).comp
      (f := fun y : TotalSpace S => (C.homeomorph.symm (t y)).1) hdec
  apply hc.congr
  filter_upwards [t.open_source.mem_nhds hz] with y hy
  change e.symm ((C.homeomorph.symm (t y)).1) = y.1
  rw [madeChart_decode]
  exact e.left_inv hy

include K C hA in
private theorem made_hausdorff : @T2Space (TotalSpace S) (parametrizationTopology A) := by
  letI := parametrizationTopology A
  letI := S.topologicalManifold.hausdorff
  apply t2Space_iff_disjoint_nhds.mpr
  intro z w hne
  by_cases hbase : z.1 = w.1
  · obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 z.1
    let t := madeChart S K C A hA e he
    have hz : z ∈ t.source := hp
    have hw : w ∈ t.source := by
      change w.1 ∈ e.source
      rw [← hbase]
      exact hp
    have hcoord : t z ≠ t w := fun h => hne (t.injOn hz hw h)
    exact (t.continuousAt hz).disjoint (disjoint_nhds_nhds.mpr hcoord) (t.continuousAt hw)
  · exact (made_projection_continuous S K C A hA).continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hbase)
      (made_projection_continuous S K C A hA).continuousAt


include K C in
private theorem bundleOfRawCharts
    (hopen : ∀ e d he hd, IsOpen
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd)).source)
    (hcont : ∀ e d he hd, ContinuousOn
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd))
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd)).source)
    (hsm : ∀ e d he hd, ContDiffOnModel (⊤ : ℕ∞)
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd))
      ((rawChart S K C e he).symm.trans (rawChart S K C d hd)).source) :
    Nonempty (TangentBundleStructure S) := by
  classical
  let D : Set (PartialEquiv (TotalSpace S) (ModelSpace (n+n) a)) :=
    {t | ∃ e he, t = rawChart S K C e he}
  have hcover : ∀ z : TotalSpace S, ∃ t ∈ D, z ∈ t.source := by
    intro z
    obtain ⟨e, he, hz⟩ := S.smoothStructure.property.1.1 z.1
    exact ⟨rawChart S K C e he, ⟨e, he, rfl⟩, hz⟩
  have hDopen : ∀ e ∈ D, ∀ d ∈ D, IsOpen (e.symm.trans d).source := by
    rintro e ⟨e, he, rfl⟩ d ⟨d, hd, rfl⟩
    exact hopen e d he hd
  have hDcont : ∀ e ∈ D, ∀ d ∈ D,
      ContinuousOn (e.symm.trans d) (e.symm.trans d).source := by
    rintro e ⟨e, he, rfl⟩ d ⟨d, hd, rfl⟩
    exact hcont e d he hd
  let A := parametrizationAtlasOfCover D hcover hDopen hDcont
  have hA : ∀ e he, rawChart S K C e he ∈ A.atlas :=
    fun e he => ⟨e, he, rfl⟩
  letI := S.topologicalManifold.secondCountable
  let I := {e : ModelChart n a M // e ∈ S.smoothStructure.val}
  obtain ⟨P, hP, hPc⟩ := isLindelof_univ.elim_countable_subcover
    (fun e : I => e.val.source) (fun e => e.val.open_source)
    (by
      intro p _
      obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
      exact mem_iUnion.mpr ⟨⟨e, he⟩, hp⟩)
  letI := hP.to_subtype
  letI := parametrizationTopology A
  have hcharts : parametrizationCharts A =
      {t | ∃ e he, t = madeChart S K C A hA e he} := by
    ext t
    change (t ∈ ⋃ e : PartialEquiv (TotalSpace S) (ModelSpace (n+n) a),
      ⋃ he : e ∈ A.atlas, {A.openPartialHomeomorph e he}) ↔ _
    simp only [mem_iUnion, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e, he, rfl⟩ := he
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨rawChart S K C e he, hA e he, rfl⟩
  have hcompat : ∀ e ∈ parametrizationCharts A, ∀ d ∈ parametrizationCharts A,
      ContDiffCompatible (⊤ : ℕ∞) e d := by
    rw [hcharts]
    rintro t ⟨e, he, rfl⟩ s ⟨d, hd, rfl⟩
    constructor
    · exact hsm e d he hd
    · change ContDiffOnModel (⊤ : ℕ∞)
        ((rawChart S K C d hd).symm.trans (rawChart S K C e he))
        ((rawChart S K C d hd).symm.trans (rawChart S K C e he)).source
      exact hsm d e hd he
  have hcov : IsAtlas (parametrizationCharts A) := by
    rw [hcharts]
    intro z
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 z.1
    exact ⟨madeChart S K C A hA e he, ⟨e, he, rfl⟩, hp⟩
  let t (i : P) := madeChart S K C A hA i.val.val i.val.property
  haveI : ∀ i : P, SecondCountableTopology (t i).source :=
    fun i => (t i).toHomeomorphSourceTarget.secondCountableTopology
  have hcount : SecondCountableTopology (TotalSpace S) := by
    apply secondCountableTopology_of_countable_cover (U := fun i : P => (t i).source)
      (fun i => (t i).open_source)
    apply iUnion_eq_univ_iff.mpr
    intro z
    obtain ⟨e, he, hp⟩ := mem_iUnion₂.mp (hPc (mem_univ z.1))
    exact ⟨⟨e, he⟩, hp⟩
  let R : SmoothManifold (n+n) a (TotalSpace S) :=
    ⟨⟨made_hausdorff S K C A hA, hcount, parametrizationCharts A, hcov⟩,
      ⟨maximalExtension (⊤ : ℕ∞) (parametrizationCharts A),
        Geo06.SmoothAtlases.maximalExtension_isMaximal ⟨hcov, hcompat⟩⟩⟩
  exact ⟨{
    topology := parametrizationTopology A
    productCoordinates := C
    fiberCoordinates := K
    manifold := R
    chart := madeChart S K C A hA
    chart_source := fun _ _ => rfl
    chart_target := fun _ _ => rfl
    chart_apply := fun e he z hz => rawChart_apply S K C e he z hz
    maximalAtlas := congrArg (maximalExtension (⊤ : ℕ∞)) hcharts }⟩

end Construction

/-- Tangent charts glue the disjoint union of the intrinsic derivation spaces. -/
theorem exists_bundle_conditional : exists_bundleType.{u} := by
  intro n a M _ S
  obtain ⟨K⟩ := fiberCoordinates_exists_conditional S
  obtain ⟨C⟩ := tangentProductCoordinates_exists_conditional n a
  exact bundleOfRawCharts S K C (rawChart_overlap_open S K C)
    (rawChart_transition_continuousOn S K C)
    (rawChart_transition_smooth S K C)

section Extensions
variable {X : Type u} [TopologicalSpace X] {n m l : ℕ} {r : ℕ∞}
  {ι : X → Euclidean n} {f : X → Euclidean m} {g : X → Euclidean l} {x : X}

private theorem extensionComp (hg : LocalCoordinateExtension r f g x)
    (hf : LocalCoordinateExtension r ι f x) : LocalCoordinateExtension r ι g x := by
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hf
  obtain ⟨V, hV, hxV, G, hG, heG⟩ := hg
  refine ⟨U ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hxU, ?_⟩, G ∘ F,
    hG.comp (hF.mono inter_subset_left) (fun _ hy => hy.2), ?_⟩
  · change F (ι x) ∈ V
    rw [heF.eq_of_nhds]
    exact hxV
  · exact (heF.fun_comp G).trans heG

/-- Pull a germ back along a continuous map of source spaces. -/
private theorem extensionPrecomp {Y : Type v} [TopologicalSpace Y] {p : Y} {h : Y → X}
    (hf : LocalCoordinateExtension r ι f x) (hh : ContinuousAt h p) (hp : h p = x) :
    LocalCoordinateExtension r (ι ∘ h) (f ∘ h) p := by
  subst x
  obtain ⟨U, hU, hx, F, hF, he⟩ := hf
  exact ⟨U, hU, hx, F, hF, he.comp_tendsto hh⟩

end Extensions

section ChartCalculus
variable {n m l : ℕ} {a b c : ModelKind}
  {M : Type u} {N : Type v} {P : Type*}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The upstream transition extension gives the same germ in the manifold. -/
private theorem chartTransitionExtension {r : ℕ∞} {e d : ModelChart n a M}
    (h : ContDiffCompatible r e d) {x : M} (hx : x ∈ e.source) (hxd : x ∈ d.source) :
    ChartContDiffAt r e d id x := by
  have hxt : e x ∈ (e.symm.trans d).source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨e.map_source hx, by simpa only [e.left_inv hx] using hxd⟩
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := h.1 (e x) hxt
  refine ⟨U, hU, hxU, F, hF, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx, d.open_source.mem_nhds hxd,
    ((continuous_subtype_val.continuousAt.comp (e.continuousAt hx)).preimage_mem_nhds
      (hU.mem_nhds hxU))] with y hye hyd hyU
  have hyt : e y ∈ (e.symm.trans d).source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨e.map_source hye, by simpa only [e.left_inv hye] using hyd⟩
  have := heq (e y) hyt hyU
  simpa only [OpenPartialHomeomorph.trans_apply, e.left_inv hye, id_eq] using this

/-- Pre- and post-composition by coordinate transitions proves chart independence. -/
private theorem changeCharts {r : ℕ∞}
    {e e' : ModelChart n a M} {d d' : ModelChart m b N}
    {f : M → N} {x : M} (hf : ContinuousAt f x)
    (he : ContDiffCompatible r e' e) (hd : ContDiffCompatible r d d')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hfx : f x ∈ d.source) (hfx' : f x ∈ d'.source)
    (h : ChartContDiffAt r e d f x) : ChartContDiffAt r e' d' f x := by
  have hsource := chartTransitionExtension he hx' hx
  have htarget := extensionPrecomp
    (chartTransitionExtension hd hfx hfx') hf rfl
  exact extensionComp htarget (extensionComp h hsource)

private theorem smoothAt_iff_oneChart
    (r : ℕ∞) (A : Set (ModelChart n a M)) (B : Set (ModelChart m b N))
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B) (f : M → N) (x : M) :
    ManifoldContDiffAt r A B f x ↔
      ContinuousAt f x ∧ ∃ e ∈ A, ∃ d ∈ B,
        x ∈ e.source ∧ f x ∈ d.source ∧ ChartContDiffAt r e d f x := by
  constructor
  · intro h
    obtain ⟨e, he, hx⟩ := hA.1 x
    obtain ⟨d, hd, hfx⟩ := hB.1 (f x)
    exact ⟨h.1, e, he, d, hd, hx, hfx, h.2 e he d hd hx hfx⟩
  · rintro ⟨hf, e, he, d, hd, hx, hfx, h⟩
    refine ⟨hf, ?_⟩
    intro e' he' d' hd' hx' hfx'
    exact changeCharts hf (hA.2 e' he' e he) (hB.2 d hd d' hd')
      hx hx' hfx hfx' h

private theorem smoothAt_comp {r : ℕ∞}
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)}
    {C : Set (ModelChart l c P)} (hB : IsAtlas B) {f : M → N} {g : N → P} {x : M}
    (hf : ManifoldContDiffAt r A B f x) (hg : ManifoldContDiffAt r B C g (f x)) :
    ManifoldContDiffAt r A C (g ∘ f) x := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro e he d hd hx hfx
  obtain ⟨j, hj, hxj⟩ := hB (f x)
  have ht : LocalCoordinateExtension r (fun y => (j (f y)).val)
      (fun y => (d (g (f y))).val) x :=
    extensionPrecomp (ι := fun z : N => (j z).val)
      (f := fun z : N => (d (g z)).val) (hg.2 j hj d hd hxj hfx) hf.1 rfl
  exact extensionComp ht (hf.2 e he j hj hx hxj)
private theorem smooth_id (r : ℕ∞) (A : Set (ModelChart n a M))
    (hA : IsContDiffAtlas r A) : ManifoldContDiff r A A id := by
  intro x
  exact ⟨continuousAt_id, fun e he d hd hx hxd =>
    chartTransitionExtension (hA.2 e he d hd) hx hxd⟩

end ChartCalculus

theorem projection_smooth_conditional :
    projection_smoothType.{u} := by
  intro n a M _ S B
  letI := B.topology
  intro z
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 z.1
  let t := B.chart e he
  have hz : z ∈ t.source := by simpa only [t, B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, _root_.SmoothManifolds.TangentBundleData.zeroSection, mem_preimage] using hp
  have hπ : ContinuousAt (projection S) z := by
    have htarget : (B.productCoordinates.homeomorph.symm (t z)).1 ∈ e.target := by
      rw [chart_decode S B e he z hp]
      exact e.map_source hp
    have hdec : ContinuousAt
        (fun y : TotalSpace S => (B.productCoordinates.homeomorph.symm (t y)).1) z :=
      continuous_fst.continuousAt.comp
        (B.productCoordinates.homeomorph.symm.continuous.continuousAt.comp (t.continuousAt hz))
    have hc : ContinuousAt (fun y : TotalSpace S =>
        e.symm ((B.productCoordinates.homeomorph.symm (t y)).1)) z :=
      (e.symm.continuousAt htarget).comp (f := fun y : TotalSpace S =>
        (B.productCoordinates.homeomorph.symm (t y)).1) hdec
    apply hc.congr
    filter_upwards [t.open_source.mem_nhds hz] with y hy
    have hyp : y.1 ∈ e.source := by simpa only [t, B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, _root_.SmoothManifolds.TangentBundleData.zeroSection, mem_preimage] using hy
    change e.symm ((B.productCoordinates.homeomorph.symm (t y)).1) = y.1
    rw [chart_decode S B e he y hyp]
    exact e.left_inv hyp
  apply (smoothAt_iff_oneChart (⊤ : ℕ∞) _ _
    B.manifold.smoothStructure.property.1 S.smoothStructure.property.1 (projection S) z).mpr
  refine ⟨hπ, t, chart_mem S B e he, e, he, hz, hp, ?_⟩
  let L := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n)).comp
    B.productCoordinates.linearEquiv.symm.toContinuousLinearMap
  refine ⟨univ, isOpen_univ, mem_univ _, L, L.contDiff.contDiffOn, ?_⟩
  filter_upwards [t.open_source.mem_nhds hz] with y hy
  have hyp : y.1 ∈ e.source := by simpa only [t, B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, _root_.SmoothManifolds.TangentBundleData.zeroSection, mem_preimage] using hy
  change (B.productCoordinates.linearEquiv.symm (t y).val).1 = (e y.1).val
  rw [B.chart_apply e he y hyp, ContinuousLinearEquiv.symm_apply_apply]

theorem zero_smooth_conditional :
    zero_smoothType.{u} := by
  intro n a M _ S B
  letI := B.topology
  intro p
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let t := B.chart e he
  let g : M → ModelSpace (n+n) a := fun q =>
    B.productCoordinates.homeomorph (e q, ⟨0, mem_univ _⟩)
  have hg (q : M) (hq : q ∈ e.source) : t (zeroSection S q) = g q := by
    apply Subtype.ext
    change ((B.chart e he) (zeroSection S q)).val =
      B.productCoordinates.linearEquiv ((e q).val, 0)
    have hh := B.chart_apply e he (zeroSection S q) hq
    change ((B.chart e he) (zeroSection S q)).val =
      B.productCoordinates.linearEquiv ((e q).val, B.fiberCoordinates.equiv e he q hq 0) at hh
    simpa only [map_zero] using hh
  have hzt : zeroSection S p ∈ t.source := by
    simpa only [t, B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, _root_.SmoothManifolds.TangentBundleData.zeroSection, mem_preimage] using hp
  have hgt : g p ∈ t.target := hg p hp ▸ t.map_source hzt
  have hc : ContinuousAt (zeroSection S) p := by
    have hc := (t.symm.continuousAt hgt).comp
      (B.productCoordinates.homeomorph.continuous.continuousAt.comp
        ((e.continuousAt hp).prodMk continuousAt_const))
    apply hc.congr
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    change t.symm (g q) = zeroSection S q
    rw [← hg q hq]
    apply t.left_inv
    simpa only [t, B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, _root_.SmoothManifolds.TangentBundleData.zeroSection, mem_preimage] using hq
  apply (smoothAt_iff_oneChart (⊤ : ℕ∞) _ _
    S.smoothStructure.property.1 B.manifold.smoothStructure.property.1 (zeroSection S) p).mpr
  refine ⟨hc, e, he, t, chart_mem S B e he, hp, hzt, ?_⟩
  let F : Euclidean n → Euclidean (n+n) :=
    fun x => B.productCoordinates.linearEquiv (x, 0)
  refine ⟨univ, isOpen_univ, mem_univ _, F,
    (B.productCoordinates.linearEquiv.contDiff.comp
      (contDiff_id.prodMk contDiff_const)).contDiffOn, ?_⟩
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact (congrArg Subtype.val (hg q hq)).symm

theorem locallyTrivial_conditional :
    locallyTrivialType.{u} := by
  intro n a M _ S B e he
  letI := B.topology
  let t := B.chart e he
  have hs : (projection S ⁻¹' e.source) = t.source := (B.chart_source e he).symm
  have ht (y : ModelSpace (n+n) a) : y ∈ t.target ↔
      B.productCoordinates.homeomorph.symm y ∈ e.target ×ˢ univ := by
    rw [B.chart_target]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [Homeomorph.symm_apply_apply] using hq
    · intro hy
      exact ⟨_, hy, B.productCoordinates.homeomorph.apply_symm_apply y⟩
  let h1 := Homeomorph.setCongr hs
  let h2 := B.productCoordinates.homeomorph.symm.subtype ht
  let h3 := Homeomorph.Set.prod e.target (univ : Set (ModelSpace n .euclidean))
  let hv : (univ : Set (ModelSpace n .euclidean)) ≃ₜ Euclidean n :=
    (Homeomorph.Set.univ (ModelSpace n .euclidean)).trans (Homeomorph.Set.univ (Euclidean n))
  let h := h1.trans (t.toHomeomorphSourceTarget.trans
    (h2.trans (h3.trans (e.toHomeomorphSourceTarget.symm.prodCongr hv))))
  refine ⟨h, ?_⟩
  intro z
  constructor
  · change e.symm ((B.productCoordinates.homeomorph.symm (t z.val)).1) = z.val.1
    rw [chart_decode S B e he z.val z.property]
    exact e.left_inv z.property
  · change (B.productCoordinates.homeomorph.symm (t z.val)).2.val = _
    rw [chart_decode S B e he z.val z.property]

/-- The fiber coordinate of a tangent chart, defined on the whole carrier
so it can be used as a representative of a germ. -/
def chartFiber {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (z : TotalSpace S) :
    Euclidean n := (B.productCoordinates.linearEquiv.symm ((B.chart e he) z).val).2

theorem chartFiber_eq {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (z : TotalSpace S) (hz : z.1 ∈ e.source) :
    chartFiber B e he z = B.fiberCoordinates.equiv e he z.1 hz z.2 := by
  unfold chartFiber
  rw [B.chart_apply e he z hz, ContinuousLinearEquiv.symm_apply_apply]

/-- Postcomposition of an ambient representative by a continuous linear map. -/
theorem extension_linear {X : Type*} [TopologicalSpace X] {k n m : ℕ}
    {ι : X → Euclidean k} {f : X → Euclidean n} {x : X}
    (h : LocalCoordinateExtension (⊤ : ℕ∞) ι f x)
    (L : Euclidean n →L[ℝ] Euclidean m) :
    LocalCoordinateExtension (⊤ : ℕ∞) ι (fun y => L (f y)) x := by
  obtain ⟨U, hU, hx, F, hF, he⟩ := h
  exact ⟨U, hU, hx, fun z => L (F z), L.contDiff.comp_contDiffOn hF,
    he.fun_comp L⟩

theorem chartFiber_smoothAt {n k : ℕ} {a c : ModelKind} {M : Type u} {Q : Type v}
    [TopologicalSpace M] [TopologicalSpace Q]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (R : SmoothManifold k c Q) (f : Q → TotalSpace S) (x : Q)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (hx : (f x).1 ∈ e.source) :
    letI := B.topology
    ManifoldContDiffAt (⊤ : ℕ∞) R.smoothStructure.val B.manifold.smoothStructure.val f x →
    ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val
      (fun y => chartFiber B e he (f y)) x := by
  letI := B.topology
  intro hf
  let L := (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean n)).comp
    B.productCoordinates.linearEquiv.symm.toContinuousLinearMap
  have ht : f x ∈ (B.chart e he).source := by
    simpa only [B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, mem_preimage] using hx
  refine ⟨L.continuous.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp (((B.chart e he).continuousAt ht).comp hf.1)), ?_⟩
  intro d hd hxd
  exact extension_linear (hf.2 d hd (B.chart e he) (chart_mem S B e he) hxd ht) L

/-- Reconstruct a smooth lift from its base and a local smooth fiber component.
Continuity of the lift is proved here using the inverse of its tangent chart. -/
theorem lift_smoothAt_of_coeff {n k : ℕ} {a c : ModelKind} {M : Type u} {Q : Type v}
    [TopologicalSpace M] [TopologicalSpace Q]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (R : SmoothManifold k c Q) (f : Q → TotalSpace S) (x : Q)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (hx : (f x).1 ∈ e.source) (w : Q → Euclidean n)
    (hp : ManifoldContDiffAt (⊤ : ℕ∞) R.smoothStructure.val S.smoothStructure.val
      (fun y => (f y).1) x)
    (hw : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val w x)
    (heq : ∀ᶠ y in 𝓝 x, ∃ hy : (f y).1 ∈ e.source,
      w y = B.fiberCoordinates.equiv e he (f y).1 hy (f y).2) :
    letI := B.topology
    ManifoldContDiffAt (⊤ : ℕ∞) R.smoothStructure.val B.manifold.smoothStructure.val f x := by
  letI := B.topology
  let t := B.chart e he
  let g : Q → ModelSpace (n+n) a := fun y =>
    B.productCoordinates.homeomorph (e (f y).1, ⟨w y, mem_univ _⟩)
  have htg : ∀ᶠ y in 𝓝 x, t (f y) = g y := by
    filter_upwards [heq] with y hy
    obtain ⟨hy, hwy⟩ := hy
    apply Subtype.ext
    change (t (f y)).val = B.productCoordinates.linearEquiv ((e (f y).1).val, w y)
    rw [hwy, B.chart_apply e he (f y) hy]
  have ht : f x ∈ t.source := by
    simpa only [t, B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, mem_preimage] using hx
  have htg0 : t (f x) = g x := (show (fun y => t (f y)) =ᶠ[𝓝 x] g from htg).eq_of_nhds
  have hgt : g x ∈ t.target := htg0 ▸ t.map_source ht
  have hgc : ContinuousAt g x :=
    B.productCoordinates.homeomorph.continuous.continuousAt.comp
      (((e.continuousAt hx).comp (f := fun y => (f y).1) hp.1).prodMk
        (hw.1.codRestrict (fun y => mem_univ (w y))))
  have hfc : ContinuousAt f x := by
    apply ((t.symm.continuousAt hgt).comp hgc).congr
    filter_upwards [htg, heq] with y hy hye
    change t.symm (g y) = f y
    rw [← hy]
    apply t.left_inv
    simpa only [t, B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, mem_preimage] using hye.choose
  apply (smoothAt_iff_oneChart (⊤ : ℕ∞) _ _
    R.smoothStructure.property.1 B.manifold.smoothStructure.property.1 f x).mpr
  obtain ⟨d, hd, hxd⟩ := R.smoothStructure.property.1.1 x
  refine ⟨hfc, d, hd, t, chart_mem S B e he, hxd, ht, ?_⟩
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := hp.2 d hd e he hxd hx
  obtain ⟨V, hV, hxV, G, hG, hGeq⟩ := hw.2 d hd hxd
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    fun z => B.productCoordinates.linearEquiv (F z, G z),
    B.productCoordinates.linearEquiv.contDiff.comp_contDiffOn
      ((hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right)), ?_⟩
  filter_upwards [hFeq, hGeq, htg] with y hyF hyG hyt
  rw [hyF, hyG, hyt]
  rfl

theorem lift_smooth_iff_conditional :
    lift_smooth_iffType.{u,v} := by
  intro n k a c M Q _ _ S B R f
  letI := B.topology
  constructor
  · intro hf
    have hp : IsSmoothMap R S (fun y => (f y).1) := fun y =>
      smoothAt_comp B.manifold.smoothStructure.property.1.1
        (hf y) (projection_smooth_conditional S B (f y))
    refine ⟨hp, ?_⟩
    intro x e he hx
    let V := (fun y => (f y).1) ⁻¹' e.source
    have hV : IsOpen V := e.open_source.preimage
      (continuous_iff_continuousAt.mpr fun y => (hp y).1)
    refine ⟨V, hV, hx, fun y hy => hy, fun y => chartFiber B e he (f y), ?_,
      chartFiber_smoothAt S B R f x e he hx (hf x)⟩
    intro y hy
    exact chartFiber_eq S B e he (f y) hy
  · rintro ⟨hp, hw⟩ x
    obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 (f x).1
    obtain ⟨V, hV, hxV, hVe, w, hweq, hws⟩ := hw x e he hx
    apply lift_smoothAt_of_coeff S B R f x e he hx w (hp x) hws
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact ⟨hVe y hy, hweq y hy⟩

theorem euclidean_add_smoothAt {k n : ℕ} {c : ModelKind} {Q : Type*}
    [TopologicalSpace Q] (R : SmoothManifold k c Q) (v w : Q → Euclidean n) (x : Q)
    (hv : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val v x)
    (hw : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val w x) :
    ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val (fun y => v y + w y) x := by
  refine ⟨hv.1.add hw.1, ?_⟩
  intro d hd hx
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hv.2 d hd hx
  obtain ⟨V, hV, hxV, G, hG, heG⟩ := hw.2 d hd hx
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun z => F z + G z,
    (hF.mono inter_subset_left).add (hG.mono inter_subset_right), ?_⟩
  filter_upwards [heF, heG] with y hyF hyG
  rw [hyF, hyG]

theorem euclidean_smul_smoothAt {k n : ℕ} {c : ModelKind} {Q : Type*}
    [TopologicalSpace Q] (R : SmoothManifold k c Q) (v : Q → Euclidean n)
    (s : Q → ℝ) (x : Q)
    (hv : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val v x)
    (hs : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val
      (fun y => fun _ : Fin 1 => s y) x) :
    ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val (fun y => s y • v y) x := by
  refine ⟨((continuous_apply 0).continuousAt.comp hs.1).smul hv.1, ?_⟩
  intro d hd hx
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hv.2 d hd hx
  obtain ⟨V, hV, hxV, G, hG, heG⟩ := hs.2 d hd hx
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun z => G z 0 • F z,
    ((contDiffOn_pi.mp (hG.mono inter_subset_right)) 0).smul (hF.mono inter_subset_left), ?_⟩
  filter_upwards [heF, heG] with y hyF hyG
  rw [hyF, hyG]

theorem operations_smooth_conditional :
    operations_smoothType.{u,v} := by
  intro n k a c M Q _ _ S B R p v w s
  letI := B.topology
  constructor
  · intro hv hw x
    have hp := fun y => smoothAt_comp B.manifold.smoothStructure.property.1.1
      (hv y) (projection_smooth_conditional S B ⟨p y, v y⟩)
    obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 (p x)
    let v' := fun y => chartFiber B e he ⟨p y, v y⟩
    let w' := fun y => chartFiber B e he ⟨p y, w y⟩
    have hv' := chartFiber_smoothAt S B R (fun y => ⟨p y, v y⟩) x e he hx (hv x)
    have hw' := chartFiber_smoothAt S B R (fun y => ⟨p y, w y⟩) x e he hx (hw x)
    apply lift_smoothAt_of_coeff S B R (fun y => ⟨p y, v y + w y⟩) x e he hx
      (fun y => v' y + w' y) (hp x) (euclidean_add_smoothAt R v' w' x hv' hw')
    filter_upwards [(hp x).1.preimage_mem_nhds (e.open_source.mem_nhds hx)] with y hy
    change p y ∈ e.source at hy
    refine ⟨hy, ?_⟩
    change chartFiber B e he ⟨p y, v y⟩ + chartFiber B e he ⟨p y, w y⟩ = _
    simp only [chartFiber_eq S B e he ⟨p y, v y⟩ hy,
      chartFiber_eq S B e he ⟨p y, w y⟩ hy, map_add]
  · intro hv hs x
    have hp := fun y => smoothAt_comp B.manifold.smoothStructure.property.1.1
      (hv y) (projection_smooth_conditional S B ⟨p y, v y⟩)
    obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 (p x)
    let v' := fun y => chartFiber B e he ⟨p y, v y⟩
    have hv' := chartFiber_smoothAt S B R (fun y => ⟨p y, v y⟩) x e he hx (hv x)
    apply lift_smoothAt_of_coeff S B R (fun y => ⟨p y, s y • v y⟩) x e he hx
      (fun y => s y • v' y) (hp x) (euclidean_smul_smoothAt R v' s x hv' (hs x))
    filter_upwards [(hp x).1.preimage_mem_nhds (e.open_source.mem_nhds hx)] with y hy
    change p y ∈ e.source at hy
    refine ⟨hy, ?_⟩
    change s y • chartFiber B e he ⟨p y, v y⟩ = _
    rw [chartFiber_eq S B e he _ hy, map_smul]

/-- Realizations have the same intrinsic fiber coordinates, regardless of
choices of ambient product rearrangement. -/
theorem identity_smooth {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B D : TangentBundleStructure S) :
    @ManifoldContDiff (n+n) (n+n) a a (TotalSpace S) (TotalSpace S)
      B.topology D.topology (⊤ : ℕ∞) B.smoothAtlas D.smoothAtlas id := by
  letI := B.topology
  apply (@lift_smooth_iff_conditional.{u,u} n (n+n) a a M (TotalSpace S) _ B.topology
    S D B.manifold id).mpr
  refine ⟨projection_smooth_conditional S B, ?_⟩
  intro z e he hz
  let V := projection S ⁻¹' e.source
  have hp := projection_smooth_conditional S B
  have hV : IsOpen V := e.open_source.preimage
    (continuous_iff_continuousAt.mpr fun y => (hp y).1)
  have hid := smooth_id (⊤ : ℕ∞) B.manifold.smoothStructure.val
    B.manifold.smoothStructure.property.1
  refine ⟨V, hV, hz, fun y hy => hy, fun y => chartFiber B e he y, ?_,
    chartFiber_smoothAt S B B.manifold id z e he hz (hid z)⟩
  intro y hy
  change y.1 ∈ e.source at hy
  change chartFiber B e he y = D.fiberCoordinates.equiv e he y.1 hy y.2
  rw [chartFiber_eq S B e he y hy]
  have h := chartCoordinates_unique (B.fiberCoordinates.isCoordinates e he y.1 hy)
    (D.fiberCoordinates.isCoordinates e he y.1 hy)
  exact congrArg (fun E : TangentSpace S y.1 ≃ₗ[ℝ] Euclidean n => E y.2) h

theorem canonical_conditional :
    canonicalType.{u} := by
  intro n a M _ S B D
  let h : @Diffeomorph (n+n) (n+n) a a (TotalSpace S) (TotalSpace S)
      B.topology D.topology B.smoothAtlas D.smoothAtlas :=
    @ContDiffDiffeomorph.mk (n+n) (n+n) a a (TotalSpace S) (TotalSpace S)
      B.topology D.topology (⊤ : ℕ∞) B.smoothAtlas D.smoothAtlas
      (Equiv.refl _) (identity_smooth S B D) (identity_smooth S D B)
  exact ⟨h, rfl⟩


/-- The local half-space face is exactly the complement of its ambient interior. -/
private theorem mem_modelFace_iff_not_mem_interior {n : ℕ} {kind : ModelKind}
    (x : ModelSpace n kind) :
    x.val ∈ modelFace n kind ↔ x.val ∉ interior (modelSet n kind) := by
  cases kind with
  | euclidean => simp [modelFace, modelSet]
  | halfSpace =>
    cases n with
    | zero => simp [modelFace, halfSpaceFace, modelSet, halfSpaceSet]
    | succ n =>
      have hi : interior (modelSet (n + 1) .halfSpace) =
          {z : Euclidean (n + 1) | 0 < z (Fin.last n)} := by
        change interior ((fun z : Euclidean (n + 1) => z (Fin.last n)) ⁻¹' Ici 0) = _
        rw [← (isOpenMap_eval (Fin.last n)).preimage_interior_eq_interior_preimage
          (continuous_apply (Fin.last n)), interior_Ici]
        rfl
      rw [hi]
      change x.val (Fin.last n) = 0 ↔ ¬ 0 < x.val (Fin.last n)
      exact ⟨fun h => by rw [h]; exact lt_irrefl _,
        fun h => le_antisymm (le_of_not_gt h) x.property⟩

/-- Convert a model-neighborhood assertion into an ambient assertion at an
interior point. This step does not assume boundary invariance. -/
private theorem eventually_ambient_of_model {n : ℕ} {kind : ModelKind}
    (x : ModelSpace n kind) (hx : x.val ∈ interior (modelSet n kind))
    {P : Euclidean n → Prop} (h : ∀ᶠ z in 𝓝 x, P z.val) : ∀ᶠ z in 𝓝 x.val, P z := by
  have hm : map (Subtype.val : ModelSpace n kind → Euclidean n) (𝓝 x) = 𝓝 x.val := by
    rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)]
  rw [← hm]
  exact h

/-- Inverse ambient germs preserve interior points of the two permitted models.
Only the source interior is needed: the chain rule there gives a left inverse,
and finite dimension makes the forward derivative surjective. -/
private theorem model_inverse_preserves_interior {n : ℕ} {a b : ModelKind}
    (x : ModelSpace n a) (y : ModelSpace n b)
    {F G : Euclidean n → Euclidean n}
    (hF : DifferentiableAt ℝ F x.val) (hG : DifferentiableAt ℝ G y.val)
    (hFx : F x.val = y.val)
    (hGF : (fun z : ModelSpace n a => G (F z.val)) =ᶠ[𝓝 x] Subtype.val)
    (hmap : ∀ᶠ z : ModelSpace n a in 𝓝 x, F z.val ∈ modelSet n b)
    (hx : x.val ∈ interior (modelSet n a)) :
    y.val ∈ interior (modelSet n b) := by
  have heq : (G ∘ F) =ᶠ[𝓝 x.val] id := eventually_ambient_of_model x hx hGF
  have hG' : DifferentiableAt ℝ G (F x.val) := hFx.symm ▸ hG
  have hcomp := (hG'.hasFDerivAt.comp x.val hF.hasFDerivAt).congr_of_eventuallyEq heq.symm
  have hlin : (fderiv ℝ G y.val).comp (fderiv ℝ F x.val) =
      ContinuousLinearMap.id ℝ (Euclidean n) := by
    simpa only [hFx] using hcomp.unique (hasFDerivAt_id x.val)
  have hinj : Function.Injective (fderiv ℝ F x.val) := by
    intro u v huv
    have hh := congrArg (fderiv ℝ G y.val) huv
    simpa only [← ContinuousLinearMap.comp_apply, hlin, ContinuousLinearMap.id_apply] using hh
  have hsurj : Function.Surjective (fderiv ℝ F x.val) :=
    (fderiv ℝ F x.val).toLinearMap.injective_iff_surjective.mp hinj
  have hm : ∀ᶠ z in 𝓝 x.val, F z ∈ modelSet n b := eventually_ambient_of_model x hx hmap
  by_contra hy
  have hyface := (mem_modelFace_iff_not_mem_interior y).mpr hy
  cases b with
  | euclidean => exact hyface
  | halfSpace =>
    cases n with
    | zero => exact hyface
    | succ n =>
      change y.val (Fin.last n) = 0 at hyface
      have hmin : IsLocalMin (fun z => F z (Fin.last n)) x.val := by
        filter_upwards [hm] with z hz
        change F x.val (Fin.last n) ≤ F z (Fin.last n)
        rw [hFx, hyface]
        exact hz
      have hz := hmin.hasFDerivAt_eq_zero
        (((ContinuousLinearMap.proj (Fin.last n) : Euclidean (n + 1) →L[ℝ] ℝ)).hasFDerivAt.comp x.val hF.hasFDerivAt)
      obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
      have hh := DFunLike.congr_fun hz v
      change (fderiv ℝ F x.val v) (Fin.last n) = 0 at hh
      rw [hv] at hh
      exact one_ne_zero hh

/-- Analytic chart comparison, with different source and target model kinds
permitted. Smoothness is used only through the two actual extension germs. -/
private theorem chart_interior_preserved {n : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] (c : ModelChart n a M) (d : ModelChart n b M) (p : M)
    (hc : p ∈ c.source) (_hd : p ∈ d.source)
    (hcd : ChartContDiffAt (⊤ : ℕ∞) c d id p)
    (hdc : ChartContDiffAt (⊤ : ℕ∞) d c id p)
    (hp : (c p).val ∈ interior (modelSet n a)) :
    (d p).val ∈ interior (modelSet n b) := by
  obtain ⟨U, hU, hpU, F, hF, heF⟩ := hcd
  obtain ⟨V, hV, hpV, G, hG, heG⟩ := hdc
  have hFc : F (c p).val = (d p).val := heF.eq_of_nhds
  have hGF : (fun z : ModelSpace n a => G (F z.val)) =ᶠ[𝓝 (c p)] Subtype.val := by
    have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
      simpa only [ContinuousAt, c.left_inv hc] using c.symm.continuousAt (c.map_source hc)
    filter_upwards [heF.comp_tendsto ht, heG.comp_tendsto ht,
      c.open_target.mem_nhds (c.map_source hc)] with z hzF hzG hz
    change F (c (c.symm z)).val = (d (c.symm z)).val at hzF
    change G (d (c.symm z)).val = (c (c.symm z)).val at hzG
    rw [c.right_inv hz] at hzF hzG
    rw [hzF, hzG]
  have hm : ∀ᶠ z : ModelSpace n a in 𝓝 (c p), F z.val ∈ modelSet n b := by
    have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
      simpa only [ContinuousAt, c.left_inv hc] using c.symm.continuousAt (c.map_source hc)
    filter_upwards [heF.comp_tendsto ht, c.open_target.mem_nhds (c.map_source hc)] with z hzF hz
    change F (c (c.symm z)).val = (d (c.symm z)).val at hzF
    rw [c.right_inv hz] at hzF
    rw [hzF]
    exact (d (c.symm z)).property
  exact model_inverse_preserves_interior (c p) (d p)
    ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp))
    ((hG.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)) hFc hGF hm hp

private theorem modelFace_chart_independent {n : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] (c : ModelChart n a M) (d : ModelChart n b M) (p : M)
    (hc : p ∈ c.source) (hd : p ∈ d.source)
    (hcd : ChartContDiffAt (⊤ : ℕ∞) c d id p)
    (hdc : ChartContDiffAt (⊤ : ℕ∞) d c id p) :
    (c p).val ∈ modelFace n a ↔ (d p).val ∈ modelFace n b := by
  rw [mem_modelFace_iff_not_mem_interior, mem_modelFace_iff_not_mem_interior]
  exact not_congr ⟨chart_interior_preserved c d p hc hd hcd hdc,
    chart_interior_preserved d c p hd hc hdc hcd⟩

private theorem intrinsicBoundary_iff_chart {n : ℕ} {kind : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n kind M) (c : ModelChart n kind M)
    (hc : c ∈ S.smoothStructure.val) (p : M) (hp : p ∈ c.source) :
    p ∈ intrinsicBoundary S ↔ (c p).val ∈ modelFace n kind := by
  constructor
  · rintro ⟨d, hd, hpd, hface⟩
    have hdc := S.smoothStructure.property.1.2 d hd c hc
    exact (modelFace_chart_independent d c p hpd hp
      (chartTransitionExtension hdc hpd hp)
      (chartTransitionExtension (Geo06.SmoothAtlases.contDiffCompatible_symm hdc) hp hpd)).mp hface
  · intro hface
    exact ⟨c, hc, hp, hface⟩

/-- Every allowed rearrangement of the product coordinates preserves its face.
This argument includes the empty face in dimension zero. -/
theorem productCoordinates_face_conditional : productCoordinates_faceType := by
  intro n m a C x v hx
  have hpre : C.linearEquiv ⁻¹' modelSet (n+m) a = modelSet n a ×ˢ univ := by
    ext z
    exact C.mem_model z
  have hi := congrArg (fun s : Set (Euclidean n × Euclidean m) => (x, v) ∈ s)
    (C.linearEquiv.toHomeomorph.preimage_interior (modelSet (n+m) a))
  change (C.linearEquiv (x, v) ∈ interior (modelSet (n+m) a)) =
    ((x, v) ∈ interior (C.linearEquiv ⁻¹' modelSet (n+m) a)) at hi
  rw [hpre, interior_prod_eq, interior_univ] at hi
  have hc : C.linearEquiv (x, v) ∈ modelSet (n+m) a := (C.mem_model _).mpr ⟨hx, mem_univ _⟩
  rw [mem_modelFace_iff_not_mem_interior ⟨_, hc⟩, mem_modelFace_iff_not_mem_interior ⟨x, hx⟩]
  simpa only [mem_preimage, mem_prod, mem_univ, and_true] using not_congr (iff_of_eq hi)

theorem boundary_conditional : boundaryType.{u} := by
  intro n a M _ S B
  letI := B.topology
  ext z
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 z.1
  have hz : z ∈ (B.chart e he).source := by simpa only [B.chart_source, _root_.SmoothManifolds.TangentBundleData.projection, mem_preimage] using hp
  rw [intrinsicBoundary_iff_chart B.manifold (B.chart e he) (chart_mem S B e he) z hz]
  change ((B.chart e he) z).val ∈ modelFace (n+n) a ↔ z.1 ∈ intrinsicBoundary S
  rw [intrinsicBoundary_iff_chart S e he z.1 hp, B.chart_apply e he z hp]
  exact productCoordinates_face_conditional B.productCoordinates (e z.1).val
    (B.fiberCoordinates.equiv e he z.1 hp z.2) (e z.1).property

private theorem discrete_of_zeroAtlas {a : ModelKind} {X : Type*} [TopologicalSpace X]
    (S : SmoothManifold 0 a X) : DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  obtain ⟨e, _, hx⟩ := S.smoothStructure.property.1.1 x
  haveI : Subsingleton (ModelSpace 0 a) := inferInstance
  have hs : e.source = {x} := by
    ext y
    refine ⟨fun hy => e.injOn hy hx (Subsingleton.elim _ _), ?_⟩
    rintro rfl
    exact hx
  exact hs ▸ e.open_source

theorem zeroDimension_conditional : zeroDimensionType.{u} := by
  intro a M _ S B
  letI := B.topology
  letI : DiscreteTopology M := discrete_of_zeroAtlas S
  letI : DiscreteTopology (TotalSpace S) := discrete_of_zeroAtlas B.manifold
  refine ⟨inferInstance, ?_⟩
  let h : TotalSpace S ≃ M := {
    toFun := projection S
    invFun := zeroSection S
    left_inv := fun z => by
      rcases z with ⟨p, v⟩
      obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
      let E := B.fiberCoordinates.equiv e he p hp
      exact congrArg (Sigma.mk p) (E.injective (Subsingleton.elim _ _))
    right_inv := fun _ => rfl }
  exact ⟨⟨h, continuous_of_discreteTopology, continuous_of_discreteTopology⟩, rfl⟩

end Geo06.TangentBundleStructure

def _root_.«Geo06».«TangentBundleStructure».«FiberCoordinates» : _root_.«Specs».«Geo06».«TangentBundleStructure».«FiberCoordinatesType» :=
  @_root_.«Geo06».«TangentBundleStructure».«FiberCoordinates_conditional»
def _root_.«Geo06».«TangentBundleStructure».«SmoothScalar» : _root_.«Specs».«Geo06».«TangentBundleStructure».«SmoothScalarType» :=
  @_root_.«Geo06».«TangentBundleStructure».«SmoothScalar_conditional»
def _root_.«Geo06».«TangentBundleStructure».«TangentBundleStructure» : _root_.«Specs».«Geo06».«TangentBundleStructure».«TangentBundleStructureType» :=
  @_root_.«Geo06».«TangentBundleStructure».«TangentBundleStructure_conditional»
def _root_.«Geo06».«TangentBundleStructure».«TotalSpace» : _root_.«Specs».«Geo06».«TangentBundleStructure».«TotalSpaceType» :=
  @_root_.«Geo06».«TangentBundleStructure».«TotalSpace_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«boundary» : _root_.«Specs».«Geo06».«TangentBundleStructure».«boundaryType» :=
  @_root_.«Geo06».«TangentBundleStructure».«boundary_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«canonical» : _root_.«Specs».«Geo06».«TangentBundleStructure».«canonicalType» :=
  @_root_.«Geo06».«TangentBundleStructure».«canonical_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«empty» : _root_.«Specs».«Geo06».«TangentBundleStructure».«emptyType» :=
  @_root_.«Geo06».«TangentBundleStructure».«empty_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«exists_bundle» : _root_.«Specs».«Geo06».«TangentBundleStructure».«exists_bundleType» :=
  @_root_.«Geo06».«TangentBundleStructure».«exists_bundle_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«fiberCoordinates_exists» : _root_.«Specs».«Geo06».«TangentBundleStructure».«fiberCoordinates_existsType» :=
  @_root_.«Geo06».«TangentBundleStructure».«fiberCoordinates_exists_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«lift_smooth_iff» : _root_.«Specs».«Geo06».«TangentBundleStructure».«lift_smooth_iffType» :=
  @_root_.«Geo06».«TangentBundleStructure».«lift_smooth_iff_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«locallyTrivial» : _root_.«Specs».«Geo06».«TangentBundleStructure».«locallyTrivialType» :=
  @_root_.«Geo06».«TangentBundleStructure».«locallyTrivial_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«operations_coordinates» : _root_.«Specs».«Geo06».«TangentBundleStructure».«operations_coordinatesType» :=
  @_root_.«Geo06».«TangentBundleStructure».«operations_coordinates_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«operations_smooth» : _root_.«Specs».«Geo06».«TangentBundleStructure».«operations_smoothType» :=
  @_root_.«Geo06».«TangentBundleStructure».«operations_smooth_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«productCoordinates_face» : _root_.«Specs».«Geo06».«TangentBundleStructure».«productCoordinates_faceType» :=
  @_root_.«Geo06».«TangentBundleStructure».«productCoordinates_face_conditional»
def _root_.«Geo06».«TangentBundleStructure».«projection» : _root_.«Specs».«Geo06».«TangentBundleStructure».«projectionType» :=
  @_root_.«Geo06».«TangentBundleStructure».«projection_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«projection_smooth» : _root_.«Specs».«Geo06».«TangentBundleStructure».«projection_smoothType» :=
  @_root_.«Geo06».«TangentBundleStructure».«projection_smooth_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«tangentProductCoordinates_exists» : _root_.«Specs».«Geo06».«TangentBundleStructure».«tangentProductCoordinates_existsType» :=
  @_root_.«Geo06».«TangentBundleStructure».«tangentProductCoordinates_exists_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«transition_jacobian» : _root_.«Specs».«Geo06».«TangentBundleStructure».«transition_jacobianType» :=
  @_root_.«Geo06».«TangentBundleStructure».«transition_jacobian_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«transition_smooth» : _root_.«Specs».«Geo06».«TangentBundleStructure».«transition_smoothType» :=
  @_root_.«Geo06».«TangentBundleStructure».«transition_smooth_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«zeroDimension» : _root_.«Specs».«Geo06».«TangentBundleStructure».«zeroDimensionType» :=
  @_root_.«Geo06».«TangentBundleStructure».«zeroDimension_conditional»
def _root_.«Geo06».«TangentBundleStructure».«zeroSection» : _root_.«Specs».«Geo06».«TangentBundleStructure».«zeroSectionType» :=
  @_root_.«Geo06».«TangentBundleStructure».«zeroSection_conditional»
theorem _root_.«Geo06».«TangentBundleStructure».«zero_smooth» : _root_.«Specs».«Geo06».«TangentBundleStructure».«zero_smoothType» :=
  @_root_.«Geo06».«TangentBundleStructure».«zero_smooth_conditional»
