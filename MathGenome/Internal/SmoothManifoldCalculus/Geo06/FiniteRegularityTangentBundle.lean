import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularityTangentBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle

namespace Geo06.FiniteRegularityTangentBundle

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.BoundaryData
open _root_.SmoothManifolds.FiniteRegularity (fiber_coordinates_class_self fiber_coordinates_change
  tangentTransition_local_regular transitionLinearEquiv fiberModel_exists)
open Specs.Geo06.FiniteRegularityTangentBundle
open Set Filter
open scoped Topology

universe u

section Charts

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {A : Set (ModelChart n a M)}
  (S : ∀ p, FiberModel A p) (C : ProductCoordinates n a n .euclidean a)
  (e : ModelChart n a M) (he : e ∈ A)

private noncomputable def encode (z : TotalSpace A) : ModelSpace (n+n) a := by
  classical
  exact C.homeomorph (e z.1,
    ⟨if hp : z.1 ∈ e.source then (S z.1).coordinates e he hp z.2 else 0, mem_univ _⟩)

private theorem encode_eq (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    encode S C e he z = C.homeomorph (e z.1, ⟨(S z.1).coordinates e he hz z.2, mem_univ _⟩) := by
  simp only [encode, dite_eq_left hz]

private noncomputable def decode (y : ModelSpace (n+n) a) : TotalSpace A := by
  classical
  let (x, v) := C.homeomorph.symm y
  let p := e.symm x
  letI := (S p).group
  exact ⟨p, if hx : x ∈ e.target then tangentClass A p e he (e.map_target hx) v.val else 0⟩

private theorem decode_eq (x : ModelSpace n a) (v : ModelSpace n .euclidean)
    (hx : x ∈ e.target) :
    decode S C e he (C.homeomorph (x, v)) =
      ⟨e.symm x, tangentClass A (e.symm x) e he (e.map_target hx) v.val⟩ := by
  unfold decode
  generalize h : C.homeomorph.symm (C.homeomorph (x, v)) = z
  rw [Homeomorph.symm_apply_apply] at h
  subst z
  simp only [dite_eq_left hx]

private theorem class_of_coordinates (p : M) (hp : p ∈ e.source)
    (v : CoordinateTangent A p) :
    tangentClass A p e he hp ((S p).coordinates e he hp v) = v := by
  let := (S p).group
  let := (S p).module
  apply ((S p).coordinates e he hp).injective
  exact fiber_coordinates_class_self 1 le_rfl A p (S p) e he hp _

private noncomputable def raw (e : ModelChart n a M) (he : e ∈ A) :
    PartialEquiv (TotalSpace A) (ModelSpace (n+n) a) where
  toFun := encode S C e he
  invFun := decode S C e he
  source := projection A ⁻¹' e.source
  target := C.homeomorph '' (e.target ×ˢ univ)
  map_source' z hz := by
    rw [encode_eq S C e he z hz]
    exact ⟨_, ⟨e.map_source hz, mem_univ _⟩, rfl⟩
  map_target' y hy := by
    obtain ⟨⟨x, v⟩, ⟨hx, _⟩, rfl⟩ := hy
    rw [decode_eq S C e he x v hx]
    exact e.map_target hx
  left_inv' z hz := by
    change z.1 ∈ e.source at hz
    rw [encode_eq S C e he z hz, decode_eq S C e he _ _ (e.map_source hz)]
    have hp := e.map_target (e.map_source hz)
    change (⟨e.symm (e z.1), tangentClass A (e.symm (e z.1)) e he hp
      ((S z.1).coordinates e he hz z.2)⟩ : TotalSpace A) = z
    generalize hq : e.symm (e z.1) = q at hp ⊢
    rw [e.left_inv hz] at hq
    subst q
    exact congrArg (Sigma.mk z.1) (class_of_coordinates S e he z.1 hz z.2)
  right_inv' y hy := by
    obtain ⟨⟨x, v⟩, ⟨hx, _⟩, rfl⟩ := hy
    rw [decode_eq S C e he x v hx, encode_eq S C e he _ (e.map_target hx)]
    apply congrArg C.homeomorph
    refine Prod.ext (e.right_inv hx) (Subtype.ext ?_)
    exact fiber_coordinates_class_self 1 le_rfl A (e.symm x) (S _) e he (e.map_target hx) _

private theorem raw_overlap (d : ModelChart n a M) (hd : d ∈ A) :
    ((raw S C e he).symm.trans (raw S C d hd)).source =
      C.homeomorph '' ((e.symm.trans d).source ×ˢ univ) := by
  ext y
  obtain ⟨⟨x, v⟩, rfl⟩ := C.homeomorph.surjective y
  simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, raw,
    OpenPartialHomeomorph.trans_source, C.homeomorph.injective.mem_set_image,
    mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage]
  change (x ∈ e.target ∧ (decode S C e he (C.homeomorph (x, v))).1 ∈ d.source) ↔ _
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, by simpa only [decode_eq S C e he x v hx] using h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, by simpa only [decode_eq S C e he x v hx] using h⟩

private theorem raw_transition (d : ModelChart n a M) (hd : d ∈ A)
    (x : ModelSpace n a) (v : ModelSpace n .euclidean) (hx : x ∈ (e.symm.trans d).source) :
    ((raw S C e he).symm.trans (raw S C d hd)) (C.homeomorph (x, v)) =
      C.homeomorph (d (e.symm x), ⟨chartDerivative e d id (e.symm x) v.val, mem_univ _⟩) := by
  change encode S C d hd (decode S C e he (C.homeomorph (x, v))) = _
  have hdsource : e.symm x ∈ d.source := hx.2
  rw [decode_eq S C e he x v hx.1, encode_eq S C d hd _ hdsource,
    (S (e.symm x)).coordinates_class e d he hd (e.map_target hx.1) hx.2]

private theorem ambient_val (x : ModelSpace n a) (v : ModelSpace n .euclidean) :
    (C.homeomorph (x, v)).val = C.linearEquiv (x.val, v.val) :=
  rfl

private theorem raw_regular (r : ℕ) (hr : 1 ≤ r) (hA : IsContDiffAtlas r A)
    (d : ModelChart n a M) (hd : d ∈ A) :
    ContDiffOnModel (r - 1 : ℕ)
      ((raw S C e he).symm.trans (raw S C d hd))
      ((raw S C e he).symm.trans (raw S C d hd)).source := by
  intro y hy
  obtain ⟨⟨x, v⟩, rfl⟩ := C.homeomorph.surjective y
  rw [raw_overlap] at hy
  have hx : x ∈ (e.symm.trans d).source :=
    ((C.homeomorph.injective.mem_set_image).mp hy).1
  obtain ⟨U, F, hU, hpU, _hF, hTF, hagree⟩ :=
    tangentTransition_local_regular r hr A hA e d he hd (e.symm x) (e.map_target hx.1) hx.2
  have hnear : ∀ᶠ x' in 𝓝 x, ∀ v' : Euclidean n,
      ambientTangentMap F (x'.val, v') =
        ((d (e.symm x')).val, chartDerivative e d id (e.symm x') v') := by
    filter_upwards [(e.symm.continuousAt hx.1).tendsto.eventually hagree,
      e.open_target.mem_nhds hx.1] with x' h hx'
    simpa only [e.right_inv hx'] using h.2
  obtain ⟨V, hVagree, hV, hxV⟩ := mem_nhds_iff.mp hnear
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  have hxU : x.val ∈ U := by simpa only [e.right_inv hx.1] using hpU
  let P := C.linearEquiv.symm ⁻¹' ((U ∩ W) ×ˢ (univ : Set (Euclidean n)))
  refine ⟨P, ((hU.inter hW).prod isOpen_univ).preimage C.linearEquiv.symm.continuous,
    ?_, fun z => C.linearEquiv (ambientTangentMap F (C.linearEquiv.symm z)), ?_, ?_⟩
  · rw [ambient_val]
    change C.linearEquiv.symm (C.linearEquiv (x.val, v.val)) ∈ (U ∩ W) ×ˢ univ
    rw [C.linearEquiv.symm_apply_apply]
    exact ⟨⟨hxU, hxV⟩, mem_univ _⟩
  · exact C.linearEquiv.contDiff.comp_contDiffOn
      (hTF.comp C.linearEquiv.symm.contDiff.contDiffOn
        (fun _ hz => ⟨hz.1.1, hz.2⟩))
  · intro y' hy' hy'P
    obtain ⟨⟨x', v'⟩, rfl⟩ := C.homeomorph.surjective y'
    rw [raw_overlap] at hy'
    have hx' : x' ∈ (e.symm.trans d).source :=
      ((C.homeomorph.injective.mem_set_image).mp hy').1
    rw [ambient_val] at hy'P
    change C.linearEquiv.symm (C.linearEquiv (x'.val, v'.val)) ∈ (U ∩ W) ×ˢ univ at hy'P
    rw [C.linearEquiv.symm_apply_apply] at hy'P
    dsimp only
    rw [ambient_val, C.linearEquiv.symm_apply_apply, raw_transition S C e he d hd x' v' hx',
      ambient_val, hVagree hy'P.1.2 v'.val]

end Charts

private theorem continuousOn_of_ambient {k : ℕ} {b : ModelKind} {r : ℕ∞}
    {f : ModelSpace k b → ModelSpace k b} {D : Set (ModelSpace k b)}
    (h : ContDiffOnModel r f D) : ContinuousOn f D := by
  intro x hx
  obtain ⟨U, hU, hxU, G, hG, hagree⟩ := h x hx
  apply tendsto_subtype_rng.mpr
  have hc := (hG.continuousOn.continuousAt (hU.mem_nhds hxU)).comp
    (continuous_subtype_val.continuousAt (x := x))
  apply hc.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))]
      with y hy hyU
    exact (hagree y hy hyU).symm
  · exact (hagree x hx hxU).symm

section Construction

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {A : Set (ModelChart n a M)}

private theorem projection_continuous
    [TopologicalSpace (TotalSpace A)] (hA : IsAtlas A)
    (C : ProductCoordinates n a n .euclidean a)
    (t : ∀ e : ModelChart n a M, e ∈ A → ModelChart (n+n) a (TotalSpace A))
    (hs : ∀ e he, (t e he).source = projection A ⁻¹' e.source)
    (hcoord : ∀ e he (z : TotalSpace A), z.1 ∈ e.source →
      (C.homeomorph.symm (t e he z)).1 = e z.1) :
    Continuous (projection A) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨e, he, hz⟩ := hA z.1
  have ht : z ∈ (t e he).source := (hs e he).symm ▸ hz
  let f : TotalSpace A → ModelSpace n a := fun w => (C.homeomorph.symm (t e he w)).1
  have hf : ContinuousAt f z :=
    continuous_fst.continuousAt.comp
      (C.homeomorph.symm.continuous.continuousAt.comp ((t e he).continuousAt ht))
  have htarget : f z ∈ e.target := by
    change (C.homeomorph.symm (t e he z)).1 ∈ e.target
    rw [hcoord e he z hz]
    exact e.map_source hz
  apply ((e.symm.continuousAt htarget).comp hf).congr
  filter_upwards [(t e he).open_source.mem_nhds ht] with w hw
  have hp : w.1 ∈ e.source := by
    rw [hs e he] at hw
    exact hw
  change e.symm (f w) = w.1
  exact (congrArg e.symm (hcoord e he w hp)).trans (e.left_inv hp)

private theorem glued_hausdorff [TopologicalSpace (TotalSpace A)] [T2Space M]
    (hA : IsAtlas A) (hπ : Continuous (projection A))
    (t : ∀ e : ModelChart n a M, e ∈ A → ModelChart (n+n) a (TotalSpace A))
    (hs : ∀ e he, (t e he).source = projection A ⁻¹' e.source) :
    T2Space (TotalSpace A) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro z w hzw
  by_cases hp : z.1 = w.1
  · obtain ⟨e, he, hz⟩ := hA z.1
    have hsZ : z ∈ (t e he).source := (hs e he).symm ▸ hz
    have hsW : w ∈ (t e he).source := by
      rw [hs e he]
      change w.1 ∈ e.source
      rwa [← hp]
    exact ((t e he).continuousAt hsZ).disjoint
      (disjoint_nhds_nhds.mpr fun h => hzw ((t e he).injOn hsZ hsW h))
      ((t e he).continuousAt hsW)
  · exact hπ.continuousAt.disjoint (disjoint_nhds_nhds.mpr hp) hπ.continuousAt

private theorem glued_secondCountable [TopologicalSpace (TotalSpace A)] [T2Space M]
    [SecondCountableTopology M] (hA : IsAtlas A)
    (t : ∀ e : ModelChart n a M, e ∈ A → ModelChart (n+n) a (TotalSpace A))
    (hs : ∀ e he, (t e he).source = projection A ⁻¹' e.source) :
    SecondCountableTopology (TotalSpace A) := by
  let base : SmoothManifolds.TopologicalManifold n a M := ⟨inferInstance, inferInstance, A, hA⟩
  obtain ⟨D, hD, hDA, hcover⟩ := base.countable_chart_cover
  let := hD.to_subtype
  let f (e : D) := t e.1 (hDA e.2)
  let (e : D) : SecondCountableTopology (f e).source := (f e).secondCountableTopology_source
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (fun e : D => (f e).open_source)
  apply eq_univ_of_forall
  intro z
  obtain ⟨e, he, hz⟩ := hcover z.1
  exact mem_iUnion.mpr ⟨⟨e, he⟩, (hs e (hDA he)).symm ▸ hz⟩

private theorem productCoordinates_exists (n : ℕ) (a : ModelKind) :
    ∃ C : ProductCoordinates n a n .euclidean a,
      a = .halfSpace → ∀ hn : 0 < n, ∀ z,
        C.linearEquiv z ⟨n + n - 1, by omega⟩ = z.1 ⟨n - 1, by omega⟩ := by
  cases a with
  | euclidean =>
    obtain ⟨C⟩ := SmoothManifolds.TangentBundle.tangentProductCoordinates_exists n .euclidean
    exact ⟨C, by intro h; cases h⟩
  | halfSpace =>
    cases n with
    | zero =>
      obtain ⟨C⟩ := SmoothManifolds.TangentBundle.tangentProductCoordinates_exists 0 .halfSpace
      exact ⟨C, by intro _ h; omega⟩
    | succ k =>
      obtain ⟨C, hC⟩ := SmoothManifolds.exists_leftHalfSpace_productCoordinates k (k+1)
      refine ⟨C, fun _ _ z => ?_⟩
      convert hC z using 2 <;> apply Fin.ext <;> simp [Fin.val_last]

theorem bundleOfFamily_exists : bundleOfFamily_existsType.{u} := by
  intro n a M _ _ _ r hr A hA S
  obtain ⟨C, hC⟩ := productCoordinates_exists n a
  let charts : Set (PartialEquiv (TotalSpace A) (ModelSpace (n+n) a)) :=
    {t | ∃ e he, t = raw S C e he}
  have hcover : ∀ z : TotalSpace A, ∃ t ∈ charts, z ∈ t.source := by
    intro z
    obtain ⟨e, he, hz⟩ := hA.1 z.1
    exact ⟨raw S C e he, ⟨e, he, rfl⟩, hz⟩
  have hopen : ∀ t ∈ charts, ∀ s ∈ charts, IsOpen (t.symm.trans s).source := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    rw [raw_overlap]
    exact C.homeomorph.isOpenMap _ ((e.symm.trans d).open_source.prod isOpen_univ)
  have hcompat : ∀ t ∈ charts, ∀ s ∈ charts,
      ContDiffOnModel (r - 1 : ℕ) (t.symm.trans s) (t.symm.trans s).source := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    exact raw_regular S C e he r hr hA d hd
  let core := parametrizationAtlasOfCover charts hcover hopen
    (fun t ht s hs => continuousOn_of_ambient (hcompat t ht s hs))
  let := core.toTopologicalSpace
  let t (e : ModelChart n a M) (he : e ∈ A) :=
    core.openPartialHomeomorph (raw S C e he) ⟨e, he, rfl⟩
  have hs (e : ModelChart n a M) (he : e ∈ A) :
      (t e he).source = projection A ⁻¹' e.source := rfl
  have ht (e : ModelChart n a M) (he : e ∈ A) (z : TotalSpace A) (hz : z.1 ∈ e.source) :
      t e he z = C.homeomorph (e z.1, ⟨(S z.1).coordinates e he hz z.2, mem_univ _⟩) :=
    encode_eq S C e he z hz
  have hπ := projection_continuous hA.1 C t hs (fun e he z hz => by
    rw [ht e he z hz, Homeomorph.symm_apply_apply])
  let B : Bundle A := {
    fibers := S
    coordinates := C
    last_normal := hC
    core := core
    rawChart := raw S C
    core_atlas := rfl
    chart_source := hs
    chart_target := fun _ _ => rfl
    chart_apply := fun e he z hz => congrArg Subtype.val (ht e he z hz)
    hausdorff := glued_hausdorff hA.1 hπ t hs
    secondCountable := glued_secondCountable hA.1 t hs }
  refine ⟨B, rfl, ?_⟩
  constructor
  · intro z
    obtain ⟨e, he, hz⟩ := hA.1 z.1
    exact ⟨B.chart e he, ⟨e, he, rfl⟩, hz⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    constructor
    · exact raw_regular S C e he r hr hA d hd
    · exact raw_regular S C d hd r hr hA e he

theorem bundle_exists : bundle_existsType.{u} := by
  intro n a M _ _ _ r hr A hA
  have hr' : (1 : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hr
  let S (p : M) : FiberModel A p := Classical.choice (fiberModel_exists r hr' A hA p)
  obtain ⟨B, _, hB⟩ := bundleOfFamily_exists r hr A hA S
  exact ⟨B, hB⟩

theorem transition_coefficients : transition_coefficientsType.{u} := by
  intro n a M _ r hr A hA e d he hd p hp hpd
  obtain ⟨U, F, hU, hpU, hF, _, hevent⟩ :=
    tangentTransition_local_regular r hr A hA e d he hd p hp hpd
  have horder : ((r - 1 : ℕ) : ℕ∞) + 1 ≤ (r : ℕ∞) := by
    exact_mod_cast (show r - 1 + 1 ≤ r by omega)
  refine ⟨U, F, hU, hpU, hF, hF.fderiv_of_isOpen hU (by exact_mod_cast horder), ?_⟩
  filter_upwards [hevent] with q hq
  exact ⟨hq.1, congrArg Prod.fst (hq.2 0), ContinuousLinearMap.ext fun v =>
    congrArg Prod.snd (hq.2 v)⟩

end Construction

section BundleCharts

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {A : Set (ModelChart n a M)} (B : Bundle A)

include B in
private theorem base_cover : IsAtlas A := by
  intro p
  let := (B.fibers p).group
  let z : TotalSpace A := ⟨p, 0⟩
  have hm := B.core.chart_mem_atlas z
  rw [B.core_atlas] at hm
  obtain ⟨e, he, h⟩ := hm
  have hz := B.core.mem_chart_source z
  rw [h, B.chart_source] at hz
  exact ⟨e, he, hz⟩

private theorem chart_source (e : ModelChart n a M) (he : e ∈ A) :
    letI := B.topology
    (B.chart e he).source = projection A ⁻¹' e.source :=
  B.chart_source e he

private theorem chart_eq (e : ModelChart n a M) (he : e ∈ A)
    (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    letI := B.topology
    B.chart e he z =
      B.coordinates.homeomorph (e z.1, ⟨(B.fibers z.1).coordinates e he hz z.2, mem_univ _⟩) :=
  Subtype.ext (B.chart_apply e he z hz)

private theorem chart_ambient (e : ModelChart n a M) (he : e ∈ A)
    (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    letI := B.topology
    (B.chart e he z).val = B.coordinates.linearEquiv
      ((e z.1).val, (B.fibers z.1).coordinates e he hz z.2) :=
  B.chart_apply e he z hz

private theorem chart_decode (e : ModelChart n a M) (he : e ∈ A)
    (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    letI := B.topology
    B.coordinates.homeomorph.symm (B.chart e he z) =
      (e z.1, ⟨(B.fibers z.1).coordinates e he hz z.2, mem_univ _⟩) := by
  let := B.topology
  rw [chart_eq B e he z hz, Homeomorph.symm_apply_apply]

private theorem proj_continuous : letI := B.topology; Continuous (projection A) := by
  let := B.topology
  exact projection_continuous (base_cover B) B.coordinates B.chart (chart_source B)
    (fun e he z hz => congrArg Prod.fst (chart_decode B e he z hz))

private theorem inverse_class (e : ModelChart n a M) (he : e ∈ A)
    (x : ModelSpace n a) (hx : x ∈ e.target) (v : ModelSpace n .euclidean) :
    letI := B.topology
    (B.chart e he).symm (B.coordinates.homeomorph (x, v)) =
      ⟨e.symm x, tangentClass A (e.symm x) e he (e.map_target hx) v.val⟩ := by
  let := B.topology
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hx
  let z : TotalSpace A := ⟨p, tangentClass A p e he hp v.val⟩
  have hz : z ∈ (B.chart e he).source := (chart_source B e he).symm ▸ hp
  have h := chart_eq B e he z hp
  change B.chart e he z = B.coordinates.homeomorph
    (e (e.symm x), ⟨(B.fibers p).coordinates e he hp (tangentClass A p e he hp v.val), _⟩) at h
  rw [e.right_inv hx, fiber_coordinates_class_self 1 le_rfl] at h
  rw [← h, (B.chart e he).left_inv hz]

theorem chart_inverse : chart_inverseType.{u} := by
  intro n a M _ A B e he x hx v
  let p := e.symm x
  let := (B.fibers p).group
  let := (B.fibers p).module
  have h := inverse_class B e he x hx (⟨v, mem_univ _⟩ : ModelSpace n .euclidean)
  refine ⟨h.trans ?_, h⟩
  apply congrArg (Sigma.mk p)
  apply ((B.fibers p).coordinates e he (e.map_target hx)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact fiber_coordinates_class_self 1 le_rfl A p (B.fibers p) e he (e.map_target hx) v

theorem chart_transition : chart_transitionType.{u} := by
  intro n a M _ A B e d he hd
  let := B.topology
  refine ⟨?_, ?_⟩
  · ext y
    obtain ⟨⟨x, v⟩, rfl⟩ := B.coordinates.homeomorph.surjective y
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    change (B.coordinates.homeomorph (x, v) ∈ (B.rawChart e he).target ∧
      (B.chart e he).symm (B.coordinates.homeomorph (x, v)) ∈ (B.chart d hd).source) ↔ _
    rw [B.chart_target e he, chart_source B d hd, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source]
    simp only [B.coordinates.homeomorph.injective.mem_set_image, mem_prod, mem_univ,
      and_true, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, by simpa only [inverse_class B e he x hx v, projection] using h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, by simpa only [inverse_class B e he x hx v, projection] using h⟩
  · intro x hx v
    have hdsource : e.symm x ∈ d.source := hx.2
    change B.chart d hd ((B.chart e he).symm
      (B.coordinates.homeomorph (x, ⟨v, mem_univ _⟩))) = _
    rw [inverse_class B e he x hx.1, chart_eq B d hd _ hdsource,
      (B.fibers (e.symm x)).coordinates_class e d he hd (e.map_target hx.1) hdsource]

private theorem fiber_coordinates_unique (D : Bundle A)
    (e : ModelChart n a M) (he : e ∈ A) (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    (B.fibers z.1).coordinates e he hz z.2 = (D.fibers z.1).coordinates e he hz z.2 := by
  rw [← class_of_coordinates B.fibers e he z.1 hz z.2]
  simp only [fiber_coordinates_class_self 1 le_rfl]

private theorem identity_continuous (D : Bundle A) :
    Continuous[B.topology, D.topology] (id : TotalSpace A → TotalSpace A) := by
  apply (@continuous_iff_continuousAt _ _ B.topology D.topology id).mpr
  intro z
  obtain ⟨e, he, hz⟩ := base_cover B z.1
  let tB := B.chart e he
  let tD := D.chart e he
  let f (w : TotalSpace A) := D.coordinates.homeomorph (B.coordinates.homeomorph.symm (tB w))
  have hB : z ∈ tB.source := (B.chart_source e he).symm ▸ hz
  have hD : z ∈ tD.source := (D.chart_source e he).symm ▸ hz
  have hformula (w : TotalSpace A) (hw : w.1 ∈ e.source) : f w = tD w := by
    change D.coordinates.homeomorph (B.coordinates.homeomorph.symm (B.chart e he w)) = _
    rw [chart_decode B e he w hw, chart_eq D e he w hw,
      fiber_coordinates_unique B D e he w hw]
  let := B.topology
  have htarget : f z ∈ tD.target := by
    rw [hformula z hz]
    exact @OpenPartialHomeomorph.map_source _ _ D.topology _ tD _ hD
  have hf : ContinuousAt f z := D.coordinates.homeomorph.continuous.continuousAt.comp
    (B.coordinates.homeomorph.symm.continuous.continuousAt.comp (tB.continuousAt hB))
  let tInv (y : ModelSpace (n+n) a) : TotalSpace A := by
    let := D.topology
    exact tD.symm y
  have hg : @ContinuousAt _ _ _ D.topology tInv (f z) := by
    let := D.topology
    exact tD.symm.continuousAt htarget
  apply @ContinuousAt.congr _ _ B.topology D.topology _ z id
    (@ContinuousAt.comp _ _ _ B.topology _ D.topology _ _ _ hg hf)
  filter_upwards [tB.open_source.mem_nhds hB] with w hw
  have hb : w.1 ∈ e.source := by
    rw [chart_source B e he] at hw
    exact hw
  change tInv (f w) = w
  rw [hformula w hb]
  have hwD : w ∈ (D.rawChart e he).source := by
    rw [D.chart_source]
    exact hb
  exact @OpenPartialHomeomorph.left_inv _ _ D.topology _ tD _ hwD

theorem topology_unique : topology_uniqueType.{u} := by
  intro n a M _ A B D
  exact le_antisymm (continuous_id_iff_le.mp (identity_continuous B D))
    (continuous_id_iff_le.mp (identity_continuous D B))

end BundleCharts

section Regularity

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {A : Set (ModelChart n a M)}

private theorem atlas_at_lower_order (r : ℕ) (hA : IsContDiffAtlas r A) :
    IsContDiffAtlas (r - 1 : ℕ) A := by
  have hlo : (↑(r - 1 : ℕ) : ℕ∞) ≤ r := by exact_mod_cast Nat.sub_le r 1
  refine ⟨hA.1, fun e he d hd => ?_⟩
  obtain ⟨hforward, hback⟩ := hA.2 e he d hd
  constructor
  · intro x hx
    obtain ⟨U, hU, hxU, F, hF, h⟩ := hforward x hx
    exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hlo), h⟩
  · intro x hx
    obtain ⟨U, hU, hxU, F, hF, h⟩ := hback x hx
    exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hlo), h⟩

theorem projection_regular :
    projection_regularType.{u} := by
  intro n a M _ r _hr A hA B
  let := B.topology
  intro hB z
  obtain ⟨e, he, hz⟩ := hA.1 z.1
  let t := B.chart e he
  have ht : z ∈ t.source := (chart_source B e he).symm ▸ hz
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart (r - 1 : ℕ) _ _ hB (atlas_at_lower_order r hA) (projection A) z).mpr
  refine ⟨(proj_continuous B).continuousAt, t, ⟨e, he, rfl⟩, e, he, ht, hz, ?_⟩
  let L := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n)).comp
    B.coordinates.linearEquiv.symm.toContinuousLinearMap
  refine ⟨univ, isOpen_univ, mem_univ _, L, L.contDiff.contDiffOn, ?_⟩
  filter_upwards [t.open_source.mem_nhds ht] with w hw
  rw [chart_source B e he] at hw
  have hwBase : w.1 ∈ e.source := hw
  change (B.coordinates.linearEquiv.symm (B.chart e he w).val).1 = (e w.1).val
  rw [chart_ambient B e he w hwBase, ContinuousLinearEquiv.symm_apply_apply]

private theorem continuousAt_in_chart {X : Type*} [TopologicalSpace X] (B : Bundle A)
    (e : ModelChart n a M) (he : e ∈ A) {f : X → TotalSpace A}
    {g : X → ModelSpace (n+n) a} {x : X} (hx : (f x).1 ∈ e.source)
    (hg : ContinuousAt g x) (hf : ∀ᶠ y in 𝓝 x,
      (f y).1 ∈ e.source ∧ g y = B.rawChart e he (f y)) :
    @ContinuousAt X (TotalSpace A) _ B.topology f x := by
  let := B.topology
  let t := B.chart e he
  have ht : f x ∈ t.source := (chart_source B e he).symm ▸ hx
  have hgx : g x = t (f x) := hf.self_of_nhds.2
  have hgt : g x ∈ t.target := hgx.symm ▸ t.map_source ht
  apply ((t.symm.continuousAt hgt).comp hg).congr
  filter_upwards [hf] with y hy
  have hgy : g y = t (f y) := hy.2
  change t.symm (g y) = f y
  rw [hgy]
  exact t.left_inv ((chart_source B e he).symm ▸ hy.1)

theorem zeroSection_regular :
    zeroSection_regularType.{u} := by
  intro n a M _ r _hr A hA B
  let := B.topology
  intro hB p
  obtain ⟨e, he, hp⟩ := hA.1 p
  let t := B.chart e he
  let f := zeroSection A B.fibers
  let g : M → ModelSpace (n+n) a := fun q =>
    B.coordinates.homeomorph (e q, ⟨0, mem_univ _⟩)
  have hformula (q : M) (hq : q ∈ e.source) : g q = t (f q) := by
    apply Subtype.ext
    change B.coordinates.linearEquiv ((e q).val, 0) = (B.chart e he (f q)).val
    have hq' : (f q).1 ∈ e.source := hq
    rw [chart_ambient B e he (f q) hq']
    let := (B.fibers q).group
    let := (B.fibers q).module
    change B.coordinates.linearEquiv ((e q).val, 0) =
      B.coordinates.linearEquiv ((e q).val, (B.fibers q).coordinates e he hq 0)
    rw [map_zero]
  have ht : f p ∈ t.source := (chart_source B e he).symm ▸ hp
  have hg : ContinuousAt g p := B.coordinates.homeomorph.continuous.continuousAt.comp
    ((e.continuousAt hp).prodMk continuousAt_const)
  have hf : ContinuousAt f p := continuousAt_in_chart B e he hp hg (by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact ⟨hq, hformula q hq⟩)
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart (r - 1 : ℕ) _ _ (atlas_at_lower_order r hA) hB f p).mpr
  refine ⟨hf, e, he, t, ⟨e, he, rfl⟩, hp, ht, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _, fun x => B.coordinates.linearEquiv (x, 0),
    (B.coordinates.linearEquiv.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn,
    ?_⟩
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact congrArg Subtype.val (hformula q hq)

theorem locallyTrivial : locallyTrivialType.{u} := by
  intro n a M _ A B e he
  let := B.topology
  let t := B.chart e he
  let sd := projection A ⁻¹' e.source
  let V := e.target ×ˢ (univ : Set (ModelSpace n .euclidean))
  have hs : sd = t.source := (chart_source B e he).symm
  have ht (y : ModelSpace (n+n) a) : y ∈ t.target ↔ B.coordinates.homeomorph.symm y ∈ V := by
    obtain ⟨x, rfl⟩ := B.coordinates.homeomorph.surjective y
    change B.coordinates.homeomorph x ∈ (B.rawChart e he).target ↔ _
    rw [B.chart_target, Homeomorph.symm_apply_apply]
    exact B.coordinates.homeomorph.injective.mem_set_image
  let decodeTarget := B.coordinates.homeomorph.symm.subtype ht
  let split := Homeomorph.Set.prod e.target (univ : Set (ModelSpace n .euclidean))
  let vector : (univ : Set (ModelSpace n .euclidean)) ≃ₜ Euclidean n :=
    (Homeomorph.Set.univ _).trans (Homeomorph.Set.univ _)
  let h : sd ≃ₜ (e.source × Euclidean n) :=
    (Homeomorph.setCongr hs).trans (t.toHomeomorphSourceTarget.trans
      (decodeTarget.trans (split.trans (e.toHomeomorphSourceTarget.symm.prodCongr vector))))
  have hformula (z : sd) :
      (h z).1.val = z.val.1 ∧
        (h z).2 = (B.fibers z.val.1).coordinates e he z.property z.val.2 := by
    constructor
    · change e.symm (B.coordinates.homeomorph.symm (t z.val)).1 = z.val.1
      rw [chart_decode B e he z.val z.property]
      exact e.left_inv z.property
    · change (B.coordinates.homeomorph.symm (t z.val)).2.val = _
      rw [chart_decode B e he z.val z.property]
  refine ⟨h, hformula, B.coordinates.linearEquiv.symm, B.coordinates.linearEquiv,
    B.coordinates.linearEquiv.symm.contDiff, B.coordinates.linearEquiv.contDiff, ?_, ?_⟩
  · intro z
    have hz := hformula z
    have hzBase : z.val.1 ∈ e.source := z.property
    rw [hz.1, hz.2, chart_ambient B e he z.val hzBase,
      ContinuousLinearEquiv.symm_apply_apply]
  · intro y
    have hy := hformula (h.symm y)
    rw [h.apply_symm_apply] at hy
    have hyBase : (h.symm y).val.1 ∈ e.source := (h.symm y).property
    rw [chart_ambient B e he (h.symm y).val hyBase]
    exact congrArg B.coordinates.linearEquiv (Prod.ext
      (congrArg (fun p : M => (e p).val) hy.1) hy.2)

end Regularity

section Operations

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {A : Set (ModelChart n a M)} (B : Bundle A)

private def unpack (e : ModelChart n a M) (he : e ∈ A) (z : TotalSpace A) :
    ModelSpace n a × ModelSpace n .euclidean := by
  let := B.topology
  exact B.coordinates.homeomorph.symm (B.chart e he z)

private theorem unpack_eq (e : ModelChart n a M) (he : e ∈ A)
    (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    unpack B e he z =
      (e z.1, ⟨(B.fibers z.1).coordinates e he hz z.2, mem_univ _⟩) :=
  chart_decode B e he z hz

private theorem unpack_continuousAt (e : ModelChart n a M) (he : e ∈ A)
    (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    letI := B.topology
    ContinuousAt (unpack B e he) z := by
  let := B.topology
  exact B.coordinates.homeomorph.symm.continuous.continuousAt.comp
    ((B.chart e he).continuousAt ((chart_source B e he).symm ▸ hz))

private theorem add_formula (e : ModelChart n a M) (he : e ∈ A)
    (p : M) (hp : p ∈ e.source) (v w : CoordinateTangent A p) :
    letI := B.topology
    B.chart e he (fiberAdd A B.fibers ⟨p, (v, w)⟩) =
      B.coordinates.homeomorph (e p,
        ⟨(B.fibers p).coordinates e he hp v + (B.fibers p).coordinates e he hp w, mem_univ _⟩) := by
  let := B.topology
  let := (B.fibers p).group
  let := (B.fibers p).module
  rw [chart_eq B e he _ (show (fiberAdd A B.fibers ⟨p, (v,w)⟩).1 ∈ e.source from hp)]
  change B.coordinates.homeomorph (e p, ⟨(B.fibers p).coordinates e he hp (v + w), _⟩) = _
  rw [map_add]

private theorem smul_formula (e : ModelChart n a M) (he : e ∈ A)
    (p : M) (hp : p ∈ e.source) (v : CoordinateTangent A p) (s : ℝ) :
    letI := B.topology
    B.chart e he (fiberSMul A B.fibers (s, ⟨p, v⟩)) =
      B.coordinates.homeomorph (e p, ⟨s • (B.fibers p).coordinates e he hp v, mem_univ _⟩) := by
  let := B.topology
  let := (B.fibers p).group
  let := (B.fibers p).module
  rw [chart_eq B e he _ (show (fiberSMul A B.fibers (s, ⟨p,v⟩)).1 ∈ e.source from hp)]
  change B.coordinates.homeomorph (e p, ⟨(B.fibers p).coordinates e he hp (s • v), _⟩) = _
  rw [map_smul]

include B in
private theorem add_continuous :
    letI := B.topology
    letI : TopologicalSpace (SameBasePairs A) := TopologicalSpace.induced (pairVectors A) inferInstance
    Continuous (fiberAdd A B.fibers) := by
  let := B.topology
  let : TopologicalSpace (SameBasePairs A) := TopologicalSpace.induced (pairVectors A) inferInstance
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨e, he, hz⟩ := base_cover B z.1
  let u (w : SameBasePairs A) := unpack B e he (pairVectors A w).1
  let v (w : SameBasePairs A) := unpack B e he (pairVectors A w).2
  have hpair : Continuous (pairVectors A) := continuous_induced_dom
  have hu : ContinuousAt u z :=
    (unpack_continuousAt B e he _ hz).comp (continuous_fst.comp hpair).continuousAt
  have hv : ContinuousAt v z :=
    (unpack_continuousAt B e he _ hz).comp (continuous_snd.comp hpair).continuousAt
  let g (w : SameBasePairs A) := B.coordinates.homeomorph
    ((u w).1, ⟨(u w).2.val + (v w).2.val, mem_univ _⟩)
  have hg : ContinuousAt g z := B.coordinates.homeomorph.continuous.continuousAt.comp
    (hu.fst.prodMk (((continuous_subtype_val.continuousAt.comp hu.snd).add
      (continuous_subtype_val.continuousAt.comp hv.snd)).codRestrict (fun _ => mem_univ _)))
  apply continuousAt_in_chart B e he hz hg
  have hp : Continuous (fun w : SameBasePairs A => w.1) :=
    (proj_continuous B).comp (continuous_fst.comp hpair)
  filter_upwards [hp.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)] with w hw
  refine ⟨hw, ?_⟩
  rcases w with ⟨p, v₁, v₂⟩
  change p ∈ e.source at hw
  change B.coordinates.homeomorph
    ((unpack B e he ⟨p, v₁⟩).1,
      ⟨(unpack B e he ⟨p, v₁⟩).2.val + (unpack B e he ⟨p, v₂⟩).2.val, _⟩) =
    B.chart e he (fiberAdd A B.fibers ⟨p, (v₁,v₂)⟩)
  rw [unpack_eq B e he ⟨p, v₁⟩ hw, unpack_eq B e he ⟨p, v₂⟩ hw,
    add_formula B e he p hw v₁ v₂]

include B in
private theorem smul_continuous :
    letI := B.topology
    Continuous (fiberSMul A B.fibers) := by
  let := B.topology
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨e, he, hz⟩ := base_cover B z.2.1
  let v (w : ℝ × TotalSpace A) := unpack B e he w.2
  have hv : ContinuousAt v z :=
    (unpack_continuousAt B e he _ hz).comp continuous_snd.continuousAt
  let g (w : ℝ × TotalSpace A) := B.coordinates.homeomorph
    ((v w).1, ⟨w.1 • (v w).2.val, mem_univ _⟩)
  have hg : ContinuousAt g z := B.coordinates.homeomorph.continuous.continuousAt.comp
    (hv.fst.prodMk ((continuous_fst.continuousAt.smul
      (continuous_subtype_val.continuousAt.comp hv.snd)).codRestrict (fun _ => mem_univ _)))
  apply continuousAt_in_chart B e he (f := fiberSMul A B.fibers) hz hg
  have hp : Continuous (fun w : ℝ × TotalSpace A => w.2.1) :=
    (proj_continuous B).comp continuous_snd
  filter_upwards [hp.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)] with w hw
  refine ⟨hw, ?_⟩
  rcases w with ⟨s, p, v₁⟩
  change p ∈ e.source at hw
  change B.coordinates.homeomorph
    ((unpack B e he ⟨p, v₁⟩).1, ⟨s • (unpack B e he ⟨p, v₁⟩).2.val, _⟩) =
    B.chart e he (fiberSMul A B.fibers (s, ⟨p, v₁⟩))
  rw [unpack_eq B e he ⟨p, v₁⟩ hw, smul_formula B e he p hw v₁ s]

theorem operations_regular : operations_regularType.{u} := by
  intro n a M _ A B
  let := B.topology
  let : TopologicalSpace (SameBasePairs A) := TopologicalSpace.induced (pairVectors A) inferInstance
  refine ⟨add_continuous B, smul_continuous B,
    fun z => B.coordinates.linearEquiv (z.1, z.2.1 + z.2.2),
    fun z => B.coordinates.linearEquiv (z.2.1, z.1 • z.2.2), ?_, ?_, ?_⟩
  · exact B.coordinates.linearEquiv.contDiff.comp
      (contDiff_fst.prodMk (contDiff_snd.fst.add contDiff_snd.snd))
  · exact B.coordinates.linearEquiv.contDiff.comp
      (contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd))
  · intro e he p hp v w s
    exact ⟨congrArg Subtype.val (add_formula B e he p hp v w),
      congrArg Subtype.val (smul_formula B e he p hp v s)⟩

end Operations

section BoundaryAndDegenerateCases

theorem boundary :
    boundaryType.{u} := by
  intro n a M _ r hr A hA B
  let := B.topology
  have hr' : (1 : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hr
  have baseFace (e : ModelChart n a M) (he : e ∈ A) (p : M) (hp : p ∈ e.source) :
      p ∈ atlasFace A ↔ (e p).val ∈ modelFace n a := by
    constructor
    · rintro ⟨d, hd, hpd, hface⟩
      apply (Geo06.IntrinsicBoundary.modelFace_chart_independent hr' d e p hpd hp ?_ ?_).mp hface
      · exact SmoothManifolds.chartContDiffAt_of_compatible (hA.2 d hd e he) hpd hp
      · exact SmoothManifolds.chartContDiffAt_of_compatible (hA.2 e he d hd) hp hpd
    · exact fun h => ⟨e, he, hp, h⟩
  have chartFace (e : ModelChart n a M) (he : e ∈ A) (z : TotalSpace A) (hz : z.1 ∈ e.source) :
      ((B.chart e he) z).val ∈ modelFace (n+n) a ↔ z.1 ∈ atlasFace A := by
    rw [chart_ambient B e he z hz, baseFace e he z.1 hz]
    exact SmoothManifolds.TangentBundle.productCoordinates_face B.coordinates
      (e z.1).val ((B.fibers z.1).coordinates e he hz z.2) (e z.1).property
  have hboundary : atlasFace B.atlas = projection A ⁻¹' atlasFace A := by
    ext z
    constructor
    · rintro ⟨t, ⟨e, he, rfl⟩, hz, hface⟩
      rw [chart_source B e he] at hz
      exact (chartFace e he z hz).mp hface
    · intro h
      obtain ⟨e, he, hz⟩ := hA.1 z.1
      exact ⟨B.chart e he, ⟨e, he, rfl⟩, (chart_source B e he).symm ▸ hz,
        (chartFace e he z hz).mpr h⟩
  refine ⟨hboundary, fun e he z hz => ?_⟩
  rw [hboundary]
  exact (chartFace e he z hz).symm

private theorem discrete_of_zero_atlas {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {A : Set (ModelChart 0 a X)} (hA : IsAtlas A) : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨e, he, hx⟩ := hA x
  have h : e.source = {x} := by
    ext y
    constructor
    · intro hy
      exact mem_singleton_iff.mpr (e.injOn hy hx (Subsingleton.elim _ _))
    · intro hy
      rwa [mem_singleton_iff.mp hy]
  rw [← h]
  exact e.open_source

theorem zeroDimension : zeroDimensionType.{u} := by
  intro a M _ A B
  let := B.topology
  have hA := base_cover B
  let single (p : M) : Unique (CoordinateTangent A p) := by
    let e := Classical.choose (hA p)
    have he := Classical.choose_spec (hA p)
    letI := (B.fibers p).group
    letI := (B.fibers p).module
    exact Equiv.unique ((B.fibers p).coordinates e he.1 he.2).toEquiv
  have hbase : DiscreteTopology M := discrete_of_zero_atlas hA
  have htotal : DiscreteTopology (TotalSpace A) := by
    apply discrete_of_zero_atlas (A := B.atlas)
    intro z
    obtain ⟨e, he, hz⟩ := hA z.1
    exact ⟨B.chart e he, ⟨e, he, rfl⟩, (chart_source B e he).symm ▸ hz⟩
  let := single
  let := hbase
  let := htotal
  refine ⟨fun p => ⟨single p⟩, hbase, htotal, ?_⟩
  exact ⟨⟨Equiv.sigmaUnique M (CoordinateTangent A), continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩, rfl⟩

theorem empty : emptyType.{u} := by
  intro n a M _ _ A
  exact ⟨fun z => isEmptyElim z.1⟩

end BoundaryAndDegenerateCases


theorem transition_linear_equiv : transition_linear_equivType.{u} := by
  intro n a M _ r hr A hA B e d he hd p hp hpd
  have hr' : (1 : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hr
  refine ⟨transitionLinearEquiv r hr' A hA p e d he hd hp hpd, fun _ => rfl, fun _ => rfl, ?_⟩
  exact fiber_coordinates_change r hr' A p (B.fibers p) e d he hd hp hpd

section Canonical

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {A : Set (ModelChart n a M)}

private theorem identity_regular
    (r : ℕ) (B D : Bundle A)
    (hB : @IsContDiffAtlas _ _ _ B.topology (r - 1 : ℕ) B.atlas)
    (hD : @IsContDiffAtlas _ _ _ D.topology (r - 1 : ℕ) D.atlas) :
    @ManifoldContDiff _ _ _ _ _ _ B.topology D.topology (r - 1 : ℕ) B.atlas D.atlas id := by
  intro z
  obtain ⟨e, he, hz⟩ := base_cover B z.1
  apply (@Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart _ _ _ _ _ _ B.topology D.topology
    (r - 1 : ℕ) B.atlas D.atlas hB hD id z).mpr
  refine ⟨@Continuous.continuousAt _ _ B.topology D.topology _ z (identity_continuous B D),
    B.chart e he, ⟨e, he, rfl⟩, D.chart e he, ⟨e, he, rfl⟩,
    (B.chart_source e he).symm ▸ hz, (D.chart_source e he).symm ▸ hz, ?_⟩
  let L := D.coordinates.linearEquiv.toContinuousLinearMap.comp
    B.coordinates.linearEquiv.symm.toContinuousLinearMap
  refine ⟨univ, isOpen_univ, mem_univ _, L, L.contDiff.contDiffOn, ?_⟩
  let := B.topology
  have hsrc : z ∈ (B.chart e he).source := (B.chart_source e he).symm ▸ hz
  filter_upwards [(B.chart e he).open_source.mem_nhds hsrc] with w hw
  have hwBase : w.1 ∈ e.source := by
    rw [chart_source B e he] at hw
    exact hw
  change D.coordinates.linearEquiv (B.coordinates.linearEquiv.symm (B.rawChart e he w).val) =
    (D.rawChart e he w).val
  rw [B.chart_apply e he w hwBase, ContinuousLinearEquiv.symm_apply_apply,
    D.chart_apply e he w hwBase, fiber_coordinates_unique B D e he w hwBase]

theorem canonical :
    canonicalType.{u} := by
  intro n a M _ r A B D hB hD
  exact ⟨@ContDiffDiffeomorph.mk _ _ _ _ _ _ B.topology D.topology (r - 1 : ℕ)
    B.atlas D.atlas (Equiv.refl _) (identity_regular r B D hB hD)
    (identity_regular r D B hD hB), rfl⟩

end Canonical

theorem sameBase_chart : sameBase_chartType.{u} := by
  intro n a M _ A B e he
  let := B.topology
  let : TopologicalSpace (SameBasePairs A) := TopologicalSpace.induced (pairVectors A) inferInstance
  let X := {z : SameBasePairs A | z.1 ∈ e.source}
  let Y := e.target × (Euclidean n × Euclidean n)
  let coord (p : M) (hp : p ∈ e.source) (v : CoordinateTangent A p) :=
    (B.fibers p).coordinates e he hp v
  let forward (z : X) : Y :=
    (⟨e z.val.1, e.map_source z.property⟩,
      (coord z.val.1 z.property z.val.2.1, coord z.val.1 z.property z.val.2.2))
  let inverse (y : Y) : X :=
    let p := e.symm y.1.val
    let hp := e.map_target y.1.property
    ⟨⟨p, (tangentClass A p e he hp y.2.1, tangentClass A p e he hp y.2.2)⟩, hp⟩
  have hl : Function.LeftInverse inverse forward := by
    rintro ⟨⟨p, v, w⟩, hp⟩
    apply Subtype.ext
    have hq := e.map_target (e.map_source hp)
    change (⟨e.symm (e p), (tangentClass A (e.symm (e p)) e he hq (coord p hp v),
      tangentClass A (e.symm (e p)) e he hq (coord p hp w))⟩ : SameBasePairs A) = ⟨p, (v,w)⟩
    generalize h : e.symm (e p) = q at hq ⊢
    rw [e.left_inv hp] at h
    subst q
    rw [class_of_coordinates B.fibers e he p hp v, class_of_coordinates B.fibers e he p hp w]
  have hr : Function.RightInverse inverse forward := by
    rintro ⟨x, v, w⟩
    apply Prod.ext
    · exact Subtype.ext (e.right_inv x.property)
    · exact Prod.ext (fiber_coordinates_class_self 1 le_rfl A _ (B.fibers _) e he _ v)
        (fiber_coordinates_class_self 1 le_rfl A _ (B.fibers _) e he _ w)
  have hpair : Continuous (pairVectors A) := continuous_induced_dom
  have hcPair : Continuous (fun z : X => pairVectors A z.val) :=
    hpair.comp continuous_subtype_val
  let u₁ (z : X) := unpack B e he (pairVectors A z.val).1
  let u₂ (z : X) := unpack B e he (pairVectors A z.val).2
  have hc₁ : Continuous u₁ := continuous_iff_continuousAt.mpr fun z =>
    (unpack_continuousAt B e he (pairVectors A z.val).1 z.property).comp
      (f := fun w : X => (pairVectors A w.val).1) hcPair.fst.continuousAt
  have hc₂ : Continuous u₂ := continuous_iff_continuousAt.mpr fun z =>
    (unpack_continuousAt B e he (pairVectors A z.val).2 z.property).comp
      (f := fun w : X => (pairVectors A w.val).2) hcPair.snd.continuousAt
  have hcForward : Continuous forward := by
    have hb (z : X) : (u₁ z).1 ∈ e.target := by
      change (unpack B e he ⟨z.val.1, z.val.2.1⟩).1 ∈ e.target
      have hz : z.val.1 ∈ e.source := z.property
      rw [unpack_eq B e he ⟨z.val.1, z.val.2.1⟩ hz]
      exact e.map_source z.property
    have hEq : forward = fun z => (⟨(u₁ z).1, hb z⟩, ((u₁ z).2.val, (u₂ z).2.val)) := by
      funext z
      apply Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
      · exact (congrArg Prod.fst (unpack_eq B e he ⟨z.val.1, z.val.2.1⟩ z.property)).symm
      · exact (congrArg (fun t => t.2.val)
          (unpack_eq B e he ⟨z.val.1, z.val.2.1⟩ z.property)).symm
      · exact (congrArg (fun t => t.2.val)
          (unpack_eq B e he ⟨z.val.1, z.val.2.2⟩ z.property)).symm
    rw [hEq]
    exact (hc₁.fst.subtype_mk hb).prodMk
      ((continuous_subtype_val.comp hc₁.snd).prodMk (continuous_subtype_val.comp hc₂.snd))
  have hcInv : Continuous inverse := by
    apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    let t := B.chart e he
    have lift (v : Y → Euclidean n) (hv : Continuous v) :
        Continuous (fun y : Y => t.symm (B.coordinates.homeomorph
          (y.1.val, ⟨v y, mem_univ _⟩))) := by
      have hc : Continuous (fun y : Y => B.coordinates.homeomorph
          (y.1.val, ⟨v y, mem_univ _⟩)) :=
        B.coordinates.homeomorph.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (hv.subtype_mk _))
      apply t.symm.continuousOn.comp_continuous hc
      intro y
      change B.coordinates.homeomorph (y.1.val, ⟨v y, mem_univ _⟩) ∈ (B.rawChart e he).target
      rw [B.chart_target]
      exact mem_image_of_mem _ ⟨y.1.property, mem_univ _⟩
    have hEq : (pairVectors A ∘ fun y => (inverse y).val) = fun y : Y =>
        (t.symm (B.coordinates.homeomorph (y.1.val, ⟨y.2.1, mem_univ _⟩)),
         t.symm (B.coordinates.homeomorph (y.1.val, ⟨y.2.2, mem_univ _⟩))) := by
      funext y
      exact Prod.ext
        (inverse_class B e he y.1.val y.1.property ⟨y.2.1, mem_univ _⟩).symm
        (inverse_class B e he y.1.val y.1.property ⟨y.2.2, mem_univ _⟩).symm
    rw [hEq]
    exact (lift (fun y => y.2.1) continuous_snd.fst).prodMk
      (lift (fun y => y.2.2) continuous_snd.snd)
  exact ⟨⟨⟨forward, inverse, hl, hr⟩, hcForward, hcInv⟩, fun _ => ⟨rfl, rfl⟩⟩

abbrev TotalSpace : TotalSpaceType.{u} := TotalSpaceValue
def projection : projectionType.{u} := projectionValue
abbrev Bundle : BundleType.{u} := BundleValue
def zeroSection : zeroSectionType.{u} := zeroSectionValue
def fiberAdd : fiberAddType.{u} := fiberAddValue
def fiberSMul : fiberSMulType.{u} := fiberSMulValue

end Geo06.FiniteRegularityTangentBundle
