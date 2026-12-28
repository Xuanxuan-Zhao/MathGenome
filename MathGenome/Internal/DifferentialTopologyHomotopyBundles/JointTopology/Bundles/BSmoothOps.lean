import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothOps
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option maxHeartbeats 1000000
namespace JointTopology.Bundles.SmoothOps
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Geo0702.PrincipalGluing Geo0702.AssociatedBundle
open private smooth_pullback_bundle openChart_mem smooth_pair from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private smoothTransition from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
universe u

theorem pull : Expected.pull.{u} := by
  intro M N P G _ _ _ _ _ n m d S L H D T f h
  exact ⟨smooth_pullback_bundle D f f.continuous h⟩

theorem realBundle : Expected.realBundle.{u} := Geo0702.AssociatedBundle.smoothReal
theorem complexBundle : Expected.complexBundle.{u} := Geo0702.AssociatedBundle.smoothComplex

theorem coordinates : Expected.coordinates.{u} := by
  intro 𝕜 _ M P G F _ _ _ _ _ _ _ n r S B R e A
  let := A.addCommGroup
  let := A.module
  let := A.topology
  intro i j x hi hj v
  have ht := Geo0702.AssociatedBundle.transition B R i j x hi hj v
  rw [← A.chart_rep i ⟨x,hi⟩ v, ← A.chart_rep j ⟨x,hj⟩ _] at ht
  have hm : x ∈ (A.bundle.trivialization j).baseSet := by
    rwa [A.bundle.trivialization_baseSet, A.chart_domain]
  rw [A.toQuotient.injective ht, (A.bundle.trivialization j).apply_mk_symm hm]

open Set Topology Filter TopologicalSpace SmoothManifolds
open SmoothManifolds.ProductData SmoothManifolds.LieBracketData
open scoped Topology ContDiff

section
variable {M F E : Type u} [TopologicalSpace M] [TopologicalSpace F] [TopologicalSpace E]
  (p : E → M) (hp : Continuous p) (U : Set M) (ho : IsOpen U)
  (t : (p ⁻¹' U) ≃ₜ (U × F)) (ht : ∀ z, (t z).1.val = p z.val)
  (a : E → F) (b : M × F → E)

include ht in
private def localEquiv : OpenPartialHomeomorph E (M × F) := by
  classical
  let f (x : E) := (p x, if h : p x ∈ U then (t ⟨x,h⟩).2 else a x)
  let g (y : M × F) := if h : y.1 ∈ U then (t.symm (⟨y.1,h⟩,y.2)).val else b y
  have hf (z : p ⁻¹' U) : f z.val = ((t z).1.val,(t z).2) :=
    Prod.ext (ht z).symm (dite_eq_left z.property)
  have hg (z : U × F) : g (z.1.val,z.2) = (t.symm z).val := dite_eq_left z.1.property
  refine {
    toFun := f, invFun := g, source := p ⁻¹' U, target := Prod.fst ⁻¹' U,
    open_source := ho.preimage hp, open_target := ho.preimage continuous_fst,
    map_source' := fun _ h => h, map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
    continuousOn_toFun := ?_, continuousOn_invFun := ?_ }
  · intro y h
    rw [show g y = _ from hg (⟨y.1,h⟩,y.2)]
    exact Subtype.property _
  · intro x h
    rw [hf ⟨x,h⟩, hg, t.symm_apply_apply]
  · intro y h
    rw [show g y = _ from hg (⟨y.1,h⟩,y.2), hf, t.apply_symm_apply]
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_subtype_val.comp (continuous_fst.comp t.continuous)).prodMk
      (continuous_snd.comp t.continuous)).congr fun z => (hf z).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : (Prod.fst ⁻¹' U : Set (M × F)) → U × F := fun y => (⟨y.val.1,y.property⟩,y.val.2)
    have hj : Continuous j := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
    exact (continuous_subtype_val.comp (t.symm.continuous.comp hj)).congr fun z => (hg (j z)).symm
end

/- Adapt the product-chart argument of MathGenome Geo0702.Core.PrincipalGluing
   to the balanced quotient itself. The fiber need not be a group or inhabited. -/
section Atlas
variable {M G P F : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
  [TopologicalSpace P] [TopologicalSpace F] {n d r : ℕ} {k : ModelKind}
  {S : SmoothManifold n k M} {L : SmoothManifold d .euclidean G}
  {H : LieGroupStructure L} {T : SmoothManifold r .euclidean F}
  (D : SmoothPrincipalBundle S L H P) (A : SmoothRepresentation L T)

local notation "I" => ChartIndex D.toPrincipalBundle
local notation "E" => AssociatedTotal D.toPrincipalBundle A.rep
local notation "π₀" => associatedProj D.toPrincipalBundle A.rep
local notation "hπ" => continuous_associatedProj D.toPrincipalBundle A.rep
local notation "tr" => associatedChart D.toPrincipalBundle A.toContinuousRepresentation

private theorem over (i : I) (z : π₀ ⁻¹' i.val.baseSet) : (tr i.val z).1.val = π₀ z.val := by
  obtain ⟨y,rfl⟩ := (tr i.val).symm.surjective z
  rw [Homeomorph.apply_symm_apply]
  exact (i.val.section_proj y.1).symm

private def localTriv (i : I) : OpenPartialHomeomorph E (M × F) :=
  localEquiv π₀ hπ i.val.baseSet i.val.isOpen_baseSet (tr i.val) (over D A i)
    (fun z => Quotient.out z |>.2)
    (fun z => associatedMk D.toPrincipalBundle A.rep
      ((D.covers z.1).choose.section ⟨z.1,(D.covers z.1).choose_spec.2⟩) z.2)

private def fiberCoord (i : I) (z : E) := (localTriv D A i z).2

private theorem coord (i : I) (z : E) (h : π₀ z ∈ i.val.baseSet) :
    fiberCoord D A i z = (tr i.val ⟨z,h⟩).2 := by
  classical
  exact dite_eq_left h

private theorem fiberCoord_transition (i j : I) (p : E)
    (hi : π₀ p ∈ i.val.baseSet) (hj : π₀ p ∈ j.val.baseSet) :
    fiberCoord D A j p = A.rep (j.val.transition i.val ⟨π₀ p,hj,hi⟩) (fiberCoord D A i p) := by
  let x := π₀ p
  let z : π₀ ⁻¹' i.val.baseSet := ⟨p,hi⟩
  have he : tr i.val z = (⟨x,hi⟩, fiberCoord D A i p) :=
    Prod.ext (Subtype.ext (over D A i z)) (coord D A i p hi).symm
  have eq : p = associatedMk D.toPrincipalBundle A.rep (i.val.section ⟨x,hi⟩)
      (fiberCoord D A i p) := congrArg Subtype.val ((tr i.val).symm_apply_apply z).symm |>.trans
        (congrArg (fun y => ((tr i.val).symm y).val) he)
  rw [Geo0702.sectionTransition D.toPrincipalBundle j.val i.val ⟨x,hj,hi⟩,
    Geo0702.associatedRelation] at eq
  rw [coord D A j p hj]
  let y : j.val.baseSet × F := (⟨x,hj⟩, A.rep (j.val.transition i.val ⟨x,hj,hi⟩) (fiberCoord D A i p))
  have hh : (⟨p,hj⟩ : π₀ ⁻¹' j.val.baseSet) = (tr j.val).symm y := Subtype.ext eq
  rw [hh, Homeomorph.apply_symm_apply]
private theorem cover (x : M) : ∃ i : I, x ∈ i.val.baseSet := by
  obtain ⟨i, h, hx⟩ := D.covers x
  exact ⟨⟨i,h⟩,hx⟩

private theorem hausdorff (hM : T2Space M) (hF : T2Space F) :
    T2Space E := by
  let := hM
  let := hF
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_cases hbase : (π₀ x) = (π₀ y)
  · obtain ⟨i,hi,hx⟩ := D.covers (π₀ x)
    let e := localTriv D A ⟨i,hi⟩
    have hy : y ∈ e.source := by
      change π₀ y ∈ i.baseSet
      rwa [← hbase]
    exact (e.continuousAt hx).disjoint
      (disjoint_nhds_nhds.mpr (fun h => hxy (e.injOn hx hy h))) (e.continuousAt hy)
  · exact (hπ).continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hbase) (hπ).continuousAt

private theorem secondCountable (hM : SecondCountableTopology M) (hF : SecondCountableTopology F) :
    SecondCountableTopology E := by
  let := hM
  let := hF
  obtain ⟨J, hJ, hcover⟩ := isOpen_iUnion_countable (fun i : I => i.val.baseSet) (fun i => i.val.isOpen_baseSet)
  let _ : Countable J := hJ.to_subtype
  let V (j : J) := (localTriv D A j.val).source
  let (j : J) : SecondCountableTopology (V j) :=
    (localTriv D A j.val).secondCountableTopology_source
  apply secondCountableTopology_of_countable_cover (U := V)
    (fun j => (localTriv D A j.val).open_source)
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hx : (π₀ x) ∈ ⋃ i ∈ J, i.val.baseSet := by
    rw [hcover]
    exact mem_iUnion.mpr (cover D (π₀ x))
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨i, hi⟩, hxi⟩

variable (R : ProductCoordinates n k r .euclidean (productKind n k r .euclidean))

private def totalChart (i : I) (c : ModelChart n k M) (e : ModelChart r .euclidean F) :
    ModelChart (n + r) (productKind n k r .euclidean) E :=
  (localTriv D A i).trans (productChart R c e)

private theorem totalChart_source (i : I) (c : ModelChart n k M) (e : ModelChart r .euclidean F)
    (p : E) :
    p ∈ (totalChart D A R i c e).source ↔
      (π₀ p) ∈ i.val.baseSet ∧ (π₀ p) ∈ c.source ∧ fiberCoord D A i p ∈ e.source := by
  simp only [totalChart, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    productChart_source, mem_prod]
  rfl

private theorem totalChart_val (i : I) (c : ModelChart n k M) (e : ModelChart r .euclidean F)
    (p : E) :
    (totalChart D A R i c e p).val = R.linearEquiv ((c (π₀ p)).val, (e (fiberCoord D A i p)).val) := rfl

private def totalAtlas : Set (ModelChart (n + r) (productKind n k r .euclidean)
    E) :=
  {a | ∃ i c, c ∈ S.smoothStructure.val ∧ ∃ e ∈ T.smoothStructure.val,
    a = totalChart D A R i c e}

private theorem totalChart_transition
    (i j : I) (c b : ModelChart n k M) (e v : ModelChart r .euclidean F)
    (hc : c ∈ S.smoothStructure.val) (hb : b ∈ S.smoothStructure.val)
    (he : e ∈ T.smoothStructure.val) (hv : v ∈ T.smoothStructure.val)
    (p : E) (hp : p ∈ (totalChart D A R i c e).source)
    (hp' : p ∈ (totalChart D A R j b v).source) :
    ChartContDiffAt (⊤ : ℕ∞) (totalChart D A R i c e) (totalChart D A R j b v) id p := by
  obtain ⟨hi, hpc, hpe⟩ := (totalChart_source D A R i c e p).mp hp
  obtain ⟨hj, hpb, hpv⟩ := (totalChart_source D A R j b v p).mp hp'
  let W := j.val.baseSet ∩ i.val.baseSet
  let hW : IsOpen W := (j.val.isOpen_baseSet).inter (i.val.isOpen_baseSet)
  let SW := openManifold S W hW
  let Z := principalProduct SW T R
  let x : W := ⟨(π₀ p), hj, hi⟩
  let y : W × F := (x, fiberCoord D A i p)
  let f : W × F → M × F := fun q => (q.1.val, A.rep (j.val.transition i.val q.1) q.2)
  let Y := principalProduct S T R
  have hfst : IsSmoothMap Z.manifold SW Prod.fst :=
    (differential_product SW T R Z.manifold Z.atlas_eq).1
  have hsnd : IsSmoothMap Z.manifold T Prod.snd :=
    (differential_product SW T R Z.manifold Z.atlas_eq).2.1
  have hinc := (exists_openSubset_smoothManifold S W hW).choose_spec.2.2
  have h₁ : IsSmoothMap Z.manifold S (fun q : W × F => q.1.val) :=
    manifoldContDiff_comp _ _ _ _ SW.smoothStructure.property.1.1 _ _ hfst hinc
  have hg : IsSmoothMap Z.manifold L (fun q : W × F => j.val.transition i.val q.1) :=
    manifoldContDiff_comp _ _ _ _ SW.smoothStructure.property.1.1 _ _ hfst (smoothTransition D j i)
  let ZG := A.product
  have h₂ : IsSmoothMap Z.manifold T (fun q : W × F => A.rep (j.val.transition i.val q.1) q.2) :=
    manifoldContDiff_comp _ _ _ _ ZG.manifold.smoothStructure.property.1.1 _ _
      (smooth_pair ZG _ _ hg hsnd) A.smooth_apply
  have hf : IsSmoothMap Z.manifold Y.manifold f := smooth_pair Y _ _ h₁ h₂
  let cW := c.subtypeRestr (s := ⟨W, hW⟩) ⟨x⟩
  have hcW := openChart_mem hW x c hc
  have hu : productChart R cW e ∈ Z.manifold.smoothStructure.val := by
    rw [Z.atlas_eq]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas R _ _ _ SW.smoothStructure.property.1 T.smoothStructure.property.1)
      ⟨cW, hcW, e, he, rfl⟩
  have hv' : productChart R b v ∈ Y.manifold.smoothStructure.val := by
    rw [Y.atlas_eq]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas R _ _ _ S.smoothStructure.property.1 T.smoothStructure.property.1)
      ⟨b, hb, v, hv, rfl⟩
  have hy : y ∈ (productChart R cW e).source := by
    rw [productChart_source]
    exact ⟨by simpa only [cW, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hpc, hpe⟩
  have hy' : f y ∈ (productChart R b v).source := by
    rw [productChart_source]
    exact ⟨hpb, by
      change A.rep (j.val.transition i.val ⟨(π₀ p), hj, hi⟩) (fiberCoord D A i p) ∈ v.source
      rw [← fiberCoord_transition D A i j p hi hj]
      exact hpv⟩
  let g : E → W × F := fun p' => by
    classical
    exact (if h : (π₀ p') ∈ W then ⟨(π₀ p'), h⟩ else x, fiberCoord D A i p')
  have hg₁ : ContinuousAt (fun q => (g q).1) p := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply (hπ).continuousAt.congr
    filter_upwards [(hπ).continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨hj, hi⟩)]
      with q hq
    change (π₀ q) ∈ W at hq
    simp [g, hq]
  have hg₂ : ContinuousAt (fun q => (g q).2) p := by
    change ContinuousAt (fun q => (localTriv D A i q).2) p
    exact continuous_snd.continuousAt.comp
      ((localTriv D A i).continuousAt hi)
  have hgp : g p = y := by simp [g, show (π₀ p) ∈ W from ⟨hj, hi⟩, y, x]
  have h := LocalCoordinateExtension.precomp
    ((hf y).2 _ hu _ hv' hy hy') (hg₁.prodMk hg₂) hgp
  obtain ⟨O, hO, hzO, F, hF, heq⟩ := h
  refine ⟨O, hO, ?_, F, hF, ?_⟩
  · simpa only [Function.comp_apply, hgp, totalChart_val, productChart_val, cW,
      OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, y, x] using hzO
  · filter_upwards [heq,
      (hπ).continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨hj, hi⟩)]
      with q hq hqW
    change (π₀ q) ∈ W at hqW
    simpa only [Function.comp_apply, totalChart_val, productChart_val, id_eq,
      g, dite_eq_left hqW, cW, OpenPartialHomeomorph.subtypeRestr_coe,
      Set.domRestrict_apply, f, ← fiberCoord_transition D A i j q hqW.2 hqW.1] using hq

private theorem totalAtlas_compatible :
    IsContDiffAtlas (⊤ : ℕ∞) (totalAtlas D A R) := by
  constructor
  · intro p
    obtain ⟨i, hi⟩ := cover D (π₀ p)
    obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 (π₀ p)
    obtain ⟨e, he, hpe⟩ := T.smoothStructure.property.1.1 (fiberCoord D A i p)
    exact ⟨_, ⟨i, c, hc, e, he, rfl⟩, (totalChart_source D A R i c e p).mpr ⟨hi, hpc, hpe⟩⟩
  · rintro _ ⟨i, c, hc, e, he, rfl⟩ _ ⟨j, b, hb, v, hv, rfl⟩
    exact contDiffCompatible_of_germs (totalChart_transition D A R i j c b e v hc hb he hv)
      (totalChart_transition D A R j i b c v e hb hc hv he)

private def totalManifold :
    SmoothManifold (n + r) (productKind n k r .euclidean) E where
  topologicalManifold := ⟨hausdorff D A S.topologicalManifold.hausdorff T.topologicalManifold.hausdorff,
    secondCountable D A S.topologicalManifold.secondCountable T.topologicalManifold.secondCountable,
    _, (totalAtlas_compatible D A R).1⟩
  smoothStructure := ⟨_, maximalExtension_isMaximal (totalAtlas_compatible D A R)⟩


private theorem totalChart_mem
    (i : I) (c : ModelChart n k M) (e : ModelChart r .euclidean F)
    (hc : c ∈ S.smoothStructure.val) (he : e ∈ T.smoothStructure.val) :
    totalChart D A R i c e ∈ (totalManifold D A R).smoothStructure.val :=
  subset_maximalExtension (totalAtlas_compatible D A R) ⟨i, c, hc, e, he, rfl⟩

private theorem projection_smooth :
    IsSmoothMap (totalManifold D A R) S π₀ := by
  intro p
  obtain ⟨i, hi⟩ := cover D (π₀ p)
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 (π₀ p)
  obtain ⟨e, he, hpe⟩ := T.smoothStructure.property.1.1 (fiberCoord D A i p)
  apply (manifoldContDiffAt_iff_oneChart _ _ _
    (totalManifold D A R).smoothStructure.property.1 S.smoothStructure.property.1 _ p).mpr
  refine ⟨(hπ).continuousAt,
    _, totalChart_mem D A R i c e hc he, c, hc,
    (totalChart_source D A R i c e p).mpr ⟨hi, hpc, hpe⟩, hpc,
    univ, isOpen_univ, mem_univ _, fun z => (R.linearEquiv.symm z).1,
    R.linearEquiv.symm.contDiff.fst.contDiffOn, ?_⟩
  exact Eventually.of_forall (fun q => by
    change (R.linearEquiv.symm (totalChart D A R i c e q).val).1 = (c (π₀ q)).val
    rw [totalChart_val, R.linearEquiv.symm_apply_apply])

private theorem chart_smooth (i : I) :
    let hol := i.val.isOpen_baseSet
    let hop := hol.preimage hπ
    let X := openManifold (totalManifold D A R) (π₀ ⁻¹' i.val.baseSet) hop
    let Z := principalProduct (openManifold S (i.val.baseSet) hol) T R
    IsSmoothMap X Z.manifold (tr i.val) ∧
      IsSmoothMap Z.manifold X (tr i.val).symm := by
  dsimp only
  let hol := i.val.isOpen_baseSet
  let hop := hol.preimage hπ
  let X := openManifold (totalManifold D A R) (π₀ ⁻¹' i.val.baseSet) hop
  let B := openManifold S (i.val.baseSet) hol
  let Z := principalProduct B T R
  let f := (tr i.val)
  have hproj (p : π₀ ⁻¹' i.val.baseSet) : (f p).1.val = (π₀ p.val) := over D A i p
  have hcoord (p : π₀ ⁻¹' i.val.baseSet) : (f p).2 = fiberCoord D A i p.val := (coord D A i p.val p.property).symm
  have pick (p : π₀ ⁻¹' i.val.baseSet) :
      ∃ c ∈ S.smoothStructure.val, ∃ e ∈ T.smoothStructure.val,
        (π₀ p.val) ∈ c.source ∧ fiberCoord D A i p.val ∈ e.source := by
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 (π₀ p.val)
    obtain ⟨e, he, hq⟩ := T.smoothStructure.property.1.1 (fiberCoord D A i p.val)
    exact ⟨c, hc, e, he, hp, hq⟩
  have chartPairs (p : π₀ ⁻¹' i.val.baseSet) :
      ∃ cp ∈ X.smoothStructure.val, ∃ cz ∈ Z.manifold.smoothStructure.val,
        p ∈ cp.source ∧ f p ∈ cz.source ∧
        ∀ q : π₀ ⁻¹' i.val.baseSet, (cp q).val = (cz (f q)).val := by
    obtain ⟨c, hc, e, he, hpc, hpe⟩ := pick p
    let cp := (totalChart D A R i c e).subtypeRestr
      (s := ⟨π₀ ⁻¹' i.val.baseSet, hop⟩) ⟨p⟩
    let cb := c.subtypeRestr (s := ⟨i.val.baseSet, hol⟩) ⟨(f p).1⟩
    let cz := productChart R cb e
    have hcz : cz ∈ Z.manifold.smoothStructure.val := by
      rw [Z.atlas_eq]
      exact subset_maximalExtension (productAtlas_isContDiffAtlas _ _ _ _
        B.smoothStructure.property.1 T.smoothStructure.property.1)
        ⟨cb, openChart_mem hol (f p).1 c hc, e, he, rfl⟩
    refine ⟨cp, openChart_mem hop p _ (totalChart_mem D A R i c e hc he),
      cz, hcz, ?_, ?_, ?_⟩
    · simp only [cp, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
      exact (totalChart_source D A R i c e p.val).mpr ⟨p.property, hpc, hpe⟩
    · simp only [cz, productChart_source, cb, OpenPartialHomeomorph.subtypeRestr_source]
      exact ⟨show (f p).1.val ∈ c.source by rwa [hproj], show (f p).2 ∈ e.source by rwa [hcoord]⟩
    · intro q
      change (totalChart D A R i c e q.val).val =
        R.linearEquiv ((c (f q).1.val).val, (e (f q).2).val)
      rw [totalChart_val, hproj, hcoord]
  constructor
  · intro p
    obtain ⟨cp, hcp, cz, hcz, hp, hz, hEq⟩ := chartPairs p
    exact (manifoldContDiffAt_iff_oneChart _ _ _ X.smoothStructure.property.1
      Z.manifold.smoothStructure.property.1 f p).mpr
      ⟨f.continuous.continuousAt, cp, hcp, cz, hcz, hp, hz,
        (LocalCoordinateExtension.self _ (fun q => (cp q).val) p).congr
          (Eventually.of_forall hEq)⟩
  · intro z
    obtain ⟨cp, hcp, cz, hcz, hp, hz, hEq⟩ := chartPairs (f.symm z)
    exact (manifoldContDiffAt_iff_oneChart _ _ _ Z.manifold.smoothStructure.property.1
      X.smoothStructure.property.1 f.symm z).mpr
      ⟨f.symm.continuous.continuousAt, cz, hcz, cp, hcp, by
          have eq : f (f.symm z) = z := f.apply_symm_apply z
          exact eq ▸ hz,
        hp, (LocalCoordinateExtension.self _ (fun q => (cz q).val) z).congr
          (Eventually.of_forall (fun q => by
            have eq : f (f.symm q) = q := f.apply_symm_apply q
            exact congrArg (fun r => (cz r).val) eq.symm |>.trans (hEq (f.symm q)).symm))⟩


end Atlas

theorem associated : Expected.associated.{u} := by
  intro M P G F _ _ _ _ _ n d r S L H T D A
  let R : ProductCoordinates n .euclidean r .euclidean (productKind n .euclidean r .euclidean) :=
    (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  refine ⟨⟨totalManifold D A R, projection_smooth D A R, ?_⟩⟩
  intro i hi
  exact ⟨principalProduct (openManifold S _ i.isOpen_baseSet) T R, chart_smooth D A R ⟨i,hi⟩⟩

/- The parameter differentiation argument adapts SmoothManifolds.LieBrackets.leftDifferential_smooth
   to conjugation and a variable input tangent vector. -/
section Adjoint
open
  SmoothManifolds.DifferentialData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleData
variable {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    {S : SmoothManifold n .euclidean G} (A : LieGroupStructure S)

private theorem adSigma (g : G) (v : LieFiber S) (f : G → G)
    (hf : f = fun x => g * x * g⁻¹) (K : LieFiber S →ₗ[ℝ] TangentSpace S (f 1))
    (hK : IsDifferential S S f 1 K) :
    (⟨1, Ad S A g v⟩ : TotalSpace S) = ⟨f 1, K v⟩ := by
  subst f
  have htransport {x y : G} (h : x = y)
      (L : LieFiber S →ₗ[ℝ] TangentSpace S x) :
      (⟨y, (Eq.rec (motive := fun z _ => LieFiber S →ₗ[ℝ] TangentSpace S z) L h) v⟩ :
        TotalSpace S) = ⟨x, L v⟩ := by cases h; rfl
  rw [((differential_exists S S _ (conjugation_smooth S A g) 1).unique hK
    (Classical.choose_spec (differential_exists S S _ (conjugation_smooth S A g) 1).exists))]
  exact htransport (by simp : g * (1 : G) * g⁻¹ = 1) _

private theorem adOne (v : LieFiber S) : Ad S A 1 v = v := by
  have h := adSigma A 1 v id (by funext; simp) LinearMap.id (differential_id S 1)
  exact eq_of_heq (Sigma.mk.inj h).2

private theorem adMul (g p : G) (v : LieFiber S) :
    Ad S A (g*p) v = Ad S A g (Ad S A p v) := by
  let c (a x : G) := a * x * a⁻¹
  let K (a q : G) := Classical.choose (differential_exists S S (c a) (conjugation_smooth S A a) q)
  have hK (a q : G) : IsDifferential S S (c a) q (K a q) :=
    (Classical.choose_spec (differential_exists S S (c a) (conjugation_smooth S A a) q)).1
  have hc := differential_comp S S S (c p) (c g) (conjugation_smooth S A p)
    (conjugation_smooth S A g) 1 _ _ (hK p 1) (hK g (c p 1))
  have h := congrArg (totalMap S S (c g) (K g)) (adSigma A p v _ rfl _ (hK p 1))
  have h' := adSigma A (g*p) v (c g ∘ c p) (by funext; simp [c,mul_assoc]) _ hc
  have h'' := adSigma A g (Ad S A p v) _ rfl _ (hK g 1)
  exact eq_of_heq (Sigma.mk.inj (h'.trans (h.symm.trans h''.symm))).2

private theorem conjugation (A : LieGroupStructure S) :
    IsSmoothMap A.productManifold S (fun z => z.1 * z.2 * z.1⁻¹) := by
  let Z : PrincipalProduct (c := .euclidean) S S :=
    ⟨A.productCoordinates, A.productManifold, A.productAtlas⟩
  have hfst := (differential_product S S A.productCoordinates A.productManifold A.productAtlas).1
  have hi := manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hfst A.inversion_smooth
  exact manifoldContDiff_comp _ _ _ _ A.productManifold.smoothStructure.property.1.1 _ _
    (smooth_pair Z _ _ A.multiplication_smooth hi) A.multiplication_smooth

/-- Differentiate the local smooth representative of conjugation in the
second slot at 1. Compare with the intrinsic differential in a fixed chart. -/
private theorem adSmooth (B : TangentBundleStructure S)
    (d : ModelChart n .euclidean G) (hd : d ∈ S.smoothStructure.val) (hd1 : 1 ∈ d.source)
    (T : SmoothManifold n .euclidean (Euclidean n)) (hT : StandardModel T)
    (Z : SmoothManifold (n+n) .euclidean (G × Euclidean n))
    (hZ : Z.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas A.productCoordinates S.smoothStructure.val T.smoothStructure.val)) :
    let b := B.fiberCoordinates.equiv d hd 1 hd1
    IsSmoothMap Z T (fun z => b (Ad S A z.1 (b.symm z.2))) := by
  intro b
  let act (z : G × Euclidean n) := b (Ad S A z.1 (b.symm z.2))
  intro z0
  let g0 := z0.1
  obtain ⟨e, he, heg⟩ := S.smoothStructure.property.1.1 g0
  have hprod : productChart A.productCoordinates e d ∈ A.productManifold.smoothStructure.val := by
    rw [A.productAtlas]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas A.productCoordinates _ _ _
      S.smoothStructure.property.1 S.smoothStructure.property.1) ⟨e, he, d, hd, rfl⟩
  have hpg : (g0, (1 : G)) ∈ (productChart A.productCoordinates e d).source := by
    simpa only [productChart_source, Set.mem_prod] using And.intro heg hd1
  have hegg : g0 * (1 : G) * g0⁻¹ ∈ d.source := by simpa using hd1
  obtain ⟨U, hU, hpU, F, hF, hrep⟩ :=
    (conjugation A (g0, 1)).2 _ hprod d hd hpg hegg
  change A.productCoordinates.linearEquiv ((e g0).val, (d 1).val) ∈ U at hpU
  let C := A.productCoordinates.linearEquiv
  let I : Euclidean n →L[ℝ] Euclidean (n+n) := C.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean n))
  let embed : Euclidean n → Euclidean (n+n) := fun z => C (z, (d 1).val)
  have hembed : ContDiff ℝ (⊤ : ℕ∞) embed :=
    C.contDiff.comp (contDiff_id.prodMk contDiff_const)
  let W := embed ⁻¹' U
  have hW : IsOpen W := hU.preimage hembed.continuous
  have hgW : (e g0).val ∈ W := hpU

  let c := productChart A.productCoordinates e (fiberChart n)
  have hc : c ∈ Z.smoothStructure.val := by
    rw [hZ]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas _ _ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1) ⟨e, he, _, hT, rfl⟩
  have hz : z0 ∈ c.source := by
    unfold c; rw [productChart_source]
    exact ⟨heg, mem_univ _⟩
  have hlocal : LocalCoordinateExtension (⊤ : ℕ∞) (fun z => (c z).val) act z0 := by
    let O := (fun y => (C.symm y).1) ⁻¹' W
    have hO : IsOpen O := hW.preimage C.symm.continuous.fst
    have hval (z : G × Euclidean n) : C.symm (c z).val = ((e z.1).val,z.2) :=
      C.symm_apply_apply _
    let H (y : Euclidean (n+n)) :=
      fderiv ℝ F (embed (C.symm y).1) (I (C.symm y).2)
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) H O := by
      exact ((hF.fderiv_of_isOpen hU (by simp)).comp
        (hembed.comp C.symm.contDiff.fst).contDiffOn (fun _ hy => hy)).clm_apply
        (I.contDiff.comp C.symm.contDiff.snd).contDiffOn
    refine ⟨O,hO,?_,H,hH,?_⟩
    · change (C.symm (c z0).val).1 ∈ W
      rw [hval]
      exact hgW
    suffices h : ∀ᶠ g in 𝓝 g0, ∀ v : LieFiber S,
        fderiv ℝ F (embed (e g).val) (I (b v)) = b (Ad S A g v) by
      filter_upwards [(continuous_fst.continuousAt (x := z0)).preimage_mem_nhds h] with z hzz
      have hh := hzz (b.symm z.2)
      simpa only [H, hval, LinearEquiv.apply_symm_apply, act] using hh
    have hdg : ContinuousAt (fun g : G => (g, (1 : G))) g0 :=
      continuousAt_id.prodMk continuousAt_const
    have hcoord : ContinuousAt (fun g => (e g).val) g0 :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt heg)
    filter_upwards [e.open_source.mem_nhds heg,
      hcoord.preimage_mem_nhds (hW.mem_nhds hgW),
      hdg.preimage_mem_nhds (eventually_eventually_nhds.mpr hrep)] with g hg hgU hgrep
    intro v
    let E := B.fiberCoordinates.equiv
    let L := Classical.choose (differential_exists S S (fun q => g * q * g⁻¹)
      (conjugation_smooth S A g) 1)
    have hL := (Classical.choose_spec (differential_exists S S (fun q => g * q * g⁻¹)
      (conjugation_smooth S A g) 1)).1
    have hg1 : g * (1 : G) * g⁻¹ ∈ d.source := by simpa using hd1
    let embedg : Euclidean n → Euclidean (n+n) := fun z => C ((e g).val, z)
    have hegsm : ContDiff ℝ (⊤ : ℕ∞) embedg :=
      C.contDiff.comp (contDiff_const.prodMk contDiff_id)
    let V := embedg ⁻¹' U
    have hV : IsOpen V := hU.preimage hegsm.continuous
    have h1V : (d 1).val ∈ V := hgU
    have hfg : ContDiffOn ℝ (⊤ : ℕ∞) (F ∘ embedg) V :=
      hF.comp hegsm.contDiffOn (fun _ hz => hz)
    have hrg : (fun q => (F ∘ embedg) (d q).val) =ᶠ[𝓝 (1 : G)]
        (fun q => (d (g * q * g⁻¹)).val) := by
      have hc : ContinuousAt (fun q : G => (g, q)) 1 :=
        continuousAt_const.prodMk continuousAt_id
      have hgrep' : (fun z : G × G => F (productChart A.productCoordinates e d z).val)
          =ᶠ[𝓝 (g, 1)] (fun z => (d (z.1 * z.2 * z.1⁻¹)).val) := hgrep
      filter_upwards [hgrep'.comp_tendsto hc] with q hq
      exact hq
    have hj := differential_jacobian S S (fun q => g * q * g⁻¹) (conjugation_smooth S A g) 1
      L hL d d hd hd hd1 hg1 (E d hd 1 hd1) (E d hd (g*1*g⁻¹) hg1)
      (B.fiberCoordinates.isCoordinates d hd 1 hd1)
      (B.fiberCoordinates.isCoordinates d hd (g*1*g⁻¹) hg1)
      V (F ∘ embedg) hV h1V hfg hrg v
    have hFg : DifferentiableAt ℝ F (embedg (d 1).val) :=
      (hF.contDiffAt (hU.mem_nhds h1V)).differentiableAt (by simp)
    have hegder : HasFDerivAt embedg I (d 1).val := by
      convert C.hasFDerivAt.comp (d 1).val
        (hasFDerivAt_const (e g).val (d 1).val |>.prodMk (hasFDerivAt_id (d 1).val)) using 1
      all_goals rfl
    have hder := (hFg.hasFDerivAt.comp (d 1).val hegder).fderiv
    rw [hder] at hj
    have hs := congrArg (TangentBundle.chartFiber B d hd) (adSigma A g v _ rfl L hL)
    rw [TangentBundle.chartFiber_eq S B d hd _ hd1,
      TangentBundle.chartFiber_eq S B d hd _ hg1] at hs
    exact (hj.trans (by rfl)).symm.trans hs.symm

  have hcont := (TangentBundle.euclidean_smoothAt_of_chart Z act z0 c hc hz hlocal).1
  exact (manifoldContDiffAt_iff_oneChart _ _ _ Z.smoothStructure.property.1
    T.smoothStructure.property.1 act z0).mpr ⟨hcont,c,hc,_,hT,hz,mem_univ _,hlocal⟩

private def adLinear (A : LieGroupStructure S) : G →* (LieFiber S ≃ₗ[ℝ] LieFiber S) where
  toFun g :=
    { Ad S A g with
      invFun := Ad S A g⁻¹
      left_inv := fun v => by change Ad S A g⁻¹ (Ad S A g v) = v; rw [← adMul, inv_mul_cancel, adOne]
      right_inv := fun v => by change Ad S A g (Ad S A g⁻¹ v) = v; rw [← adMul, mul_inv_cancel, adOne] }
  map_one' := LinearEquiv.ext (adOne A)
  map_mul' g h := LinearEquiv.ext (adMul A g h)

end Adjoint

theorem adjoint : Expected.adjoint.{u} := by
  intro M P G _ _ _ _ n d S L H D
  obtain ⟨B⟩ := TangentBundle.exists_bundle L
  obtain ⟨c,hc,h1⟩ := L.smoothStructure.property.1.1 (1 : G)
  let b := B.fiberCoordinates.equiv c hc 1 h1
  let : NormedAddCommGroup (LieFiber L) := NormedAddCommGroup.induced _ _ b b.injective
  let : NormedSpace ℝ (LieFiber L) := NormedSpace.induced ℝ _ _ b
  let e : LieFiber L ≃L[ℝ] Euclidean d :=
    (show LieFiber L ≃ₗᵢ[ℝ] Euclidean d from ⟨b, fun _ => rfl⟩).toContinuousLinearEquiv
  obtain ⟨T,hT⟩ := Geo0702.AssociatedBundle.standardModel d
  obtain ⟨Z,_,hZ⟩ := exists_product_smoothManifold L T H.productCoordinates
  have hs := adSmooth H B c hc h1 T hT Z hZ
  have hcont : Continuous (fun z : G × Euclidean d => e (Ad L H z.1 (e.symm z.2))) :=
    continuous_iff_continuousAt.mpr fun z => (hs z).1
  let R : Representation ℝ G (LieFiber L) :=
    { linear := adLinear H
      continuous_apply := by
        have h := e.symm.continuous.comp (hcont.comp
          (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
        simp only [Function.comp_def, e.symm_apply_apply] at h
        exact h }
  have ha : SmoothAction L T e R := ⟨H.productCoordinates,Z,hZ,hs⟩
  exact ⟨LieFiber L, inferInstance, inferInstance, LinearEquiv.refl ℝ _, e, R,
    fun _ _ => rfl, ⟨T,hT,ha⟩, Geo0702.AssociatedBundle.smoothReal D R e T hT ha⟩

end JointTopology.Bundles.SmoothOps
