import Mathlib.Analysis.SpecificLimits.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Refine
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks

/-! ## Local homology and atlas assembly -/

noncomputable section
open Classical CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open scoped unitInterval
namespace IndexGeometry.TOP08.Links
open Structures

variable {V : Type} {K : Complex V} {v : V} (hv : {v} ∈ K.faces)

@[simp] lemma vertex_self : (vertex K v hv).val v = 1 := by simp [vertex]

def cut : P202Specs.Excision.Data where
  pair := ⟨TopCat.of ↥(realization K), {vertex K v hv}ᶜ⟩
  removed := {x : ↥(realization K) | x.val v ≤ 0}
  subset := by
    intro x hx e
    change x = vertex K v hv at e
    change x.val v ≤ 0 at hx
    norm_num [e] at hx
  closure_subset := by
    have hc : IsClosed {x : ↥(realization K) | x.val v ≤ 0} :=
      isClosed_le ((continuous_apply v).comp continuous_subtype_val) continuous_const
    rw [hc.closure_eq, isClosed_singleton.isOpen_compl.interior_eq]
    intro x hx e
    change x = vertex K v hv at e
    change x.val v ≤ 0 at hx
    norm_num [e] at hx

abbrev Star (K : Complex V) (v : V) := {x : ↥(realization K) // ¬ x.val v ≤ 0}
abbrev Punct := {x : Star K v // x.val ≠ vertex K v hv}

def mix (t : I) (x y : V → ℝ) (i : V) := (1 - t.val) * x i + t.val * y i

lemma mix_mem {s : Finset V} {x y : V → ℝ} (t : I)
    (hx : x ∈ faceSet s) (hy : y ∈ faceSet s) : mix t x y ∈ faceSet s := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hx.1 i))
    (mul_nonneg t.property.1 (hy.1 i)), fun i hi => ?_, ?_⟩
  · simp [mix, hx.2.1 i hi, hy.2.1 i hi]
  · simp [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2]

lemma incident (x : Star K v) :
    ∃ s ∈ K.faces, v ∈ s ∧ x.val.val ∈ faceSet s := by
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.mp x.val.property
  exact ⟨s, hs, Classical.byContradiction fun a => x.property (h.2.1 v a).le, h⟩

lemma apex {s : Finset V} (h : v ∈ s) : (vertex K v hv).val ∈ faceSet s := by
  refine ⟨fun i => by simp [vertex]; split <;> norm_num, fun i hi => ?_, ?_⟩
  · simp [vertex, show i ≠ v by rintro rfl; contradiction]
  · simp [vertex, h]

def shrink (z : I × Star K v) : Star K v :=
  ⟨⟨mix z.1 z.2.val.val (vertex K v hv).val, by
    obtain ⟨s, hs, h, hx⟩ := incident z.2
    exact Set.mem_iUnion₂.mpr ⟨s, hs, mix_mem _ hx (apex hv h)⟩⟩, by
    apply not_le.mpr
    simp only [mix, vertex_self, mul_one]
    have a := lt_of_not_ge z.2.property
    have b := z.1.property
    rcases b.1.eq_or_lt with e|e
    · simpa [← e] using a
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr b.2) a.le) e⟩

include hv in
theorem starContractible : ContractibleSpace (Star K v) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨vertex K v hv, by simp⟩, ⟨{
    toFun := shrink hv
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · unfold shrink mix
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have ht : Continuous (fun z : I × Star K v => z.1.val) := continuous_fst.subtype_val
    have hx : Continuous (fun z : I × Star K v => z.2.val.val i) :=
      (continuous_apply i).comp continuous_snd.subtype_val.subtype_val
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  · intro x
    ext i
    simp [shrink, mix]
  · intro x
    ext i
    simp [shrink, mix]

abbrev Radius := Set.Ioo (0 : ℝ) 1
abbrev Base := ↥(realization (link K v hv))

lemma height_lt (x : Punct hv) : x.val.val.val v < 1 := by
  obtain ⟨s, hs, h, hx⟩ := incident x.val
  have he := Finset.add_sum_erase s x.val.val.val h
  rw [hx.2.2] at he
  by_contra! a
  have hn : ∀ i ∈ s.erase v, 0 ≤ x.val.val.val i := fun i _ => hx.1 i
  have hz : ∑ i ∈ s.erase v, x.val.val.val i = 0 := by
    linarith [Finset.sum_nonneg hn]
  apply x.property
  ext i
  by_cases e : i = v
  · rw [e, vertex_self]; linarith
  simp only [vertex, ite_eq_right e]
  by_cases hi : i ∈ s
  · exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_erase.mpr ⟨e, hi⟩)
  exact hx.2.1 i hi

def project (x : Punct hv) : Base hv :=
  ⟨fun i => if i = v then 0 else x.val.val.val i / (1 - x.val.val.val v), by
    obtain ⟨s, hs, h, hx⟩ := incident x.val
    have hp := sub_pos.mpr (height_lt hv x)
    refine Set.mem_iUnion₂.mpr ⟨s.erase v, ⟨K.down hs (Finset.erase_subset _ _),
      Finset.notMem_erase _ _, by rwa [Finset.insert_erase h]⟩, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact le_rfl
      exact div_nonneg (hx.1 i) hp.le
    · intro i hi
      dsimp only
      split
      · rfl
      next e => rw [hx.2.1 i (fun a => hi (Finset.mem_erase.mpr ⟨e,a⟩)), zero_div]
    · rw [Finset.sum_congr (s₁ := s.erase v) (s₂ := s.erase v) rfl
        (g := fun i => x.val.val.val i / (1 - x.val.val.val v))
        (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1), ← Finset.sum_div,
        Finset.sum_erase_eq_sub h, hx.2.2, div_self hp.ne']⟩

lemma base_zero (y : Base hv) : y.val v = 0 := by
  obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.mp y.property
  exact hy.2.1 v hs.2.1

def cone (z : Base hv × ↥Radius) : Punct hv :=
  let t : I := ⟨z.2.val, z.2.property.1.le, z.2.property.2.le⟩
  let w := mix t z.1.val (vertex K v hv).val
  have hw : w v = z.2.val := by simp [w, mix, base_zero, t]
  ⟨⟨⟨w, by
    obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.mp z.1.property
    refine Set.mem_iUnion₂.mpr ⟨insert v s, hs.2.2, mix_mem t ?_ (apex hv (by simp))⟩
    exact ⟨hy.1, fun i hi => hy.2.1 i (fun a => hi (Finset.mem_insert_of_mem a)),
      by rw [Finset.sum_insert hs.2.1, base_zero, hy.2.2, zero_add]⟩⟩,
      not_le.mpr (hw.symm ▸ z.2.property.1)⟩, by
    intro e
    have eq : w v = (vertex K v hv).val v := congrArg (fun a : ↥(realization K) => a.val v) e
    rw [hw, vertex_self] at eq
    exact z.2.property.2.ne eq⟩

def punctHomeo : Punct hv ≃ₜ Base hv × ↥Radius where
  toFun x := (project hv x, ⟨x.val.val.val v, lt_of_not_ge x.val.property, height_lt hv x⟩)
  invFun := cone hv
  left_inv x := by
    ext i
    by_cases h : i = v
    · simp [h, cone, mix, base_zero]
    simp [cone, mix, project, vertex, h, mul_div_cancel₀ _ (sub_pos.mpr (height_lt hv x)).ne']
  right_inv z := by
    have hw : (cone hv z).val.val.val v = z.2.val := by simp [cone, mix, base_zero]
    apply Prod.ext
    · ext i
      change (project hv (cone hv z)).val i = z.1.val i
      simp only [project, hw]
      by_cases h : i = v
      · simp [h, base_zero]
      simp [cone, mix, vertex, h, mul_div_cancel_left₀ _ (sub_pos.mpr z.2.property.2).ne']
    · exact Subtype.ext hw
  continuous_toFun := by
    have hc (i : V) : Continuous (fun x : Punct hv => x.val.val.val i) :=
      (continuous_apply i).comp continuous_subtype_val.subtype_val.subtype_val
    refine Continuous.prodMk ?_ ((hc v).subtype_mk _)
    unfold project
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases h : i = v
    · simp [h]; exact continuous_const
    simp only [h, ↓reduceIte]
    exact (hc i).div (continuous_const.sub (hc v)) fun x => (sub_pos.mpr (height_lt hv x)).ne'
  continuous_invFun := by
    unfold cone
    dsimp only
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_snd.subtype_val).mul
      ((continuous_apply i).comp continuous_fst.subtype_val)).add
      (continuous_snd.subtype_val.mul continuous_const)

theorem localHomology : Specs.IndexGeometry.TOP08.Links.localHomology := by
  intro V K _ v hv i
  let D := cut hv
  have := JointTopology.Singular.ordinaryExcision ℤ D
  have : Nonempty D.excised.space := ⟨(⟨vertex K v hv, by simp⟩ : Star K v)⟩
  have : ContractibleSpace D.excised.space := starContractible hv
  have : ContractibleSpace ↥Radius :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (Set.nonempty_Ioo.mpr zero_lt_one)
  let e := (punctHomeo hv).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl (Base hv)).prodCongr
      (ContractibleSpace.hequiv_unit ↥Radius).some).trans
      (Homeomorph.prodUnique (Base hv) Unit).toHomotopyEquiv)
  exact ⟨(asIso (homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) D.inclusion) i)).symm ≪≫
    P202.SpheresDisks.contractiblePairIso ℤ ℤ D.excised i ≪≫
    P202.SpheresDisks.reducedHomologyIsoOfHomotopyEquiv ℤ ℤ
      (X := D.excised.sub) (Y := TopCat.of (Base hv)) e (i-1)⟩

open SmoothManifolds.ModelData

theorem compactFace (s : Finset V) : IsCompact (faceSet s) := by
  have hc : IsClosed (faceSet s) := by
    unfold faceSet
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
  refine (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => 1)).of_isClosed_subset hc ?_
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  change x i ≤ 1
  by_cases h : i ∈ s
  · exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) h).trans_eq hx.2.2
  rw [hx.2.1 i h]
  exact zero_le_one

theorem compactRealization (h : K.faces.Finite) : CompactSpace ↥(realization K) :=
  isCompact_iff_compactSpace.mp (h.isCompact_biUnion fun s _ => compactFace s)

theorem countableBase (h : K.faces.Finite) : SecondCountableTopology ↥(realization K) := by
  let S := {v : V | {v} ∈ K.faces}
  have hs : S.Finite := h.preimage (f := fun v : V => ({v} : Finset V)) (by
    intro a _ b _ e
    simpa using e)
  let := hs.fintype
  have := compactRealization h
  let f : ↥(realization K) → (↥S → ℝ) := fun x i => x.val i.val
  have c : Continuous f := continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val
  have zero (x : ↥(realization K)) (i : V) (hi : i ∉ S) : x.val i = 0 := by
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp x.property
    exact hx.2.1 i fun e => hi (K.down hs (Finset.singleton_subset_iff.mpr e))
  have inj : Function.Injective f := by
    intro x y e
    ext i
    by_cases a : i ∈ S
    · exact congrFun e ⟨i,a⟩
    rw [zero x i a, zero y i a]
  exact (c.isClosedEmbedding inj).isEmbedding.secondCountableTopology

theorem starsCover (x : ↥(realization K)) :
    ∃ v : V, {v} ∈ K.faces ∧ 0 < x.val v := by
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp x.property
  by_contra! h
  have he : ∑ i ∈ s, x.val i ≤ 0 := Finset.sum_nonpos fun i hi =>
    h i (K.down hs (Finset.singleton_subset_iff.mpr hi))
  rw [hx.2.2] at he
  exact one_pos.not_ge he

theorem assemble (h : K.faces.Finite) {n : ℕ}
    (c : {v : V // {v} ∈ K.faces} → ModelChart n .euclidean ↥(realization K))
    (dom : ∀ v, (c v).source = {x | 0 < x.val v.val})
    (pl : ∀ v, PLOn (c v).source Subtype.val (fun x => (c v x).val) ∧
      PLOn (c v).source (fun x => (c v x).val) Subtype.val)
    (changes : ∀ v w, PLOn ((c v).source ∩ (c w).source)
      (fun x => (c v x).val) (fun x => (c w x).val)) :
    CompactSpace ↥(realization K) ∧
    ∃ M : TopologicalManifold n .euclidean ↥(realization K),
      PLAtlas M.atlas ∧ PLTriangulation (patches M.atlas) K (Homeomorph.refl _) := by
  have cover : TopologicalAtlas (Set.range c) := by
    intro x
    obtain ⟨v, hv, hx⟩ := starsCover x
    exact ⟨c ⟨v,hv⟩, Set.mem_range_self _, by rw [dom]; exact hx⟩
  refine ⟨compactRealization h, ⟨inferInstance, countableBase h, Set.range c, cover⟩,
    ⟨cover, ?_⟩, ?_⟩
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact changes v w
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact pl v


lemma plOn_subsingleton {X E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] {D : Set X} (h : D.Subsingleton) (a : X → E)
    (b : X → F) : PLOn D a b := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · refine ⟨∅, by simp, by simp, locallyFinite_of_finite _, by simp, by simp⟩
  have e := h.eq_singleton_of_mem hx
  subst D
  refine ⟨{{a x}}, ?_, ?_, locallyFinite_of_finite _, ?_, ?_⟩
  · rintro _ rfl
    exact affineIndependent_of_subsingleton _ _
  · simp
  · rintro _ rfl _ rfl
    simp
  · rintro _ rfl
    refine ⟨AffineMap.const ℝ E (b x), ?_⟩
    rintro _ rfl _
    rfl

lemma sphereEmpty : IsEmpty ↥(realization (sphereBoundary 0)) := by
  constructor
  intro x
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp x.property
  have e : s = ∅ := by
    by_contra he
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    apply hs
    exact Finset.eq_univ_of_forall fun j => (show i = j from Fin.ext (by omega)) ▸ hi
  have := hx.2.2
  simp [e] at this

lemma plSphereZero : Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary 0)) ↔
    IsEmpty (Base hv) := by
  have := sphereEmpty
  constructor
  · rintro ⟨e⟩
    exact ⟨fun x => isEmptyElim (e.val x)⟩
  · intro he
    exact ⟨Homeomorph.empty, plOn_subsingleton Set.subsingleton_of_subsingleton _ _,
      plOn_subsingleton Set.subsingleton_of_subsingleton _ _⟩

lemma isolated_iff : IsOpen ({vertex K v hv} : Set ↥(realization K)) ↔ IsEmpty (Base hv) := by
  constructor
  · intro ho
    constructor
    intro y
    let f : I → ↥(realization K) := fun t =>
      ⟨mix t y.val (vertex K v hv).val, by
        obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.mp y.property
        refine Set.mem_iUnion₂.mpr ⟨insert v s, hs.2.2, mix_mem t ?_ (apex hv (by simp))⟩
        exact ⟨hy.1, fun i hi => hy.2.1 i (fun a => hi (Finset.mem_insert_of_mem a)),
          by rw [Finset.sum_insert hs.2.1, base_zero, hy.2.2, zero_add]⟩⟩
    have hc : Continuous f := by
      unfold f mix
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hcl : IsClopen (f ⁻¹' {vertex K v hv}) :=
      ⟨isClosed_singleton.preimage hc, ho.preimage hc⟩
    have h1 : (1 : I) ∈ f ⁻¹' {vertex K v hv} := by
      change f 1 = _
      ext i
      simp [f, mix]
    have h0 : (0 : I) ∈ f ⁻¹' {vertex K v hv} := by
      rw [hcl.eq_univ ⟨1,h1⟩]
      trivial
    change f 0 = vertex K v hv at h0
    have he := congrArg (fun x : ↥(realization K) => x.val v) h0
    simp [f, mix, base_zero] at he
  · intro he
    have e : {x : ↥(realization K) | 0 < x.val v} = {vertex K v hv} := by
      ext x
      constructor
      · intro a
        by_contra hn
        exact isEmptyElim (project hv ⟨⟨x,not_le.mpr a⟩,hn⟩)
      · rintro rfl
        simp
    rw [← e]
    exact isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

theorem linkSphere_zero (c : ModelChart 0 .euclidean ↥(realization K))
    (hc : vertex K v hv ∈ c.source) :
    Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary 0)) := by
  apply (plSphereZero hv).mpr
  apply (isolated_iff hv).mp
  have e : c.source = {vertex K v hv} := Set.Subsingleton.eq_singleton_of_mem
    (fun _ hx _ hy => c.injOn hx hy (Subsingleton.elim _ _)) hc
  exact e ▸ c.open_source


open scoped Topology in
/-- A locally finite PL parametrization has a finite family of affine pieces
through any specified point which covers a relative neighbourhood there. -/
theorem incidentPieces {X E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] {D : Set X} {a : X → E} {b : X → F}
    (h : PLOn D a b) {p : X} (hp : p ∈ D) :
    ∃ U : Set (Finset E), U.Finite ∧
      (∀ s ∈ U, a p ∈ convexHull ℝ (s : Set E) ∧ convexHull ℝ (s : Set E) ⊆ a '' D ∧
        ∃ L : E →ᵃ[ℝ] F, ∀ x ∈ D, a x ∈ convexHull ℝ (s : Set E) → L (a x) = b x) ∧
      (⋃ s ∈ U, convexHull ℝ (s : Set E)) ∈ 𝓝[a '' D] (a p) := by
  obtain ⟨T, _, he, hl, _, ha⟩ := h
  let z : ↥(a '' D) := ⟨a p, p, hp, rfl⟩
  let f := fun s : ↥T => {y : ↥(a '' D) | y.val ∈ convexHull ℝ (s.val : Set E)}
  have hf : LocallyFinite f := hl
  refine ⟨Subtype.val '' {s | z ∈ f s}, (hf.point_finite z).image _, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨hs, ?_, ha s.val s.property⟩
    intro x hx
    rw [← he]
    exact Set.mem_iUnion₂.mpr ⟨s.val,s.property,hx⟩
  · have hc : ∀ s, IsClosed (f s) := fun s =>
      (s.val.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
    rw [← show z.val = a p from rfl, ← map_nhds_subtype_val]
    rw [Filter.mem_map]
    apply Filter.mem_of_superset (hf.iInter_compl_mem_nhds hc z)
    intro y hy
    have ym := he.ge y.property
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp ym
    refine Set.mem_iUnion₂.mpr ⟨s, ⟨⟨s,hs⟩, ?_, rfl⟩, hys⟩
    by_contra hz
    exact Set.mem_iInter₂.mp hy ⟨s,hs⟩ hz hys
end IndexGeometry.TOP08.Links
end

/-! ## Affine interpolation of matching radial sections -/

noncomputable section
open Classical Filter Topology
namespace IndexGeometry.TOP08.Links
open Structures Refinement

section Interpolation
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma extendVertices {s : Finset E} (h : AffineIndependent ℝ (fun x : ↥s => x.val))
    (f : E → F) : ∃ L : E →ᵃ[ℝ] F, Set.EqOn L f (s : Set E) := by
  obtain ⟨t, hst, ht, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top h
  let b : AffineBasis (↥t) ℝ E := ⟨Subtype.val,ht,by rw [Subtype.range_coe,htop]⟩
  let idx : ↥s → ↥t := fun i => ⟨i.val,hst i.property⟩
  let L : ↥s → E →ᵃ[ℝ] F := fun i =>
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (f i.val)).toAffineMap.comp (b.coord (idx i))
  refine ⟨∑ i, L i, ?_⟩
  intro x hx
  let j : ↥s := ⟨x,hx⟩
  let ev : (E →ᵃ[ℝ] F) →+ F := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  change ev (∑ i, L i) = f x
  rw [map_sum, Finset.sum_eq_single j]
  · change b.coord (idx j) (b (idx j)) • f x = _
    rw [b.coord_apply_eq, one_smul]
  · intro i _ hij
    change b.coord (idx i) (b (idx j)) • f i.val = 0
    rw [b.coord_apply_ne (fun he => hij (Subtype.ext (congrArg (fun a : ↥t => a.val) he))), zero_smul]
  · simp

lemma interpolate {T : Set (Finset E)}
    (indep : ∀ s ∈ T, AffineIndependent ℝ (fun x : ↥s => x.val))
    (meet : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E))) (f : E → F) :
    ∃ g : E → F, ∀ s ∈ T, ∃ L : E →ᵃ[ℝ] F, Set.EqOn L f (s : Set E) ∧
      Set.EqOn g L (convexHull ℝ (s : Set E)) := by
  choose! L hl using fun s hs => extendVertices (indep s hs) f
  have point (x : E) : ∃ y : F, ∀ s ∈ T, x ∈ convexHull ℝ (s : Set E) → y = L s x := by
    by_cases h : ∃ s ∈ T, x ∈ convexHull ℝ (s : Set E)
    · obtain ⟨s,hs,hx⟩ := h
      refine ⟨L s x, fun t ht hy => ?_⟩
      have eq : Set.EqOn (L s) (L t) ((s : Set E) ∩ (t : Set E)) :=
        fun _ ha => (hl s hs ha.1).trans (hl t ht ha.2).symm
      apply AffineMap.eqOn_affineSpan eq
      apply convexHull_subset_affineSpan
      rw [← meet s hs t ht]
      exact ⟨hx,hy⟩
    exact ⟨0,fun s hs hx => (h ⟨s,hs,hx⟩).elim⟩
  choose g hg using point
  exact ⟨g,fun s hs => ⟨L s, hl s hs, fun x hx => hg x s hs hx⟩⟩

end Interpolation

section Straighten
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {M : Mesh E} {f : E → F}

/-- The matching of radial sections is geometric, without a linearity requirement. -/
def MatchesHulls (M : Mesh E) (f : E → F) : Prop :=
  ∀ s ∈ M.faces, f '' hull s = convexHull ℝ (f '' (s : Set E))

lemma MatchesHulls.independent (h : MatchesHulls M f) (hi : Set.InjOn f (space M))
    {s : Finset E} (hs : s ∈ M.faces) :
    AffineIndependent ℝ (fun x : ↥(s.image f) => x.val) := by
  by_contra bad
  have hn : s.Nonempty := by
    by_contra! he
    subst s
    apply bad
    simp only [Finset.image_empty]
    exact affineIndependent_of_subsingleton _ _
  have hc : s.centroid ℝ id ∈ hull s := s.centroid_mem_convexHull hn
  have hm : f (s.centroid ℝ id) ∈ convexHull ℝ (↑(s.image f) : Set F) := by
    rw [Finset.coe_image, ← h s hs]
    exact ⟨_,hc,rfl⟩
  obtain ⟨y,hy⟩ := Caratheodory.mem_convexHull_erase bad hm
  let u := s.filter (fun x => f x ≠ y.val)
  have sub := Finset.filter_subset (fun x => f x ≠ y.val) s
  have hu : u ∈ M.faces := M.down hs sub
  have eq : ((↑((s.image f).erase y.val)) : Set F) = f '' (u : Set E) := by
    ext z
    simp [u]; grind
  rw [eq, ← h u hu] at hy
  obtain ⟨x,hx,hfx⟩ := hy
  have e := hi (in_space hu hx) (in_space hs hc) hfx
  rw [e] at hx
  have hsu := centroid_carrier hs hu hn hx
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp y.property
  exact (Finset.mem_filter.mp (hsu hz)).2 he

lemma MatchesHulls.inter (h : MatchesHulls M f) (hi : Set.InjOn f (space M))
    {s t : Finset E} (hs : s ∈ M.faces) (ht : t ∈ M.faces) :
    convexHull ℝ (f '' (s : Set E)) ∩ convexHull ℝ (f '' (t : Set E)) =
      convexHull ℝ (f '' (s : Set E) ∩ f '' (t : Set E)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rw [← h s hs, ← h t ht]
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  have := hi (in_space ht hy) (in_space hs hx) he
  subst y
  have hm : x ∈ hull (s ∩ t) := (M.meet s hs t ht) ▸ (show x ∈ hull s ∩ hull t from ⟨hx,hy⟩)
  have hy' := Set.mem_image_of_mem f hm
  rw [h _ (M.down hs Finset.inter_subset_left), Finset.coe_inter] at hy'
  exact convexHull_mono (Set.image_inter_subset _ _ _) hy'

lemma MatchesHulls.straighten (h : MatchesHulls M f) (hi : Set.InjOn f (space M)) :
    ∃ g : E → F, ∃ k : F → E, Set.BijOn g (space M) (f '' space M) ∧
      Set.LeftInvOn k g (space M) ∧
      ∀ s ∈ M.faces, (∃ L : E →ᵃ[ℝ] F, Set.EqOn g L (hull s)) ∧
        ∃ A : F →ᵃ[ℝ] E, Set.EqOn k A (f '' hull s) := by
  have mt : ∀ s ∈ M.faces, ∀ t ∈ M.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht
    rw [← Finset.coe_inter]
    exact M.meet s hs t ht
  obtain ⟨g,hg⟩ := interpolate M.indep mt f
  let T := (fun s : Finset E => s.image f) '' M.faces
  have ind : ∀ s ∈ T, AffineIndependent ℝ (fun x : ↥s => x.val) := by
    rintro _ ⟨s,hs,rfl⟩
    exact h.independent hi hs
  have im : ∀ s ∈ T, ∀ t ∈ T,
      convexHull ℝ (s : Set F) ∩ convexHull ℝ (t : Set F) =
        convexHull ℝ ((s : Set F) ∩ (t : Set F)) := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    simpa only [Finset.coe_image] using h.inter hi hs ht
  obtain ⟨k,hk⟩ := interpolate ind im (Function.invFunOn f (space M))
  have img (s) (hs : s ∈ M.faces) : g '' hull s = f '' hull s := by
    obtain ⟨L,hl,he⟩ := hg s hs
    rw [h s hs, hull, he.image_eq, L.image_convexHull, hl.image_eq]
  have li : Set.LeftInvOn k g (space M) := by
    intro x hx
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨L,hl,he⟩ := hg s hs
    obtain ⟨A,ha,he'⟩ := hk (s.image f) ⟨s,hs,rfl⟩
    rw [Finset.coe_image] at ha he'
    have eq : Set.EqOn (A.comp L) (AffineMap.id ℝ E) (s : Set E) := by
      intro z hz
      rw [AffineMap.comp_apply, hl hz, ha (Set.mem_image_of_mem _ hz)]
      exact hi.leftInvOn_invFunOn (in_space hs (subset_convexHull ℝ _ hz))
    have hm : g x ∈ f '' hull s := img s hs ▸ Set.mem_image_of_mem g hx
    rw [he' (h s hs ▸ hm), he hx]
    exact AffineMap.eqOn_affineSpan eq (convexHull_subset_affineSpan _ hx)
  have eq : g '' space M = f '' space M := by
    simp only [space,Set.image_iUnion]
    exact Set.iUnion_congr fun s => Set.iUnion_congr fun hs => img s hs
  refine ⟨g,k,⟨Set.mapsTo_iff_image_subset.mpr eq.le, li.injOn, eq.ge⟩,li,?_⟩
  intro s hs
  obtain ⟨L,_,he⟩ := hg s hs
  obtain ⟨A,_,he'⟩ := hk (s.image f) ⟨s,hs,rfl⟩
  rw [Finset.coe_image, ← h s hs] at he'
  exact ⟨⟨L,he⟩,A,he'⟩

end Straighten

/-- Interpolate in both directions on the corresponding vertex sets.
The radial correspondence need only match hulls, as in Bryant,
*Piecewise Linear Topology*, Theorem 2.1. -/
theorem plFromMatching {W V : Type} [Fintype W] {K : Complex W} {L : Complex V}
    {M : Mesh (W → ℝ)} (hm : space M = realization K) {f : (W → ℝ) → V → ℝ}
    (h : MatchesHulls M f) (hi : Set.BijOn f (space M) (realization L)) :
    Nonempty (PLHomeomorphism L K) := by
  obtain ⟨g,k,hg,li,ha⟩ := h.straighten hi.injOn
  rw [hi.image_eq,hm] at hg
  let e := hg.equiv g
  have cont : ContinuousOn g (space M) := by
    let := M.fin.to_subtype
    have aux : space M = ⋃ i : ↥M.faces, hull i.val := by rw [Set.iUnion_subtype]; rfl
    rw [aux]
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => i.val.finite_toSet.isClosed_convexHull ℝ) ?_
    intro i
    obtain ⟨A,he⟩ := (ha _ i.property).1
    have hc : Continuous A := by
      apply continuous_pi
      intro v
      exact (((LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap).comp A).continuous_of_finiteDimensional
    exact hc.continuousOn.congr he
  have := isCompact_iff_compactSpace.mp (hm ▸ (poly_space M).compact :
    IsCompact (realization K))
  rw [hm] at cont li
  have ce : Continuous e := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp cont) _
  let d : ↥(realization K) ≃ₜ ↥(realization L) := ce.homeoOfEquivCompactToT2
  have inv (x : ↥(realization L)) : (d.symm x).val = k x.val := by
    have a := li (d.symm x).property
    have b : g (d.symm x).val = x.val := congrArg Subtype.val (d.apply_symm_apply x)
    rw [b] at a
    exact a.symm
  refine ⟨d.symm, ?_, ?_⟩
  · let T := (fun s : Finset (W → ℝ) => s.image f) '' M.faces
    have := (M.fin.image (fun s => s.image f)).to_subtype
    refine ⟨T, ?_, ?_, locallyFinite_of_finite _, ?_, ?_⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact h.independent hi.injOn hs
    · rw [Set.image_univ, Subtype.range_coe, ← hi.image_eq]
      ext y
      constructor
      · intro hy
        obtain ⟨_,⟨s,hs,rfl⟩,hs'⟩ := Set.mem_iUnion₂.mp hy
        rw [Finset.coe_image, ← h s hs] at hs'
        exact Set.image_mono (in_space hs) hs'
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
        refine Set.mem_iUnion₂.mpr ⟨s.image f,⟨s,hs,rfl⟩,?_⟩
        rw [Finset.coe_image, ← h s hs]
        exact ⟨x,hx,rfl⟩
    · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
      simpa only [Finset.coe_image] using h.inter hi.injOn hs ht
    · rintro _ ⟨s,hs,rfl⟩
      obtain ⟨A,he⟩ := (ha s hs).2
      refine ⟨A,fun x _ hx => ?_⟩
      rw [Finset.coe_image, ← h s hs] at hx
      exact (he hx).symm.trans (inv x).symm
  · have := M.fin.to_subtype
    refine ⟨M.faces, M.indep, ?_, locallyFinite_of_finite _, ?_, ?_⟩
    · rw [Set.image_univ, Subtype.range_coe]
      exact hm
    · intro s hs t ht
      simpa only [hull, Finset.coe_inter] using M.meet s hs t ht
    · intro s hs
      obtain ⟨A,he⟩ := (ha s hs).1
      exact ⟨A,fun x _ hx => (he hx).symm⟩

section Projective
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma affine_pair (L : E →ᵃ[ℝ] F) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    L (a • x + b • y) = a • L x + b • L y := by
  rw [show a = 1 - b by linarith, ← AffineMap.lineMap_apply_module,
    ← AffineMap.lineMap_apply_module, AffineMap.lineMap_apply, L.map_vadd,
    map_smul, L.linear_apply_vsub, AffineMap.lineMap_apply]

lemma projectiveHull (s : Finset E) (f : E → F) (A : E →ᵃ[ℝ] F) (u : E →ᵃ[ℝ] ℝ)
    (hp : ∀ x ∈ convexHull ℝ (s : Set E), 0 < u x ∧ A x = u x • f x) :
    f '' convexHull ℝ (s : Set E) = convexHull ℝ (f '' (s : Set E)) := by
  have combo {x y : E} (hx : x ∈ convexHull ℝ (s : Set E))
      (hy : y ∈ convexHull ℝ (s : Set E)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a+b=1) :
      f (a • x + b • y) = (a*u x / u (a • x + b • y)) • f x +
        (b*u y / u (a • x + b • y)) • f y := by
    obtain ⟨ht,he⟩ := hp _ (convex_convexHull ℝ _ hx hy ha hb hab)
    apply (smul_right_injective F ht.ne')
    dsimp only
    rw [← he, affine_pair A x y hab, (hp _ hx).2, (hp _ hy).2, smul_add,
        smul_smul,smul_smul,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',
        mul_div_cancel₀ _ ht.ne']
  apply Set.Subset.antisymm
  · let C := convexHull ℝ (f '' (s : Set E))
    have hc : Convex ℝ (convexHull ℝ (s : Set E) ∩ f ⁻¹' C) := by
      rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
      have hxy := convex_convexHull ℝ _ hx hy ha hb hab
      refine ⟨hxy, ?_⟩
      rw [Set.mem_preimage, combo hx hy ha hb hab]
      exact convex_convexHull ℝ _ hx' hy'
        (div_nonneg (mul_nonneg ha (hp _ hx).1.le) (hp _ hxy).1.le)
        (div_nonneg (mul_nonneg hb (hp _ hy).1.le) (hp _ hxy).1.le)
        (by rw [← add_div, affine_pair u x y hab, smul_eq_mul, smul_eq_mul]
            exact div_self (by simpa only [affine_pair u x y hab,smul_eq_mul] using
              (hp _ hxy).1.ne'))
    rintro _ ⟨x,hx,rfl⟩
    exact (convexHull_min (t := convexHull ℝ (s : Set E) ∩ f ⁻¹' C) (fun z hz => ⟨subset_convexHull ℝ _ hz,
      subset_convexHull ℝ _ (Set.mem_image_of_mem f hz)⟩) hc hx).2
  · refine convexHull_min (Set.image_mono (subset_convexHull ℝ _)) ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    have px := (hp x hx).1
    have py := (hp y hy).1
    let d := a * u y + b * u x
    have hd : 0 < d := by
      unfold d
      rcases ha.eq_or_lt with h|h
      · rw [← h,zero_mul,zero_add]; exact mul_pos (by linarith) px
      exact add_pos_of_pos_of_nonneg (mul_pos h py) (mul_nonneg hb px.le)
    have ha' := div_nonneg (mul_nonneg ha py.le) hd.le
    have hb' := div_nonneg (mul_nonneg hb px.le) hd.le
    have ht : a * u y / d + b * u x / d = 1 := by rw [← add_div]; exact div_self hd.ne'
    refine ⟨_,convex_convexHull ℝ _ hx hy ha' hb' ht,?_⟩
    rw [combo hx hy ha' hb' ht, affine_pair u x y ht, smul_eq_mul, smul_eq_mul,
      show a * u y / d * u x + b * u x / d * u y = u x * u y / d by
        linear_combination (u x * u y / d) * hab]
    congr 2 <;> field_simp
end Projective
end IndexGeometry.TOP08.Links
end

/-! ## The link of a vertex in a compatible chart -/

noncomputable section
open Classical Filter Topology SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.Links
open Structures Refinement

variable {n : ℕ}
abbrev Boundary (n : ℕ) := realization (sphereBoundary n)

lemma boundary_iff {x : Fin (n+1) → ℝ} :
    x ∈ Boundary n ↔ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ i, x i = 0 := by
  constructor
  · intro hx
    obtain ⟨s,hs,hy⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨hy.1,(Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => hy.2.1 i hi)).symm.trans hy.2.2,?_⟩
    by_contra! h
    exact hs (Finset.eq_univ_of_forall fun i => Classical.byContradiction fun hi => h i (hy.2.1 i hi))
  · rintro ⟨hp,hs,i,hi⟩
    refine Set.mem_iUnion₂.mpr ⟨Finset.univ.erase i, (Finset.erase_ssubset
      (Finset.mem_univ i)).ne,hp,?_,?_⟩
    · simpa using hi
    · rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),hs,hi,sub_zero]

def direction (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] Euclidean n where
  toFun x i := x i.succ - x 0
  map_add' x y := by ext i; simp; ring
  map_smul' r x := by ext i; simp [mul_sub]

lemma direction_eq {x y : Fin (n+1) → ℝ} (hx : x ∈ Boundary n) (hy : y ∈ Boundary n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a • direction n x = b • direction n y) :
    a = b ∧ (0 < a → x = y) := by
  obtain ⟨xp,xs,i,xi⟩ := boundary_iff.mp hx
  obtain ⟨yp,ys,j,yj⟩ := boundary_iff.mp hy
  have diff (k : Fin (n+1)) : a * x k - b * y k = a * x 0 - b * y 0 := by
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      have e : a * (x k.succ - x 0) = b * (y k.succ - y 0) := congrFun h k
      linarith
  have eq (k) : a * x k = b * y k := by
    have e := diff i
    have d := diff j
    rw [xi] at e
    rw [yj] at d
    linarith [diff k,mul_nonneg ha (xp j),mul_nonneg hb (yp i)]
  have ab : a = b := by
    have z := Finset.sum_congr (Finset.univ (α := Fin (n+1)) |> Eq.refl) (fun k _ => eq k)
    rwa [← Finset.mul_sum, ← Finset.mul_sum,xs,ys,mul_one,mul_one] at z
  subst b
  exact ⟨rfl,fun ha => funext fun k => mul_left_cancel₀ ha.ne' (eq k)⟩

lemma direction_ne {x : Fin (n+1) → ℝ} (hx : x ∈ Boundary n) : direction n x ≠ 0 := by
  intro he
  exact one_ne_zero (direction_eq hx hx zero_le_one le_rfl
    (by rw [he,smul_zero,smul_zero] : (1:ℝ) • direction n x = (0:ℝ) • direction n x)).1

lemma direction_surj (y : Euclidean n) (hy : y ≠ 0) :
    ∃ x ∈ Boundary n, ∃ r : ℝ, 0 < r ∧ y = r • direction n x := by
  let z : Fin (n+1) → ℝ := Fin.cons (α := fun _ => ℝ) 0 y
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image z Finset.univ_nonempty
  let w := fun j => z j - z i
  have hp (j) : 0 ≤ w j := sub_nonneg.mpr (hi j (Finset.mem_univ _))
  let r := ∑ j, w j
  have hr : 0 < r := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => hp j)) ?_
    intro e
    have hw (j) : w j = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp
      e.symm j (Finset.mem_univ _)
    apply hy
    ext k
    have a := hw k.succ
    have b := hw 0
    simp [w,z] at a b
    change y k = 0
    linarith
  refine ⟨fun j => w j / r, boundary_iff.mpr ⟨fun j => div_nonneg (hp j) hr.le,
    by rw [← Finset.sum_div]; exact div_self hr.ne',i,by simp [w]⟩,r,hr,?_⟩
  ext j
  change y j = r * (w j.succ / r - w 0 / r)
  rw [mul_sub,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']
  simp [w,z]

lemma face_hull {W : Type} (s : Finset W) :
    faceSet s = convexHull ℝ ((fun i j : W => if i = j then (1 : ℝ) else 0) '' (s : Set W)) := by
  let e := fun i j : W => if i = j then (1 : ℝ) else 0
  apply Set.Subset.antisymm
  · intro x hx
    have hc := s.centerMass_mem_convexHull (w := x) (z := e) (s := e '' (s : Set W))
      (fun i _ => hx.1 i) (by rw [hx.2.2]; norm_num)
      (fun i hi => Set.mem_image_of_mem e hi)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hx.2.2] at hc
    have eq : ∑ i ∈ s, x i • e i = x := by
      ext j
      by_cases h : j ∈ s
      · simp [Finset.sum_apply,e,h]
      · simp [Finset.sum_apply,e,h,hx.2.1 j h]
    rwa [eq] at hc
  · apply convexHull_min
    · rintro _ ⟨i,hi,rfl⟩
      refine ⟨fun j => by dsimp; split <;> norm_num, fun j hj => ?_,?_⟩
      · simp [show i ≠ j by rintro rfl; contradiction]
      · simp [show i ∈ s from hi]
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
        fun i hi => by simp [hx.2.1 i hi,hy.2.1 i hi],?_⟩
      simp [Finset.sum_add_distrib, ← Finset.mul_sum,hx.2.2,hy.2.2,hab]

lemma polyBoundary (n : ℕ) : Poly (Boundary n) := by
  let e := fun i j : Fin (n+1) => if i = j then (1 : ℝ) else 0
  refine ⟨(fun s => Finset.image e s) '' (sphereBoundary n).faces,
    (Set.toFinite _).image _,?_⟩
  rw [Set.biUnion_image]
  simp only [Boundary,realization,face_hull,hull,Finset.coe_image,e]
  refine Set.iUnion_congr fun s => Set.iUnion_congr fun _ => ?_
  congr 2
  ext i j
  split <;> simp_all

lemma smallDirection (r : ℝ) (hr : 0 < r) :
    ∀ᶠ y in 𝓝 (0 : Euclidean n), y ≠ 0 →
      ∃ x ∈ Boundary n, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ y = t • (r • direction n x) := by
  have hc := ((polyBoundary n).compact.image (direction n).continuous_of_finiteDimensional).isClosed
  have hz : 0 ∈ (direction n '' Boundary n)ᶜ := by
    rintro ⟨x,hx,he⟩
    exact direction_ne hx he
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hz)
  filter_upwards [Metric.ball_mem_nhds (0 : Euclidean n) (mul_pos hr hε)] with y hy hn
  obtain ⟨x,hx,a,ha,rfl⟩ := direction_surj y hn
  refine ⟨x,hx,a/r,div_pos ha hr,?_,by rw [smul_smul,div_mul_cancel₀ _ hr.ne']⟩
  have hb : ε ≤ ‖direction n x‖ := by
    by_contra! hl
    exact he (show direction n x ∈ Metric.ball 0 ε by simpa using hl) ⟨x,hx,rfl⟩
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hy
  apply (div_le_one hr).mpr
  exact (le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hb ha.le).trans hy.le) hε)

lemma smallBoundary (p : Euclidean n) {U : Set (Euclidean n)} (hU : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Boundary n, p + r • direction n x ∈ U := by
  obtain ⟨O,ho,hop,hpo⟩ := mem_nhds_iff.mp hU
  let g := fun z : ℝ × (Fin (n+1) → ℝ) => p + z.1 • direction n z.2
  have cg : Continuous g := continuous_const.add (continuous_fst.smul
    ((direction n).continuous_of_finiteDimensional.comp continuous_snd))
  obtain ⟨a,b,oa,_,ha,hb,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (polyBoundary n).compact (hop.preimage cg)
    (by rintro ⟨t,x⟩ ⟨ht,_⟩; change t = 0 at ht; simpa [g,ht] using hpo)
  obtain ⟨r,hr,hra⟩ := (show ∃ r ∈ Set.Ioi (0 : ℝ), r ∈ a from
    (show (Set.Ioi (0 : ℝ) ∩ a).Nonempty from Filter.nonempty_of_mem
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (oa.mem_nhds (ha rfl))))))
  exact ⟨r,hr,fun x hx => ho (h (show (r,x) ∈ a ×ˢ b from ⟨hra,hb hx⟩))⟩

section Slice
variable {V : Type} {K : Complex V} {v : V} (hv : {v} ∈ K.faces)
abbrev CoordChart (K : Complex V) (n : ℕ) := ModelChart n .euclidean ↥(realization K)

def coord (c : CoordChart K n) (x : ↥(realization K)) := (c x).val
def back (c : CoordChart K n) (y : Euclidean n) := c.symm ⟨y,Set.mem_univ _⟩

lemma back_coord (c : CoordChart K n) {x} (h : x ∈ c.source) :
    back c (coord c x) = x := c.left_inv h

lemma coord_back (c : CoordChart K n) {y} (h : y ∈ coord c '' c.source) :
    coord c (back c y) = y := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [back_coord c hx]

lemma coord_open (c : CoordChart K n) : IsOpen (coord c '' c.source) := by
  have e : coord c '' c.source = (fun y : Euclidean n =>
      (⟨y,Set.mem_univ _⟩ : ModelSpace n .euclidean)) ⁻¹' c.target := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact c.map_source hx
    intro hy
    exact ⟨back c y,c.map_target hy,congrArg Subtype.val (c.right_inv hy)⟩
  rw [e]
  exact c.open_target.preimage (continuous_id.subtype_mk _)

def sectionPoint (p : Euclidean n) (r : ℝ) : (Fin (n+1) → ℝ) →ᵃ[ℝ] Euclidean n :=
  AffineMap.const ℝ _ p + (r • direction n).toAffineMap

structure SectionData (c : CoordChart K n) (hv : {v} ∈ K.faces) where
  r : ℝ
  pos : 0 < r
  pieces : Set (Finset (Euclidean n))
  fin : pieces.Finite
  affine : ∀ s ∈ pieces, coord c (vertex K v hv) ∈ hull s ∧
    hull s ⊆ coord c '' c.source ∧ ∃ A : Euclidean n →ᵃ[ℝ] (V → ℝ),
      ∀ y ∈ hull s, (back c y).val = A y
  hit : ∀ x ∈ Boundary n, sectionPoint (coord c (vertex K v hv)) r x ∈ ⋃ s ∈ pieces, hull s
  star : ∀ x ∈ Boundary n, 0 < (back c (sectionPoint (coord c (vertex K v hv)) r x)).val v

lemma section_exists (c : CoordChart K n) (hc : vertex K v hv ∈ c.source)
    (hp : PLOn c.source (coord c) Subtype.val) : Nonempty (SectionData c hv) := by
  obtain ⟨T,ht,hf,hU⟩ := incidentPieces hp hc
  let p := coord c (vertex K v hv)
  have hn : (⋃ s ∈ T, hull s) ∈ 𝓝 p := by
    rw [nhdsWithin_eq_nhds.mpr ((coord_open c).mem_nhds (Set.mem_image_of_mem _ hc))] at hU
    exact hU
  have cb : ContinuousAt (back c) p :=
    (c.continuousAt_symm (c.map_source hc)).comp_of_eq
      (show ContinuousAt (fun y : Euclidean n => (⟨y,Set.mem_univ _⟩ :
        ModelSpace n .euclidean)) p from (continuous_id.subtype_mk _).continuousAt) rfl
  have hs : ∀ᶠ y in 𝓝 p, 0 < (back c y).val v := by
    have e : 0 < (back c p).val v := by simp [p,back_coord c hc]
    exact ((continuous_apply v).continuousAt.comp
      (continuous_subtype_val.continuousAt.comp cb)).eventually (lt_mem_nhds e)
  obtain ⟨r,hr,h⟩ := smallBoundary p (inter_mem hn hs)
  refine ⟨r,hr,T,ht,?_,fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩
  intro s hs
  obtain ⟨a,b,A,hA⟩ := hf s hs
  refine ⟨a,b,A,fun y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := b hy
  rw [back_coord c hz]
  exact (hA z hz hy).symm

namespace SectionData
variable {hv} {c : CoordChart K n} (D : SectionData c hv)
def atRadius (D : SectionData c hv) (x : Fin (n+1) → ℝ) (t : ℝ) :=
  coord c (vertex K v hv) + t • (D.r • direction n x)

def point (D : SectionData c hv) (x : Fin (n+1) → ℝ) :=
  back c (sectionPoint (coord c (vertex K v hv)) D.r x)

lemma target {x} (hx : x ∈ Boundary n) :
    coord c (D.point x) = sectionPoint (coord c (vertex K v hv)) D.r x := by
  obtain ⟨s,hs,he⟩ := Set.mem_iUnion₂.mp (D.hit x hx)
  exact coord_back c ((D.affine s hs).2.1 he)

lemma punct {x} (hx : x ∈ Boundary n) : D.point x ≠ vertex K v hv := by
  intro h
  have ht := D.target hx
  rw [h] at ht
  change coord c (vertex K v hv) = coord c (vertex K v hv) + D.r • direction n x at ht
  exact (smul_ne_zero D.pos.ne' (direction_ne hx)) (add_eq_left.mp ht.symm)

def projectPoint (D : SectionData c hv) (x : Fin (n+1) → ℝ) : V → ℝ :=
  fun i => if i = v then 0 else (D.point x).val i / (1 - (D.point x).val v)

def weight (D : SectionData c hv) (x : Fin (n+1) → ℝ) := 1 - (D.point x).val v

lemma projected {x} (hx : x ∈ Boundary n) :
    D.projectPoint x ∈ realization (link K v hv) ∧ 0 < D.weight x ∧ D.weight x ≤ 1 := by
  let z : Punct hv := ⟨⟨D.point x,not_le.mpr (D.star x hx)⟩,D.punct hx⟩
  exact ⟨(project hv z).property,sub_pos.mpr (height_lt hv z),
    sub_le_self _ (D.star x hx).le⟩

lemma unproject {x} (hx : x ∈ Boundary n) :
    (D.point x).val - (vertex K v hv).val =
      D.weight x • (D.projectPoint x - (vertex K v hv).val) := by
  have hp := (D.projected hx).2.1.ne'
  ext i
  by_cases e : i = v
  · simp [e,weight,projectPoint]
  simp [projectPoint,vertex,e,weight] at hp ⊢
  rw [mul_div_cancel₀ _ hp]

lemma radial (hc : vertex K v hv ∈ c.source) {x} (hx : x ∈ Boundary n)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    coord c (back c (D.atRadius x t)) = D.atRadius x t ∧
    (back c (D.atRadius x t)).val - (vertex K v hv).val =
      (t * D.weight x) • (D.projectPoint x - (vertex K v hv).val) := by
  obtain ⟨s,hs,he⟩ := Set.mem_iUnion₂.mp (D.hit x hx)
  obtain ⟨hp,hsub,A,ha⟩ := D.affine s hs
  let p := coord c (vertex K v hv)
  let q := sectionPoint p D.r x
  have eq : D.atRadius x t = (1-t) • p + t • q := by
    change p + t • (D.r • direction n x) = (1-t) • p + t • (p + D.r • direction n x)
    module
  have hm : D.atRadius x t ∈ hull s := by
    rw [eq]
    exact convex_convexHull ℝ _ hp he (sub_nonneg.mpr ht') ht (by ring)
  refine ⟨coord_back c (hsub hm),?_⟩
  have ap : A p = (vertex K v hv).val := (ha _ hp).symm.trans (by rw [back_coord c hc])
  have aq : A q = (D.point x).val := (ha _ he).symm
  rw [ha _ hm, eq, affine_pair A p q (by ring),ap,aq,← smul_smul,← D.unproject hx]
  module

lemma injective (hc : vertex K v hv ∈ c.source) :
    Set.InjOn D.projectPoint (Boundary n) := by
  intro x hx y hy he
  obtain ⟨a,b⟩ := D.radial hc hx (D.projected hy).2.1.le (D.projected hy).2.2
  obtain ⟨d,e⟩ := D.radial hc hy (D.projected hx).2.1.le (D.projected hx).2.2
  rw [he,mul_comm] at b
  have h : back c (D.atRadius x (D.weight y)) = back c (D.atRadius y (D.weight x)) :=
    Subtype.ext (sub_left_inj.mp (b.trans e.symm))
  rw [h,d] at a
  unfold atRadius at a
  have z := add_left_cancel a
  rw [smul_smul,smul_smul] at z
  exact (direction_eq hy hx (mul_pos (D.projected hx).2.1 D.pos).le
    (mul_pos (D.projected hy).2.1 D.pos).le z).2 (mul_pos (D.projected hx).2.1 D.pos) |>.symm

def approach (y : Links.Base hv) (t : unitInterval) : ↥(realization K) :=
  ⟨mix t (vertex K v hv).val y.val, by
    obtain ⟨s,hs,hy⟩ := Set.mem_iUnion₂.mp y.property
    refine Set.mem_iUnion₂.mpr ⟨insert v s, hs.2.2, mix_mem t (apex hv (by simp)) ?_⟩
    exact ⟨hy.1, fun i hi => hy.2.1 i (fun a => hi (Finset.mem_insert_of_mem a)),
      by rw [Finset.sum_insert hs.2.1,base_zero,hy.2.2,zero_add]⟩⟩

lemma surjective (hc : vertex K v hv ∈ c.source) :
    Set.SurjOn D.projectPoint (Boundary n) (realization (link K v hv)) := by
  intro y hy
  let z : Links.Base hv := ⟨y,hy⟩
  let p := coord c (vertex K v hv)
  have ca : Continuous (approach z) := by
    unfold approach mix
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have a0 : approach z 0 = vertex K v hv := by ext i; simp [approach,mix]
  have ht : Tendsto (approach z) (𝓝 0) (𝓝 (vertex K v hv)) := a0 ▸ ca.continuousAt (x := 0)
  have hq : Tendsto (fun t => coord c (approach z t) - p) (𝓝 0) (𝓝 0) := by
    have hc' : ContinuousAt (coord c) (vertex K v hv) :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hc)
    simpa only [p,sub_self] using! ((hc'.tendsto.comp ht).sub (tendsto_const_nhds (x := p)))
  have hw := (ht.eventually (c.open_source.eventually_mem hc)).and
    (hq.eventually (smallDirection D.r D.pos))
  have : NeBot (𝓝[>] (0 : unitInterval)) := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  obtain ⟨t,ht',hs,hd⟩ := (eventually_mem_nhdsWithin.and (hw.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : unitInterval))))).exists
  have tp : 0 < t.val := ht'
  have zy : y v = 0 := base_zero hv z
  have hn : coord c (approach z t) - p ≠ 0 := by
    intro e
    have h := congrArg (back c) (sub_eq_zero.mp e)
    change back c (coord c (approach z t)) = back c (coord c (vertex K v hv)) at h
    rw [back_coord c hs,back_coord c hc] at h
    have a := congrArg (fun w : ↥(realization K) => w.val v) h
    simp [approach,mix,z,zy] at a
    exact (ne_of_gt (show 0 < t from ht')) a
  obtain ⟨x,hx,b,hb,hb',eq⟩ := hd hn
  have eb : coord c (approach z t) = D.atRadius x b := by
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  have hr := (D.radial hc hx hb.le hb').2
  rw [← eb,back_coord c hs] at hr
  have hleft : (approach z t).val - (vertex K v hv).val =
      t.val • (y - (vertex K v hv).val) := by
    ext i
    simp [approach,mix,z]
    ring
  rw [hleft] at hr
  have zero : D.projectPoint x v = 0 := by simp [projectPoint]
  have ew : b * D.weight x = t.val := by
    have e := congrFun hr v
    simp [zy,zero] at e
    linarith
  rw [ew] at hr
  exact ⟨x,hx,(sub_left_inj.mp (smul_right_injective (V → ℝ) tp.ne' hr)).symm⟩

lemma match_piece (s : Finset (Fin (n+1) → ℝ)) (hs : hull s ⊆ Boundary n)
    (B : (Fin (n+1) → ℝ) →ᵃ[ℝ] (V → ℝ))
    (he : ∀ x ∈ hull s, (D.point x).val = B x) :
    D.projectPoint '' hull s = convexHull ℝ (D.projectPoint '' (s : Set _)) := by
  let q := (vertex K v hv).val
  let u := AffineMap.const ℝ (Fin (n+1) → ℝ) (1 : ℝ) -
    (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp B
  let A := B - AffineMap.const ℝ _ q +
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight q).toAffineMap.comp u
  apply projectiveHull s D.projectPoint A u
  intro x hx
  have hu : u x = D.weight x := by
    change 1 - B x v = 1 - (D.point x).val v
    rw [he x hx]
  change 0 < u x ∧ B x - q + u x • q = u x • D.projectPoint x
  rw [hu,← he x hx]
  refine ⟨(D.projected (hs hx)).2.1,?_⟩
  unfold q
  rw [D.unproject (hs hx),smul_sub,sub_add_cancel]

include D in
theorem sphere (hc : vertex K v hv ∈ c.source) :
    Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary n)) := by
  let A := sectionPoint (coord c (vertex K v hv)) D.r
  let g := fun s : Finset (Euclidean n) => Boundary n ∩ A ⁻¹' hull s
  have fam : Family (Boundary n) (g '' D.pieces) := by
    refine ⟨polyBoundary n,D.fin.image _,?_⟩
    rintro _ ⟨s,_,rfl⟩
    refine ⟨inverseImage _ _ _ _ A ?_ (poly_hull s),Set.inter_subset_left⟩
    obtain ⟨T,hT,hb⟩ := polyBoundary n
    exact ⟨T,hT,hb,fun _ _ => ⟨A,Set.eqOn_refl _ _⟩⟩
  obtain ⟨M,hm,hr⟩ := common _ _ _ fam
  have cov : (⋃ s ∈ D.pieces, g s) = space M := by
    rw [hm]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left) ?_
    intro x hx
    obtain ⟨s,hs,hy⟩ := Set.mem_iUnion₂.mp (D.hit x hx)
    exact Set.mem_iUnion₂.mpr ⟨s,hs,hx,hy⟩
  have resp : ∀ s ∈ D.pieces, Respects M (g s) := fun s h => (hr _ ⟨s,h,rfl⟩).1
  refine plFromMatching (K := sphereBoundary n) (f := D.projectPoint) hm ?_ ?_
  · intro s hs
    rcases s.eq_empty_or_nonempty with rfl|hn
    · simp [hull]
    obtain ⟨a,ha⟩ := hn
    have hne : D.pieces.Nonempty := by
      have hax : a ∈ Boundary n := hm ▸ in_space hs (subset_convexHull ℝ _ ha)
      obtain ⟨u,hu,_⟩ := Set.mem_iUnion₂.mp (D.hit _ hax)
      exact ⟨u,hu⟩
    obtain ⟨u,hu,hsub⟩ := cover_face hs resp cov hne
    obtain ⟨_,_,B,hB⟩ := D.affine u hu
    exact D.match_piece s (fun _ hx => (hsub hx).1) (B.comp A) (fun _ hx => hB _ (hsub hx).2)
  · rw [hm]
    exact ⟨fun _ hx => (D.projected hx).1,D.injective hc,D.surjective hc⟩

end SectionData

theorem linkSphere : Specs.IndexGeometry.TOP08.Links.linkSphere := by
  intro V K _ v hv n c hc _ hi
  obtain ⟨D⟩ := section_exists hv c hc hi
  exact D.sphere hc

end Slice
end IndexGeometry.TOP08.Links
end

/-! ## Locally finite subdivisions and PL chart changes -/

noncomputable section
open Classical Filter Topology
namespace IndexGeometry.TOP08.Links
open Structures Refinement

/- Cut the polyhedron at levels 1/(k+1) of each strict affine inequality.
Inside a fixed zone all later tests have constant sign. Consequently the
arrangements can share representatives and every old face persists.
Near any point the faces are already present at a finite stage. -/
namespace Bands
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def level (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

lemma pos (k) : 0 < level k := by unfold level; positivity
lemma dec : StrictAnti level := by
  intro m n h
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

def cut (g : E →ᵃ[ℝ] ℝ) (k : ℕ) := g - AffineMap.const ℝ E (level k)
def zone (P : Set E) (G : Tests E) (k : ℕ) := {x ∈ P | ∀ g ∈ G, level k ≤ g x}
def region (P : Set E) (G : Tests E) := {x ∈ P | ∀ g ∈ G, 0 < g x}
def tests (T G : Tests E) (k : ℕ) : Tests E :=
  let S := T ∪ (⋃ g ∈ G, ⋃ i ≤ k, {cut g i})
  S ∪ (fun g => -g) '' S

variable {P : Set E} {T G : Tests E} {m k : ℕ}
lemma tests_fin (ht : T.Finite) (hg : G.Finite) (k) : (tests T G k).Finite := by
  have aux := ht.union (hg.biUnion fun g _ =>
    (Set.finite_Iic k).biUnion fun i _ => Set.finite_singleton (cut g i))
  exact aux.union (aux.image _)

lemma neg {g} (h : g ∈ tests T G k) : -g ∈ tests T G k := by
  rcases h with h|⟨a,ha,rfl⟩
  · exact Or.inr ⟨_,h,rfl⟩
  rw [neg_neg]; exact Or.inl ha

lemma mem_cut {g} (hg : g ∈ G) (h : m ≤ k) : cut g m ∈ tests T G k :=
  Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨g,hg,Set.mem_iUnion₂.mpr ⟨m,h,rfl⟩⟩))

lemma test_mono (h : m ≤ k) : tests T G m ⊆ tests T G k := by
  have aux : T ∪ (⋃ g ∈ G, ⋃ i ≤ m, {cut g i}) ⊆ T ∪ (⋃ g ∈ G, ⋃ i ≤ k, {cut g i}) := by
    apply Set.union_subset_union_right
    intro a ha
    obtain ⟨g,hg,hi⟩ := Set.mem_iUnion₂.mp ha
    obtain ⟨i,him,e⟩ := Set.mem_iUnion₂.mp hi
    exact Set.mem_iUnion₂.mpr ⟨g,hg,Set.mem_iUnion₂.mpr ⟨i,him.trans h,e⟩⟩
  exact Set.union_subset_union aux (Set.image_mono aux)

lemma prof_mono {S U : Tests E} {x y} (h : profile U x ⊆ profile U y) (hs : S ⊆ U) :
    profile S x ⊆ profile S y := fun _ ha => ⟨ha.1,(h ⟨hs ha.1,ha.2⟩).2⟩

lemma prof_lift {x y} (hx : x ∈ zone P G m) (hy : y ∈ zone P G m)
    (h : profile (tests T G m) x ⊆ profile (tests T G m) y) (k : ℕ) :
    profile (tests T G k) x ⊆ profile (tests T G k) y := by
  intro g hg
  refine ⟨hg.1,?_⟩
  by_cases a : g ∈ tests T G m
  · exact (h ⟨a,hg.2⟩).2
  have b := hg.2
  rcases hg.1 with (hT|hc)|⟨u,hu,rfl⟩
  · exact (a (Or.inl (Or.inl hT))).elim
  · obtain ⟨u,hu,hi⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hi
    change g = cut u i at hi
    subst g
    have l : m < i := lt_of_not_ge fun e => a (mem_cut hu e)
    exact sub_nonneg.mpr ((dec l).le.trans (hy.2 u hu))
  · rcases hu with hT|hc
    · exact (a (neg (Or.inl (Or.inl hT)))).elim
    obtain ⟨w,hw,hi⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hi
    change u = cut w i at hi
    subst u
    have l : m < i := lt_of_not_ge fun e => a (neg (mem_cut hw e))
    change 0 ≤ -(w x - level i) at b
    linarith [dec l,hx.2 w hw]

lemma stable (ht : Stable T P) (k : ℕ) : Stable (tests T G k) (zone P G k) := by
  intro x hx y hy
  refine ⟨ht x hx.1 y (prof_mono hy (fun _ h => Or.inl (Or.inl h))),fun g hg => ?_⟩
  exact sub_nonneg.mp (hy ⟨mem_cut hg le_rfl,sub_nonneg.mpr (hx.2 _ hg)⟩).2

lemma incl (h : m ≤ k) : zone P G m ⊆ zone P G k :=
  fun _ hx => ⟨hx.1,fun _ hg => (dec.antitone h).trans (hx.2 _ hg)⟩

lemma inside : zone P G k ⊆ region P G :=
  fun _ hx => ⟨hx.1,fun _ hg => (pos k).trans_le (hx.2 _ hg)⟩

lemma reaches (hg : G.Finite) {x} (hx : x ∈ region P G) :
    ∃ k, ∀ g ∈ G, level k < g x := by
  have ht : Tendsto level atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ((eventually_all_finite hg).mpr fun g h => ht.eventually (gt_mem_nhds (hx.2 g h))).exists

variable [FiniteDimensional ℝ E]

/-- One representative for each full sequence of sign profiles. -/
structure Grid (P : Set E) (G : Tests E) where
  T : Tests E
  R : Set E
  ft : T.Finite
  fg : G.Finite
  compact : IsCompact P
  base : Stable T P
  unique : Set.InjOn (fun x k => profile (tests T G k) x) R
  rep : ∀ x ∈ region P G, ∃ y ∈ R, ∀ k, profile (tests T G k) y = profile (tests T G k) x

lemma grid_exists (hp : Poly P) (hg : G.Finite) : Nonempty (Grid P G) := by
  obtain ⟨U,hu,hs⟩ := hp.tests
  let f := fun x k => profile (tests U G k) x
  obtain ⟨R,_,hi,he⟩ := (show Set.SurjOn f (region P G) (f '' region P G) from
    Set.Subset.rfl).exists_subset_injOn_image_eq
  refine ⟨U,R,hu,hg,hp.compact,hs,hi,fun x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := he.ge (Set.mem_image_of_mem f hx)
  exact ⟨y,hy,congrFun hy'⟩

namespace Grid
variable (d : Grid P G)

def arr (k : ℕ) : Arrangement E where
  tests := tests d.T G k
  fin := tests_fin d.ft d.fg k
  neg := fun _ h => neg h
  reps := d.R ∩ zone P G k
  inj := by
    intro x hx y hy he
    exact d.unique hx.1 hy.1 (funext fun j => Set.Subset.antisymm
      (prof_lift hx.2 hy.2 he.le j) (prof_lift hy.2 hx.2 he.ge j))

lemma space_eq (k) : space (d.arr k).mesh = zone P G k := by
  have hs : Stable (d.arr k).tests (zone P G k) := stable d.base k
  apply (d.arr k).space_eq hs _ Set.inter_subset_right
  have hc : IsCompact (zone P G k) := by
    change IsCompact (P ∩ {x | ∀ g ∈ G, level k ≤ g x})
    apply d.compact.inter_right
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_le continuous_const g.continuous_of_finiteDimensional
  apply (d.arr k).cover hc hs
  intro x hx
  obtain ⟨y,hy,he⟩ := d.rep x (inside hx)
  exact ⟨y,⟨hy,hs x hx y (he k).ge⟩,he k⟩

omit [FiniteDimensional ℝ E] in
lemma compatible {s : Finset E} (h : s ∈ (d.arr m).faces)
    (hz : ∀ x ∈ s, x ∈ zone P G k) : s ∈ (d.arr k).faces := by
  refine ⟨fun x hx => ⟨(h.1 hx).1,hz x hx⟩,fun x hx y hy => ?_⟩
  rcases h.2 x hx y hy with a|a
  · exact Or.inl (prof_lift (h.1 hx).2 (h.1 hy).2 a k)
  · exact Or.inr (prof_lift (h.1 hy).2 (h.1 hx).2 a k)

omit [FiniteDimensional ℝ E] in
lemma mono (h : m ≤ k) : (d.arr m).faces ⊆ (d.arr k).faces :=
  fun _ hs => d.compatible hs fun _ hx => incl h (hs.1 hx).2

omit [FiniteDimensional ℝ E] in
lemma near {s : Finset E} (h : s ∈ (d.arr m).faces) {x} (hx : x ∈ hull s)
    (hc : ∀ g ∈ G, level k < g x) : s ∈ (d.arr k).faces := by
  rcases le_total m k with e|e
  · exact d.mono e h
  have hn : s.Nonempty := by by_contra! he; simp [he,hull] at hx
  obtain ⟨p,hp,hmin⟩ := (d.arr m).top h hn
  refine d.compatible h (fun y hy => ⟨(h.1 hy).2.1,fun g hg => ?_⟩)
  have hcut : cut g k ∈ (d.arr m).tests := mem_cut hg e
  have hpos : 0 ≤ cut g k p := by
    by_contra! hn
    have e' := ((d.arr m).in_cell hmin hx
      (show -cut g k ∈ (d.arr m).sig p from ⟨(d.arr m).neg _ hcut, neg_nonneg.mpr hn.le⟩)).2
    change 0 ≤ -(g x - level k) at e'
    linarith [hc g hg]
  exact sub_nonneg.mp (hmin y hy ⟨hcut,hpos⟩).2

def faces := ⋃ k, (d.arr k).faces

lemma cover : (⋃ s ∈ d.faces, hull s) = region P G := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hs
    exact inside ((d.space_eq k).le (Set.mem_iUnion₂.mpr ⟨s,hk,hx⟩))
  · intro hx
    obtain ⟨k,hk⟩ := reaches d.fg hx
    obtain ⟨s,hs,hx'⟩ := Set.mem_iUnion₂.mp ((d.space_eq k).ge
      (show x ∈ zone P G k from ⟨hx.1,fun g hg => (hk g hg).le⟩))
    exact Set.mem_iUnion₂.mpr ⟨s,Set.mem_iUnion.mpr ⟨k,hs⟩,hx'⟩

end Grid

variable {A B X : Type} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [T2Space A]
  [AddCommGroup B] [Module ℝ B]

lemma Grid.locallyFinite (d : Grid P G) (a : E →ᵃ[ℝ] A) (ac : Continuous a)
    (ai : Set.InjOn a P) {S : Set A} (hs : a '' region P G = S) :
    LocallyFinite (fun s : ↥((fun t : Finset E => t.image a) '' d.faces) =>
      {x : ↥S | x.val ∈ convexHull ℝ (s.val : Set A)}) := by
  intro x
  obtain ⟨y,hy,he⟩ := hs.ge x.property
  obtain ⟨k,hk⟩ := reaches d.fg hy
  let U := {z : E | ∀ g ∈ G, level k < g z}
  have ho : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    simpa only [Set.Finite.mem_toFinset] using isOpen_biInter_finset (s := d.fg.toFinset) (f := fun g => {z | level k < g z})
      (fun g _ => isOpen_lt continuous_const g.continuous_of_finiteDimensional)
  have hc := ((d.compact.diff ho).image ac).isClosed
  refine ⟨Subtype.val ⁻¹' (a '' (P \ U))ᶜ,
    (hc.isOpen_compl.preimage continuous_subtype_val).mem_nhds ?_, ?_⟩
  · rintro ⟨z,⟨hz,hz'⟩,ha⟩
    exact hz' ((ai hy.1 hz (he.trans ha.symm)) ▸ (show y ∈ U from hk))
  · apply Set.Finite.subset ((((d.arr k).finite.image (fun s => s.image a)).preimage
      Subtype.val_injective.injOn))
    rintro ⟨_,⟨s,hs,rfl⟩⟩ ⟨w,hw,hw'⟩
    change w.val ∈ convexHull ℝ (↑(s.image a) : Set A) at hw
    rw [Finset.coe_image,← a.image_convexHull] at hw
    obtain ⟨z,hz,ez⟩ := hw
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hs
    have hzp := (d.space_eq m).le (Set.mem_iUnion₂.mpr ⟨s,hm,hz⟩)
    have hu : z ∈ U := by
      by_contra hn
      exact hw' ⟨z,⟨hzp.1,hn⟩,ez⟩
    exact ⟨s,d.near hm hz hu,rfl⟩

lemma plOn (hp : Poly P) (hg : G.Finite) (a : E →ᵃ[ℝ] A) (b : E →ᵃ[ℝ] B)
    (ac : Continuous a) (ai : Set.InjOn a P) {D : Set X} {u : X → A} {w : X → B}
    (src : ∀ x ∈ D, ∃ z ∈ region P G, a z = u x ∧ b z = w x)
    (tgt : ∀ z ∈ region P G, a z ∈ u '' D) : PLOn D u w := by
  obtain ⟨d⟩ := grid_exists hp hg
  have hs : a '' region P G = u '' D := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr tgt) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he,_⟩ := src x hx
    exact ⟨z,hz,he⟩
  have mat (k) : MatchesHulls (d.arr k).mesh a := fun s _ => a.image_convexHull _
  have inj (k) : Set.InjOn a (space (d.arr k).mesh) :=
    ai.mono (fun _ h => ((d.space_eq k).le h).1)
  refine ⟨_,?_,?_,d.locallyFinite a ac ai hs,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hs
    exact (mat k).independent (inj k) hk
  · rw [Set.biUnion_image,← hs,← d.cover]
    simp only [Set.image_iUnion, Finset.coe_image,hull,a.image_convexHull]
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
    rw [Finset.coe_image,Finset.coe_image]
    exact (mat (max i j)).inter (inj _) (d.mono (le_max_left _ _) hi)
      (d.mono (le_max_right _ _) hj)
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hs
    have sub : hull s ⊆ P := fun _ h => ((d.space_eq k).le (in_space
      (show s ∈ (d.arr k).mesh.faces from hk) h)).1
    obtain ⟨L,hL⟩ := extendVertices ((mat k).independent (inj k) hk)
      (fun z => b (Function.invFunOn a P z))
    have eq : Set.EqOn (L.comp a) b (s : Set E) := by
      intro z hz
      rw [AffineMap.comp_apply, hL (Finset.mem_image_of_mem _ hz)]
      dsimp only
      rw [
        ai.leftInvOn_invFunOn (sub (subset_convexHull ℝ _ hz))]
    refine ⟨L,fun x hx hux => ?_⟩
    rw [Finset.coe_image,← a.image_convexHull] at hux
    obtain ⟨z,hz,ez⟩ := hux
    obtain ⟨y,hy,ey,ew⟩ := src x hx
    have e := ai hy.1 (sub hz) (ey.trans ez.symm)
    subst y
    rw [← ez,← ew]
    exact AffineMap.eqOn_affineSpan eq (convexHull_subset_affineSpan _ hz)

end Bands
end IndexGeometry.TOP08.Links

namespace IndexGeometry.TOP08.Links
open Structures Refinement SmoothManifolds.ModelData

lemma polyProd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {Q : Set F}
    (hp : Poly P) (hq : Poly Q) : Poly (P ×ˢ Q) := by
  obtain ⟨S,hS,rfl⟩ := hp
  obtain ⟨T,hT,rfl⟩ := hq
  refine ⟨(fun z : Finset E × Finset F => z.1 ×ˢ z.2) '' (S ×ˢ T),
    (hS.prod hT).image _,?_⟩
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨_,⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩,hz⟩ := Set.mem_iUnion₂.mp h
    simp only [hull,Finset.coe_product,convexHull_prod,Set.mem_prod] at hz
    exact ⟨Set.mem_iUnion₂.mpr ⟨s,hs,hz.1⟩,Set.mem_iUnion₂.mpr ⟨t,ht,hz.2⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t,ht,hy⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨s ×ˢ t,⟨(s,t),⟨hs,ht⟩,rfl⟩,?_⟩
    rw [hull,Finset.coe_product,convexHull_prod]
    exact ⟨hx,hy⟩

lemma compactInv {E A : Type} [TopologicalSpace E] [Nonempty E] [TopologicalSpace A]
    [T2Space A] {P : Set E} (hp : IsCompact P) {a : E → A}
    (ac : Continuous a) (ai : Set.InjOn a P) :
    ContinuousOn (Function.invFunOn a P) (a '' P) := by
  have := isCompact_iff_compactSpace.mp hp
  have bij : Set.BijOn a P (a '' P) := ⟨Set.mapsTo_image _ _,ai,Set.Subset.rfl⟩
  let e := bij.equiv a
  have ce : Continuous e := (ac.comp continuous_subtype_val).subtype_mk _
  let d := ce.homeoOfEquivCompactToT2
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (a '' P).domRestrict (Function.invFunOn a P) = Subtype.val ∘ d.symm := by
    ext x
    have eq : a (d.symm x).val = x.val := congrArg Subtype.val (d.apply_symm_apply x)
    change Function.invFunOn a P x.val = (d.symm x).val
    exact (congrArg (Function.invFunOn a P) eq.symm).trans (ai.leftInvOn_invFunOn (d.symm x).property)
  rw [h]
  exact continuous_subtype_val.comp d.symm.continuous

abbrev AmbientGraph (W : Type) (n : ℕ) := (W → ℝ) × Euclidean n
variable {V W : Type} [Fintype W] {n : ℕ} {K : Complex V} {v : V}
  {j : (W → ℝ) →ₗ[ℝ] (V → ℝ)}
def srcMap (j : (W → ℝ) →ₗ[ℝ] (V → ℝ)) (n : ℕ) : AmbientGraph W n →ᵃ[ℝ] (V → ℝ) :=
  j.toAffineMap.comp AffineMap.fst

def levelAt (j : (W → ℝ) →ₗ[ℝ] (V → ℝ)) (n : ℕ) (v : V) : AmbientGraph W n →ᵃ[ℝ] ℝ :=
  (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (srcMap j n)

def patchDom (K : Complex V) (v : V) := {x : ↥(realization K) | 0 < x.val v}

/-- Both projections are injective on the closed graph. The positive
vertex coordinate cuts out the open chart. On overlaps take pairs of
graph points with the same barycentric coordinates. -/
structure ChartGraph (K : Complex V) (v : V) (n : ℕ) (j : (W → ℝ) →ₗ[ℝ] (V → ℝ)) where
  P : Set (AmbientGraph W n)
  poly : Poly P
  inj : Set.InjOn (srcMap j n) P
  inj' : Set.InjOn Prod.snd P
  sub : ∀ z ∈ P, 0 < j z.1 v → j z.1 ∈ realization K
  onto : ∀ x ∈ patchDom K v, ∃ z ∈ P, j z.1 = x.val
  opened : IsOpen (Prod.snd '' {z ∈ P | 0 < j z.1 v})

namespace ChartGraph
variable (C : ChartGraph K v n j)

lemma continuous_src (j : (W → ℝ) →ₗ[ℝ] (V → ℝ)) (n : ℕ) : Continuous (srcMap j n) := by
  apply continuous_pi
  intro i
  exact (((LinearMap.proj i : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap).comp
    (srcMap j n)).continuous_of_finiteDimensional

def U := {z ∈ C.P | 0 < j z.1 v}

def lift (x : ↥(realization K)) := Function.invFunOn (srcMap j n) C.P x.val

lemma lift_of {x : ↥(realization K)} {z} (hz : z ∈ C.P) (he : j z.1 = x.val) :
    C.lift x = z := by
  unfold lift
  rw [← he]
  exact C.inj.leftInvOn_invFunOn hz

lemma lifted {x} (hx : x ∈ patchDom K v) : C.lift x ∈ C.U ∧ j (C.lift x).1 = x.val := by
  obtain ⟨z,hz,he⟩ := C.onto x hx
  rw [C.lift_of hz he]
  exact ⟨⟨hz,by rw [he]; exact hx⟩,he⟩

def target := {y : ModelSpace n .euclidean | y.val ∈ Prod.snd '' C.U}

def forward (x : ↥(realization K)) : ModelSpace n .euclidean :=
  ⟨(C.lift x).2,Set.mem_univ _⟩

def reverse (hv : {v} ∈ K.faces) (y : ModelSpace n .euclidean) : ↥(realization K) :=
  if h : y ∈ C.target then
    ⟨j (Function.invFunOn Prod.snd C.P y.val).1, by
      obtain ⟨z,hz,he⟩ := h
      rw [← he,C.inj'.leftInvOn_invFunOn hz.1]
      exact C.sub _ hz.1 hz.2⟩
  else vertex K v hv

lemma reverse_of (hv : {v} ∈ K.faces) {z} (hz : z ∈ C.U) {y : ModelSpace n .euclidean}
    (he : z.2 = y.val) : (C.reverse hv y).val = j z.1 := by
  have hy : y ∈ C.target := ⟨z,hz,he⟩
  simp only [reverse,dite_eq_left hy]
  rw [← he,C.inj'.leftInvOn_invFunOn hz.1]

def chart (hv : {v} ∈ K.faces) : CoordChart K n where
  toFun := C.forward
  invFun := C.reverse hv
  source := patchDom K v
  target := C.target
  map_source' x hx := ⟨C.lift x,(C.lifted hx).1,rfl⟩
  map_target' := by
    rintro y ⟨z,hz,he⟩
    change 0 < (C.reverse hv y).val v
    rw [C.reverse_of hv hz he]
    exact hz.2
  left_inv' x hx := Subtype.ext ((C.reverse_of hv (C.lifted hx).1
      (y := C.forward x) rfl).trans (C.lifted hx).2)
  right_inv' := by
    rintro y ⟨z,hz,he⟩
    apply Subtype.ext
    change (C.lift (C.reverse hv y)).2 = y.val
    rw [C.lift_of hz.1 (C.reverse_of hv hz he).symm,he]
  continuousOn_toFun := by
    have h : ContinuousOn C.lift (patchDom K v) := by
      apply (compactInv C.poly.compact (continuous_src j n) C.inj).comp
        continuous_subtype_val.continuousOn
      intro x hx
      exact C.onto x hx
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact h.snd
  continuousOn_invFun := by
    have h : ContinuousOn (fun y : ModelSpace n .euclidean =>
        Function.invFunOn Prod.snd C.P y.val) C.target := by
      apply (compactInv C.poly.compact continuous_snd C.inj').comp
        continuous_subtype_val.continuousOn
      rintro y ⟨z,hz,he⟩
      exact ⟨z,hz.1,he⟩
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ((continuous_src j n).comp_continuousOn h).congr ?_
    intro y hy
    simp only [Function.comp_apply,reverse,dite_eq_left hy]
    rfl
  open_source := isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  open_target := C.opened.preimage continuous_subtype_val

lemma from_U {z} (hz : z ∈ C.U) :
    ∃ x ∈ patchDom K v, j z.1 = x.val ∧ z.2 = (C.forward x).val := by
  let x : ↥(realization K) := ⟨j z.1,C.sub z hz.1 hz.2⟩
  refine ⟨x,hz.2,rfl,?_⟩
  change z.2 = (C.lift x).2
  rw [C.lift_of hz.1 (show j z.1 = x.val from rfl)]

lemma pl (hv : {v} ∈ K.faces) :
    PLOn (C.chart hv).source Subtype.val (fun x => (C.chart hv x).val) ∧
    PLOn (C.chart hv).source (fun x => (C.chart hv x).val) Subtype.val := by
  have eq : Bands.region C.P {levelAt j n v} = C.U := by
    ext z
    simp [Bands.region,U,levelAt,srcMap]
  constructor
  · refine Bands.plOn C.poly (Set.finite_singleton (levelAt j n v))
      (srcMap j n) AffineMap.snd (continuous_src j n) C.inj ?_ ?_
    · intro x hx
      exact ⟨C.lift x,eq.ge (C.lifted hx).1,(C.lifted hx).2,rfl⟩
    · intro z hz
      obtain ⟨x,hx,he,_⟩ := C.from_U (eq.le hz)
      exact ⟨x,hx,he.symm⟩
  · refine Bands.plOn C.poly (Set.finite_singleton (levelAt j n v))
      AffineMap.snd (srcMap j n) continuous_snd C.inj' ?_ ?_
    · intro x hx
      exact ⟨C.lift x,eq.ge (C.lifted hx).1,rfl,(C.lifted hx).2⟩
    · intro z hz
      obtain ⟨x,hx,_,he⟩ := C.from_U (eq.le hz)
      exact ⟨x,hx,he.symm⟩

variable {w : V} (D : ChartGraph K w n j)
def overlap := {z ∈ C.P ×ˢ D.P | z.1.1 = z.2.1}

lemma polyOverlap : Poly (C.overlap D) := by
  let A : (AmbientGraph W n × AmbientGraph W n) →ᵃ[ℝ] (W → ℝ) :=
    (AffineMap.fst.comp AffineMap.fst) - (AffineMap.fst.comp AffineMap.snd)
  have hp := polyProd C.poly D.poly
  have e : C.overlap D = (C.P ×ˢ D.P) ∩ A ⁻¹' {0} := by
    ext z
    change (_ ∧ z.1.1 = z.2.1) ↔ _ ∧ z.1.1 - z.2.1 = 0
    rw [sub_eq_zero]
  rw [e]
  apply inverseImage _ _ _ _ A
  · obtain ⟨T,ht,he⟩ := hp
    exact ⟨T,ht,he,fun _ _ => ⟨A,Set.eqOn_refl _ _⟩⟩
  · simpa [hull] using (poly_hull ({0} : Finset (W → ℝ)))

lemma change_pl (hj : Function.Injective j) (hv : {v} ∈ K.faces) (hw : {w} ∈ K.faces) :
    PLOn ((C.chart hv).source ∩ (D.chart hw).source)
      (fun x => (C.chart hv x).val) (fun x => (D.chart hw x).val) := by
  let a : (AmbientGraph W n × AmbientGraph W n) →ᵃ[ℝ] Euclidean n := AffineMap.snd.comp AffineMap.fst
  let b : (AmbientGraph W n × AmbientGraph W n) →ᵃ[ℝ] Euclidean n := AffineMap.snd.comp AffineMap.snd
  let G : Tests (AmbientGraph W n × AmbientGraph W n) :=
    {(levelAt j n v).comp AffineMap.fst, (levelAt j n w).comp AffineMap.snd}
  have inj : Set.InjOn a (C.overlap D) := by
    intro x hx y hy he
    have h := C.inj' hx.1.1 hy.1.1 he
    refine Prod.ext h (D.inj hx.1.2 hy.1.2 ?_)
    exact congrArg j (hx.2.symm.trans ((congrArg Prod.fst h).trans hy.2))
  have eq : ∀ z, z ∈ Bands.region (C.overlap D) G ↔ z ∈ C.overlap D ∧
      0 < j z.1.1 v ∧ 0 < j z.2.1 w := by
    intro z
    simp [G,Bands.region,levelAt,srcMap]
    tauto
  refine Bands.plOn (C.polyOverlap D) (show G.Finite by simp [G]) a b
    a.continuous_of_finiteDimensional inj ?_ ?_
  · rintro x ⟨hx,hy⟩
    obtain ⟨hc,he⟩ := C.lifted hx
    obtain ⟨hd,hf⟩ := D.lifted hy
    exact ⟨(C.lift x,D.lift x),(eq _).mpr ⟨⟨⟨hc.1,hd.1⟩,hj (he.trans hf.symm)⟩,
      hc.2,hd.2⟩,rfl,rfl⟩
  · intro z hz
    obtain ⟨hu,hx,hy⟩ := (eq z).mp hz
    obtain ⟨x,hx',he,ha⟩ := C.from_U (z := z.1) ⟨hu.1.1,hx⟩
    refine ⟨x,⟨hx',?_⟩,ha.symm⟩
    change 0 < x.val w
    rw [← he,hu.2]
    exact hy
end ChartGraph
end IndexGeometry.TOP08.Links
end

/-! ## Cone charts from spherical links -/

noncomputable section
open Classical Filter Topology SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.Links
open Structures Refinement

section PolyCones
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def joinPoint (p : E) (Q : Set E) := {z | z = p ∨ ∃ x ∈ Q, z ∈ segment ℝ p x}

lemma polyJoin (p : E) {Q : Set E} (h : Poly Q) : Poly (joinPoint p Q) := by
  obtain ⟨T,ht,rfl⟩ := h
  refine ⟨insert {p} (insert p '' T), (ht.image _).insert _, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨s,hs,hz⟩ := Set.mem_iUnion₂.mp hz
    rcases hs with rfl | ⟨s,hs,rfl⟩
    · exact Or.inl (by simpa [hull] using hz)
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact Or.inl (by simpa [hull] using hz)
    rw [hull,Finset.coe_insert,convexHull_insert (Finset.coe_nonempty.mpr hn)] at hz
    obtain ⟨_,rfl,x,hx,he⟩ := mem_convexJoin.mp hz
    exact Or.inr ⟨x,Set.mem_iUnion₂.mpr ⟨s,hs,hx⟩,he⟩
  · rintro (rfl|⟨x,hx,he⟩)
    · exact Set.mem_iUnion₂.mpr ⟨{z},Set.mem_insert _ _,by simp [hull]⟩
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨insert p s,Or.inr ⟨s,hs,rfl⟩,?_⟩
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))
      (hull_mono (Finset.subset_insert _ _) hx) he

lemma polyRange {V : Type} {S : Set (V → ℝ)} (hc : IsCompact S)
    {f : ↥S → E} (h : PLOn Set.univ Subtype.val f) : Poly (Set.range f) := by
  obtain ⟨T,_,he,hl,_,ha⟩ := h
  have hc' : CompactSpace ↥(Subtype.val '' (Set.univ : Set ↥S)) :=
    isCompact_iff_compactSpace.mp (by rwa [Set.image_univ,Subtype.range_coe])
  let U := {s : ↥T | {x : ↥(Subtype.val '' (Set.univ : Set ↥S)) |
      x.val ∈ convexHull ℝ (s.val : Set (V → ℝ))}.Nonempty}
  have hu : U.Finite := hl.finite_nonempty_of_compact
  choose! L hL using ha
  refine ⟨(fun s : ↥T => s.val.image (L s.val)) '' U,hu.image _,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨_,⟨s,_,rfl⟩,hy⟩ := Set.mem_iUnion₂.mp hy
    rw [hull,Finset.coe_image,← AffineMap.image_convexHull] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hm := he.le (Set.mem_iUnion₂.mpr ⟨s.val,s.property,hx⟩)
    obtain ⟨z,_,rfl⟩ := hm
    exact ⟨z,(hL _ s.property z trivial hx).symm⟩
  · rintro ⟨x,rfl⟩
    have hm : x.val ∈ Subtype.val '' (Set.univ : Set ↥S) := ⟨x,trivial,rfl⟩
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp (he.ge hm)
    refine Set.mem_iUnion₂.mpr ⟨s.image (L s),⟨⟨s,hs⟩,⟨⟨x.val,hm⟩,hx⟩,rfl⟩,?_⟩
    rw [hull,Finset.coe_image,← AffineMap.image_convexHull]
    exact ⟨x.val,hx,hL s hs x trivial hx⟩
end PolyCones

variable {n : ℕ}
def interiorModel (n : ℕ) : Set (Euclidean n) :=
  {y | y = 0 ∨ ∃ x ∈ Boundary n, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ y = r • direction n x}

lemma openInterior (n : ℕ) : IsOpen (interiorModel n) := by
  let H := fun y : Euclidean n => Fin.cons (α := fun _ => ℝ) 0 y
  let f := fun i (y : Euclidean n) => ∑ j, (H y j - H y i)
  have hc (i : Fin (n+1)) : Continuous (fun y => H y i) := by
    cases i using Fin.cases with
    | zero => simpa [H] using (continuous_const (X := Euclidean n) (y := (0:ℝ)))
    | succ i => simpa [H] using (continuous_apply i : Continuous fun y : Euclidean n => y i)
  have he : interiorModel n = ⋂ i, {y | f i y < 1} := by
    ext y
    rw [Set.mem_iInter]
    by_cases hz : y = 0
    · subst y
      have h0 (i) : H 0 i = 0 := by cases i using Fin.cases <;> simp [H]
      simp [interiorModel,f,h0]
    obtain ⟨x,hx,r,hr,rfl⟩ := direction_surj y hz
    have e (i) : H (r • direction n x) i = r * (x i - x 0) := by
      cases i using Fin.cases with
      | zero => simp [H]
      | succ i => simp [H,direction]
    obtain ⟨hp,hs,j,hj⟩ := boundary_iff.mp hx
    have hf (i) : f i (r • direction n x) = r - ∑ _k : Fin (n+1), r * x i := by
      unfold f
      simp only [e]
      simp_rw [show ∀ k, r * (x k - x 0) - r * (x i - x 0) = r * x k - r * x i by intro; ring]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,mul_one]
    constructor
    · rintro (h|⟨z,hz',t,ht,ht',eq⟩)
      · contradiction
      have hrt := (direction_eq hx hz' hr.le ht.le eq).1
      intro i
      change f i _ < 1
      rw [hf]
      exact lt_of_le_of_lt (sub_le_self _ (Finset.sum_nonneg fun _ _ => mul_nonneg hr.le (hp i)))
        (hrt ▸ ht')
    · intro h
      have a : f j (r • direction n x) < 1 := h j
      exact Or.inr ⟨x,hx,r,hr,by simpa [hf,hj] using a,rfl⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_finsetSum _ (fun j _ => (hc j).sub (hc i))) continuous_const

variable {V W : Type} [Fintype W] {K : Complex V} {v : V} {hv : {v} ∈ K.faces}

structure Labels (K : Complex V) (W : Type) where
  take : (V → ℝ) →ₗ[ℝ] (W → ℝ)
  put : (W → ℝ) →ₗ[ℝ] (V → ℝ)
  inj : Function.Injective put
  restore : ∀ x ∈ realization K, put (take x) = x

namespace Labels
variable (R : Labels K W) (H : PLHomeomorphism (link K v hv) (sphereBoundary n))

def tip (R : Labels K W) (hv : {v} ∈ K.faces) : AmbientGraph W n :=
  (R.take (vertex K v hv).val,0)

def rim (x : Links.Base hv) : AmbientGraph W n := (R.take x.val,direction n (H.val x).val)

def graph := joinPoint (R.tip (n := n) hv) (Set.range (R.rim H))

lemma poly (h : K.faces.Finite) : Poly (R.graph H) := by
  apply polyJoin
  have hl : (link K v hv).faces.Finite := h.subset (fun _ a => a.1)
  have hc := isCompact_iff_compactSpace.mpr (compactRealization hl)
  apply polyRange hc
  obtain ⟨T,hi,he,hf,hm,ha⟩ := H.property.1
  refine ⟨T,hi,he,hf,hm,?_⟩
  intro s hs
  obtain ⟨L,hL⟩ := ha s hs
  refine ⟨R.take.toAffineMap.prod ((direction n).toAffineMap.comp L),fun x hx hxs => ?_⟩
  exact Prod.ext rfl (congrArg (direction n) (hL x hx hxs))

lemma zero_mem : R.tip (n := n) hv ∈ R.graph H := Or.inl rfl

lemma on_ray (x : Links.Base hv) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ray (R.tip hv) (R.rim H x) t ∈ R.graph H :=
  Or.inr ⟨_,⟨x,rfl⟩,1-t,t,sub_nonneg.mpr ht',ht,by ring,rfl⟩

lemma split_ray {z} (hz : z ∈ R.graph H) :
    z = R.tip hv ∨ ∃ x : Links.Base hv, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      z = ray (R.tip hv) (R.rim H x) t := by
  rcases hz with h|⟨_,⟨x,rfl⟩,a,b,ha,hb,hab,rfl⟩
  · exact Or.inl h
  rcases hb.eq_or_lt with e | e
  · left
    rw [← e,show a = 1 by linarith,one_smul,zero_smul,add_zero]
  right
  exact ⟨x,b,e,by linarith,by rw [ray,show 1-b=a by linarith]⟩

omit [Fintype W] in
lemma tip_val (hv : {v} ∈ K.faces) :
    R.put (R.tip (n := n) hv).1 = (vertex K v hv).val :=
  R.restore _ (vertex K v hv).property

lemma ray_val (x : Links.Base hv) (t : ℝ) :
    R.put (ray (R.tip hv) (R.rim H x) t).1 =
      (1-t) • (vertex K v hv).val + t • x.val := by
  have hx : x.val ∈ realization K := by
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp x.property
    exact Set.mem_iUnion₂.mpr ⟨s,hs.1,hx⟩
  change R.put ((1-t) • R.take (vertex K v hv).val + t • R.take x.val) = _
  rw [map_add,map_smul,map_smul,R.restore _ hx,R.restore _ (vertex K v hv).property]

lemma ray_v (x : Links.Base hv) (t : ℝ) :
    R.put (ray (R.tip hv) (R.rim H x) t).1 v = 1-t := by
  simp [R.ray_val H x t,base_zero]

lemma ray_snd (x : Links.Base hv) (t : ℝ) :
    (ray (R.tip hv) (R.rim H x) t).2 = t • direction n (H.val x).val := by
  change (1-t) • (0 : Euclidean n) + _ = _
  rw [smul_zero,zero_add]
  rfl

lemma inj_src : Set.InjOn (srcMap R.put n) (R.graph H) := by
  intro z hz w hw e
  change R.put z.1 = R.put w.1 at e
  have ev := congrFun e v
  rcases R.split_ray H hz with rfl|⟨x,t,ht,_,rfl⟩ <;>
    rcases R.split_ray H hw with rfl|⟨y,u,hu,_,rfl⟩
  · rfl
  · rw [R.tip_val,vertex_self,R.ray_v] at ev; linarith
  · rw [R.tip_val,vertex_self,R.ray_v] at ev; linarith
  rw [R.ray_v,R.ray_v] at ev
  have et : u = t := by linarith
  subst u
  rw [R.ray_val,R.ray_val] at e
  have ex : x = y := Subtype.ext (smul_right_injective _ ht.ne' (add_left_cancel e))
  rw [ex]

lemma inj_snd : Set.InjOn Prod.snd (R.graph H) := by
  intro z hz w hw e
  rcases R.split_ray H hz with rfl|⟨x,t,ht,_,rfl⟩ <;>
    rcases R.split_ray H hw with rfl|⟨y,u,hu,_,rfl⟩
  · rfl
  · rw [R.ray_snd] at e
    exact (smul_ne_zero hu.ne' (direction_ne (H.val y).property) e.symm).elim
  · rw [R.ray_snd] at e
    exact (smul_ne_zero ht.ne' (direction_ne (H.val x).property) e).elim
  rw [R.ray_snd,R.ray_snd] at e
  obtain ⟨et,eq⟩ := direction_eq (H.val x).property (H.val y).property ht.le hu.le e
  have ex := H.val.injective (Subtype.ext (eq ht))
  rw [et,ex]

lemma sub_src {z} (hz : z ∈ R.graph H) : R.put z.1 ∈ realization K := by
  rcases R.split_ray H hz with rfl|⟨x,t,ht,ht',rfl⟩
  · rw [R.tip_val]; exact (vertex K v hv).property
  rw [R.ray_val]
  exact (SectionData.approach x ⟨t,ht.le,ht'⟩).property

lemma onto_src (x : ↥(realization K)) (hx : x ∈ patchDom K v) :
    ∃ z ∈ R.graph H, R.put z.1 = x.val := by
  by_cases he : x = vertex K v hv
  · exact ⟨_,R.zero_mem H,(R.tip_val hv).trans (congrArg Subtype.val he.symm)⟩
  let z : Punct hv := ⟨⟨x,not_le.mpr hx⟩,he⟩
  have ht : x.val v < 1 := height_lt hv z
  have hp : 0 < x.val v := hx
  refine ⟨_,R.on_ray H (project hv z) (sub_nonneg.mpr ht.le) (sub_le_self _ hp.le),?_⟩
  rw [R.ray_val,sub_sub_cancel,add_comm]
  exact congrArg (fun w : Punct hv => w.val.val.val) ((punctHomeo hv).left_inv z)

lemma image_open :
    Prod.snd '' {z ∈ R.graph H | 0 < R.put z.1 v} = interiorModel n := by
  ext y
  constructor
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    rcases R.split_ray H hz with rfl|⟨x,t,ht,_,rfl⟩
    · exact Or.inl rfl
    rw [R.ray_v] at hz'
    exact Or.inr ⟨_,(H.val x).property,t,ht,sub_pos.mp hz',R.ray_snd H x t⟩
  · rintro (rfl|⟨x,hx,t,ht,ht',rfl⟩)
    · exact ⟨_,⟨R.zero_mem H,by rw [R.tip_val,vertex_self]; norm_num⟩,rfl⟩
    let z := H.val.symm ⟨x,hx⟩
    refine ⟨_,⟨R.on_ray H z ht.le ht'.le,?_⟩,?_⟩
    · rw [R.ray_v]; exact sub_pos.mpr ht'
    rw [R.ray_snd]
    simp [z]

def model (h : K.faces.Finite) : ChartGraph K v n R.put where
  P := R.graph H
  poly := R.poly H h
  inj := R.inj_src H
  inj' := R.inj_snd H
  sub := fun _ hz _ => R.sub_src H hz
  onto := R.onto_src H
  opened := by rw [R.image_open H]; exact openInterior n

include R in
theorem atlas (h : K.faces.Finite) (hs : SphericalLinks K n) :
    CompactSpace ↥(realization K) ∧
    ∃ M : TopologicalManifold n .euclidean ↥(realization K),
      PLAtlas M.atlas ∧ PLTriangulation (patches M.atlas) K (Homeomorph.refl _) := by
  let C := fun v : {v : V // {v} ∈ K.faces} =>
    R.model (v := v.val) (hv := v.property) (hs v.val v.property).some h
  exact assemble h (fun v => (C v).chart v.property) (fun _ => rfl)
    (fun v => (C v).pl v.property)
    (fun v w => (C v).change_pl (C w) R.inj v.property w.property)
end Labels

def usedLabels (K : Complex V) : Labels K {v : V // {v} ∈ K.faces} where
  take := {
    toFun := fun x i => x i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  put := {
    toFun := fun x i => if h : {i} ∈ K.faces then x ⟨i,h⟩ else 0
    map_add' := by
      intro x y
      ext i
      by_cases h : {i} ∈ K.faces <;> simp [h]
    map_smul' := by
      intro a x
      ext i
      by_cases h : {i} ∈ K.faces <;> simp [h] }
  inj := by
    intro x y e
    ext i
    simpa [i.property] using congrFun e i.val
  restore := by
    intro x hx
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    ext i
    by_cases h : {i} ∈ K.faces
    · simp [h]
    have e := hx.2.1 i (fun hi => h (K.down hs (Finset.singleton_subset_iff.mpr hi)))
    simp [h,e]

theorem closedPL : Specs.IndexGeometry.TOP08.Links.closedPL := by
  intro V K h n hs
  have hf : {v : V | {v} ∈ K.faces}.Finite := h.preimage
    (f := fun v : V => ({v} : Finset V)) (by intro a _ b _ e; simpa using e)
  let : Fintype {v : V // {v} ∈ K.faces} := hf.fintype
  exact (usedLabels K).atlas h hs

end IndexGeometry.TOP08.Links
end
