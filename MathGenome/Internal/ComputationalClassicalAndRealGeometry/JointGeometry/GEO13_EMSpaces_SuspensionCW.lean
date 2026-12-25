import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces_SuspensionCW
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Topology
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open P202.Cellular

universe u

namespace JointGeometry.EMSpaces

section Collapse

variable {T Q : Type u} [TopologicalSpace T] [TopologicalSpace Q]
variable {q : T → Q} {B : Set T}

private theorem collapse_open_image (hq : IsQuotientMap q)
    (hf : ∀ x y, q x = q y → x = y ∨ (x ∈ B ∧ y ∈ B))
    {U : Set T} (hU : IsOpen U) (hs : B ⊆ U ∨ Disjoint U B) :
    IsOpen (q '' U) := by
  apply hq.isCoinducing.isOpen_preimage.mp
  convert hU using 1
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    rcases hf y x he with rfl | ⟨hyB, hxB⟩
    · exact hy
    · rcases hs with hs | hs
      · exact hs hxB
      · exact (Set.disjoint_left.mp hs hy hyB).elim
  · exact fun h => mem_image_of_mem q h

private theorem collapse_complement_embedding (hq : IsQuotientMap q)
    (hf : ∀ x y, q x = q y → x = y ∨ (x ∈ B ∧ y ∈ B))
    (hB : IsClosed B) : IsEmbedding (fun x : ↥(Bᶜ) => q x.1) := by
  refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hq.continuous.comp continuous_subtype_val) ?_ ?_).isEmbedding
  · intro x y h
    rcases hf x.1 y.1 h with hxy | hh
    · exact Subtype.ext hxy
    · exact (x.property hh.1).elim
  · intro U hU
    rw [image_comp q Subtype.val U]
    refine collapse_open_image (B := B) hq hf
      (hB.isOpen_compl.isOpenMap_subtype_val U hU) (Or.inr (Set.disjoint_left.mpr ?_))
    rintro _ ⟨x, _, rfl⟩ hx
    exact x.property hx

end Collapse

private abbrev suspensionProjection (X : BasedSpace.{u}) (a : I × X) : suspension X :=
  suspMk X a.1 a.2

private abbrev suspensionCollapsed (X : BasedSpace.{u}) : Set (I × X) :=
  {a | a.1 = 0 ∨ a.1 = 1 ∨ a.2 = X.point}

private theorem suspensionProjection_quotient (X : BasedSpace.{u}) :
    IsQuotientMap (suspensionProjection X) :=
  isQuotientMap_quot_mk

private theorem suspensionProjection_eq {X : BasedSpace.{u}} {a b : I × X}
    (h : suspensionProjection X a = suspensionProjection X b) :
    a = b ∨ (a ∈ suspensionCollapsed X ∧ b ∈ suspensionCollapsed X) := by
  let s : Setoid (I × X) :=
    ⟨fun x y => x = y ∨ (x ∈ suspensionCollapsed X ∧ y ∈ suspensionCollapsed X),
      ⟨fun _ => Or.inl rfl, fun h => h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ And.symm),
        by
          intro x y z hxy hyz
          rcases hxy with rfl | ⟨hx, hy⟩
          · exact hyz
          rcases hyz with rfl | ⟨_, hz⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hz⟩⟩⟩
  let f : suspension X → Quotient s :=
    Quot.lift (Quotient.mk s) (fun _ _ h => Quotient.sound (Or.inr h))
  exact Quotient.exact (congrArg f h)

private theorem suspensionCollapsed_closed (X : BasedSpace.{u}) [T2Space X] :
    IsClosed (suspensionCollapsed X) := by
  exact (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const))

private theorem suspension_hausdorff (X : BasedSpace.{u}) [T2Space X] :
    T2Space (suspension X) := by
  let q := suspensionProjection X
  have hq := suspensionProjection_quotient X
  have hf : ∀ a b, q a = q b → a = b ∨
      (a ∈ suspensionCollapsed X ∧ b ∈ suspensionCollapsed X) :=
    fun _ _ => suspensionProjection_eq
  -- The end faces and the marked track can be separated from any outside point
  -- by product neighborhoods in the cylinder.
  have sep (a b : I × X) (ha : a ∈ suspensionCollapsed X)
      (hb : b ∉ suspensionCollapsed X) :
      ∃ U V : Set (I × X), IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
        Disjoint U V ∧ suspensionCollapsed X ⊆ U ∧ Disjoint V (suspensionCollapsed X) := by
    have ht : b.1 ∉ ({0, 1} : Set I) := fun h => by
      rcases (mem_insert_iff.mp h) with h | h
      · exact hb (Or.inl h)
      · exact hb (Or.inr (Or.inl (mem_singleton_iff.mp h)))
    have hx : X.point ≠ b.2 := fun h => hb (Or.inr (Or.inr h.symm))
    obtain ⟨Uₓ, Vₓ, hUₓ, hVₓ, hp, hxV, hdₓ⟩ := t2_separation hx
    obtain ⟨Uₜ, Vₜ, hUₜ, hVₜ, hends, htV, hdₜ⟩ :=
      SeparatedNhds.of_isCompact_isCompact
          (((Set.finite_singleton _).insert _).isCompact)
          (isCompact_singleton (x := b.1))
          (Set.disjoint_singleton_right.mpr ht)
    let U : Set (I × X) := Uₜ ×ˢ univ ∪ univ ×ˢ Uₓ
    let V : Set (I × X) := Vₜ ×ˢ Vₓ
    have hBU : suspensionCollapsed X ⊆ U := by
      rintro ⟨t, x⟩ (h | h | h)
      · exact Or.inl ⟨hends (mem_insert_iff.mpr (Or.inl h)), mem_univ _⟩
      · exact Or.inl ⟨hends (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h))), mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, by rw [show x = X.point from h]; exact hp⟩
    have hd : Disjoint U V := by
      apply Set.disjoint_left.mpr
      rintro z (h | h) k
      · exact Set.disjoint_left.mp hdₜ h.1 k.1
      · exact Set.disjoint_left.mp hdₓ h.2 k.2
    exact ⟨U, V, (hUₜ.prod isOpen_univ).union (isOpen_univ.prod hUₓ),
      hVₜ.prod hVₓ, hBU ha, ⟨htV (mem_singleton _), hxV⟩, hd, hBU,
      hd.symm.mono_right hBU⟩
  have image_disjoint {U V : Set (I × X)} (hd : Disjoint U V)
      (hv : Disjoint V (suspensionCollapsed X)) : Disjoint (q '' U) (q '' V) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    rcases hf b a he with rfl | h
    · exact Set.disjoint_left.mp hd ha hb
    · exact Set.disjoint_left.mp hv hb h.1
  have sep_image (a b : I × X) (ha : a ∈ suspensionCollapsed X)
      (hb : b ∉ suspensionCollapsed X) :
      ∃ U V : Set (suspension X), IsOpen U ∧ IsOpen V ∧ q a ∈ U ∧ q b ∈ V ∧
        Disjoint U V := by
    obtain ⟨U,V,hU,hV,haU,hbV,hd,hBU,hVB⟩ := sep a b ha hb
    exact ⟨q '' U, q '' V, collapse_open_image hq hf hU (Or.inl hBU),
      collapse_open_image hq hf hV (Or.inr hVB), mem_image_of_mem _ haU,
      mem_image_of_mem _ hbV, image_disjoint hd hVB⟩
  refine ⟨?_⟩
  intro x y hxy
  obtain ⟨a,rfl⟩ := hq.surjective x
  obtain ⟨b,rfl⟩ := hq.surjective y
  by_cases ha : a ∈ suspensionCollapsed X
  · exact sep_image a b ha (fun hb => hxy (Quot.sound ⟨ha,hb⟩))
  by_cases hb : b ∈ suspensionCollapsed X
  · obtain ⟨V,U,hV,hU,hbV,haU,hd⟩ := sep_image b a hb ha
    exact ⟨U,V,hU,hV,haU,hbV,hd.symm⟩
  · obtain ⟨U,V,hU,hV,haU,hbV,hd⟩ := t2_separation (ne_of_apply_ne q hxy)
    let W : Set (I × X) := (suspensionCollapsed X)ᶜ
    have hW : IsOpen W := (suspensionCollapsed_closed X).isOpen_compl
    have hD (S : Set (I × X)) : Disjoint (S ∩ W) (suspensionCollapsed X) :=
      disjoint_compl_left.mono_left inter_subset_right
    exact ⟨q '' (U ∩ W), q '' (V ∩ W),
      collapse_open_image hq hf (hU.inter hW) (Or.inr (hD U)),
      collapse_open_image hq hf (hV.inter hW) (Or.inr (hD V)),
      mem_image_of_mem _ ⟨haU, ha⟩, mem_image_of_mem _ ⟨hbV, hb⟩,
      image_disjoint (hd.mono inter_subset_left inter_subset_left) (hD V)⟩

section QuotientCells

open P202.Topology.CellularApproximation (cellIndex_unique)

variable {T Q : Type u} [TopologicalSpace T] [TopologicalSpace Q] [CWStructure T]
variable (A : Subcomplex T) (q : T → Q) (p : Q)

private abbrev CollapseCell (n : ℕ) :=
  {c : Cell T n // c ∉ A.cells n} ⊕ PLift (n = 0)

@[instance_reducible] private def collapseCells (hq : Continuous q) : CellStructure Q where
  Cell := CollapseCell A
  characteristic n := fun
    | .inl c => (⟨q, hq⟩ : C(T, Q)).comp (characteristic T n c.1)
    | .inr _ => ContinuousMap.const _ p

private theorem collapse_openCell_old (hq : Continuous q) (n : ℕ)
    (c : {c : Cell T n // c ∉ A.cells n}) :
    let := collapseCells A q p hq
    openCell Q n (Sum.inl c) = q '' openCell T n c.1 :=
  range_comp q (interiorMap T n c.1)

private theorem collapse_openCell_point (hq : Continuous q) (n : ℕ) (h : PLift (n = 0)) :
    let := collapseCells A q p hq
    openCell Q n (Sum.inr h) = {p} := by
  let := collapseCells A q p hq
  change range (fun _ : OpenDisk n => p) = {p}
  let : Nonempty (OpenDisk n) := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩
  exact range_const

private theorem subcomplex_mem_of_cell (n : ℕ) (c : Cell T n) {x : T}
    (hx : x ∈ openCell T n c) : x ∈ A.carrier ↔ c ∈ A.cells n := by
  constructor
  · intro h
    obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp h
    have he : (⟨n,c⟩ : Σ n, Cell T n) = ⟨m,d.1⟩ := cellIndex_unique hx hd
    cases he
    exact d.2
  · intro hc
    exact mem_iUnion₂.mpr ⟨n,⟨c,hc⟩,hx⟩

private def collapseIndex (d : Σ n, Cell T n) : Σ n, CollapseCell A n := by
  classical
  exact if h : d.2 ∈ A.cells d.1 then ⟨0,.inr ⟨rfl⟩⟩ else ⟨d.1,.inl ⟨d.2,h⟩⟩

private theorem collapseIndex_dim_le (d : Σ n, Cell T n) :
    (collapseIndex A d).1 ≤ d.1 := by
  unfold collapseIndex
  split
  · exact Nat.zero_le _
  · exact le_rfl

private theorem collapseIndex_mem (hq : Continuous q)
    (hp : ∀ x ∈ A.carrier, q x = p) {x : T} (d : Σ n, Cell T n)
    (hx : x ∈ openCell T d.1 d.2) :
    let := collapseCells A q p hq
    q x ∈ openCell Q (collapseIndex A d).1 (collapseIndex A d).2 := by
  let := collapseCells A q p hq
  classical
  by_cases h : d.2 ∈ A.cells d.1
  · have hidx : collapseIndex A d = ⟨0, Sum.inr ⟨rfl⟩⟩ := by
      unfold collapseIndex
      split
      · rfl
      · contradiction
    rw [hidx]
    change q x ∈ openCell Q 0 (Sum.inr ⟨rfl⟩)
    rw [collapse_openCell_point A q p hq]
    exact mem_singleton_iff.mpr (hp x ((subcomplex_mem_of_cell A _ _ hx).mpr h))
  · have hidx : collapseIndex A d = ⟨d.1, Sum.inl ⟨d.2,h⟩⟩ := by
      unfold collapseIndex
      split
      · contradiction
      · rfl
    rw [hidx]
    change q x ∈ openCell Q d.1 (Sum.inl ⟨d.2,h⟩)
    rw [collapse_openCell_old A q p hq]
    exact mem_image_of_mem _ hx

omit [TopologicalSpace Q] in
private theorem collapse_point_fiber
    (hf : ∀ x y, q x = q y → x = y ∨ (x ∈ A.carrier ∧ y ∈ A.carrier))
    (hp : ∀ x ∈ A.carrier, q x = p) (hne : A.carrier.Nonempty) (x : T) :
    q x = p ↔ x ∈ A.carrier := by
  refine ⟨fun h => ?_, hp x⟩
  obtain ⟨a,ha⟩ := hne
  rcases hf x a (h.trans (hp a ha).symm) with rfl | h'
  · exact ha
  · exact h'.1

@[instance_reducible] private def quotientCWStructure [T2Space Q] (hq : IsQuotientMap q)
    (hf : ∀ x y, q x = q y → x = y ∨ (x ∈ A.carrier ∧ y ∈ A.carrier))
    (hp : ∀ x ∈ A.carrier, q x = p) (hne : A.carrier.Nonempty) : CWStructure Q := by
  classical
  letI S := collapseCells A q p hq.continuous
  have hpoint := collapse_point_fiber A q p hf hp hne
  have hEmb := collapse_complement_embedding hq hf (P202.Topology.subcomplexClosed A)
  have hOld n (c : {c : Cell T n // c ∉ A.cells n}) :
      openCell Q n (Sum.inl c) = q '' openCell T n c.1 :=
    collapse_openCell_old A q p hq.continuous _ _
  have hNew n (h : PLift (n = 0)) : openCell Q n (Sum.inr h) = {p} :=
    collapse_openCell_point A q p hq.continuous _ _
  have hRep d {x} (hx : x ∈ openCell T d.1 d.2) :
      q x ∈ openCell Q (collapseIndex A d).1 (collapseIndex A d).2 :=
    collapseIndex_mem A q p hq.continuous hp d hx
  refine P202.Topology.cwStructureOfWeak (X := Q) ?_ ?_ ?_ ?_ ?_ ?_
  · intro n c
    rcases c with c | h
    · let f : OpenDisk n → ↥(A.carrierᶜ) := fun x =>
        ⟨interiorMap T n c.1 x, fun hx =>
          c.2 ((subcomplex_mem_of_cell A n c.1 (mem_range_self x)).mp hx)⟩
      have hf' : IsEmbedding f :=
        (IsEmbedding.subtypeVal (p := fun x : T => x ∈ A.carrierᶜ)).of_comp_iff.mp
          (CWStructure.interior_embedding n c.1)
      exact hEmb.comp hf'
    · obtain rfl := h.down
      exact IsEmbedding.of_subsingleton _
  · intro d _ e _ hne'
    apply Set.disjoint_left.mpr
    intro z hd he
    change z ∈ openCell Q d.1 d.2 at hd
    change z ∈ openCell Q e.1 e.2 at he
    rcases d with ⟨n,c|hc⟩ <;> rcases e with ⟨m,d|hd'⟩
    · rw [hOld] at hd he
      obtain ⟨x,hx,rfl⟩ := hd
      obtain ⟨y,hy,hyx⟩ := he
      rcases hf y x hyx with rfl | h
      · apply hne'
        have hcd : (⟨n,c.1⟩ : Σ n, Cell T n) = ⟨m,d.1⟩ := cellIndex_unique hx hy
        obtain ⟨rfl,hcd⟩ := Sigma.mk.inj_iff.mp hcd
        have hcd' : c = d := Subtype.ext (eq_of_heq hcd)
        subst d
        rfl
      · exact c.2 ((subcomplex_mem_of_cell A n c.1 hx).mp h.2)
    · rw [hOld] at hd
      rw [hNew] at he
      obtain ⟨x,hx,heq⟩ := hd
      exact c.2 ((subcomplex_mem_of_cell A n c.1 hx).mp
        ((hpoint x).mp (heq.trans (mem_singleton_iff.mp he))))
    · rw [hNew] at hd
      rw [hOld] at he
      obtain ⟨x,hx,heq⟩ := he
      exact d.2 ((subcomplex_mem_of_cell A m d.1 hx).mp
        ((hpoint x).mp (heq.trans (mem_singleton_iff.mp hd))))
    · obtain rfl := hc.down
      obtain rfl := hd'.down
      exact hne' (congrArg (fun h : PLift (0 = 0) => (⟨0, Sum.inr h⟩ : Σ n, CollapseCell A n))
        (Subsingleton.elim hc hd'))
  · refine eq_univ_of_forall ?_
    intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    have hx : x ∈ ⋃ n, ⋃ c, openCell T n c := by rw [CWStructure.cover]; exact mem_univ _
    obtain ⟨n,c,hxc⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨_, _, hRep ⟨n,c⟩ hxc⟩
  · intro n c x _
    rcases c with c | h
    · have hx := CWStructure.boundary_lands n c.1 (mem_univ x)
      obtain ⟨m, hm, d, hd⟩ := by
        simpa only [skeletonLT, mem_iUnion, exists_prop] using hx
      have hlt := (collapseIndex_dim_le A ⟨m,d⟩).trans_lt hm
      exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨_, hRep ⟨m,d⟩ hd⟩⟩⟩
    · obtain rfl := h.down
      have hs : (x : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
      have hn := Metric.mem_sphere.mp x.property
      simp [hs] at hn
  · intro n c
    rcases c with c | h
    · obtain ⟨F,hF⟩ := CWStructure.closure_finite n c.1
      refine ⟨F.image (collapseIndex A), ?_⟩
      rintro _ ⟨x,rfl⟩
      obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp (hF (mem_range_self x))
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hd,hRep d hxd⟩
    · refine ⟨{⟨n,.inr h⟩}, ?_⟩
      rintro _ ⟨x,rfl⟩
      refine mem_iUnion₂.mpr ⟨⟨n,.inr h⟩, Finset.mem_singleton_self _, ?_⟩
      rw [hNew]
      exact mem_singleton _
  · -- On every collapsed characteristic disk the projection is constant.
    intro D
    constructor
    · exact fun h n c => h.preimage (characteristic Q n c).continuous
    · intro hD
      apply hq.isCoinducing.isClosed_preimage.mp
      apply (CWStructure.weak_topology (q ⁻¹' D)).mpr
      intro n c
      by_cases hc : c ∈ A.cells n
      · have hconst : ∀ x : Disk n, q (characteristic T n c x) = p := by
          intro x
          apply hp
          apply A.contains_closures n c hc
          rw [P202.Topology.closureOpenCell]
          exact mem_range_self x
        change IsClosed ((fun x => q (characteristic T n c x)) ⁻¹' D)
        simp only [hconst]
        by_cases h : p ∈ D
        · rw [preimage_const_of_mem h]
          exact isClosed_univ
        · rw [preimage_const_of_notMem h]
          exact isClosed_empty
      · exact hD n (.inl ⟨c,hc⟩)

end QuotientCells

open private suspensionCellSubcomplex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open private cellPartialEquiv cellPartialEquiv_open from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

open JointGeometry.SpaceCofibers (basedCellular)
open P202.Topology.CellularApproximation.Cylinder (cylinderCWStructure)

/-- Put the quotient cell structure on the adopted reduced suspension. -/
private def suspensionBasedCW (X : BasedCW.{u}) : BasedCW.{u} := by
  let C := basedCellular X
  letI := C.cellular
  letI := cylinderCWStructure C.toBasedSpace
  let Csub := suspensionCellSubcomplex C
  let A := Csub.choose
  have hA : A.carrier = suspensionCollapsed X.toBasedSpace := Csub.choose_spec
  let Y := suspension X.toBasedSpace
  let q := suspensionProjection X.toBasedSpace
  have hq : IsQuotientMap q := suspensionProjection_quotient X.toBasedSpace
  letI : T2Space X.toBasedSpace := X.hausdorff
  letI hY : T2Space Y := suspension_hausdorff X.toBasedSpace
  have hf (a b) (h : q a = q b) :
      a = b ∨ (a ∈ A.carrier ∧ b ∈ A.carrier) := by
    rw [hA]
    exact suspensionProjection_eq h
  have hp : ∀ a ∈ A.carrier, q a = Y.point := by
    rw [hA]
    exact fun _ ha => suspMk_eq_point ha
  have hne : A.carrier.Nonempty := by
    rw [hA]
    exact ⟨(0, X.point), Or.inl rfl⟩
  letI := quotientCWStructure A q Y.point hq hf hp hne
  let cells := cwComplexOfCellStructure Y.point
  refine ⟨Y,hY,cells,?_⟩
  refine ⟨Sum.inr ⟨rfl⟩, ?_⟩
  change Y.point ∈ cellPartialEquiv Y.point 0 (Sum.inr ⟨rfl⟩) '' Metric.ball 0 1
  rw [cellPartialEquiv_open, collapse_openCell_point A q Y.point hq.continuous]
  exact mem_singleton _

theorem suspension_hasBasedCWModel : Specs.Expected.suspension_hasBasedCWModel.{u} := by
  intro X
  let C := suspensionBasedCW X
  let f := BasedMap.id (suspension X.toBasedSpace)
  change ∃ (C : BasedCW.{u}) (f : BasedMap C.toBasedSpace (suspension X.toBasedSpace)),
    HasBasedInverse f
  refine ⟨C, f, f, ?_, ?_⟩
  all_goals
    have he : f.comp f = f := BasedMap.ext (fun _ => rfl)
    change (f.comp f).hom.HomotopicRel f.hom _
    rw [he]
    exact ContinuousMap.HomotopicRel.refl _

end JointGeometry.EMSpaces
