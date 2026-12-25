import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FiberGroups
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Topology CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs JointGeometry.SpaceCofibers.Specs

universe u

namespace JointGeometry.RelativeExcision.SuspensionPairs

open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- A based quotient whose only nontrivial fiber is the designated subspace. -/
structure CollapsesRange {A X Y : BasedSpace.{u}} (j : BasedMap A X)
    (q : BasedMap X Y) : Prop where
  isQuotientMap : Topology.IsQuotientMap q
  eq_iff (x y : X) : q x = q y ↔ x = y ∨ (x ∈ range j ∧ y ∈ range j)

theorem CollapsesRange.eq_point_iff {A X Y : BasedSpace.{u}} {j : BasedMap A X}
    {q : BasedMap X Y} (h : CollapsesRange j q) (x : X) :
    q x = Y.point ↔ x ∈ range j := by
  rw [← q.point_eq, h.eq_iff]
  have hp : X.point ∈ range j := ⟨A.point, j.point_eq⟩
  exact ⟨fun h => h.elim (fun e => e.symm ▸ hp) And.left, fun hx => Or.inr ⟨hx, hp⟩⟩

theorem suspMk_eq_iff (X : BasedSpace.{u}) (t s : I) (x y : X) :
    suspMk X t x = suspMk X s y ↔
      (t, x) = (s, y) ∨
        ((t = 0 ∨ t = 1 ∨ x = X.point) ∧ (s = 0 ∨ s = 1 ∨ y = X.point)) :=
  eq_collapse _ _ _

theorem suspMk_eq_point_iff (X : BasedSpace.{u}) (t : I) (x : X) :
    suspMk X t x = (suspension X).point ↔ t = 0 ∨ t = 1 ∨ x = X.point := by
  change suspMk X t x = suspMk X 0 X.point ↔ _
  rw [suspMk_eq_iff]
  exact ⟨fun h => h.elim (fun e => Or.inl (congrArg Prod.fst e)) And.left,
    fun h => Or.inr ⟨h, Or.inl rfl⟩⟩

theorem suspMap_isQuotientMap {X Y : BasedSpace.{u}} (q : BasedMap X Y)
    (hq : Topology.IsQuotientMap q) : Topology.IsQuotientMap (suspMap q) := by
  have hprod : Topology.IsQuotientMap (fun p : I × X => (p.1, q p.2)) :=
    (Homeomorph.prodComm Y I).isQuotientMap.comp
      ((P202.Topology.quotientProductInterval q hq).comp
        (Homeomorph.prodComm I X).isQuotientMap)
  have hX : Topology.IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) :=
    isQuotientMap_quot_mk
  have hY : Topology.IsQuotientMap (fun p : I × Y => suspMk Y p.1 p.2) :=
    isQuotientMap_quot_mk
  have hcomp : Topology.IsQuotientMap ((suspMap q) ∘ (fun p : I × X => suspMk X p.1 p.2)) :=
    hY.comp hprod
  exact hX.of_comp_isQuotientMap hcomp

/-- Reduced suspension commutes with collapsing the designated subspace.
This states the quotient property for the actual suspended map. -/
theorem CollapsesRange.suspend {A X Y : BasedSpace.{u}} {j : BasedMap A X}
    {q : BasedMap X Y} (h : CollapsesRange j q) : CollapsesRange (suspMap j) (suspMap q) where
  isQuotientMap := suspMap_isQuotientMap q h.isQuotientMap
  eq_iff := by
    have hqj (z : suspension A) : suspMap q (suspMap j z) = (suspension Y).point := by
      refine Quot.inductionOn z ?_
      rintro ⟨t, a⟩
      exact (suspMk_eq_point_iff Y _ _).mpr (Or.inr (Or.inr
        ((h.eq_point_iff _).mpr ⟨a, rfl⟩)))
    have fiber_eq (z : suspension X) :
        suspMap q z = (suspension Y).point ↔ z ∈ range (suspMap j) := by
      constructor
      · refine Quot.inductionOn z ?_
        rintro ⟨t, x⟩ hx
        have hx' : t = 0 ∨ t = 1 ∨ q x = Y.point := (suspMk_eq_point_iff Y _ _).mp hx
        rcases hx' with ht | ht | hp
        · exact ⟨(suspension A).point,
            (suspMap j).point_eq.trans (suspMk_eq_point (Or.inl ht)).symm⟩
        · exact ⟨(suspension A).point,
            (suspMap j).point_eq.trans (suspMk_eq_point (Or.inr (Or.inl ht))).symm⟩
        · obtain ⟨a, rfl⟩ := (h.eq_point_iff x).mp hp
          exact ⟨suspMk A t a, rfl⟩
      · rintro ⟨z, rfl⟩
        exact hqj z
    intro x y
    refine ⟨?_, ?_⟩
    · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
      obtain ⟨t, a⟩ := a
      obtain ⟨s, b⟩ := b
      intro he
      change suspMk Y t (q a) = suspMk Y s (q b) at he
      rcases (suspMk_eq_iff Y t s (q a) (q b)).mp he with e | ⟨ha, hb⟩
      · have ht := congrArg Prod.fst e
        change t = s at ht
        subst s
        rcases (h.eq_iff a b).mp (congrArg Prod.snd e) with rfl | ⟨ha, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨(fiber_eq _).mp (suspMk_eq_point (Or.inr (Or.inr
            ((h.eq_point_iff _).mpr ha)))), (fiber_eq _).mp (suspMk_eq_point
            (Or.inr (Or.inr ((h.eq_point_iff _).mpr hb))))⟩
      · exact Or.inr ⟨(fiber_eq _).mp (suspMk_eq_point ha), (fiber_eq _).mp (suspMk_eq_point hb)⟩
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · exact ((fiber_eq x).mpr hx).trans ((fiber_eq y).mpr hy).symm

theorem quotientMap_collapsesRange {X : BasedCW.{u}} (A : BasedPair X) :
    CollapsesRange (inclusion A) (quotientMap A) where
  isQuotientMap :=
    P202.GoodPairQuotient.quotientProjection_isQuotientMap (pair A)
  eq_iff x y := by
    have hr : range (inclusion A) = (A.subcomplex : Set X.toBasedSpace) :=
      Subtype.range_coe
    rw [hr]
    exact Quotient.eq''

theorem iteratedSuspQuotientMap_collapsesRange {X : BasedCW.{u}} (A : BasedPair X) (k : ℕ) :
    CollapsesRange (iteratedSuspMap (inclusion A) k) (iteratedSuspMap (quotientMap A) k) := by
  induction k with
  | zero => exact quotientMap_collapsesRange A
  | succ k ih => exact ih.suspend


open P202Specs.GoodPairQuotient in
/-- The quotient comparison preserves the map from the ambient space. -/
def CollapsesRange.quotientHomeomorph {A X Y : BasedSpace.{u}} {j : BasedMap A X}
    {q : BasedMap X Y} (h : CollapsesRange j q) :
    quotientSpace (⟨X.space, range j⟩ : JointGeometry.Homology.Specs.Pair) ≃ₜ Y := by
  let P : JointGeometry.Homology.Specs.Pair := ⟨X.space, range j⟩
  let f : quotientSpace P → Y :=
    Quotient.lift q (fun x y hxy => (h.eq_iff x y).2 hxy)
  have hf (x : X) : f (quotientProjection P x) = q x := rfl
  have hi : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y hxy => ?_)
    exact Quotient.sound ((h.eq_iff x y).mp hxy)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := h.isQuotientMap.surjective y
    exact ⟨quotientProjection P x, rfl⟩
  have hproj := P202.GoodPairQuotient.quotientProjection_isQuotientMap P
  have hcomp : Topology.IsQuotientMap (f ∘ quotientProjection P) := h.isQuotientMap
  have hq := hproj.of_comp_isQuotientMap hcomp
  exact (Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorph
    (fun _ => hq.isCoinducing.isOpen_preimage)

open P202Specs.GoodPairQuotient in
@[simp] theorem CollapsesRange.quotientHomeomorph_apply {A X Y : BasedSpace.{u}} {j : BasedMap A X}
    {q : BasedMap X Y} (h : CollapsesRange j q) (x : X) :
    h.quotientHomeomorph (quotientProjection (⟨X.space, range j⟩ :
      JointGeometry.Homology.Specs.Pair) x) = q x := rfl

private def collapsedCylinder (X : BasedSpace.{u}) : Set (I × X) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point}

private theorem collapsedCylinder_closed (X : BasedSpace.{u}) [T1Space X] :
    IsClosed (collapsedCylinder X) :=
  (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_singleton (x := X.point)).preimage continuous_snd))

private def suspensionProjection (X : BasedSpace.{u}) (p : I × X) : suspension X :=
  suspMk X p.1 p.2

private theorem suspensionProjection_preimage_image (X : BasedSpace.{u})
    (S : Set (I × X)) :
    suspensionProjection X ⁻¹' (suspensionProjection X '' S) =
      S ∪ (collapsedCylinder X ∩ {_p | (S ∩ collapsedCylinder X).Nonempty}) := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨⟨s, y⟩, hy, he⟩
    rcases (suspMk_eq_iff X s t y x).mp he with e | ⟨hc, hd⟩
    · exact Or.inl (e ▸ hy)
    · exact Or.inr ⟨hd, ⟨(s, y), hy, hc⟩⟩
  · rintro (h | ⟨hd, ⟨⟨s, y⟩, hy, hc⟩⟩)
    · exact mem_preimage.mpr (mem_image_of_mem _ h)
    · exact ⟨(s, y), hy, (suspMk_eq_iff X s t y x).2 (Or.inr ⟨hc, hd⟩)⟩

private theorem suspensionProjection_closedMap (X : BasedSpace.{u}) [T1Space X] :
    IsClosedMap (suspensionProjection X) := by
  intro S hS
  apply (isQuotientMap_quot_mk (r := collapseRel (· ∈ collapsedCylinder X))).isClosed_preimage.mp
  change IsClosed (suspensionProjection X ⁻¹' (suspensionProjection X '' S))
  rw [suspensionProjection_preimage_image]
  exact hS.union ((collapsedCylinder_closed X).inter isClosed_const)

theorem suspMap_closedEmbedding {A X : BasedSpace.{u}} [T1Space X] (j : BasedMap A X)
    (hj : IsClosedEmbedding j) : IsClosedEmbedding (suspMap j) := by
  have hprod : IsClosedEmbedding (fun p : I × A => (p.1, j p.2)) :=
    IsClosedEmbedding.id.prodMap hj
  have hp : ∀ (a : A), j a = X.point ↔ a = A.point := by
    intro a
    rw [← j.point_eq]
    exact hj.injective.eq_iff
  have hinj : Function.Injective (suspMap j) := by
    intro x y
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => ?_))
    obtain ⟨t, a⟩ := p
    obtain ⟨s, b⟩ := q
    intro h
    change suspMk X t (j a) = suspMk X s (j b) at h
    exact (suspMk_eq_iff A t s a b).mpr ((suspMk_eq_iff X t s (j a) (j b)).mp h |>.imp
      (fun h => hprod.injective h)
      (fun ⟨ha, hb⟩ => ⟨by simpa only [hp] using ha, by simpa only [hp] using hb⟩))
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (suspMap j).hom.continuous hinj
  intro S hS
  let T := suspensionProjection A ⁻¹' S
  have hT : IsClosed T := hS.preimage (continuous_suspMk A)
  have he : suspMap j '' S =
      suspensionProjection X '' ((fun p : I × A => (p.1, j p.2)) '' T) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      exact ⟨(p.1, j p.2), ⟨p, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨suspensionProjection A p, hp, rfl⟩
  rw [he]
  exact suspensionProjection_closedMap X _ (hprod.isClosedMap T hT)

open JointGeometry.SpaceCofibers.Specs.ConeGeometry in
theorem suspension_pathConnected (X : BasedSpace.{u}) :
    PathConnectedSpace (suspension X) := by
  let := JointGeometry.SpaceCofibers.ConeGeometry.coneContractible X
  apply Function.Surjective.pathConnectedSpace (f := toSuspension X) ?_
    (toSuspension X).hom.continuous
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨t, x⟩
  exact ⟨coneMk X (t, x), rfl⟩

theorem iteratedSuspension_pathConnected (X : BasedSpace.{u}) {k : ℕ} (hk : 0 < k) :
    PathConnectedSpace (iteratedSuspension X k) := by
  cases k with
  | zero => omega
  | succ k => exact suspension_pathConnected _

private theorem suspensionProjection_fiber (X : BasedSpace.{u}) (p : I × X)
    (hp : p ∉ collapsedCylinder X) :
    suspensionProjection X ⁻¹' {suspensionProjection X p} = {p} := by
  ext z
  exact ⟨fun h => ((suspMk_eq_iff X z.1 p.1 z.2 p.2).mp h).resolve_right
    (fun hz => hp hz.2), fun h => congrArg (suspensionProjection X) h⟩

theorem suspension_t2 (X : BasedSpace.{u}) [T2Space X] : T2Space (suspension X) := by
  constructor
  intro x y hxy
  let q := suspensionProjection X
  have hs : Function.Surjective q := Quot.mk_surjective
  have transfer {x y : suspension X} {U V : Set (I × X)}
      (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
      (hx : q ⁻¹' {x} ⊆ U) (hy : q ⁻¹' {y} ⊆ V) :
      ∃ u v : Set (suspension X), IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧
        Disjoint u v := by
    refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ,
      (suspensionProjection_closedMap X _ hU.isClosed_compl).isOpen_compl,
      (suspensionProjection_closedMap X _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨p, hp, e⟩
      exact hp (hx e)
    · rintro ⟨p, hp, e⟩
      exact hp (hy e)
    · refine Set.disjoint_left.mpr (fun z hz hw => ?_)
      obtain ⟨p, rfl⟩ := hs z
      exact Set.disjoint_left.mp hUV (not_not.mp (fun hp => hz ⟨p, hp, rfl⟩))
        (not_not.mp (fun hp => hw ⟨p, hp, rfl⟩))
  have sepPoint (p : I × X) (hp : p ∉ collapsedCylinder X) :
      ∃ u v : Set (suspension X), IsOpen u ∧ IsOpen v ∧ q p ∈ u ∧
        (suspension X).point ∈ v ∧ Disjoint u v := by
    have ht : p.1 ∉ ({0, 1} : Set I) := by
      intro h
      exact hp (by simpa [collapsedCylinder, or_assoc] using
        (Or.inl h : p.1 ∈ ({0, 1} : Set I) ∨ p.2 = X.point))
    have ha : p.2 ≠ X.point := fun e => hp (Or.inr (Or.inr e))
    obtain ⟨U, hU, hu, hUc⟩ := normal_exists_closure_subset
      (s := ({p.1} : Set I)) (t := ({0, 1} : Set I)ᶜ)
      isClosed_singleton ((isClosed_singleton.union (isClosed_singleton (x := (1 : I)))).isOpen_compl)
      (singleton_subset_iff.mpr ht)
    obtain ⟨V, W, hV, hW, hv, hw, hVW⟩ := t2_separation ha
    refine transfer (hU.prod hV) (isClosed_closure.prod hW.isClosed_compl).isOpen_compl
      (Set.disjoint_left.mpr (fun z hz hz' => hz'
        ⟨subset_closure hz.1, fun hzW => Set.disjoint_left.mp hVW hz.2 hzW⟩)) ?_ ?_
    · rw [suspensionProjection_fiber X p hp]
      exact singleton_subset_iff.mpr ⟨hu rfl, hv⟩
    · intro z hz h
      rcases (suspMk_eq_point_iff X z.1 z.2).mp hz with ht₀ | ht₁ | ha
      · exact hUc h.1 (by simp [ht₀])
      · exact hUc h.1 (by simp [ht₁])
      · exact h.2 (ha.symm ▸ hw)
  obtain ⟨p, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  classical
  by_cases hp : p ∈ collapsedCylinder X
  · have e : q p = (suspension X).point := suspMk_eq_point hp
    have hb : b ∉ collapsedCylinder X := fun hb => hxy (e.trans (suspMk_eq_point hb).symm)
    obtain ⟨U, V, hU, hV, hu, hv, hUV⟩ := sepPoint b hb
    exact ⟨V, U, hV, hU, e.symm ▸ hv, hu, hUV.symm⟩
  by_cases hb : b ∈ collapsedCylinder X
  · have e : q b = (suspension X).point := suspMk_eq_point hb
    obtain ⟨U, V, hU, hV, hu, hv, hUV⟩ := sepPoint p hp
    exact ⟨U, V, hU, hV, hu, e.symm ▸ hv, hUV⟩
  obtain ⟨U, V, hU, hV, hu, hv, hUV⟩ := t2_separation (fun e : p = b => hxy (congrArg q e))
  apply transfer hU hV hUV
  · rw [suspensionProjection_fiber X p hp]
    exact singleton_subset_iff.mpr hu
  · rw [suspensionProjection_fiber X b hb]
    exact singleton_subset_iff.mpr hv


private theorem suspensionProjection_image_isOpen (X : BasedSpace.{u})
    {S : Set (I × X)} (hS : IsOpen S) (h : Disjoint S (collapsedCylinder X)) :
    IsOpen (suspensionProjection X '' S) := by
  apply (isQuotientMap_quot_mk (r := collapseRel (· ∈ collapsedCylinder X))).isOpen_preimage.mp
  change IsOpen (suspensionProjection X ⁻¹' (suspensionProjection X '' S))
  rw [suspensionProjection_preimage_image]
  have hnone : ¬ (S ∩ collapsedCylinder X).Nonempty := by
    rw [h.inter_eq]
    exact not_nonempty_empty
  simpa [hnone] using hS

private theorem suspensionProjection_openEmbedding (X : BasedSpace.{u}) [T1Space X] :
    IsOpenEmbedding (fun p : ↥((collapsedCylinder X)ᶜ) => suspensionProjection X p.val) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_suspMk X).comp continuous_subtype_val)
  · intro x y he
    apply Subtype.ext
    exact ((suspMk_eq_iff X x.val.1 y.val.1 x.val.2 y.val.2).mp he).resolve_right
      (fun h => x.property h.1)
  · intro S hS
    change IsOpen ((suspensionProjection X ∘ Subtype.val) '' S)
    simpa only [image_image, Function.comp_def] using suspensionProjection_image_isOpen X
      ((collapsedCylinder_closed X).isOpen_compl.isOpenMap_subtype_val _ hS)
      (Set.disjoint_left.mpr (by rintro _ ⟨p, _, rfl⟩ hp; exact p.property hp))

section CylinderCells

open P202.Cellular
open P202.Topology.CellularApproximation.Cylinder
open JointGeometry.SpaceCofibers (basedCellular cwStructure toP202Subcomplex)
open private suspensionCellSubcomplex cylinderEnds diskChart diskChart_ball diskChart_closedBall
  diskChart_sphere from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

variable (X : BasedCW.{u})

local instance : Topology.CWComplex (univ : Set X.toBasedSpace) := X.cells
local instance : CWStructure X.toBasedSpace := cwStructure X
local instance : CWStructure (I × X.toBasedSpace) := cylinderCWStructure X.toBasedSpace

private def collapsedSubcomplex : P202.Cellular.Subcomplex (I × X.toBasedSpace) :=
  (suspensionCellSubcomplex (basedCellular X)).choose

private theorem collapsedSubcomplex_carrier :
    (collapsedSubcomplex X).carrier = collapsedCylinder X.toBasedSpace :=
  (suspensionCellSubcomplex (basedCellular X)).choose_spec

private abbrev suspendedCell (n : ℕ) : Type u :=
  (PLift (n = 0)) ⊕ {c : Cell (I × X.toBasedSpace) n //
    c ∉ (collapsedSubcomplex X).cells n}

private def suspendedCharacteristic (n : ℕ) :
    suspendedCell X n → C(Disk n, suspension X.toBasedSpace)
  | Sum.inl _ => ContinuousMap.const _ (suspension X.toBasedSpace).point
  | Sum.inr c => (⟨suspensionProjection X.toBasedSpace, continuous_suspMk _⟩ :
      C(I × X.toBasedSpace, suspension X.toBasedSpace)).comp (characteristic _ n c.val)

@[instance_reducible] private def suspendedCellStructure : CellStructure (suspension X.toBasedSpace) where
  Cell := suspendedCell X
  characteristic := suspendedCharacteristic X

local instance : CellStructure (suspension X.toBasedSpace) := suspendedCellStructure X

private theorem suspendedOpenCell_inr (n : ℕ)
    (c : {c : Cell (I × X.toBasedSpace) n // c ∉ (collapsedSubcomplex X).cells n}) :
    openCell (suspension X.toBasedSpace) n (Sum.inr c) =
      suspensionProjection X.toBasedSpace '' openCell (I × X.toBasedSpace) n c.val := by
  exact range_comp (suspensionProjection X.toBasedSpace) (interiorMap _ n c.val)

private theorem suspendedOpenCell_inl (n : ℕ) (h : PLift (n = 0)) :
    openCell (suspension X.toBasedSpace) n (Sum.inl h) =
      {(suspension X.toBasedSpace).point} := by
  let : Nonempty (OpenDisk n) := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩
  exact range_const

private theorem interior_outside (n : ℕ)
    (c : {c : Cell (I × X.toBasedSpace) n // c ∉ (collapsedSubcomplex X).cells n})
    {p : I × X.toBasedSpace} (hp : p ∈ openCell (I × X.toBasedSpace) n c.val) :
    p ∉ collapsedCylinder X.toBasedSpace := by
  intro h
  rw [← collapsedSubcomplex_carrier X] at h
  obtain ⟨m, d, hd⟩ := mem_iUnion₂.mp h
  have he := P202.Topology.CellularApproximation.cellIndex_unique
    (d := ⟨n, c.val⟩) (e := ⟨m, d.val⟩) hp hd
  exact c.property ((congrArg (fun k : Σ n, Cell (I × X.toBasedSpace) n =>
    k.2 ∈ (collapsedSubcomplex X).cells k.1) he).mpr d.property)

private theorem suspendedInterior_embedding (n : ℕ) (c : suspendedCell X n) :
    IsEmbedding (interiorMap (suspension X.toBasedSpace) n c) := by
  rcases c with h | c
  · obtain ⟨rfl⟩ := h
    exact IsEmbedding.of_subsingleton _
  · let f : OpenDisk n → ↥((collapsedCylinder X.toBasedSpace)ᶜ) :=
      fun p => ⟨interiorMap _ n c.val p, interior_outside X n c (mem_range_self p)⟩
    have hf : IsEmbedding f :=
      (IsEmbedding.subtypeVal.of_comp_iff (f := f)).mp (CWStructure.interior_embedding n c.val)
    exact (suspensionProjection_openEmbedding X.toBasedSpace).isEmbedding.comp hf

private def baseCell : suspendedCell X 0 := Sum.inl ⟨rfl⟩

private def projectCell (d : Σ n, Cell (I × X.toBasedSpace) n) :
    Σ n, suspendedCell X n := by
  classical
  exact if h : d.2 ∈ (collapsedSubcomplex X).cells d.1 then ⟨0, baseCell X⟩
    else ⟨d.1, Sum.inr ⟨d.2, h⟩⟩

private theorem projectCell_dim (d : Σ n, Cell (I × X.toBasedSpace) n) :
    (projectCell X d).1 ≤ d.1 := by
  classical
  unfold projectCell
  split <;> simp

private theorem projection_mem_projectCell (d : Σ n, Cell (I × X.toBasedSpace) n)
    {p : I × X.toBasedSpace} (hp : p ∈ openCell _ d.1 d.2) :
    suspensionProjection X.toBasedSpace p ∈
      openCell (suspension X.toBasedSpace) (projectCell X d).1 (projectCell X d).2 := by
  classical
  by_cases h : d.2 ∈ (collapsedSubcomplex X).cells d.1
  · have hh : projectCell X d = ⟨0, baseCell X⟩ := by
      unfold projectCell
      split
      · rfl
      · contradiction
    rw [hh, baseCell, suspendedOpenCell_inl]
    apply suspMk_eq_point
    change p ∈ collapsedCylinder X.toBasedSpace
    rw [← collapsedSubcomplex_carrier X]
    exact mem_iUnion₂.mpr ⟨d.1, ⟨d.2, h⟩, hp⟩
  · have hh : projectCell X d = ⟨d.1, Sum.inr ⟨d.2, h⟩⟩ := by
      unfold projectCell
      split
      · contradiction
      · rfl
    rw [hh, suspendedOpenCell_inr]
    exact mem_image_of_mem _ hp

private theorem suspendedCells_cover :
    ⋃ (n : ℕ) (c : suspendedCell X n), openCell (suspension X.toBasedSpace) n c = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨p, rfl⟩ := Quot.exists_rep z
  have hp : p ∈ ⋃ (n : ℕ) (c : Cell (I × X.toBasedSpace) n), openCell _ n c := by
    rw [CWStructure.cover]
    trivial
  obtain ⟨n, c, hpc⟩ := mem_iUnion₂.mp hp
  exact mem_iUnion₂.mpr ⟨(projectCell X ⟨n, c⟩).1, (projectCell X ⟨n, c⟩).2,
    projection_mem_projectCell X ⟨n, c⟩ hpc⟩

private theorem suspendedCells_disjoint :
    (univ : Set (Σ n, suspendedCell X n)).PairwiseDisjoint
      (fun d => openCell (suspension X.toBasedSpace) d.1 d.2) := by
  intro ⟨n, c⟩ _ ⟨m, d⟩ _ hne
  simp only [Function.onFun] 
  rcases c with h | c <;> rcases d with h' | d
  · obtain ⟨rfl⟩ := h
    obtain ⟨rfl⟩ := h'
    exact (hne rfl).elim
  · rw [suspendedOpenCell_inl, suspendedOpenCell_inr]
    refine Set.disjoint_left.mpr ?_
    rintro _ rfl ⟨p, hp, hq⟩
    exact interior_outside X m d hp ((suspMk_eq_point_iff _ _ _).mp hq)
  · rw [suspendedOpenCell_inl, suspendedOpenCell_inr]
    refine Set.disjoint_right.mpr ?_
    rintro _ rfl ⟨p, hp, hq⟩
    exact interior_outside X n c hp ((suspMk_eq_point_iff _ _ _).mp hq)
  · rw [suspendedOpenCell_inr, suspendedOpenCell_inr]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨r, hr, he⟩
    have hpr := ((suspMk_eq_iff X.toBasedSpace r.1 p.1 r.2 p.2).mp he).resolve_right
      (fun hh => interior_outside X m d hr hh.1)
    change r = p at hpr
    subst r
    have hc := P202.Topology.CellularApproximation.cellIndex_unique
      (d := ⟨n, c.val⟩) (e := ⟨m, d.val⟩) hp hr
    have hh := congrArg (projectCell X) hc
    classical
    exact hne (by simpa [projectCell, c.property, d.property] using hh)

private theorem suspendedCells_boundary (n : ℕ) (c : suspendedCell X n) :
    MapsTo (boundaryMap (suspension X.toBasedSpace) n c) univ
      (skeletonLT (suspension X.toBasedSpace) n) := by
  intro z _
  rcases c with h | c
  · obtain ⟨rfl⟩ := h
    have hnorm : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    have : z.val = 0 := Subsingleton.elim _ _
    simp [this] at hnorm
  · have hz := CWStructure.boundary_lands n c.val (mem_univ z)
    obtain ⟨m, hm, d, hd⟩ : ∃ m, ∃ _ : m < n, ∃ d : Cell (I × X.toBasedSpace) m,
        boundaryMap _ n c.val z ∈ openCell _ m d := by
      simpa only [skeletonLT, mem_iUnion] using hz
    refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨
      lt_of_le_of_lt (projectCell_dim X ⟨m, d⟩) hm, mem_iUnion.mpr ⟨(projectCell X ⟨m, d⟩).2, ?_⟩⟩⟩
    exact projection_mem_projectCell X ⟨m, d⟩ hd

private theorem suspendedCells_finite (n : ℕ) (c : suspendedCell X n) :
    ∃ F : Finset (Σ m, suspendedCell X m),
      closedCell (suspension X.toBasedSpace) n c ⊆
        ⋃ d ∈ F, openCell (suspension X.toBasedSpace) d.1 d.2 := by
  classical
  rcases c with h | c
  · obtain ⟨rfl⟩ := h
    refine ⟨{⟨0, baseCell X⟩}, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, baseCell, suspendedOpenCell_inl]
    rfl
  · obtain ⟨F, hF⟩ := CWStructure.closure_finite n c.val
    refine ⟨F.image (projectCell X), ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.mp (hF (mem_range_self z))
    exact mem_iUnion₂.mpr ⟨projectCell X d, Finset.mem_image_of_mem _ hd,
      projection_mem_projectCell X d hzd⟩

private theorem suspendedCells_weak (S : Set (suspension X.toBasedSpace)) :
    IsClosed S ↔ ∀ n (c : suspendedCell X n),
      IsClosed (suspendedCharacteristic X n c ⁻¹' S) := by
  refine ⟨fun h n c => h.preimage (suspendedCharacteristic X n c).continuous, ?_⟩
  intro h
  apply (isQuotientMap_quot_mk (r := collapseRel (· ∈ collapsedCylinder X.toBasedSpace))).isClosed_preimage.mp
  apply (CWStructure.weak_topology _).mpr
  intro n c
  classical
  by_cases hc : c ∈ (collapsedSubcomplex X).cells n
  · have eq (z : Disk n) : suspensionProjection X.toBasedSpace (characteristic _ n c z) =
        (suspension X.toBasedSpace).point := by
      apply suspMk_eq_point
      change characteristic _ n c z ∈ collapsedCylinder X.toBasedSpace
      rw [← collapsedSubcomplex_carrier X]
      exact P202.Topology.CellularApproximation.selected_disk_mem (collapsedSubcomplex X) c hc z
    change IsClosed ((fun z : Disk n =>
      suspensionProjection X.toBasedSpace (characteristic _ n c z)) ⁻¹' S)
    simp only [eq]
    exact isClosed_const
  · exact h n (Sum.inr ⟨c, hc⟩)

@[instance_reducible] private def suspendedCWStructure :
    CWStructure (suspension X.toBasedSpace) :=
  letI := suspension_t2 X.toBasedSpace
  P202.Topology.cwStructureOfWeak (suspendedInterior_embedding X)
    (suspendedCells_disjoint X) (suspendedCells_cover X)
    (suspendedCells_boundary X) (suspendedCells_finite X) (suspendedCells_weak X)

end CylinderCells

section MathlibCW

open P202.Cellular
open private diskChart diskChart_ball diskChart_closedBall diskChart_sphere
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y]

private def openDiskChart (n : ℕ) : OpenDisk n ≃ₜ Metric.ball (0 : Fin n → ℝ) 1 :=
  ((diskChart n).image _).trans (Homeomorph.setCongr (diskChart_ball n))

private def closedDiskChart (n : ℕ) : Disk n ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 :=
  ((diskChart n).image _).trans (Homeomorph.setCongr (diskChart_closedBall n))

private theorem invChart_closedBall {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Metric.closedBall 0 1) : (diskChart n).symm x ∈ Metric.closedBall 0 1 := by
  rw [← diskChart_closedBall n] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  simpa using hp

private def mathlibCellMap (base : Y) (n : ℕ) (c : Cell Y n) (x : Fin n → ℝ) : Y := by
  classical
  exact if hx : x ∈ Metric.closedBall 0 1 then
    characteristic Y n c ⟨(diskChart n).symm x, invChart_closedBall hx⟩ else base

private theorem mathlibCellMap_chart (base : Y) (n : ℕ) (c : Cell Y n) (x : Disk n) :
    mathlibCellMap base n c (closedDiskChart n x).val = characteristic Y n c x := by
  rw [mathlibCellMap, dite_eq_left (closedDiskChart n x).property]
  congr 1
  apply Subtype.ext
  exact (diskChart n).symm_apply_apply x.val

private theorem mathlibCellMap_openChart (base : Y) (n : ℕ) (c : Cell Y n) (x : OpenDisk n) :
    mathlibCellMap base n c (openDiskChart n x).val = interiorMap Y n c x :=
  mathlibCellMap_chart base n c (interiorInclusion n x)

private theorem mathlibCellMap_open_image (base : Y) (n : ℕ) (c : Cell Y n) :
    mathlibCellMap base n c '' Metric.ball 0 1 = openCell Y n c := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    let x : OpenDisk n := (openDiskChart n).symm ⟨p, hp⟩
    exact ⟨x, by rw [← mathlibCellMap_openChart base n c x]; simp [x]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(openDiskChart n x).val, (openDiskChart n x).property, mathlibCellMap_openChart base n c x⟩

private theorem mathlibCellMap_closed_image (base : Y) (n : ℕ) (c : Cell Y n) :
    mathlibCellMap base n c '' Metric.closedBall 0 1 = closedCell Y n c := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    let x : Disk n := (closedDiskChart n).symm ⟨p, hp⟩
    exact ⟨x, by rw [← mathlibCellMap_chart base n c x]; simp [x]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(closedDiskChart n x).val, (closedDiskChart n x).property, mathlibCellMap_chart base n c x⟩

private theorem mathlibCellMap_embedding (base : Y) (n : ℕ) (c : Cell Y n) :
    IsEmbedding (fun x : Metric.ball (0 : Fin n → ℝ) 1 => mathlibCellMap base n c x.val) := by
  let e := (openDiskChart n).symm
  have eq : (fun x : Metric.ball (0 : Fin n → ℝ) 1 => mathlibCellMap base n c x.val) =
      interiorMap Y n c ∘ e := by
    funext x
    have h := mathlibCellMap_openChart base n c (e x)
    simpa [e] using h
  rw [eq]
  exact (CWStructure.interior_embedding n c).comp e.isEmbedding

private def mathlibCellEquiv (base : Y) (n : ℕ) (c : Cell Y n) :
    PartialEquiv (Fin n → ℝ) Y := by
  have hi : InjOn (mathlibCellMap base n c) (Metric.ball 0 1) := by
    intro x hx y hy h
    have he : (⟨x, hx⟩ : Metric.ball (0 : Fin n → ℝ) 1) = ⟨y, hy⟩ :=
      (mathlibCellMap_embedding base n c).injective h
    exact congrArg Subtype.val he
  exact hi.toPartialEquiv

private theorem mathlibCellEquiv_inverse (base : Y) (n : ℕ) (c : Cell Y n) :
    ContinuousOn (mathlibCellEquiv base n c).symm (mathlibCellEquiv base n c).target := by
  let p := mathlibCellEquiv base n c
  let e := (mathlibCellMap_embedding base n c).toHomeomorph
  have ht : range (fun x : Metric.ball (0 : Fin n → ℝ) 1 => mathlibCellMap base n c x.val) =
      p.target := (image_eq_range _ _).symm
  let f := (Homeomorph.setCongr ht.symm).trans e.symm
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (continuous_subtype_val.comp f.continuous).congr ?_
  intro x
  have hx : mathlibCellMap base n c (f x).val = x.val :=
    congrArg Subtype.val (e.apply_symm_apply ((Homeomorph.setCongr ht.symm) x))
  exact (p.left_inv (f x).property).symm.trans (congrArg p.symm hx)

@[instance_reducible] private def mathlibCW (base : Y) : Topology.CWComplex (univ : Set Y) where
  cell := Cell Y
  map := mathlibCellEquiv base
  source_eq := fun _ _ => rfl
  continuousOn n c := continuousOn_iff_continuous_domRestrict.mpr (by
    have eq : (fun x : Metric.closedBall (0 : Fin n → ℝ) 1 => mathlibCellMap base n c x.val) =
        characteristic Y n c ∘ (closedDiskChart n).symm := by
      funext x
      simpa using mathlibCellMap_chart base n c ((closedDiskChart n).symm x)
    change Continuous (fun x : Metric.closedBall (0 : Fin n → ℝ) 1 =>
      mathlibCellMap base n c x.val)
    rw [eq]
    exact (characteristic Y n c).continuous.comp (closedDiskChart n).symm.continuous)
  continuousOn_symm := mathlibCellEquiv_inverse base
  pairwiseDisjoint' := by
    change (univ : Set (Σ n, Cell Y n)).PairwiseDisjoint
      (fun d => mathlibCellMap base d.1 d.2 '' Metric.ball 0 1)
    simp_rw [mathlibCellMap_open_image]
    exact CWStructure.disjoint_interiors
  mapsTo' n c := by
    classical
    obtain ⟨F, hF⟩ := CWStructure.closure_finite n c
    let cells (m : ℕ) : Finset (Cell Y m) := by
      let G := F.filter (fun d => d.1 = m)
      exact G.attach.image (fun d : {a // a ∈ G} =>
        (Finset.mem_filter.mp d.property).2 ▸ d.val.2)
    refine ⟨cells, ?_⟩
    intro x hx
    have hy : x ∈ (diskChart n) '' Metric.sphere 0 1 := by rw [diskChart_sphere]; exact hx
    obtain ⟨z, hz, rfl⟩ := hy
    let p : Sphere n := ⟨z, hz⟩
    have eq : mathlibCellEquiv base n c (diskChart n z) = boundaryMap Y n c p :=
      mathlibCellMap_chart base n c (boundaryInclusion n p)
    rw [eq]
    have hp := CWStructure.boundary_lands n c (mem_univ p)
    obtain ⟨m, hm, d, hd⟩ : ∃ m, ∃ _ : m < n, ∃ d : Cell Y m,
        boundaryMap Y n c p ∈ openCell Y m d := by
      simpa only [skeletonLT, mem_iUnion] using hp
    have hclose : boundaryMap Y n c p ∈ closedCell Y n c := mem_range_self (boundaryInclusion n p)
    obtain ⟨⟨j, k⟩, hfk, hk⟩ := mem_iUnion₂.mp (hF hclose)
    have e := P202.Topology.CellularApproximation.cellIndex_unique
      (d := ⟨m, d⟩) (e := ⟨j, k⟩) hd hk
    have hmem : (⟨m, d⟩ : Σ i, Cell Y i) ∈ F := e.symm ▸ hfk
    have hcell : d ∈ cells m := by
      apply Finset.mem_image.mpr
      refine ⟨⟨⟨m, d⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr ⟨d,
      mem_iUnion.mpr ⟨hcell, ?_⟩⟩⟩⟩
    change _ ∈ mathlibCellMap base m d '' Metric.closedBall 0 1
    rw [mathlibCellMap_closed_image]
    obtain ⟨p, hp⟩ := hd
    exact ⟨interiorInclusion m p, hp⟩
  closed' S _ hS := by
    apply (CWStructure.weak_topology S).mpr
    intro n c
    have hc : IsClosed (S ∩ closedCell Y n c) := by
      have := hS n c
      change IsClosed (S ∩ mathlibCellMap base n c '' Metric.closedBall 0 1) at this
      rwa [mathlibCellMap_closed_image] at this
    rw [show characteristic Y n c ⁻¹' S = characteristic Y n c ⁻¹' (S ∩ closedCell Y n c) by
      ext p
      exact ⟨fun h => ⟨h, mem_range_self p⟩, And.left⟩]
    exact hc.preimage (characteristic Y n c).continuous
  union' := by
    apply eq_univ_of_forall
    intro y
    have hy : y ∈ ⋃ (n : ℕ) (c : Cell Y n), openCell Y n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n, c, p, rfl⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨n, c, ?_⟩
    change _ ∈ mathlibCellMap base n c '' Metric.closedBall 0 1
    rw [mathlibCellMap_closed_image]
    exact mem_range_self (interiorInclusion n p)

end MathlibCW

section SuspendedPair

open P202.Cellular
open P202.Topology.CellularApproximation.Cylinder
open JointGeometry.SpaceCofibers (cwStructure toP202Subcomplex)

variable (X : BasedCW.{u})
local instance : Topology.CWComplex (univ : Set X.toBasedSpace) := X.cells
local instance : CWStructure X.toBasedSpace := cwStructure X
local instance : CWStructure (I × X.toBasedSpace) := cylinderCWStructure X.toBasedSpace
local instance : CWStructure (suspension X.toBasedSpace) := suspendedCWStructure X

/-- The actual reduced suspension, equipped with its cylinder quotient cells. -/
@[reducible] def suspensionCW : BasedCW.{u} where
  toBasedSpace := suspension X.toBasedSpace
  hausdorff := suspension_t2 X.toBasedSpace
  cells := mathlibCW (suspension X.toBasedSpace).point
  pointCell := by
    refine ⟨baseCell X, ?_⟩
    change (suspension X.toBasedSpace).point ∈
      mathlibCellMap (suspension X.toBasedSpace).point 0 (baseCell X) '' Metric.ball 0 1
    rw [mathlibCellMap_open_image, baseCell, suspendedOpenCell_inl]
    rfl

local instance : Topology.CWComplex (univ : Set (suspension X.toBasedSpace)) :=
  (suspensionCW X).cells

variable {X}

private def suspensionPairCylinder (A : BasedPair X) : P202.Cellular.Subcomplex (I × X.toBasedSpace) :=
  (cylinderCW_relativeSubcomplex X.toBasedSpace (toP202Subcomplex X A.subcomplex)).choose

private theorem suspensionPairCylinder_carrier (A : BasedPair X) :
    (suspensionPairCylinder A).carrier =
      ({0, 1} : Set I) ×ˢ (univ : Set X.toBasedSpace) ∪ univ ×ˢ (A.subcomplex : Set X.toBasedSpace) := by
  unfold suspensionPairCylinder
  rw [(cylinderCW_relativeSubcomplex X.toBasedSpace
    (toP202Subcomplex X A.subcomplex)).choose_spec,
    P202.Cellular.cylinderRelativeSet, JointGeometry.SpaceCofibers.toP202Subcomplex_carrier]
  ext p
  simp [or_assoc]

private theorem collapsed_subset_pairCylinder (A : BasedPair X) :
    collapsedCylinder X.toBasedSpace ⊆ (suspensionPairCylinder A).carrier := by
  rw [suspensionPairCylinder_carrier]
  rintro ⟨t, x⟩ (ht | ht | hx)
  · exact Or.inl ⟨Or.inl ht, mem_univ _⟩
  · exact Or.inl ⟨Or.inr ht, mem_univ _⟩
  · exact Or.inr ⟨mem_univ _, hx.symm ▸ A.point_mem⟩

private theorem image_pairCylinder_eq (A : BasedPair X) :
    suspensionProjection X.toBasedSpace '' (suspensionPairCylinder A).carrier =
      range (suspMap (inclusion A)) := by
  rw [suspensionPairCylinder_carrier]
  ext z
  constructor
  · rintro ⟨⟨t, x⟩, (⟨ht, _⟩ | ⟨_, hx⟩), rfl⟩
    · refine ⟨(suspension (subspace A)).point, (suspMap (inclusion A)).point_eq.trans ?_⟩
      exact (suspMk_eq_point (ht.elim Or.inl (fun h => Or.inr (Or.inl h)))).symm
    · exact ⟨suspMk (subspace A) t ⟨x, hx⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep z
    exact ⟨(t, a.val), Or.inr ⟨mem_univ _, a.property⟩, rfl⟩

/-- The suspended subspace as a subcomplex of the actual reduced suspension. -/
def suspensionPair (A : BasedPair X) : BasedPair (suspensionCW X) where
  subcomplex :=
    { carrier := suspensionProjection X.toBasedSpace '' (suspensionPairCylinder A).carrier
      «I» := fun n c => match c with
        | Sum.inl _ => True
        | Sum.inr d => d.val ∈ (suspensionPairCylinder A).cells n
      closed' := by
        apply suspensionProjection_closedMap
        rw [suspensionPairCylinder_carrier]
        exact (isClosed_singleton.union (isClosed_singleton (x := (1 : I)))).prod isClosed_univ
          |>.union (isClosed_univ.prod A.subcomplex.closed)
      union' := by
        rw [empty_union]
        ext y
        constructor
        · intro hy
          obtain ⟨n, ⟨c, hc⟩, hcy⟩ := mem_iUnion₂.mp hy
          change y ∈ mathlibCellMap _ _ _ '' Metric.ball 0 1 at hcy
          rw [mathlibCellMap_open_image] at hcy
          rcases c with h | c
          · rw [suspendedOpenCell_inl] at hcy
            obtain rfl : y = (suspension X.toBasedSpace).point := hcy
            exact ⟨(0, X.point), collapsed_subset_pairCylinder A (Or.inl rfl), rfl⟩
          · rw [suspendedOpenCell_inr] at hcy
            exact image_mono (fun p hp => mem_iUnion₂.mpr ⟨n, ⟨c.val, hc⟩, hp⟩) hcy
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨n, c, hpc⟩ := mem_iUnion₂.mp hp
          classical
          by_cases h : c.val ∈ (collapsedSubcomplex X).cells n
          · have hz : p ∈ (collapsedSubcomplex X).carrier :=
              mem_iUnion₂.mpr ⟨n, ⟨c.val, h⟩, hpc⟩
            rw [collapsedSubcomplex_carrier] at hz
            have hq : suspensionProjection X.toBasedSpace p = (suspension X.toBasedSpace).point :=
              suspMk_eq_point hz
            refine mem_iUnion₂.mpr ⟨0, ⟨baseCell X, trivial⟩, ?_⟩
            change _ ∈ mathlibCellMap (suspension X.toBasedSpace).point 0 (baseCell X) '' Metric.ball 0 1
            rw [mathlibCellMap_open_image, baseCell, suspendedOpenCell_inl]
            exact hq
          · refine mem_iUnion₂.mpr ⟨n, ⟨Sum.inr ⟨c.val, h⟩, c.property⟩, ?_⟩
            change _ ∈ mathlibCellMap _ _ _ '' Metric.ball 0 1
            rw [mathlibCellMap_open_image, suspendedOpenCell_inr]
            exact mem_image_of_mem _ hpc }
  point_mem := ⟨(0, X.point), collapsed_subset_pairCylinder A (Or.inl rfl), rfl⟩

theorem suspensionPair_carrier (A : BasedPair X) :
    ((suspensionPair A).subcomplex : Set (suspension X.toBasedSpace)) =
      range (suspMap (inclusion A)) :=
  image_pairCylinder_eq A

def suspensionPair_subspaceHomeomorph (A : BasedPair X) :
    subspace (suspensionPair A) ≃ₜ suspension (subspace A) :=
  letI : T2Space X.toBasedSpace := X.hausdorff
  let h := suspMap_closedEmbedding (inclusion A)
    (A.subcomplex.closed.isClosedEmbedding_subtypeVal)
  (Homeomorph.setCongr (suspensionPair_carrier A)).trans h.isEmbedding.toHomeomorph.symm

theorem suspensionPair_subspaceHomeomorph_comm (A : BasedPair X)
    (x : subspace (suspensionPair A)) :
    suspMap (inclusion A) (suspensionPair_subspaceHomeomorph A x) =
      inclusion (suspensionPair A) x := by
  letI : T2Space X.toBasedSpace := X.hausdorff
  let h := suspMap_closedEmbedding (inclusion A)
    (A.subcomplex.closed.isClosedEmbedding_subtypeVal)
  exact congrArg Subtype.val (h.isEmbedding.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr (suspensionPair_carrier A) x))

open P202Specs.GoodPairQuotient in
private theorem suspensionPair_quotientComparison (A : BasedPair X) :
    ∃ e : quotient (suspensionPair A) ≃ₜ suspension (quotient A),
      ∀ x, e (quotientMap (suspensionPair A) x) = suspMap (quotientMap A) x := by
  have h := (quotientMap_collapsesRange A).suspend
  have comparison (S : Set (suspension X.toBasedSpace))
      (he : S = range (suspMap (inclusion A))) :
      ∃ e : quotientSpace (⟨(suspension X.toBasedSpace).space, S⟩ :
          JointGeometry.Homology.Specs.Pair) ≃ₜ suspension (quotient A),
        ∀ x, e (quotientProjection (⟨(suspension X.toBasedSpace).space, S⟩ :
          JointGeometry.Homology.Specs.Pair) x) = suspMap (quotientMap A) x := by
    subst S
    exact ⟨h.quotientHomeomorph, h.quotientHomeomorph_apply⟩
  exact comparison _ (suspensionPair_carrier A)

def suspensionPair_quotientHomeomorph (A : BasedPair X) :
    quotient (suspensionPair A) ≃ₜ suspension (quotient A) :=
  (suspensionPair_quotientComparison A).choose

theorem suspensionPair_quotientHomeomorph_comm (A : BasedPair X) (x : suspension X.toBasedSpace) :
    suspensionPair_quotientHomeomorph A (quotientMap (suspensionPair A) x) =
      suspMap (quotientMap A) x :=
  (suspensionPair_quotientComparison A).choose_spec x

end SuspendedPair


private def homeomorphMap {X Y : BasedSpace.{u}} (e : X ≃ₜ Y) (he : e X.point = Y.point) :
    BasedMap X Y := ⟨⟨e, e.continuous⟩, he⟩

/-- A based homeomorphism induces a homeomorphism of the actual reduced suspensions. -/
def suspensionHomeomorph {X Y : BasedSpace.{u}} (e : X ≃ₜ Y) (he : e X.point = Y.point) :
    suspension X ≃ₜ suspension Y where
  toFun := suspMap (homeomorphMap e he)
  invFun := suspMap (homeomorphMap e.symm (e.symm_apply_eq.mpr he.symm))
  left_inv a := by
    refine Quot.inductionOn a ?_
    rintro ⟨t, x⟩
    change suspMk X t (e.symm (e x)) = suspMk X t x
    rw [e.symm_apply_apply]
  right_inv a := by
    refine Quot.inductionOn a ?_
    rintro ⟨t, y⟩
    change suspMk Y t (e (e.symm y)) = suspMk Y t y
    rw [e.apply_symm_apply]
  continuous_toFun := (suspMap (homeomorphMap e he)).hom.continuous
  continuous_invFun := (suspMap (homeomorphMap e.symm (e.symm_apply_eq.mpr he.symm))).hom.continuous

@[simp] theorem suspensionHomeomorph_point {X Y : BasedSpace.{u}} (e : X ≃ₜ Y)
    (he : e X.point = Y.point) :
    suspensionHomeomorph e he (suspension X).point = (suspension Y).point :=
  (suspMap (homeomorphMap e he)).point_eq

private theorem suspension_square {X Y Z W : BasedSpace.{u}}
    {f : BasedMap X Y} {g : BasedMap Z W}
    (e : X ≃ₜ Z) (h : e X.point = Z.point) (e' : Y ≃ₜ W) (h' : e' Y.point = W.point)
    (comm : ∀ x, e' (f x) = g (e x)) (a : suspension X) :
    suspensionHomeomorph e' h' (suspMap f a) = suspMap g (suspensionHomeomorph e h a) := by
  refine Quot.inductionOn a ?_
  rintro ⟨t, x⟩
  exact congrArg (suspMk W t) (comm x)

theorem suspendedPairModel : Specs.suspendedPairModel.{u} := by
  intro X A k
  induction k with
  | zero => exact ⟨X, A, Homeomorph.refl _, Homeomorph.refl _, Homeomorph.refl _,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨Y, B, eX, eA, eQ, hX, hA, hQ, iComm, qComm⟩ := ih
    let dA := suspensionPair_subspaceHomeomorph B
    let dQ := suspensionPair_quotientHomeomorph B
    have hdA : dA (subspace (suspensionPair B)).point = (suspension (subspace B)).point := by
      let : T2Space Y.toBasedSpace := Y.hausdorff
      have h := suspensionPair_subspaceHomeomorph_comm B (subspace (suspensionPair B)).point
      exact (suspMap_closedEmbedding (inclusion B)
        (letI := Y.cells; B.subcomplex.closed.isClosedEmbedding_subtypeVal)).injective
        (h.trans ((suspMap (inclusion B)).point_eq.symm))
    have hdQ : dQ (quotient (suspensionPair B)).point = (suspension (quotient B)).point :=
      (suspensionPair_quotientHomeomorph_comm B (suspension Y.toBasedSpace).point).trans
        (suspMap (quotientMap B)).point_eq
    refine ⟨suspensionCW Y, suspensionPair B, suspensionHomeomorph eX hX,
      dA.trans (suspensionHomeomorph eA hA), dQ.trans (suspensionHomeomorph eQ hQ),
      suspensionHomeomorph_point eX hX, ?_, ?_, ?_, ?_⟩
    · change suspensionHomeomorph eA hA (dA (subspace (suspensionPair B)).point) = _
      rw [hdA, suspensionHomeomorph_point]
      rfl
    · change suspensionHomeomorph eQ hQ (dQ (quotient (suspensionPair B)).point) = _
      rw [hdQ, suspensionHomeomorph_point]
      rfl
    · intro a
      change suspensionHomeomorph eX hX (inclusion (suspensionPair B) a) =
        suspMap (iteratedSuspMap (inclusion A) k) (suspensionHomeomorph eA hA (dA a))
      rw [← suspensionPair_subspaceHomeomorph_comm B a]
      exact suspension_square eA hA eX hX iComm (dA a)
    · intro y
      change suspensionHomeomorph eQ hQ (dQ (quotientMap (suspensionPair B) y)) =
        suspMap (iteratedSuspMap (quotientMap A) k) (suspensionHomeomorph eX hX y)
      rw [suspensionPair_quotientHomeomorph_comm]
      exact suspension_square eX hX eQ hQ qComm y


section Connectivity

open P202.Cellular
open P202.Topology.CellularApproximation.Cylinder
open JointGeometry.RelativeExcision.Specs (ConnectedThrough PairConnectedThrough fiber pointedMap)
open JointGeometry.SpaceCofibers (cwStructure subcomplexCellular)
open private openCell_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

/-- Every cell of dimension below `d` lies in the marked point. -/
private def lowCells (X : BasedCW.{u}) (d : ℕ) : Prop :=
  letI := X.cells
  ∀ n < d, ∀ c : Topology.CWComplex.cell (univ : Set X.toBasedSpace) n,
    Topology.CWComplex.openCell (C := (univ : Set X.toBasedSpace)) n c ⊆ {X.point}

private theorem suspension_lowCells (X : BasedCW.{u}) (d : ℕ) (h : lowCells X d) :
    lowCells (suspensionCW X) (d + 1) := by
  let := X.cells
  intro n hn c
  let := cwStructure X
  let := cylinderCWStructure X.toBasedSpace
  let := suspendedCWStructure X
  change mathlibCellMap (suspension X.toBasedSpace).point n c '' Metric.ball 0 1 ⊆ _
  rw [mathlibCellMap_open_image]
  change suspendedCell X n at c
  rcases c with h₀ | ⟨c, hc⟩
  · rw [suspendedOpenCell_inl]
  · rw [suspendedOpenCell_inr]
    rintro y ⟨p, hp, rfl⟩
    change CylinderCell X.toBasedSpace n at c
    cases c with
    | horizontal n b c =>
      rw [openCell_horizontal] at hp
      apply suspMk_eq_point
      have ht : p.1 = endpoint b := hp.1
      cases b <;> simp [endpoint] at ht <;> simp [ht]
    | prism m c =>
      rw [openCell_prism] at hp
      have hl : p.2 ∈ Topology.CWComplex.openCell
          (C := (univ : Set X.toBasedSpace)) m c := by
        rw [← openCell_eq X]
        exact hp.2
      exact suspMk_eq_point (Or.inr (Or.inr (h m (by omega) c hl)))

private theorem iteratedSuspension_lowCells (X : BasedCW.{u}) (k : ℕ) :
    ∃ Y : BasedCW.{u}, Y.toBasedSpace = iteratedSuspension X.toBasedSpace k ∧ lowCells Y k := by
  induction k with
  | zero => exact ⟨X, rfl, fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ k ih =>
    obtain ⟨Y, hY, h⟩ := ih
    exact ⟨suspensionCW Y, congrArg suspension hY, suspension_lowCells Y k h⟩

private theorem lowCells_subsingleton_pi (X : BasedCW.{u}) {d n : ℕ}
    (h : lowCells X d) (hn : 0 < n) (hnd : n < d) :
    Subsingleton (HomotopyGroup.Pi n X.toBasedSpace X.point) := by
  let := cwStructure X
  have hsk : skeletonLT X.toBasedSpace (n + 1) ⊆ {X.point} := by
    intro x hx
    obtain ⟨m, hm, c, hc⟩ : ∃ m, ∃ _ : m < n + 1, ∃ c : Cell X.toBasedSpace m,
        x ∈ openCell X.toBasedSpace m c := by simpa only [skeletonLT, mem_iUnion] using hx
    apply h m (by omega) c
    rwa [← openCell_eq X]
  have hpt : X.point ∈ skeletonLT X.toBasedSpace n := by
    obtain ⟨c, hc⟩ := X.pointCell
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨hn, mem_iUnion.mpr ⟨c,
      (openCell_eq X 0 c).symm ▸ hc⟩⟩⟩
  let e := P202.Topology.DiskCylinder.cube n
  have hb (z : Sphere n) : e (boundaryInclusion n z) ∈ Cube.boundary (Fin n) :=
    (P202.Topology.DiskCylinder.cube_boundary n (boundaryInclusion n z)).mpr
      (by change ‖z.val‖ = 1; simpa only [Metric.mem_sphere, dist_zero_right] using z.property)
  have hb' (z : Fin n → I) (hz : z ∈ Cube.boundary (Fin n)) :
      ∃ p : Sphere n, e (boundaryInclusion n p) = z := by
    let x := e.symm z
    have hnorm := (P202.Topology.DiskCylinder.cube_boundary n x).mp
      (e.apply_symm_apply z ▸ hz)
    exact ⟨⟨x.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩,
      e.apply_symm_apply z⟩
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨fun a b => ?_⟩
  have hall (c : HomotopyGroup.Pi n X.toBasedSpace X.point) : c = 1 := by
    refine Quotient.inductionOn c (fun g => ?_)
    rw [HomotopyGroup.one_def]
    apply Quotient.sound
    let f := g.val.comp (e : C(Disk n, (Fin n → I)))
    obtain ⟨K, h₀, hfix, h₁⟩ :=
      P202.Topology.CellularApproximation.diskCompression n f
        (fun z => (GenLoop.boundary g _ (hb z)).symm ▸ hpt)
    refine ⟨⟨⟨⟨fun p => K (e.symm p.2, p.1),
      K.continuous.comp ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
      ?_, ?_⟩, ?_⟩⟩
    · intro p
      exact (h₀ (e.symm p)).trans (congrArg g (e.apply_symm_apply p))
    · intro p
      exact hsk (h₁ (e.symm p))
    · intro t p hp
      obtain ⟨z, rfl⟩ := hb' p hp
      change K (e.symm (e (boundaryInclusion n z)), t) = g (e (boundaryInclusion n z))
      rw [e.symm_apply_apply]
      exact hfix z t
  exact (hall a).trans (hall b).symm

private def pairSubspaceCW {X : BasedCW.{u}} (A : BasedPair X) : BasedCW.{u} :=
  let C := subcomplexCellular A
  letI := C.cellular
  { toBasedSpace := C.toBasedSpace
    hausdorff := C.cellular.hausdorff
    cells := mathlibCW C.point
    pointCell := by
      obtain ⟨n, hn, c, hc⟩ : ∃ (n : ℕ), ∃ _ : (n : ℤ) ≤ 0, ∃ c : Cell C.toBasedSpace n,
          C.point ∈ openCell C.toBasedSpace n c := by
        simpa only [P202.Cellular.skeleton, mem_iUnion] using C.vertex
      have hz : n = 0 := by omega
      subst n
      refine ⟨c, ?_⟩
      change C.point ∈ mathlibCellMap C.point 0 c '' Metric.ball 0 1
      rwa [mathlibCellMap_open_image] }

theorem iteratedSuspension_connectedThrough (X : BasedCW.{u}) {k : ℕ} (hk : 0 < k) :
    ConnectedThrough (iteratedSuspension X.toBasedSpace k) (k - 1) := by
  refine ⟨iteratedSuspension_pathConnected X.toBasedSpace hk, ?_⟩
  obtain ⟨Y, hY, h⟩ := iteratedSuspension_lowCells X k
  rw [← hY]
  intro n hn hnk
  exact lowCells_subsingleton_pi Y h (by omega) (by omega)


open KTheoryFoundations.TopologyModelSpec (PiSucc piSuccMap piZeroMap fiberBasepoint)
open KTheoryFoundations.FiberGroupSpec (projection)
open KTheoryFoundations.FiberGroups (componentBoundary boundaryMap exactBoundaryComponents exactHomotopyGroups)

private theorem fiber_pathConnected {A X : BasedSpace.{u}} (j : BasedMap A X)
    (hA : PathConnectedSpace A) (hX₁ : Subsingleton (PiSucc 0 X.point)) :
    PathConnectedSpace (fiber j) := by
  let f := pointedMap j
  have hA₀ := (pathConnectedSpace_iff_zerothHomotopy.mp hA).2
  apply pathConnectedSpace_iff_zerothHomotopy.mpr
  refine ⟨⟨ZerothHomotopy.mk (fiber j).point⟩, ⟨fun a b => ?_⟩⟩
  have hs (z : ZerothHomotopy (fiber j)) : ∃ c, componentBoundary f c = z :=
    (exactBoundaryComponents f z).mp (hA₀.elim _ _)
  obtain ⟨a', ha⟩ := hs a
  obtain ⟨b', hb⟩ := hs b
  exact ha.symm.trans ((congrArg (componentBoundary f) (hX₁.elim a' b')).trans hb)

private theorem pairConnectedThrough_of_connectedThrough {A X : BasedSpace.{u}}
    (j : BasedMap A X) (r : ℕ) (hA : ConnectedThrough A r) (hX : ConnectedThrough X r) :
    PairConnectedThrough j r := by
  let f := pointedMap j
  refine ⟨hX.1, fun hr => ⟨?_, ?_⟩⟩
  · exact fiber_pathConnected j hA.1 (hX.2 1 (by omega) hr)
  · intro n hn hrn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hAₙ : Subsingleton (PiSucc m A.point) := hA.2 (m + 1) (by omega) (by omega)
    have hXₙ : Subsingleton (PiSucc (m + 1) X.point) := hX.2 (m + 2) (by omega) (by omega)
    refine ⟨fun a b => ?_⟩
    have hs (z : PiSucc m (fiberBasepoint f)) : ∃ c, boundaryMap f m c = z :=
      (exactHomotopyGroups f m).2.1 z |>.mp (hAₙ.elim _ _)
    obtain ⟨a', ha⟩ := hs a
    obtain ⟨b', hb⟩ := hs b
    exact ha.symm.trans ((congrArg (boundaryMap f m) (hXₙ.elim a' b')).trans hb)

theorem highSuspensionConnectivity : Specs.highSuspensionConnectivity.{u} := by
  intro X A k hk
  have hX := iteratedSuspension_connectedThrough X (k := k) (by omega)
  have hA : ConnectedThrough (iteratedSuspension (subspace A) k) (k - 1) :=
    iteratedSuspension_connectedThrough (pairSubspaceCW A) (by omega)
  exact ⟨pairConnectedThrough_of_connectedThrough (iteratedSuspMap (inclusion A) k)
    (k - 1) hA hX, hA⟩

open KTheoryFoundations.TopologyModelSpec (piOneIso) in
private theorem simplyConnected_of_piOne {X : BasedSpace.{u}} (hc : PathConnectedSpace X)
    (hπ : Subsingleton (PiSucc 0 X.point)) : SimplyConnectedSpace X := by
  let := hc
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨hc, fun x p => ?_⟩
  let e := (piOneIso X.point).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected X.point x)
  have hG : Subsingleton (FundamentalGroup X x) := e.symm.injective.subsingleton
  have hp : (CategoryTheory.End.of ⟦p⟧ : FundamentalGroup X x) =
      CategoryTheory.End.of ⟦Path.refl x⟧ := hG.elim _ _
  exact Quotient.eq.mp (show (⟦p⟧ : Path.Homotopic.Quotient x x) = ⟦Path.refl x⟧ from
    congrArg CategoryTheory.End.asHom hp)

theorem simplyConnected_of_pairConnectedThrough {A X : BasedSpace.{u}} (j : BasedMap A X)
    {r : ℕ} (hr : 0 < r) (hj : PairConnectedThrough j r)
    (hA : ConnectedThrough A 1) : SimplyConnectedSpace X := by
  let f := pointedMap j
  have hF := (pathConnectedSpace_iff_zerothHomotopy.mp (hj.2 hr).1).2
  have h₁ : Subsingleton (PiSucc 0 A.point) := hA.2 1 le_rfl le_rfl
  have hs : Function.Surjective (piSuccMap 0 f) := fun u =>
    (KTheoryFoundations.FiberGroups.exactPiOneBoundary f u).mp (hF.elim _ _)
  exact simplyConnected_of_piOne hj.1 hs.subsingleton


open KTheoryFoundations.RelativeHurewiczSpec (H cwPair RelativePi) in
open JointGeometry.SpaceCofibers (toP202Subcomplex) in
theorem pairConnectedThrough_iff_relativeHomology {X : BasedCW.{u}} (A : BasedPair X)
    [SimplyConnectedSpace X.toBasedSpace] [SimplyConnectedSpace (subspace A)] (r : ℕ) :
    PairConnectedThrough (inclusion A) r ↔ ∀ j : ℤ, j ≤ (r : ℤ) → IsZero (H (pair A) j) := by
  letI := cwStructure X
  let P := toP202Subcomplex X A.subcomplex
  have hP : cwPair (X := X.space) P = pair A := by
    change (⟨X.space, P.carrier⟩ : JointGeometry.Homology.Specs.Pair) = ⟨X.space, A.subcomplex⟩
    rw [JointGeometry.SpaceCofibers.toP202Subcomplex_carrier]
  suffices ∀ B : P202.Cellular.Subcomplex X.toBasedSpace, ∀ hB : cwPair (X := X.space) B = pair A,
      PairConnectedThrough (inclusion A) r ↔
        ∀ j : ℤ, j ≤ (r : ℤ) → IsZero (H (cwPair (X := X.space) B) j) by
    simpa only [hP] using this P hP
  intro B hB
  have hset : B.carrier = (A.subcomplex : Set X.toBasedSpace) :=
    by
      change (⟨X.space, B.carrier⟩ : JointGeometry.Homology.Specs.Pair) =
        ⟨X.space, A.subcomplex⟩ at hB
      injection hB with he
  have hrel (S : Set X.toBasedSpace) (hS : S = (A.subcomplex : Set X.toBasedSpace))
      (a : S) (ha : a.val = X.point) (n : ℕ) :
      RelativePi n (P := ⟨X.space, S⟩) a =
        HomotopyGroup.Pi (n + 1) (fiber (inclusion A)) (fiber (inclusion A)).point := by
    subst S
    have ht : a = ⟨X.point, A.point_mem⟩ := Subtype.ext ha
    subst a
    rfl
  have ha' : X.point ∈ B.carrier := hset.symm ▸ A.point_mem
  let a : (cwPair (X := X.space) B).sub := ⟨X.point, ha'⟩
  have hpi (n : ℕ) : RelativePi n a =
      HomotopyGroup.Pi (n + 1) (fiber (inclusion A)) (fiber (inclusion A)).point :=
    hrel B.carrier hset a rfl n
  have hSC : SimplyConnectedSpace (cwPair (X := X.space) B).sub := by
    change SimplyConnectedSpace B.carrier
    rw [hset]
    exact (inferInstance : SimplyConnectedSpace (subspace A))
  let := hSC
  have hπX : Subsingleton (PiSucc 0 X.point) :=
    (KTheoryFoundations.TopologyModelSpec.piOneIso X.point).injective.subsingleton
  constructor
  · intro hp j hj
    obtain ⟨_, Hn⟩ := KTheoryFoundations.RelativeHurewicz.relativeHurewicz.{u} (r - 1)
    refine (Hn X.space B a (fun n hn => ?_)).1 j (by omega)
    rw [hpi]
    exact (hp.2 (by omega)).2 (n + 1) (by omega) (by omega)
  · intro hH
    refine ⟨inferInstance, fun hr => ⟨fiber_pathConnected (inclusion A) inferInstance hπX, ?_⟩⟩
    intro i hi hir
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [← hpi]
    have hv (n : ℕ) (hn : n + 2 ≤ r) : Subsingleton (RelativePi n a) := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        obtain ⟨_, h⟩ := KTheoryFoundations.RelativeHurewicz.relativeHurewicz.{u} n
        obtain ⟨e, _⟩ := (h X.space B a (fun m hm => ih m hm (by omega))).2
        let : Subsingleton (H (cwPair (X := X.space) B) ((n + 2 : ℕ) : ℤ)) :=
          ModuleCat.isZero_iff_subsingleton.mp (hH _ (by omega))
        exact e.injective.subsingleton
    exact hv n (by omega)

end Connectivity


section HomologySuspension

open P202Specs.SingularChains (reducedHomology reducedHomologyFunctor)
open JointGeometry.SpaceCofibers (PointedCellularSpace basedCellular)
open JointGeometry.SpaceCofibers.ConeGeometry (coneGoodPair coneBaseHomeomorph coneQuotientHomeomorph)
open JointGeometry.SpaceCofibers.Specs.ConeGeometry (conePair reducedCone)
open P202Specs.GoodPairQuotient

/-- Integral reduced homology of the reduced suspension, using the good cone pair. -/
def reducedHomologySuspension (X : BasedCW.{u}) (n : ℕ) :
    reducedHomology ℤ ℤ (suspension X.toBasedSpace).space (n + 1 : ℤ) ≅ reducedHomology ℤ ℤ X.space n := by
  letI : T2Space X.toBasedSpace := X.hausdorff
  letI := JointGeometry.SpaceCofibers.ConeGeometry.coneContractible X.toBasedSpace
  letI : Nonempty (reducedCone X.toBasedSpace).space := ⟨(reducedCone X.toBasedSpace).point⟩
  letI : Nonempty (conePair X.toBasedSpace).space := ⟨(reducedCone X.toBasedSpace).point⟩
  letI : ContractibleSpace (conePair X.toBasedSpace).space :=
    JointGeometry.SpaceCofibers.ConeGeometry.coneContractible X.toBasedSpace
  let C := coneGoodPair (basedCellular X)
  let hC := (P202.GoodPairQuotient.isomorphism ℤ C).choose_spec.2
  let a := (hC (n + 1)).2.choose
  let b : P202Specs.RelativeSingularChains.relativeHomology ℤ ℤ (conePair X.toBasedSpace)
      (n + 1 : ℤ) ≅ reducedHomology ℤ ℤ (conePair X.toBasedSpace).sub n := by
    simpa only [add_sub_cancel_right] using
      P202.SpheresDisks.contractiblePairIso ℤ ℤ (conePair X.toBasedSpace) (n + 1 : ℤ)
  exact (reducedHomologyFunctor ℤ ℤ (n + 1 : ℤ)).mapIso
    (TopCat.isoOfHomeo (coneQuotientHomeomorph X.toBasedSpace)).symm ≪≫ a.symm ≪≫ b ≪≫
    (reducedHomologyFunctor ℤ ℤ n).mapIso (TopCat.isoOfHomeo (coneBaseHomeomorph X.toBasedSpace)).symm

end HomologySuspension


section SuspensionFundamentalGroup

open P202.Cellular
open P202.Topology.CellularApproximation (disk_fibre_unique)
open P202.Topology.CellularApproximation.Cylinder
open JointGeometry.SpaceCofibers (cwStructure)

variable (X : BasedCW.{u})
local instance : CWStructure X.toBasedSpace := cwStructure X
local instance : CWStructure (I × X.toBasedSpace) := cylinderCWStructure X.toBasedSpace
local instance : CWStructure (suspension X.toBasedSpace) := suspendedCWStructure X

private theorem suspendedSkeleton_one (p : suspension X.toBasedSpace)
    (hp : p ∈ skeletonLT (suspension X.toBasedSpace) 1) :
    p = (suspension X.toBasedSpace).point := by
  obtain ⟨n, hn, c, hc⟩ : ∃ n, ∃ _ : n < 1, ∃ c : Cell (suspension X.toBasedSpace) n,
      p ∈ openCell (suspension X.toBasedSpace) n c := by
    simpa only [skeletonLT, mem_iUnion] using hp
  have : n = 0 := by omega
  subst n
  change suspendedCell X 0 at c
  rcases c with a | ⟨c, hc'⟩
  · rwa [suspendedOpenCell_inl] at hc
  · rw [suspendedOpenCell_inr] at hc
    obtain ⟨z, hz, rfl⟩ := hc
    change CylinderCell X.toBasedSpace 0 at c
    cases c with
    | horizontal _ b c =>
      rw [openCell_horizontal] at hz
      have ht : z.1 = endpoint b := hz.1
      apply suspMk_eq_point
      cases b <;> simp [endpoint] at ht <;> simp [ht]

private theorem suspensionPoint_mem_skeleton (n : ℕ) (hn : 0 < n) :
    (suspension X.toBasedSpace).point ∈ skeletonLT (suspension X.toBasedSpace) n := by
  refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨hn, mem_iUnion.mpr ⟨baseCell X, ?_⟩⟩⟩
  rw [baseCell, suspendedOpenCell_inl]
  rfl

private def pointTrack [PathConnectedSpace X.toBasedSpace] (x : X.toBasedSpace) : C(I, X.toBasedSpace) := by
  classical
  exact if x = X.point then ContinuousMap.const I X.point else
    (PathConnectedSpace.somePath x X.point).toContinuousMap

private theorem pointTrack_zero [PathConnectedSpace X.toBasedSpace] (x : X.toBasedSpace) :
    pointTrack X x 0 = x := by
  classical
  unfold pointTrack
  split
  · exact ‹x = X.point›.symm
  · exact Path.source _

private theorem pointTrack_one [PathConnectedSpace X.toBasedSpace] (x : X.toBasedSpace) :
    pointTrack X x 1 = X.point := by
  classical
  unfold pointTrack
  split
  · rfl
  · exact Path.target _

private theorem pointTrack_point [PathConnectedSpace X.toBasedSpace] (t : I) :
    pointTrack X X.point t = X.point := by
  classical
  simp [pointTrack]

private def suspensionCellTrack [PathConnectedSpace X.toBasedSpace]
    (c : suspendedCell X 1) : C(Disk 1 × I, suspension X.toBasedSpace) := by
  rcases c with h | ⟨c, hc⟩
  · exact ContinuousMap.const _ (suspension X.toBasedSpace).point
  change CylinderCell X.toBasedSpace 1 at c
  cases c with
  | horizontal _ b c => exact ContinuousMap.const _ (suspension X.toBasedSpace).point
  | prism _ c =>
    let x := characteristic X.toBasedSpace 0 c ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    exact ⟨fun p => suspMk X.toBasedSpace (prismHomeomorph 0 p.1).1 (pointTrack X x p.2),
      (continuous_suspMk X.toBasedSpace).comp
        (((prismHomeomorph 0).continuous.fst.comp continuous_fst).prodMk
          ((pointTrack X x).continuous.comp continuous_snd))⟩

private theorem suspensionCellTrack_properties [PathConnectedSpace X.toBasedSpace]
    (c : suspendedCell X 1) (z : Disk 1) :
    suspensionCellTrack X c (z, 0) = characteristic (suspension X.toBasedSpace) 1 c z ∧
    suspensionCellTrack X c (z, 1) = (suspension X.toBasedSpace).point ∧
    (characteristic (suspension X.toBasedSpace) 1 c z = (suspension X.toBasedSpace).point →
      ∀ t, suspensionCellTrack X c (z, t) = (suspension X.toBasedSpace).point) := by
  rcases c with h | ⟨c, hc⟩
  · exact (by have := h.down; omega)
  change CylinderCell X.toBasedSpace 1 at c
  cases c with
  | horizontal _ b c =>
    have h : suspensionProjection X.toBasedSpace
        (endpoint b, characteristic X.toBasedSpace 1 c z) = (suspension X.toBasedSpace).point := by
      apply suspMk_eq_point
      cases b <;> simp [endpoint]
    exact ⟨h.symm, rfl, fun _ _ => rfl⟩
  | prism _ c =>
    let x := characteristic X.toBasedSpace 0 c ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let s := (prismHomeomorph 0 z).1
    have he : characteristic (suspension X.toBasedSpace) 1 (Sum.inr ⟨CylinderCell.prism 0 c, hc⟩) z =
        suspMk X.toBasedSpace s x := by
      change suspMk X.toBasedSpace s (characteristic X.toBasedSpace 0 c (prismHomeomorph 0 z).2) = _
      rw [Subsingleton.elim (prismHomeomorph 0 z).2
        (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : Disk 0)]
    change suspMk X.toBasedSpace s (pointTrack X x 0) = _ ∧
      suspMk X.toBasedSpace s (pointTrack X x 1) = _ ∧
      (_ → ∀ t, suspMk X.toBasedSpace s (pointTrack X x t) = _)
    rw [pointTrack_zero, pointTrack_one, he]
    refine ⟨rfl, suspMk_eq_point (Or.inr (Or.inr rfl)), ?_⟩
    intro h t
    rcases (suspMk_eq_point_iff _ _ _).mp h with h | h | h
    · exact suspMk_eq_point (Or.inl h)
    · exact suspMk_eq_point (Or.inr (Or.inl h))
    · rw [h, pointTrack_point]
      exact suspMk_eq_point (Or.inr (Or.inr rfl))

private theorem suspensionOneSkeleton_null [PathConnectedSpace X.toBasedSpace] :
    ∃ H : C(skeletonLT (suspension X.toBasedSpace) 2 × I, suspension X.toBasedSpace),
      (∀ p, H (p, 0) = p.val) ∧
      (∀ p, H (p, 1) = (suspension X.toBasedSpace).point) ∧
      ∀ p t, p.val = (suspension X.toBasedSpace).point →
        H (p, t) = (suspension X.toBasedSpace).point := by
  let Y := suspension X.toBasedSpace
  let R := skeletonLT Y 1 ⊕ (Σ _ : Cell Y 1, Disk 1)
  let q : R → skeletonLT Y 2 := attachmentProjection Y CWStructure.boundary_lands 1
  let F (p : R × I) : Y := match p.1 with
    | Sum.inl _ => Y.point
    | Sum.inr ⟨c, z⟩ => suspensionCellTrack X c (z, p.2)
  have hF : Continuous F := by
    apply Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    refine ⟨continuous_const, ?_⟩
    apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sigma (fun c => (suspensionCellTrack X c).continuous)
  have hf (p : R) (t : I) (h : (q p).val = Y.point) : F (p,t) = Y.point := by
    cases p with
    | inl x => rfl
    | inr x => exact (suspensionCellTrack_properties X x.1 x.2).2.2 h t
  have hq : IsQuotientMap q := CWStructure.attachment_quotient 1
  let Q : C(R × I, skeletonLT Y 2 × I) :=
    ⟨Prod.map q id, hq.continuous.prodMap continuous_id⟩
  let G : C(R × I, Y) := ⟨F, hF⟩
  have hq' : IsQuotientMap Q := P202.Topology.quotientProductInterval q hq
  have hfac : Function.FactorsThrough G Q := by
    rintro ⟨p, t⟩ ⟨p', t'⟩ e
    have ht : t = t' := congrArg Prod.snd e
    subst t'
    have ep : (q p).val = (q p').val := congrArg (fun z => z.1.val) e
    by_cases hp : (q p).val = Y.point
    · exact (hf p t hp).trans (hf p' t (ep.symm.trans hp)).symm
    · have notold : (q p).val ∉ skeletonLT Y 1 :=
        fun h => hp (suspendedSkeleton_one X _ h)
      rcases p with a | ⟨c,z⟩
      · exact (notold a.property).elim
      rcases p' with a | ⟨d,w⟩
      · exact (notold (ep.symm ▸ a.property)).elim
      obtain ⟨rfl, rfl⟩ := disk_fibre_unique c d z w ep notold
      rfl
  let H := hq'.lift G hfac
  have hH (p : R) (t : I) : H (q p,t) = F (p,t) :=
    congrArg (fun J : C(R × I, Y) => J (p,t)) (hq'.lift_comp G hfac)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨z, rfl⟩ := hq.surjective p
    change H (q z, 0) = (q z).val
    rw [hH]
    cases z with
    | inl z => exact (suspendedSkeleton_one X _ z.property).symm
    | inr z => exact (suspensionCellTrack_properties X z.1 z.2).1
  · intro p
    obtain ⟨z, rfl⟩ := hq.surjective p
    change H (q z, 1) = Y.point
    rw [hH]
    cases z with
    | inl z => rfl
    | inr z => exact (suspensionCellTrack_properties X z.1 z.2).2.1
  · intro p t hp
    obtain ⟨z, rfl⟩ := hq.surjective p
    change H (q z, t) = Y.point
    rw [hH]
    exact hf z t hp


/-- Suspending a path connected CW complex gives a simply connected space. -/
theorem suspension_simplyConnected (h : PathConnectedSpace X.toBasedSpace) :
    SimplyConnectedSpace (suspension X.toBasedSpace) := by
  let := h
  apply simplyConnected_of_piOne (suspension_pathConnected X.toBasedSpace)
  let Y := suspension X.toBasedSpace
  have hpt : Y.point ∈ skeletonLT Y 1 := suspensionPoint_mem_skeleton X 1 (by decide)
  obtain ⟨H, H₀, H₁, Hbase⟩ := suspensionOneSkeleton_null X
  let e := P202.Topology.DiskCylinder.cube 1
  have hb (z : Sphere 1) : e (boundaryInclusion 1 z) ∈ Cube.boundary (Fin 1) :=
    (P202.Topology.DiskCylinder.cube_boundary 1 (boundaryInclusion 1 z)).mpr
      (by change ‖z.val‖ = 1; simpa only [Metric.mem_sphere, dist_zero_right] using z.property)
  have hb' (p : Fin 1 → I) (hp : p ∈ Cube.boundary (Fin 1)) :
      ∃ z : Sphere 1, e (boundaryInclusion 1 z) = p := by
    let z := e.symm p
    have hz := (P202.Topology.DiskCylinder.cube_boundary 1 z).mp (e.apply_symm_apply p ▸ hp)
    exact ⟨⟨z.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩, e.apply_symm_apply p⟩
  have all (p : HomotopyGroup.Pi 1 Y Y.point) : p = 1 := by
    refine Quotient.inductionOn p (fun g => ?_)
    rw [HomotopyGroup.one_def]
    apply Quotient.sound
    let f := g.val.comp (e : C(Disk 1, (Fin 1 → I)))
    obtain ⟨K, K₀, Kbase, K₁⟩ := P202.Topology.CellularApproximation.diskCompression 1 f
      (fun z => (GenLoop.boundary g _ (hb z)).symm ▸ hpt)
    let v : C((Fin 1 → I), skeletonLT Y 2) :=
      ⟨fun p => ⟨K (e.symm p, 1), K₁ (e.symm p)⟩,
        (K.continuous.comp (e.symm.continuous.prodMk continuous_const)).subtype_mk _⟩
    have hv (p : Fin 1 → I) (hp : p ∈ Cube.boundary (Fin 1)) : (v p).val = g p := by
      obtain ⟨z, rfl⟩ := hb' p hp
      change K (e.symm (e (boundaryInclusion 1 z)), 1) = g (e (boundaryInclusion 1 z))
      rw [e.symm_apply_apply]
      exact Kbase z 1
    let g' : GenLoop (Fin 1) Y Y.point :=
      ⟨⟨fun p => (v p).val, continuous_subtype_val.comp v.continuous⟩,
        fun p hp => (hv p hp).trans (GenLoop.boundary g p hp)⟩
    have first : GenLoop.Homotopic g g' := by
      refine ⟨⟨⟨⟨fun p => K (e.symm p.2, p.1),
        K.continuous.comp ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
        ?_, fun _ => rfl⟩, ?_⟩⟩
      · intro p
        exact (K₀ (e.symm p)).trans (congrArg g (e.apply_symm_apply p))
      · intro t p hp
        obtain ⟨z, rfl⟩ := hb' p hp
        change K (e.symm (e (boundaryInclusion 1 z)), t) = g (e (boundaryInclusion 1 z))
        rw [e.symm_apply_apply]
        exact Kbase z t
    have last : GenLoop.Homotopic g' GenLoop.const := by
      refine ⟨⟨⟨⟨fun p => H (v p.2, p.1),
        H.continuous.comp ((v.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
        fun p => H₀ (v p), fun p => H₁ (v p)⟩, ?_⟩⟩
      intro t p hp
      have he := GenLoop.boundary g' p hp
      exact (Hbase (v p) t he).trans he.symm
    exact first.trans last
  exact ⟨fun a b => (all a).trans (all b).symm⟩

end SuspensionFundamentalGroup


section AbsoluteConnectivity

open JointGeometry.RelativeExcision.Specs (ConnectedThrough PairConnectedThrough fiber pointedMap)
open KTheoryFoundations.TopologyModelSpec (PiSucc piSuccMap piOneIso fiberBasepoint)
open KTheoryFoundations.FiberGroups (boundaryMap exactHomotopyGroups)
open P202Specs.SingularChains (reducedHomology reducedFunctor)
open P202Specs.RelativeSingularChains (reducedRelativeHomology relativeHomology sequence)
open P202Specs.ChainLES (DegreewiseShortExact)

private theorem exists_vertexPair (X : BasedCW.{u}) :
    letI := X.cells
    ∃ A : BasedPair X, (A.subcomplex : Set X.toBasedSpace) = {X.point} := by
  let := X.cells
  let : T2Space X.toBasedSpace := X.hausdorff
  obtain ⟨c, hc⟩ := X.pointCell
  have hec : Topology.CWComplex.openCell (C := (univ : Set X.toBasedSpace)) 0 c = {X.point} := by
    rw [Topology.CWComplex.openCell_zero_eq_singleton] at hc ⊢
    exact congrArg singleton (mem_singleton_iff.mp hc).symm
  let J (n : ℕ) : Set (Topology.CWComplex.cell (univ : Set X.toBasedSpace) n) :=
    {d | (⟨n,d⟩ : Σ m, Topology.CWComplex.cell (univ : Set X.toBasedSpace) m) = ⟨0,c⟩}
  let S : Subcomplex X :=
    { carrier := {X.point}
      «I» := J
      closed' := isClosed_singleton
      union' := by
        rw [empty_union, ← hec]
        ext p
        constructor
        · intro hp
          obtain ⟨n, ⟨d, hd⟩, hp⟩ := mem_iUnion₂.mp hp
          have eq : (⟨n,d⟩ : Σ m, Topology.CWComplex.cell (univ : Set X.toBasedSpace) m) = ⟨0,c⟩ := hd
          have e := congrArg (fun z : Σ m, Topology.CWComplex.cell (univ : Set X.toBasedSpace) m =>
            Topology.CWComplex.openCell (C := (univ : Set X.toBasedSpace)) z.1 z.2) eq
          exact e ▸ hp
        · intro hp
          exact mem_iUnion₂.mpr ⟨0, ⟨c, rfl⟩, hp⟩ }
  exact ⟨⟨S, rfl⟩, rfl⟩

private theorem pairConnectedThrough_vertex {A X : BasedSpace.{u}} [Subsingleton A]
    (j : BasedMap A X) [SimplyConnectedSpace X] (r : ℕ) :
    PairConnectedThrough j r ↔ ConnectedThrough X r := by
  let f := pointedMap j
  have hpA : ∀ n : ℕ, Subsingleton (PiSucc n A.point) := by
    intro n
    exact ⟨fun a b => Quotient.inductionOn₂ a b
      (fun p q => congrArg Quotient.mk' (GenLoop.ext p q (fun _ => Subsingleton.elim _ _)))⟩
  have hpX : Subsingleton (PiSucc 0 X.point) := (piOneIso X.point).injective.subsingleton
  have equiv (n : ℕ) : Subsingleton (PiSucc n (fiberBasepoint f)) ↔
      Subsingleton (PiSucc (n + 1) X.point) := by
    obtain ⟨ex₁, ex₂, _⟩ := exactHomotopyGroups f n
    have hs : Function.Surjective (boundaryMap f n) :=
      fun a => (ex₂ a).mp ((hpA n).elim _ _)
    have hi : Function.Injective (boundaryMap f n) := by
      apply (injective_iff_map_eq_one (boundaryMap f n)).mpr
      intro a ha
      obtain ⟨b, hb⟩ := (ex₁ a).mp ha
      have eb : b = 1 := (hpA (n+1)).elim _ _
      exact hb.symm.trans (eb ▸ map_one _)
    exact ⟨fun _ => hi.subsingleton, fun _ => hs.subsingleton⟩
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    intro i hi hir
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    cases n with
    | zero => exact hpX
    | succ n => exact (equiv n).mp ((hp.2 (by omega)).2 (n + 1) (by omega) (by omega))
  · intro hc
    refine ⟨hc.1, fun hr => ⟨fiber_pathConnected j ?_ hpX, ?_⟩⟩
    · exact ⟨⟨A.point⟩, fun x y => ⟨(Subsingleton.elim x y) ▸ Path.refl x⟩⟩
    · intro i hi hir
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact (equiv n).mpr (hc.2 (n + 2) (by omega) (by omega))

private def vertexRelativeHomologyIso {X : BasedCW.{u}} (A : BasedPair X)
    [Subsingleton (subspace A)] (j : ℤ) :
    reducedHomology ℤ ℤ X.space j ≅ relativeHomology ℤ ℤ (pair A) j := by
  let P := pair A
  let α := Classical.choice (P202.RelativeSingularChains.relative_versions_iso ℤ ℤ P)
  let S := sequence (reducedFunctor ℤ ℤ) P
  let hS := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.RelativeSingularChains.reduced_short_exact ℤ ℤ P)
  letI : Subsingleton P.sub := ‹Subsingleton (subspace A)›
  letI : Nonempty P.sub := ⟨(subspace A).point⟩
  have hzero (k : ℤ) : IsZero (S.X₁.homology k) :=
    P202.PrismHomotopy.contractible ℤ ℤ P.sub k
  letI : Mono (HomologicalComplex.homologyMap S.g j) :=
    (hS.homology_exact₂ j).mono_g ((hzero j).eq_of_src _ _)
  letI : Epi (HomologicalComplex.homologyMap S.g j) :=
    (hS.homology_exact₃ j (j - 1) (by simp)).epi_f ((hzero (j - 1)).eq_of_tgt _ _)
  let hIso : IsIso (HomologicalComplex.homologyMap S.g j) := isIso_of_mono_of_epi _
  exact (@asIso _ _ _ _ (HomologicalComplex.homologyMap S.g j) hIso) ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso α

private theorem connectedThrough_iff_reducedHomology (X : BasedCW.{u})
    [SimplyConnectedSpace X.toBasedSpace] (r : ℕ) :
    ConnectedThrough X.toBasedSpace r ↔ ∀ j : ℤ, j ≤ (r : ℤ) → IsZero (reducedHomology ℤ ℤ X.space j) := by
  letI := X.cells
  obtain ⟨A, hA⟩ := exists_vertexPair X
  letI : Subsingleton (subspace A) := by
    constructor
    intro a b
    apply Subtype.ext
    have ha := a.property
    have hb := b.property
    change a.val ∈ (A.subcomplex : Set X.toBasedSpace) at ha
    change b.val ∈ (A.subcomplex : Set X.toBasedSpace) at hb
    exact ((le_of_eq hA) ha).trans (((le_of_eq hA) hb) : b.val = X.point).symm
  letI : Nonempty (subspace A) := ⟨(subspace A).point⟩
  letI : SimplyConnectedSpace (subspace A) := inferInstance
  rw [← pairConnectedThrough_vertex (inclusion A), pairConnectedThrough_iff_relativeHomology]
  exact forall_congr' (fun j => imp_congr_right (fun _ => (vertexRelativeHomologyIso A j).isZero_iff.symm))

theorem suspension_connectedThrough (X : BasedCW.{u}) {r : ℕ} (h : ConnectedThrough X.toBasedSpace r)
    (hr : 1 ≤ r) : ConnectedThrough (suspension X.toBasedSpace) (r + 1) := by
  haveI : SimplyConnectedSpace X.toBasedSpace := simplyConnected_of_piOne h.1 (h.2 1 le_rfl hr)
  letI : SimplyConnectedSpace (suspensionCW X).toBasedSpace := suspension_simplyConnected X h.1
  have hv := (connectedThrough_iff_reducedHomology X r).mp h
  have hz := (connectedThrough_iff_reducedHomology (suspensionCW X) 1).mp
    (show ConnectedThrough (suspensionCW X).toBasedSpace 1 from
      ⟨inferInstance, fun n hn hₙ => by
        have e : n = 1 := by omega
        subst n
        exact (piOneIso (suspensionCW X).point).injective.subsingleton⟩)
  apply (connectedThrough_iff_reducedHomology (suspensionCW X) (r + 1)).mpr
  intro j hj
  by_cases h₁ : j ≤ 1
  · exact hz j h₁
  · let n := (j - 1).toNat
    have hcast : (n : ℤ) + 1 = j := by omega
    rw [← hcast]
    exact (reducedHomologySuspension X n).isZero_iff.mpr (hv n (by omega))

end AbsoluteConnectivity


set_option backward.isDefEq.respectTransparency false

section NaturalHomology

open P202Specs.GoodPairQuotient
open P202Specs.SingularChains (reducedFunctor reducedHomology reducedHomologyFunctor)
open P202Specs.RelativeSingularChains
open JointGeometry.SpaceCofibers.Specs.Foundations (quotientMapOfPair quotientPairMapOfPair)
open HomologicalComplex

private def reducedQuotientHomologyIso (D : Data.{u}) (n : ℕ) :
    reducedRelativeHomology ℤ ℤ D.pair n ≅ reducedHomology ℤ ℤ (quotientSpace D.pair) n := by
  letI := P202.GoodPairQuotient.reduced_relative_quotient_isIso_conditional
    P202.Excision.isomorphism P202.Excision.naturality ℤ D n
  letI := P202.GoodPairQuotient.quotient_reduced_projection_isIso ℤ D.pair D.nonempty n
  exact asIso (homologyMap (relativeMap (reducedFunctor ℤ ℤ) (quotientPairMap D.pair)) (n : ℤ)) ≪≫
    (asIso (homologyMap (projection (reducedFunctor ℤ ℤ) (quotientPair D.pair)) (n : ℤ))).symm

private theorem reducedQuotientHomologyIso_projection (D : Data.{u}) (n : ℕ) :
    (reducedQuotientHomologyIso D n).hom ≫
      homologyMap (projection (reducedFunctor ℤ ℤ) (quotientPair D.pair)) (n : ℤ) =
    homologyMap (relativeMap (reducedFunctor ℤ ℤ) (quotientPairMap D.pair)) (n : ℤ) := by
  let h := P202.GoodPairQuotient.quotient_reduced_projection_isIso ℤ D.pair D.nonempty (n : ℤ)
  let e := @asIso _ _ _ _
    (homologyMap (projection (reducedFunctor ℤ ℤ) (quotientPair D.pair)) (n : ℤ)) h
  change (_ ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  rfl

private theorem reducedQuotientHomologyIso_natural {D E : Data.{u}} (f : D.pair ⟶ E.pair) (n : ℕ) :
    homologyMap (relativeMap (reducedFunctor ℤ ℤ) f) (n : ℤ) ≫
        (reducedQuotientHomologyIso E n).hom =
      (reducedQuotientHomologyIso D n).hom ≫
        (reducedHomologyFunctor ℤ ℤ n).map (quotientMapOfPair f) := by
  let K := reducedFunctor ℤ ℤ
  let F := homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) (n : ℤ)
  haveI := P202.GoodPairQuotient.quotient_reduced_projection_isIso ℤ E.pair E.nonempty (n : ℤ)
  apply (cancel_mono (homologyMap (projection K (quotientPair E.pair)) (n : ℤ))).mp
  change homologyMap (relativeMap K f) (n : ℤ) ≫ (reducedQuotientHomologyIso E n).hom ≫
      homologyMap (projection K (quotientPair E.pair)) (n : ℤ) =
    (reducedQuotientHomologyIso D n).hom ≫ (reducedHomologyFunctor ℤ ℤ n).map (quotientMapOfPair f) ≫
      homologyMap (projection K (quotientPair E.pair)) (n : ℤ)
  rw [reducedQuotientHomologyIso_projection]
  have p := congrArg (fun a => F.map a) (projection_map K (quotientPairMapOfPair f))
  change _ ≫ _ = (reducedQuotientHomologyIso D n).hom ≫
    homologyMap (K.map (quotientPairMapOfPair f).map) (n : ℤ) ≫
      homologyMap (projection K (quotientPair E.pair)) (n : ℤ)
  simp only [F, homologyFunctor_map, homologyMap_comp] at p
  have p' := congrArg (fun t => (reducedQuotientHomologyIso D n).hom ≫ t) p
  refine Eq.trans ?_ p'
  erw [← Category.assoc, reducedQuotientHomologyIso_projection,
    ← homologyMap_comp, ← homologyMap_comp]
  change F.map (((relativeFunctor K).map f) ≫ ((relativeFunctor K).map (quotientPairMap E.pair))) =
    F.map (((relativeFunctor K).map (quotientPairMap D.pair)) ≫
      ((relativeFunctor K).map (quotientPairMapOfPair f)))
  erw [← Functor.map_comp, ← Functor.map_comp]
  congr 2

open JointGeometry.SpaceCofibers (PointedCellularSpace)
open JointGeometry.SpaceCofibers.ConeGeometry (coneGoodPair coneBaseHomeomorph coneQuotientHomeomorph
  coneBaseHomeomorph_natural coneQuotientHomeomorph_natural)
open JointGeometry.SpaceCofibers.Specs.ConeGeometry (conePair conePairMap reducedCone)

private def coneHomologyBoundary (X : BasedSpace.{u}) (n : ℕ) :
    reducedRelativeHomology ℤ ℤ (conePair X) (n+1 : ℤ) ≅
      reducedHomology ℤ ℤ (conePair X).sub n := by
  letI : ContractibleSpace (conePair X).space := JointGeometry.SpaceCofibers.ConeGeometry.coneContractible X
  let q := HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.reduced_short_exact ℤ ℤ (conePair X))
  exact q.δIso (n+1 : ℤ) n (by simp) (P202.PrismHomotopy.contractible ℤ ℤ _ _)
    (P202.PrismHomotopy.contractible ℤ ℤ _ _)

private theorem coneHomologyBoundary_natural {X Y : BasedSpace.{u}}
    (f : BasedMap X Y) (n : ℕ) :
    homologyMap (relativeMap (reducedFunctor ℤ ℤ) (conePairMap f)) (n+1 : ℤ) ≫
      (coneHomologyBoundary Y n).hom =
    (coneHomologyBoundary X n).hom ≫
      (reducedHomologyFunctor ℤ ℤ n).map (conePairMap f).restrict := by
  exact (P202.ChainLES.naturality
    (sequenceMap (reducedFunctor ℤ ℤ) (conePairMap f))
    (P202.RelativeSingularChains.reduced_short_exact ℤ ℤ (conePair X))
    (P202.RelativeSingularChains.reduced_short_exact ℤ ℤ (conePair Y))).2.2
    (n+1 : ℤ) n (by simp) |>.symm


private def naturalSuspensionIso (X : PointedCellularSpace.{u}) [T1Space X.toBasedSpace] (n : ℕ) :
    reducedHomology ℤ ℤ (suspension X.toBasedSpace).space (n+1 : ℤ) ≅
      reducedHomology ℤ ℤ X.space n :=
  (reducedHomologyFunctor ℤ ℤ (n+1 : ℤ)).mapIso
    (TopCat.isoOfHomeo (coneQuotientHomeomorph X.toBasedSpace)).symm ≪≫
  (reducedQuotientHomologyIso (coneGoodPair X) (n+1)).symm ≪≫
  coneHomologyBoundary X.toBasedSpace n ≪≫
  (reducedHomologyFunctor ℤ ℤ n).mapIso (TopCat.isoOfHomeo (coneBaseHomeomorph X.toBasedSpace)).symm

private theorem inverse_square {C : Type*} [Category C] {A B D E : C}
    (i : A ≅ B) (j : D ≅ E) {f : A ⟶ D} {g : B ⟶ E}
    (h : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv = i.inv ≫ f := by
  calc
    g ≫ j.inv = i.inv ≫ (i.hom ≫ g) ≫ j.inv := by
      simp only [← Category.assoc, i.inv_hom_id, Category.id_comp]
    _ = i.inv ≫ f := by simp only [← h, Category.assoc, j.hom_inv_id, Category.comp_id]

private theorem naturalSuspensionIso_natural (X Y : PointedCellularSpace.{u})
    [T1Space X.toBasedSpace] [T1Space Y.toBasedSpace]
    (f : BasedMap X.toBasedSpace Y.toBasedSpace) (n : ℕ) :
    (reducedHomologyFunctor ℤ ℤ (n+1 : ℤ)).map (TopCat.ofHom (suspMap f).hom) ≫
      (naturalSuspensionIso Y n).hom =
    (naturalSuspensionIso X n).hom ≫
      (reducedHomologyFunctor ℤ ℤ n).map (TopCat.ofHom f.hom) := by
  let qX := TopCat.isoOfHomeo (coneQuotientHomeomorph X.toBasedSpace)
  let qY := TopCat.isoOfHomeo (coneQuotientHomeomorph Y.toBasedSpace)
  let bX : X.space ≅ (conePair X.toBasedSpace).sub :=
    TopCat.isoOfHomeo (coneBaseHomeomorph X.toBasedSpace)
  let bY : Y.space ≅ (conePair Y.toBasedSpace).sub :=
    TopCat.isoOfHomeo (coneBaseHomeomorph Y.toBasedSpace)
  let d := conePairMap f
  have e₁ : qX.hom ≫ TopCat.ofHom (suspMap f).hom = quotientMapOfPair d ≫ qY.hom := by
    exact TopCat.hom_ext (ContinuousMap.ext (fun x => (coneQuotientHomeomorph_natural f x).symm))
  have e₁' : TopCat.ofHom (suspMap f).hom ≫ qY.inv = qX.inv ≫ quotientMapOfPair d := by
    exact inverse_square qX qY e₁.symm
  have e₂ : bX.hom ≫ d.restrict = TopCat.ofHom f.hom ≫ bY.hom := by
    exact TopCat.hom_ext (ContinuousMap.ext (coneBaseHomeomorph_natural f))
  have e₂' : d.restrict ≫ bY.inv = bX.inv ≫ TopCat.ofHom f.hom := by
    exact inverse_square bX bY e₂.symm
  let aX := reducedQuotientHomologyIso (coneGoodPair X) (n+1)
  let aY := reducedQuotientHomologyIso (coneGoodPair Y) (n+1)
  let F := reducedHomologyFunctor ℤ ℤ (n+1 : ℤ)
  let G := reducedHomologyFunctor ℤ ℤ n
  have p : homologyMap (relativeMap (reducedFunctor ℤ ℤ) d) (n+1 : ℤ) ≫ aY.hom =
      aX.hom ≫ F.map (quotientMapOfPair d) := by
    have e := reducedQuotientHomologyIso_natural
      (D := coneGoodPair X) (E := coneGoodPair Y) d (n+1)
    exact e
  have p' : F.map (quotientMapOfPair d) ≫ aY.inv =
      aX.inv ≫ homologyMap (relativeMap (reducedFunctor ℤ ℤ) d) (n+1 : ℤ) := by
    exact inverse_square aX aY p
  let δX := (coneHomologyBoundary X.toBasedSpace n).hom
  let δY := (coneHomologyBoundary Y.toBasedSpace n).hom
  change F.map (TopCat.ofHom (suspMap f).hom) ≫
      ((F.map qY.inv ≫ aY.inv) ≫ δY ≫ G.map bY.inv) =
    ((F.map qX.inv ≫ aX.inv) ≫ δX ≫ G.map bX.inv) ≫ G.map (TopCat.ofHom f.hom)
  have uq := congrArg (fun g => F.map g) e₁'
  have ub := congrArg (fun g => G.map g) e₂'
  simp only [Functor.map_comp] at uq ub
  have ud : homologyMap (relativeMap (reducedFunctor ℤ ℤ) d) (n+1 : ℤ) ≫ δY =
      δX ≫ G.map d.restrict := coneHomologyBoundary_natural f n
  calc
    _ = ((F.map (TopCat.ofHom (suspMap f).hom) ≫ F.map qY.inv) ≫ aY.inv) ≫
        δY ≫ G.map bY.inv := by simp only [Category.assoc]
    _ = (F.map qX.inv ≫ (F.map (quotientMapOfPair d) ≫ aY.inv)) ≫ δY ≫ G.map bY.inv := by
      rw [uq]
      simp only [Category.assoc]
    _ = (F.map qX.inv ≫ aX.inv) ≫
        (homologyMap (relativeMap (reducedFunctor ℤ ℤ) d) (n+1 : ℤ) ≫ δY) ≫ G.map bY.inv := by
      rw [p']
      simp only [Category.assoc]
    _ = _ := by
      rw [ud]
      simp only [Category.assoc]
      exact congrArg (fun t => F.map qX.inv ≫ aX.inv ≫ δX ≫ t) ub

end NaturalHomology


section Transfer

open JointGeometry.RelativeExcision.Specs (ConnectedThrough PairConnectedThrough fiber pointedMap)
open KTheoryFoundations.TopologyModelSpec (IsWeakEquivalence piSuccMap)
open KTheoryFoundations.FiberGroupSpec (squareFiberMap)
open private mapFiberAt_weakEquivalence homeomorphWeakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping

private theorem pointedPi_injective {X Y : BasedSpace.{u}} (b : BasedMap X Y)
    (hb : IsWeakEquivalence b.hom) (n : ℕ) :
    Function.Injective (piSuccMap n (pointedMap b)) := by
  obtain ⟨Y, y⟩ := Y
  obtain ⟨b, h⟩ := b
  change C(X, Y) at b
  change b X.point = y at h
  subst y
  exact (hb.2 n X.point).injective

private theorem connectedThrough_of_weak {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : IsWeakEquivalence f.hom) {r : ℕ} (h : ConnectedThrough Y r) :
    ConnectedThrough X r := by
  let := h.1
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk X.point⟩, hf.1.injective.subsingleton⟩, ?_⟩
  intro n hn hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let := h.2 (n+1) hn hr
  exact (pointedPi_injective f hf n).subsingleton

theorem connectedThrough_of_homeomorph {X Y : BasedSpace.{u}} (e : X ≃ₜ Y)
    (he : e X.point = Y.point) {r : ℕ} (h : ConnectedThrough Y r) : ConnectedThrough X r :=
  connectedThrough_of_weak (homeomorphMap e he) (homeomorphWeakEquivalence e) h

theorem pairConnectedThrough_of_homeomorph {A B X Y : BasedSpace.{u}}
    {j : BasedMap A X} {k : BasedMap B Y} (a : A ≃ₜ B) (b : X ≃ₜ Y)
    (ha : a A.point = B.point) (hb : b X.point = Y.point) (h : ∀ x, b (j x) = k (a x))
    {r : ℕ} (hk : PairConnectedThrough k r) : PairConnectedThrough j r := by
  let f := homeomorphMap a ha
  let g := homeomorphMap b hb
  let e : g.hom.comp j.hom = k.hom.comp f.hom := ContinuousMap.ext h
  let F := squareFiberMap (f := pointedMap j) (g := pointedMap k) (pointedMap f) (pointedMap g) e
  let w : BasedMap (fiber j) (fiber k) := ⟨F.map, F.point⟩
  let e' : TopCat.ofHom j.hom ≫ TopCat.ofHom g.hom =
      TopCat.ofHom f.hom ≫ TopCat.ofHom k.hom := TopCat.hom_ext e
  have hw : IsWeakEquivalence w.hom :=
    mapFiberAt_weakEquivalence (TopCat.ofHom f.hom) (TopCat.ofHom g.hom)
      e' X.point Y.point hb (homeomorphWeakEquivalence a) (homeomorphWeakEquivalence b)
  let := hk.1
  exact ⟨b.symm.surjective.pathConnectedSpace b.symm.continuous, fun hr =>
    connectedThrough_of_weak w hw (hk.2 hr)⟩

end Transfer


section RelativeConnectivityIncrease

open JointGeometry.RelativeExcision.Specs (ConnectedThrough PairConnectedThrough)
open JointGeometry.SpaceCofibers (basedCellular subcomplexCellular)
open P202Specs.SingularChains (reducedFunctor reducedHomology reducedHomologyFunctor)
open P202Specs.RelativeSingularChains
open HomologicalComplex

private abbrev reducedInclusion (P : JointGeometry.Homology.Specs.Pair.{u}) (j : ℤ) :=
  (reducedHomologyFunctor ℤ ℤ j).map P.inclusion

private abbrev integralReducedPairSequence (P : JointGeometry.Homology.Specs.Pair.{u}) :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.reduced_short_exact ℤ ℤ P)

private theorem reducedInclusion_epi {P : JointGeometry.Homology.Specs.Pair.{u}} {j : ℤ}
    (h : IsZero (reducedRelativeHomology ℤ ℤ P j)) :
    Epi (reducedInclusion P j) :=
  ((integralReducedPairSequence P).homology_exact₂ j).epi_f (h.eq_of_tgt _ _)

private theorem reducedInclusion_mono {P : JointGeometry.Homology.Specs.Pair.{u}} {j : ℤ}
    (h : IsZero (reducedRelativeHomology ℤ ℤ P (j+1))) :
    Mono (reducedInclusion P j) :=
  ((integralReducedPairSequence P).homology_exact₁ (j+1) j (by simp)).mono_g (h.eq_of_src _ _)

private theorem reducedRelativeHomology_zero {P : JointGeometry.Homology.Specs.Pair.{u}} {j : ℤ}
    [he : Epi (reducedInclusion P j)] [hm : Mono (reducedInclusion P (j-1))] :
    IsZero (reducedRelativeHomology ℤ ℤ P j) := by
  let h := integralReducedPairSequence P
  exact (h.homology_exact₃ j (j-1) (by simp)).isZero_X₂
    ((h.homology_exact₂ j).epi_f_iff.mp he)
    ((h.homology_exact₁ j (j-1) (by simp)).mono_g_iff.mp hm)

private theorem suspended_reducedInclusion_eq {X : BasedCW.{u}} (A : BasedPair X) (n : ℕ) :
    ∃ (eA : reducedHomology ℤ ℤ (pair (suspensionPair A)).sub (n+1 : ℤ) ≅
          reducedHomology ℤ ℤ (pair A).sub n)
      (eX : reducedHomology ℤ ℤ (pair (suspensionPair A)).space (n+1 : ℤ) ≅
          reducedHomology ℤ ℤ (pair A).space n),
      reducedInclusion (pair (suspensionPair A)) (n+1 : ℤ) = eA.hom ≫
        reducedInclusion (pair A) n ≫ eX.inv := by
  let := X.hausdorff
  let : T2Space (subspace A) := IsEmbedding.subtypeVal.t2Space
  let XA := subcomplexCellular A
  let XX := basedCellular X
  letI : T1Space XA.toBasedSpace := (inferInstance : T1Space (subspace A))
  letI : T1Space XX.toBasedSpace := (inferInstance : T1Space X.toBasedSpace)
  let B := suspensionPair A
  let F := reducedHomologyFunctor ℤ ℤ (n+1 : ℤ)
  let w : (pair B).sub ≅ (suspension (subspace A)).space :=
    TopCat.isoOfHomeo (suspensionPair_subspaceHomeomorph A)
  have hw : (pair B).inclusion = w.hom ≫ TopCat.ofHom (suspMap (inclusion A)).hom :=
    TopCat.hom_ext (ContinuousMap.ext (fun p => (suspensionPair_subspaceHomeomorph_comm A p).symm))
  let a := naturalSuspensionIso XA n
  let b := naturalSuspensionIso XX n
  refine ⟨F.mapIso w ≪≫ a, b, ?_⟩
  have hn := naturalSuspensionIso_natural XA XX (inclusion A) n
  apply (cancel_mono b.hom).mp
  change F.map (pair B).inclusion ≫ b.hom = (F.map w.hom ≫ a.hom) ≫
    reducedInclusion (pair A) n ≫ b.inv ≫ b.hom
  rw [hw]
  have hmap := F.map_comp w.hom (TopCat.ofHom (suspMap (inclusion A)).hom)
  erw [hmap]
  simp only [Category.assoc]
  erw [b.inv_hom_id, Category.comp_id, hn]
  rfl

private theorem suspended_pair_step {X : BasedCW.{u}} (A : BasedPair X) {r : ℕ}
    (hr : 2 ≤ r) (hA : ConnectedThrough (subspace A) 1)
    (h : PairConnectedThrough (inclusion A) r) :
    PairConnectedThrough (suspMap (inclusion A)) (r + 1) := by
  let B := suspensionPair A
  let : SimplyConnectedSpace X.toBasedSpace :=
    simplyConnected_of_pairConnectedThrough (inclusion A) (by omega) h hA
  let : SimplyConnectedSpace (subspace A) :=
    simplyConnected_of_piOne hA.1 (hA.2 1 le_rfl le_rfl)
  let : SimplyConnectedSpace (suspensionCW X).toBasedSpace := suspension_simplyConnected X h.1
  have hSA : SimplyConnectedSpace (suspension (subspace A)) :=
    suspension_simplyConnected (pairSubspaceCW A) hA.1
  let : SimplyConnectedSpace (subspace B) :=
    (suspensionPair_subspaceHomeomorph A).toHomotopyEquiv.simplyConnectedSpace_iff.mpr hSA
  let : SimplyConnectedSpace (pairSubspaceCW B).toBasedSpace := (inferInstance : SimplyConnectedSpace (subspace B))
  have ho (j : ℤ) (hj : j ≤ (r : ℤ)) : IsZero (reducedRelativeHomology ℤ ℤ (pair A) j) := by
    let α := Classical.choice
      (P202.RelativeSingularChains.relative_versions_iso ℤ ℤ (pair A))
    exact ((HomologicalComplex.homologyFunctor _ _ j).mapIso α).isZero_iff.mpr
      ((pairConnectedThrough_iff_relativeHomology A r).mp h j hj)
  have hn (j : ℤ) (hj : j ≤ (r : ℤ) + 1) :
      IsZero (reducedRelativeHomology ℤ ℤ (pair B) j) := by
    by_cases hneg : j < 0
    · exact (P202.RelativeSingularChains.reduced_negative ℤ ℤ (pair B) j hneg).2
    have hX₀ : IsZero (reducedHomology ℤ ℤ (pair B).space 0) :=
      (connectedThrough_iff_reducedHomology (suspensionCW X) 1).mp
        ⟨inferInstance, fun n hn hₙ => by
          have e : n = 1 := by omega
          subst n
          exact (KTheoryFoundations.TopologyModelSpec.piOneIso (suspensionCW X).point).injective.subsingleton⟩ 0 (by omega)
    have hepi : Epi (reducedInclusion (pair B) j) := by
      by_cases hb : j = 0
      · subst j
        exact ⟨fun g h _ => hX₀.eq_of_src g h⟩
      let n := (j-1).toNat
      have en : (n : ℤ) + 1 = j := by omega
      rw [← en]
      obtain ⟨a, b, e⟩ := suspended_reducedInclusion_eq A n
      rw [e]
      exact epi_comp' (inferInstance : Epi a.hom)
        (epi_comp' (reducedInclusion_epi (ho n (by omega))) (inferInstance : Epi b.inv))
    have hmono : Mono (reducedInclusion (pair B) (j-1)) := by
      by_cases hb : j ≤ 1
      · have hzero := (connectedThrough_iff_reducedHomology (pairSubspaceCW B) 1).mp
          (show ConnectedThrough (pairSubspaceCW B).toBasedSpace 1 from
            ⟨inferInstance, fun n hn hₙ => by
              have e : n = 1 := by omega
              subst n
              exact (KTheoryFoundations.TopologyModelSpec.piOneIso (pairSubspaceCW B).point).injective.subsingleton⟩)
        exact ⟨fun g h _ => (hzero (j-1) (by omega)).eq_of_tgt g h⟩
      let n := (j-2).toNat
      have en : (n : ℤ) + 1 = j - 1 := by omega
      rw [← en]
      obtain ⟨a, b, e⟩ := suspended_reducedInclusion_eq A n
      rw [e]
      exact mono_comp' (inferInstance : Mono a.hom)
        (mono_comp' (reducedInclusion_mono (ho ((n : ℤ) + 1) (by omega))) (inferInstance : Mono b.inv))
    exact @reducedRelativeHomology_zero _ _ hepi hmono
  have hp : PairConnectedThrough (inclusion B) (r+1) := by
    apply (pairConnectedThrough_iff_relativeHomology B (r+1)).mpr
    intro j hj
    let α := Classical.choice
      (P202.RelativeSingularChains.relative_versions_iso ℤ ℤ (pair B))
    exact ((HomologicalComplex.homologyFunctor _ _ j).mapIso α).isZero_iff.mp (hn j (by omega))
  let e := suspensionPair_subspaceHomeomorph A
  have ep : e (subspace B).point = (suspension (subspace A)).point := by
    let := X.cells
    let := X.hausdorff
    exact (suspMap_closedEmbedding (inclusion A) (A.subcomplex.closed.isClosedEmbedding_subtypeVal)).injective
      ((suspensionPair_subspaceHomeomorph_comm A (subspace B).point).trans
        (suspMap (inclusion A)).point_eq.symm)
  exact pairConnectedThrough_of_homeomorph e.symm (Homeomorph.refl _)
    (e.symm_apply_eq.mpr ep.symm) rfl
    (fun x => (suspensionPair_subspaceHomeomorph_comm A (e.symm x)).symm.trans
      (congrArg (suspMap (inclusion A)) (e.apply_symm_apply x))) hp

end RelativeConnectivityIncrease


open JointGeometry.RelativeExcision.Specs (ConnectedThrough PairConnectedThrough) in
theorem suspendedPairConnectivity : Specs.suspendedPairConnectivity.{u} := by
  intro X A r s k hr hs hJ hA
  induction k with
  | zero => simpa only [Nat.add_zero, iteratedSuspMap, iteratedSuspension] using And.intro hJ hA
  | succ k ih =>
    obtain ⟨Y, B, eX, eA, _, pX, pA, _, comm, _⟩ := suspendedPairModel A k
    have hB := connectedThrough_of_homeomorph eA pA ih.2
    have hY := pairConnectedThrough_of_homeomorph eA eX pA pX comm ih.1
    have hB₁ : ConnectedThrough (subspace B) 1 :=
      ⟨hB.1, fun n hn hₙ => hB.2 n hn (by omega)⟩
    have hrel := suspended_pair_step B (by omega) hB₁ hY
    have habs := suspension_connectedThrough (pairSubspaceCW B) hB (by omega)
    let uA := suspensionHomeomorph eA pA
    let uX := suspensionHomeomorph eX pX
    have huA := suspensionHomeomorph_point eA pA
    have huX := suspensionHomeomorph_point eX pX
    have hcomm x : uX.symm (suspMap (iteratedSuspMap (inclusion A) k) x) =
        suspMap (inclusion B) (uA.symm x) := by
      apply uX.injective
      calc
        _ = suspMap (iteratedSuspMap (inclusion A) k) x := uX.apply_symm_apply _
        _ = suspMap (iteratedSuspMap (inclusion A) k) (uA (uA.symm x)) :=
          (congrArg (suspMap (iteratedSuspMap (inclusion A) k)) (uA.apply_symm_apply x)).symm
        _ = uX (suspMap (inclusion B) (uA.symm x)) :=
          (suspension_square eA pA eX pX comm (uA.symm x)).symm
    have hpair := pairConnectedThrough_of_homeomorph uA.symm uX.symm
      (uA.symm_apply_eq.mpr huA.symm) (uX.symm_apply_eq.mpr huX.symm) hcomm hrel
    have hspace := connectedThrough_of_homeomorph uA.symm (uA.symm_apply_eq.mpr huA.symm) habs
    exact ⟨hpair, hspace⟩

end JointGeometry.RelativeExcision.SuspensionPairs
