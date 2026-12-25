import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function CategoryTheory Topology
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open P202Specs.GoodPairQuotient

universe u

namespace JointGeometry.SpaceCofibers.ConeGeometry

abbrev reducedCone := @Specs.ConeGeometry.reducedCone
abbrev coneMk := @Specs.ConeGeometry.coneMk
abbrev coneBase := @Specs.ConeGeometry.coneBase
abbrev conePair := @Specs.ConeGeometry.conePair
abbrev conePairMap := @Specs.ConeGeometry.conePairMap

open Specs.ConeGeometry (coneMk_eq_point toSuspension quotientToSuspension ConeComparison)
open Specs.ConeGeometry.Expected
open P202.GoodPairQuotient (quotient_eq_iff quotientProjection_isQuotientMap
  quotient_preimage_neighborhood quotient_neighborhood_open)

@[simp] lemma toSuspension_mk (A : BasedSpace.{u}) (t : I) (a : A) :
    toSuspension A (coneMk A (t, a)) = suspMk A t a := rfl

@[simp] lemma quotientToSuspension_mk (A : BasedSpace.{u}) (t : I) (a : A) :
    quotientToSuspension A (quotientProjection (conePair A) (coneMk A (t,a))) =
      suspMk A t a := rfl

private lemma cylinderPair_closed (A : BasedSpace.{u}) [T1Space A] :
    IsClosed (Specs.ConeGeometry.cylinderPair A).subspace := by
  exact (isClosed_singleton (x := (0 : I))).preimage continuous_fst |>.union
    ((isClosed_singleton (x := A.point)).preimage continuous_snd)

private lemma coneProjection_closed (A : BasedSpace.{u}) [T1Space A] :
    IsClosedMap (coneMk A) := by
  classical
  let P := Specs.ConeGeometry.cylinderPair A
  intro S hS
  change IsClosed (quotientProjection P '' S)
  rw [← (quotientProjection_isQuotientMap P).isClosed_preimage]
  by_cases h : (S ∩ P.subspace).Nonempty
  · have heq : quotientProjection P ⁻¹' (quotientProjection P '' S) = S ∪ P.subspace := by
      ext x
      constructor
      · rintro ⟨y, hy, e⟩
        rcases (quotient_eq_iff P y x).mp e with rfl | ⟨_, hx⟩
        · exact Or.inl hy
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨x,hx,rfl⟩
        · obtain ⟨y, hy, hy'⟩ := h
          exact ⟨y,hy,(quotient_eq_iff P y x).mpr (Or.inr ⟨hy',hx⟩)⟩
    rw [heq]
    exact hS.union (cylinderPair_closed A)
  · suffices heq : quotientProjection P ⁻¹' (quotientProjection P '' S) = S by
      rw [heq]
      exact hS
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      rcases (quotient_eq_iff P y x).mp e with rfl | ⟨hy',_⟩
      · exact hy
      · exact (h ⟨y,hy,hy'⟩).elim
    · intro hx
      exact ⟨x,hx,rfl⟩

theorem coneBase_closedEmbedding : coneBase_closedEmbedding.{u} := by
  intro A _
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (coneBase A).hom.continuous
  · intro a b h
    rcases (quotient_eq_iff (Specs.ConeGeometry.cylinderPair A) (1,a) (1,b)).mp h with
      e | ⟨ha,hb⟩
    · exact congrArg Prod.snd e
    · have ha' : (1 : I) = 0 ∨ a = A.point := ha
      have hb' : (1 : I) = 0 ∨ b = A.point := hb
      exact (ha'.resolve_left one_ne_zero).trans (hb'.resolve_left one_ne_zero).symm
  · intro S hS
    have hprod : IsClosed (({1} : Set I) ×ˢ S) := isClosed_singleton.prod hS
    have heq : coneBase A '' S = coneMk A '' (({1} : Set I) ×ˢ S) := by
      ext z
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨(1,a), ⟨rfl,ha⟩, rfl⟩
      · rintro ⟨⟨t,a⟩,⟨ht,ha⟩,rfl⟩
        change t = 1 at ht
        subst t
        exact ⟨a,ha,rfl⟩
    rw [heq]
    exact coneProjection_closed A _ hprod

def coneBaseHomeomorph : coneBaseHomeomorph_type.{u} :=
  fun A _ => (coneBase_closedEmbedding A).isEmbedding.toHomeomorph

theorem coneBaseHomeomorph_apply_exists : coneBaseHomeomorph_apply_exists.{u} :=
  ⟨coneBaseHomeomorph, fun _ _ _ => rfl⟩

theorem coneContractible : coneContractible.{u} := by
  intro A
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨(reducedCone A).point, ⟨?_⟩⟩
  let f : C(I × (I × A), reducedCone A) :=
    (coneMk A).comp ⟨fun p => (unitInterval.symm p.1 * p.2.1, p.2.2),
      (unitInterval.continuous_symm.comp continuous_fst |>.mul
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩
  let G := liftInterval (r := (collapseSetoid (Specs.ConeGeometry.cylinderPair A)).r) f (by
    intro s x y h
    rcases h with rfl | ⟨hx,hy⟩
    · rfl
    · have collapse (z : I × A) (hz : z.1 = 0 ∨ z.2 = A.point) :
          f (s,z) = (reducedCone A).point := by
        change coneMk A (unitInterval.symm s * z.1, z.2) = _
        apply coneMk_eq_point
        exact hz.imp (fun e => by rw [e, mul_zero]) id
      exact (collapse x hx).trans (collapse y hy).symm)
  refine { toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_ }
  · intro x
    induction x using Quotient.inductionOn with
    | _ z =>
      change coneMk A (unitInterval.symm 0 * z.1, z.2) = coneMk A z
      rw [unitInterval.symm_zero, one_mul]
      rfl
  · intro x
    induction x using Quotient.inductionOn with
    | _ z =>
      change coneMk A (unitInterval.symm 1 * z.1, z.2) = _
      exact coneMk_eq_point (Or.inl (by rw [unitInterval.symm_one, zero_mul]))

def coneQuotientHomeomorph : coneQuotientHomeomorph_type.{u} := fun A => by
  let q := quotientProjection (conePair A)
  let g := suspDesc (q.hom.comp (coneMk A)) (Y := based (quotientSpace (conePair A))
    (q (reducedCone A).point)) (by
      rintro ⟨t,a⟩ (ht | ht | ha)
      · exact congrArg q (coneMk_eq_point (Or.inl ht))
      · change t = 1 at ht
        subst t
        apply (quotient_eq_iff (conePair A) _ _).mpr
        exact Or.inr ⟨⟨a,rfl⟩, ⟨A.point,(coneBase A).point_eq⟩⟩
      · exact congrArg q (coneMk_eq_point (Or.inr ha)))
  exact {
    toFun := quotientToSuspension A
    invFun := g
    left_inv := by
      intro x
      induction x using Quotient.inductionOn with
      | _ y =>
        induction y using Quotient.inductionOn
        rfl
    right_inv := by
      intro x
      induction x using Quot.ind
      rfl
    continuous_toFun := (quotientToSuspension A).continuous
    continuous_invFun := g.hom.continuous }

theorem coneQuotientHomeomorph_apply_exists : coneQuotientHomeomorph_apply_exists.{u} :=
  ⟨coneQuotientHomeomorph, fun _ _ => rfl⟩

theorem coneQuotient_natural : coneQuotient_natural.{u} := by
  intro A B f x
  induction x using Quotient.inductionOn with
  | _ y =>
    induction y using Quotient.inductionOn
    rfl

def comparisonToCone : comparisonToCone_type.{u} := by
  intro X A
  let := cwStructure X
  let P := toP202Subcomplex X A.subcomplex
  let B := (subcomplexCellular A).toBasedSpace
  let Y := reducedCone B
  have hP : P.carrier = (A.subcomplex : Set X.toBasedSpace) := toP202Subcomplex_carrier X _
  let a : C(P, B) := ⟨fun x => ⟨x, hP ▸ x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let h : (ContinuousMap.const X.toBasedSpace Y.point |>.comp
      (P202Specs.Topology.HomotopyExtension.subcomplexInclusion P)).Homotopy
      ((coneBase B).hom.comp a) :=
    { toContinuousMap := (coneMk B).comp (ContinuousMap.fst.prodMk (a.comp ContinuousMap.snd))
      map_zero_left := fun _ => coneMk_eq_point (Or.inl rfl)
      map_one_left := fun _ => rfl }
  let hex := P202.Topology.cwHomotopyExtension X.toBasedSpace Y P
    (ContinuousMap.const X.toBasedSpace Y.point) _ h
  let terminal := hex.choose
  let H := hex.choose_spec.choose
  exact ⟨terminal, H, fun t x => hex.choose_spec.choose_spec t ⟨x.val,hP.symm ▸ x.property⟩⟩

open private pushConeTime pushConeTime_zero pushConeTime_one pushConeTime_base
  pushConeTime_tip continuous_pushConeTime from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

theorem boundaryHomotopy : boundaryHomotopy.{u} := by
  intro X A E
  let B := subspace A
  let f := inclusion A
  let S := suspension B
  let hx : C(I × X.toBasedSpace, S) := (toSuspension B).hom.comp E.extension.toContinuousMap
  let hc : C(I × (I × B), S) :=
    ⟨fun p => suspMk B (pushConeTime p.1 p.2.1) p.2.2,
      (continuous_suspMk B).comp
        ((continuous_pushConeTime.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd))⟩
  have hpoint (t : I) : hx (t, X.point) = S.point := by
    have h := E.on_base t B.point
    change E.extension (t, X.point) = coneMk B (t,B.point) at h
    change toSuspension B (E.extension (t, X.point)) = _
    rw [h, toSuspension_mk]
    exact suspMk_eq_point (Or.inr (Or.inr rfl))
  let pieces : C((I × X.toBasedSpace) ⊕ (I × (I × B)), S) :=
    ⟨Sum.elim hx hc, continuous_sum_dom.mpr ⟨hx.continuous, hc.continuous⟩⟩
  let G := liftInterval (r := coneRel f)
    (pieces.comp ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩) (by
      intro t x y h
      cases h with
      | bottom a =>
        change suspMk B (pushConeTime t 0) a = toSuspension B (E.extension (t,a.val))
        rw [pushConeTime_base, E.on_base, toSuspension_mk]
      | top a =>
        change suspMk B (pushConeTime t 1) a = hx (t, X.point)
        rw [pushConeTime_tip, hpoint]
        exact suspMk_eq_point (Or.inr (Or.inl rfl))
      | base s =>
        change suspMk B (pushConeTime t s) B.point = hx (t, X.point)
        rw [hpoint]
        exact suspMk_eq_point (Or.inr (Or.inr rfl)))
  apply ContinuousMap.HomotopicRel.symm
  refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    induction z using Quot.ind with
    | mk z =>
      cases z with
      | inl x =>
        change toSuspension B (E.extension (0,x)) = S.point
        rw [E.extension.apply_zero]
        exact (toSuspension B).point_eq
      | inr p =>
        change suspMk B (pushConeTime 0 p.1) p.2 = suspMk B p.1 p.2
        rw [pushConeTime_zero]
  · intro z
    induction z using Quot.ind with
    | mk z =>
      cases z with
      | inl x =>
        change toSuspension B (E.extension (1,x)) = toSuspension B (E.terminal x)
        rw [E.extension.apply_one]
      | inr p =>
        change suspMk B (pushConeTime 1 p.1) p.2 = E.arrow (quotient A).point
        rw [pushConeTime_one, BasedMap.point_eq]
        exact suspMk_eq_point (Or.inr (Or.inl rfl))
  · intro t z hz
    have e : z = (mappingCone f).point := hz
    subst z
    exact hpoint t


open private cylinderGoodPair cylinderEnds from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

/-- Descend the neighborhood deformation of the two ends and vertex line to
the cone. The three parts together have image exactly the cone base. -/
def coneGoodPair (X : PointedCellularSpace.{u}) : Data.{u} := by
  let A := X.toBasedSpace
  let := X.cellular
  let D := cylinderGoodPair X
  let P := Specs.ConeGeometry.cylinderPair A
  let q := quotientProjection P
  have subsetEnds : P.subspace ⊆ D.pair.subspace := fun _ h => h.imp id Or.inr
  have subsetU : P.subspace ⊆ D.neighborhood := subsetEnds.trans D.subset_neighborhood
  have imageEnds : q '' D.pair.subspace = (conePair A).subspace := by
    ext x
    change x ∈ q '' cylinderEnds A ↔ x ∈ range (coneBase A)
    constructor
    · rintro ⟨⟨t,a⟩, h, rfl⟩
      change t = 0 ∨ t = 1 ∨ a = A.point at h
      rcases h with h | h | h
      · exact ⟨A.point,(coneBase A).point_eq.trans (coneMk_eq_point (Or.inl h)).symm⟩
      · subst t
        exact ⟨a,rfl⟩
      · exact ⟨A.point,(coneBase A).point_eq.trans (coneMk_eq_point (Or.inr h)).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(1,a),Or.inr (Or.inl rfl),rfl⟩
  let V := q '' D.neighborhood
  have hV : IsOpen V := quotient_neighborhood_open P _ subsetU D.open_neighborhood
  let qU : C(D.neighborhood, V) :=
    ⟨fun x => ⟨q x.val, x.val, x.property, rfl⟩,
      (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hqU : IsQuotientMap qU :=
    ((quotientProjection_isQuotientMap P).restrictPreimage_isOpen hV).comp
      (Homeomorph.setCongr (quotient_preimage_neighborhood P _ subsetU).symm).isQuotientMap
  have respects (t : I) (x y : D.neighborhood) (h : qU x = qU y) :
      qU (D.deformation (t,x)) = qU (D.deformation (t,y)) := by
    have heq : q x.val = q y.val := congrArg Subtype.val h
    rcases (quotient_eq_iff P _ _).mp heq with e | ⟨hx,hy⟩
    · rw [(Subtype.ext e : x = y)]
    · rw [D.fixes t x (subsetEnds hx), D.fixes t y (subsetEnds hy), h]
  let H : I × V → V := fun p => qU (D.deformation (p.1, surjInv hqU.surjective p.2))
  have hH (t : I) (x : D.neighborhood) : H (t, qU x) = qU (D.deformation (t,x)) :=
    respects t _ x (surjInv_eq hqU.surjective _)
  have hcont : Continuous H := by
    apply hqU.continuous_lift_prod_right
    have heq : (fun p : I × D.neighborhood => H (p.1, qU p.2)) =
        fun p => qU (D.deformation p) := funext fun p => hH p.1 p.2
    rw [heq]
    exact qU.continuous.comp D.deformation.continuous
  exact {
    pair := conePair A
    nonempty := ⟨coneBase A A.point, A.point, rfl⟩
    closed := (coneBase_closedEmbedding A).isClosed_range
    neighborhood := V
    open_neighborhood := hV
    subset_neighborhood := by
      rw [← imageEnds]
      exact image_mono D.subset_neighborhood
    deformation := ⟨H,hcont⟩
    at_zero := by
      intro y
      obtain ⟨x,rfl⟩ := hqU.surjective y
      change H (0,qU x) = qU x
      rw [hH, D.at_zero]
    at_one := by
      intro y
      obtain ⟨x,rfl⟩ := hqU.surjective y
      change (H (1,qU x)).val ∈ (conePair A).subspace
      rw [hH, ← imageEnds]
      exact ⟨_,D.at_one x,rfl⟩
    fixes := by
      intro t y hy
      obtain ⟨x,rfl⟩ := hqU.surjective y
      change H (t,qU x) = qU x
      rw [hH, D.fixes]
      have hy' : q x.val ∈ q '' D.pair.subspace := imageEnds.symm ▸ hy
      have hs := quotient_preimage_neighborhood P D.pair.subspace subsetEnds
      exact hs ▸ hy' }

def coneGoodPairWithCW : coneGoodPair_type.{u} :=
  fun A C vertex => ⟨coneGoodPair ⟨A,C,vertex⟩, rfl⟩


@[simp] theorem coneGoodPair_pair (A : PointedCellularSpace.{u}) :
    (coneGoodPair A).pair = conePair A.toBasedSpace := rfl

@[simp] theorem coneBaseHomeomorph_apply (A : BasedSpace.{u}) [T1Space A] (a : A) :
    (coneBaseHomeomorph A a).val = coneBase A a := rfl

@[simp] theorem coneQuotientHomeomorph_apply (A : BasedSpace.{u})
    (x : quotientSpace (conePair A)) :
    coneQuotientHomeomorph A x = quotientToSuspension A x := rfl

theorem coneBase_natural {A B : BasedSpace.{u}} (f : BasedMap A B) (a : A) :
    (conePairMap f).map (coneBase A a) = coneBase B (f a) := rfl

theorem coneBaseHomeomorph_natural {A B : BasedSpace.{u}} [T1Space A] [T1Space B]
    (f : BasedMap A B) (a : A) :
    (conePairMap f).restrict (coneBaseHomeomorph A a) = coneBaseHomeomorph B (f a) :=
  Subtype.ext (coneBase_natural f a)

theorem coneQuotientHomeomorph_natural {A B : BasedSpace.{u}} (f : BasedMap A B)
    (x : quotientSpace (conePair A)) :
    coneQuotientHomeomorph B (Specs.Foundations.quotientMapOfPair (conePairMap f) x) =
      suspMap f (coneQuotientHomeomorph A x) :=
  coneQuotient_natural f x

theorem comparison_restrict {X : BasedCW.{u}} {A : BasedPair X}
    [T1Space (subspace A)] (E : ConeComparison A) :
    E.pairMap.restrict = (TopCat.isoOfHomeo (coneBaseHomeomorph (subspace A))).hom := by
  ext a
  exact (E.extension.apply_one a.val).symm.trans (E.on_base 1 a)

theorem comparison_arrow_apply {X : BasedCW.{u}} {A : BasedPair X} (E : ConeComparison A)
    (x : quotient A) :
    E.arrow x = coneQuotientHomeomorph (subspace A)
      (Specs.Foundations.quotientMapOfPair E.pairMap x) := rfl

end JointGeometry.SpaceCofibers.ConeGeometry
