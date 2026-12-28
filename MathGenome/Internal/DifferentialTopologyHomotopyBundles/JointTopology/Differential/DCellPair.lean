import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCellPair
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Mathlib.Topology.LocalAtTarget

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.SingularChains P202.GoodPairQuotient
open P202.Homology.CellularDegrees.Geometry
namespace JointTopology.CellPair
universe u v

open Topology P202.Homology.CellLocalization P202.Topology.Collar

/-- Allow the retract and its neighborhood both to be empty. -/
structure Neighborhood (X : Pair.{v}) where
  U : Set X.space
  closed : IsClosed X.subspace
  op : IsOpen U
  sub : X.subspace ⊆ U
  H : C(unitInterval × U, U)
  start : ∀ x, H (0, x) = x
  finish : ∀ x, (H (1, x)).val ∈ X.subspace
  fixed : ∀ t x, x.val ∈ X.subspace → H (t, x) = x

def annulus (n : ℕ) : Neighborhood (referenceDiskPair.{v} n) where
  U := {x | 1/2 < ‖x.down.val‖}
  closed := isClosed_eq (continuous_subtype_val.comp continuous_uliftDown).norm continuous_const
  op := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown).norm
  sub := by
    intro x hx
    change ‖x.down.val‖ = 1 at hx
    change 1/2 < ‖x.down.val‖
    rw [hx]
    norm_num
  H := referenceOuterDiskDeformation n
  start x := (referenceOuterDiskHomeomorph n).injective (outerDiskDeformation_zero n _)
  finish x := outerDiskDeformation_one n _
  fixed t x h := (referenceOuterDiskHomeomorph n).injective (outerDiskDeformation_fixed n _ t h)

variable {X Y : Pair.{v}}

def Neighborhood.exc (D : Neighborhood X) : P202Specs.Excision.Data :=
  ⟨⟨X.space, D.U⟩, X.subspace, D.sub, by
    rw [D.closed.closure_eq, D.op.interior_eq]
    exact D.sub⟩

def Neighborhood.inc (D : Neighborhood X) : X ⟶ D.exc.pair := ⟨𝟙 _, D.sub⟩

abbrev F (K : Type u) [Field K] (j : ℕ) :=
  relativeFunctor (chainFunctor.{u,u,v} K K) ⋙ homologyFunctor _ _ j

lemma Neighborhood.enlarge (D : Neighborhood X) (K : Type u) [Field K] (j : ℕ) :
    IsIso ((F K j).map D.inc) := by
  by_cases h : X.subspace.Nonempty
  · exact enlargePairMap_isIso K ⟨X, h, D.closed, D.U, D.op, D.sub,
      D.H, D.start, D.finish, D.fixed⟩ j
  · have : IsIso D.inc := by
      refine ⟨⟨⟨𝟙 _, ?_⟩, PairMap.ext _ _ rfl, PairMap.ext _ _ rfl⟩⟩
      intro x hx
      exact (h ⟨_, D.finish ⟨x, hx⟩⟩).elim
    exact (F K j).map_isIso _

lemma closedRestriction {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsClosedMap f) {s : Set A} {t : Set B}
    (he : ∀ x, x ∈ s ↔ f x ∈ t) :
    IsClosedMap (fun x : s => (⟨f x, (he x).mp x.property⟩ : t)) := by
  have e : s = f ⁻¹' t := Set.ext he
  subst s
  exact hf.restrictPreimage t

lemma outside {f : X ⟶ Y} (hb : Set.BijOn f.map X.subspaceᶜ Y.subspaceᶜ)
    (x : X.space) : x ∈ X.subspace ↔ f.map x ∈ Y.subspace :=
  ⟨fun h => f.mapsTo h, fun h => by
    by_contra hn
    exact hb.mapsTo hn h⟩

/-- Glue the radial paths with constant paths on the old space. -/
lemma pushNeighborhood (D : Neighborhood X) (f : X ⟶ Y)
    (hb : Set.BijOn f.map X.subspaceᶜ Y.subspaceᶜ)
    (hc : IsClosedMap f.map) (ha : IsClosed Y.subspace) :
    ∃ E : Neighborhood Y, ∀ x, x ∈ D.U ↔ f.map x ∈ E.U := by
  let W := (f.map '' D.Uᶜ)ᶜ
  have hs : Y.subspace ⊆ W := by
    rintro _ hy ⟨x, hx, rfl⟩
    exact hx (D.sub ((outside hb x).mpr hy))
  have he : ∀ x, x ∈ D.U ↔ f.map x ∈ W := by
    intro x
    constructor
    · rintro hx ⟨z, hz, eq⟩
      have hn : z ∈ X.subspaceᶜ := fun h => hz (D.sub h)
      have hn' : x ∈ X.subspaceᶜ := fun h =>
        hb.mapsTo hn (eq.symm ▸ f.mapsTo h)
      exact hz ((hb.injOn hn hn' eq).symm ▸ hx)
    · intro h
      by_contra hx
      exact h ⟨x, hx, rfl⟩
  let g : C(D.U, W) := ⟨fun x => ⟨f.map x, (he x).mp x.property⟩,
    (f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let a : C(Y.subspace, W) := ⟨fun y => ⟨y, hs y.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let q : C(D.U ⊕ Y.subspace, W) := ⟨Sum.elim g a,
    g.continuous.sumElim a.continuous⟩
  have hq : IsQuotientMap q := by
    have cg : IsClosedMap g := closedRestriction hc he
    have ca : IsClosedMap a := ha.isClosedEmbedding_subtypeVal.isClosedMap.codRestrict _
    apply (cg.sumElim ca).isQuotientMap q.continuous
    intro y
    by_cases hy : y.val ∈ Y.subspace
    · exact ⟨.inr ⟨_, hy⟩, rfl⟩
    obtain ⟨x, _, hx⟩ := hb.surjOn hy
    exact ⟨.inl ⟨x, (he x).mpr (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
  let p : C(D.U, C(unitInterval, W)) :=
    (g.comp (D.H.comp ⟨Prod.swap, continuous_swap⟩)).curry
  let b : C(Y.subspace, C(unitInterval, W)) := (a.comp ⟨Prod.fst, continuous_fst⟩).curry
  let L : C(D.U ⊕ Y.subspace, C(unitInterval, W)) :=
    ⟨Sum.elim p b, p.continuous.sumElim b.continuous⟩
  have fixL (z) (h : (q z).val ∈ Y.subspace) (t) : L z t = q z := by
    cases z with
    | inr => rfl
    | inl x => exact congrArg g (D.fixed t x ((outside hb x).mpr h))
  have fac : Function.FactorsThrough L q := by
    intro z w e
    by_cases h : (q z).val ∈ Y.subspace
    · ext t : 1
      exact (fixL z h t).trans (e.trans (fixL w (e ▸ h) t).symm)
    have h' : (q w).val ∉ Y.subspace := e ▸ h
    cases z with
    | inr y => exact (h y.property).elim
    | inl x =>
      cases w with
      | inr y => exact (h' y.property).elim
      | inl y =>
        have ex : x = y := Subtype.ext (hb.injOn
          (fun hx => h (f.mapsTo hx)) (fun hy => h' (f.mapsTo hy)) (congrArg Subtype.val e))
        rw [ex]
  let H := (hq.lift L fac).uncurry.comp (⟨Prod.swap, continuous_swap⟩ :
    C(unitInterval × W, W × unitInterval))
  have liftH (t) (z) : H (t, q z) = L z t :=
    congrArg (fun k : C(D.U ⊕ Y.subspace, C(unitInterval, W)) => k z t) (hq.lift_comp L fac)
  refine ⟨⟨W, ha, (hc _ D.op.isClosed_compl).isOpen_compl, hs, H, ?_, ?_, ?_⟩, he⟩
  · intro y
    obtain ⟨z, rfl⟩ := hq.surjective y
    rw [liftH]
    cases z with
    | inr => rfl
    | inl x => exact congrArg g (D.start x)
  · intro y
    obtain ⟨z, rfl⟩ := hq.surjective y
    rw [liftH]
    cases z with
    | inr y => exact y.property
    | inl x => exact f.mapsTo (D.finish x)
  · intro t y
    obtain ⟨z, rfl⟩ := hq.surjective y
    intro h
    exact (liftH t z).trans (fixL z h t)

lemma comparisonOfNeighborhood (D : Neighborhood X) (f : X ⟶ Y)
    (hb : Set.BijOn f.map X.subspaceᶜ Y.subspaceᶜ)
    (hc : IsClosedMap f.map) (ha : IsClosed Y.subspace)
    (K : Type u) [Field K] (j : ℕ) : IsIso ((F K j).map f) := by
  obtain ⟨E, he⟩ := pushNeighborhood D f hb hc ha
  let m : P202Specs.Excision.Map D.exc E.exc :=
    ⟨⟨f.map, fun x hx => (he x).mp hx⟩, hb.mapsTo⟩
  have hclosed : IsClosedMap (Set.MapsTo.restrict f.map _ _ hb.mapsTo) :=
    closedRestriction hc (fun x => not_congr (outside hb x))
  have hhome := isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hclosed.isQuotientMap ((f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _)
      hb.bijective.surjective, hb.bijective.injective⟩
  let e := pairIsoOfHomeomorph D.exc.excised E.exc.excised
    (hhome.homeomorph _) (fun x => he x.val)
  have hi : IsIso m.excised := by
    have eq : m.excised = e.hom := PairMap.ext _ _ rfl
    rw [eq]
    infer_instance
  have hd : IsIso ((F K j).map D.exc.inclusion) := P202.Excision.isomorphism K D.exc j
  have hy : IsIso ((F K j).map E.exc.inclusion) := P202.Excision.isomorphism K E.exc j
  have hm : IsIso ((F K j).map m.pairMap) := by
    have : IsIso ((F K j).map D.exc.inclusion ≫ (F K j).map m.pairMap) := by
      rw [← Functor.map_comp, m.square, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_left ((F K j).map D.exc.inclusion) _
  have hD := D.enlarge K j
  have hE := E.enlarge K j
  have sq : f ≫ E.inc = D.inc ≫ m.pairMap := PairMap.ext _ _ rfl
  have : IsIso ((F K j).map f ≫ (F K j).map E.inc) := by
    rw [← Functor.map_comp, sq, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((F K j).map E.inc)

theorem comparison : comparisonType.{u,v} := by
  intro K _ n Y _ hA f hb j
  have : CompactSpace (P202.Cellular.Disk n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace (referenceDiskPair.{v} n).space := by
    change CompactSpace (ULift.{v} (P202.Cellular.Disk n))
    infer_instance
  exact (P202.Homology.CoefficientExtension.ordinaryRelativeHomologyMap_isIso_iff
    K K f j).mpr (comparisonOfNeighborhood (annulus n) f hb
      f.map.hom.continuous.isClosedMap hA.isClosed K j)

end JointTopology.CellPair
