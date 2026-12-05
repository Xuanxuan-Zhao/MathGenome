import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CollarDouble
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryBoundaryCollar
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocalAtTarget
import Batteries.Tactic.OpenPrivate

namespace Geo06.CollarDouble

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open Specs.Geo06.CollarDouble
open Set Topology TopologicalSpace
open scoped ContDiff

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def projection (S : SmoothManifold n a M) : Bool × M → Double S :=
  Quotient.mk (doubleSetoid S)

private theorem quotient_projection : IsQuotientMap (projection S) :=
  isQuotientMap_quotient_mk'

@[simp] private theorem projection_pair (s : Bool) (x : M) :
    projection S (s, x) = copy S s x := rfl

private theorem copy_eq_iff {s t : Bool} {x y : M} :
    copy S s x = copy S t y ↔ x = y ∧ (s = t ∨ x ∈ intrinsicBoundary S) :=
  Quotient.eq

private theorem continuous_copy (s : Bool) : Continuous (copy S s) :=
  quotient_projection.continuous.comp (continuous_const.prodMk continuous_id)

private theorem copy_injective (s : Bool) : Function.Injective (copy S s) :=
  fun _ _ h => (copy_eq_iff.mp h).1

private theorem closedMap_copy (s : Bool) : IsClosedMap (copy S s) := by
  intro A hA
  apply quotient_projection.isClosed_preimage.mp
  have he : projection S ⁻¹' (copy S s '' A) =
      (Prod.fst ⁻¹' {s} ∩ Prod.snd ⁻¹' A) ∪
        Prod.snd ⁻¹' (A ∩ intrinsicBoundary S) := by
    ext p
    rcases p with ⟨t, x⟩
    change (∃ y ∈ A, copy S s y = copy S t x) ↔
      (t = s ∧ x ∈ A) ∨ (x ∈ A ∧ x ∈ intrinsicBoundary S)
    constructor
    · rintro ⟨y, hy, he⟩
      rcases copy_eq_iff.mp he with ⟨rfl, E | E⟩
      · exact Or.inl ⟨E.symm, hy⟩
      · exact Or.inr ⟨hy, E⟩
    · rintro (⟨hst, hx⟩ | ⟨hx, hb⟩)
      · exact ⟨x, hx, copy_eq_iff.mpr ⟨rfl, Or.inl hst.symm⟩⟩
      · exact ⟨x, hx, copy_eq_iff.mpr ⟨rfl, Or.inr hb⟩⟩
  rw [he]
  exact ((isClosed_discrete {s}).preimage continuous_fst |>.inter
    (hA.preimage continuous_snd)).union
    ((hA.inter (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S)).preimage continuous_snd)

private theorem closedEmbedding_copy (s : Bool) : IsClosedEmbedding (copy S s) :=
  .of_continuous_injective_isClosedMap (continuous_copy s) (copy_injective s) (closedMap_copy s)

private theorem bool_closedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Bool × X → Y} (h : ∀ b, IsClosedMap fun x => f (b, x)) : IsClosedMap f := by
  intro A hA
  have he : f '' A =
      (fun x => f (true, x)) '' ((fun x => (true, x)) ⁻¹' A) ∪
      (fun x => f (false, x)) '' ((fun x => (false, x)) ⁻¹' A) := by
    ext p
    constructor
    · rintro ⟨⟨s, x⟩, hx, rfl⟩
      cases s
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(true, x), hx, rfl⟩
      · exact ⟨(false, x), hx, rfl⟩
  rw [he]
  exact (h true _ (hA.preimage (continuous_const.prodMk continuous_id))).union
    (h false _ (hA.preimage (continuous_const.prodMk continuous_id)))

private theorem closedMap_projection : IsClosedMap (projection S) :=
  bool_closedMap closedMap_copy

private theorem finite_fiber_projection (p : Double S) :
    (projection S ⁻¹' {p}).Finite := by
  obtain ⟨⟨s, x⟩, rfl⟩ := quotient_projection.surjective p
  apply ((finite_univ : (univ : Set Bool).Finite).prod (finite_singleton x)).subset
  intro y hy
  exact ⟨mem_univ _, (copy_eq_iff.mp (show copy S y.1 y.2 = copy S s x from hy)).1⟩

private theorem hausdorff_double : T2Space (Double S) := by
  let := S.topologicalManifold.hausdorff
  have hproper : IsProperMap (projection S) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨quotient_projection.continuous, closedMap_projection,
        fun p => (finite_fiber_projection p).isCompact⟩
  have hh := hproper.prodMap hproper
  have hq := hh.isClosedMap.isQuotientMap hh.continuous
    (quotient_projection.surjective.prodMap quotient_projection.surjective)
  apply t2_iff_isClosed_diagonal.mpr
  apply hq.isClosed_preimage.mp
  have he : Prod.map (projection S) (projection S) ⁻¹' diagonal (Double S) =
      {p : (Bool × M) × (Bool × M) | p.1.2 = p.2.2} ∩
        ({p | p.1.1 = p.2.1} ∪ (fun p => p.1.2) ⁻¹' intrinsicBoundary S) := by
    ext p
    exact copy_eq_iff
  rw [he]
  exact (isClosed_eq continuous_fst.snd continuous_snd.snd).inter
    ((isClosed_eq continuous_fst.fst continuous_snd.fst).union
      ((Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).preimage continuous_fst.snd))

private theorem secondCountable_double : SecondCountableTopology (Double S) := by
  classical
  let := S.topologicalManifold.secondCountable
  let X := Bool × M
  let q := projection S
  let B := countableBasis X
  let U : Set (Set X) := sUnion '' {F | F.Finite ∧ F ⊆ B}
  let V := kernImage q '' U
  have hV : V.Countable :=
    ((countable_ofPred_finite_subset (countable_countableBasis X)).image sUnion).image _
  refine IsTopologicalBasis.secondCountableTopology
    (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) hV
  · rintro _ ⟨_, ⟨F, ⟨_, hFB⟩, rfl⟩, rfl⟩
    exact isClosedMap_iff_kernImage.mp closedMap_projection
      (isOpen_sUnion fun W hw => isOpen_of_mem_countableBasis (hFB hw))
  · intro y W hy hW
    let : Finite (q ⁻¹' {y}) := (finite_fiber_projection y).to_subtype
    have hlocal (x : q ⁻¹' {y}) : ∃ O ∈ B, x.val ∈ O ∧ O ⊆ q ⁻¹' W :=
      (isBasis_countableBasis X).exists_subset_of_mem_open
        (show q x.val ∈ W from x.property.symm ▸ hy)
        (hW.preimage quotient_projection.continuous)
    choose O hOB hxO hOW using hlocal
    refine ⟨kernImage q (⋃₀ range O), ⟨_, ⟨range O, ⟨finite_range O, ?_⟩, rfl⟩, rfl⟩,
      ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hOB x
    · intro x hx
      exact mem_sUnion.mpr ⟨O ⟨x, hx⟩, mem_range_self _, hxO ⟨x, hx⟩⟩
    · intro z hz
      obtain ⟨x, rfl⟩ := quotient_projection.surjective z
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := mem_sUnion.mp (hz rfl)
      exact hOW v hv

@[simp] private theorem reflect_copy (s : Bool) (x : M) :
    reflect S (copy S s x) = copy S (!s) x := rfl

private theorem continuous_reflect : Continuous (reflect S) := by
  apply quotient_projection.continuous_iff.mpr
  exact quotient_projection.continuous.comp ((continuous_of_discreteTopology :
    Continuous Bool.not).comp continuous_fst |>.prodMk continuous_snd)

/-- The quotient topology is Hausdorff and second countable, with two
closed copies that meet exactly at the reflection's fixed set. -/
theorem double_topology : double_topologyType.{u} := by
  intro n a M _ S
  refine ⟨hausdorff_double, secondCountable_double, closedEmbedding_copy,
    ?_, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro p
    obtain ⟨⟨s, x⟩, rfl⟩ := quotient_projection.surjective p
    cases s
    · exact Or.inr ⟨x, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
  · ext p
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, h⟩⟩
      exact ⟨x, (copy_eq_iff.mp h.symm).2.resolve_left (by decide), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, ⟨x, copy_eq_iff.mpr ⟨rfl, Or.inr hx⟩⟩⟩
  · intro p
    obtain ⟨⟨s, x⟩, rfl⟩ := quotient_projection.surjective p
    change reflect S (reflect S (copy S s x)) = copy S s x
    simp
  · ext p
    obtain ⟨⟨s, x⟩, rfl⟩ := quotient_projection.surjective p
    change copy S (!s) x = copy S s x ↔ copy S s x ∈ seam S
    constructor
    · intro h
      have hx := (copy_eq_iff.mp h).2.resolve_left (by cases s <;> decide)
      exact ⟨x, hx, copy_eq_iff.mpr ⟨rfl, Or.inr hx⟩⟩
    · rintro ⟨y, hy, he⟩
      have hx := (copy_eq_iff.mp he).1 ▸ hy
      exact copy_eq_iff.mpr ⟨rfl, Or.inr hx⟩

private noncomputable def homeomorph_of_same_fibers {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    {e : Y ≃ₜ Z // ∀ x, e (f x) = g x} := by
  classical
  choose F hF using hf.surjective
  choose G hG using hg.surjective
  have h₁ (x : X) : g (F (f x)) = g x := (h _ _).mp (hF _)
  have h₂ (x : X) : f (G (g x)) = f x := (h _ _).mpr (hG _)
  refine ⟨⟨⟨g ∘ F, f ∘ G, ?_, ?_⟩, ?_, ?_⟩, h₁⟩
  · intro y
    exact (h₂ (F y)).trans (hF y)
  · intro z
    exact (h₁ (G z)).trans (hG z)
  · apply hf.continuous_iff.mpr
    exact hg.continuous.congr (fun x => (h₁ x).symm)
  · apply hg.continuous_iff.mpr
    exact hf.continuous.congr (fun x => (h₂ x).symm)

private abbrev SignedTime := ↥(Ioo (-1 : ℝ) 1)

private def unsignedTime (t : SignedTime) : CollarTime :=
  ⟨|t.val|, abs_nonneg _, abs_lt.mpr t.property⟩

@[simp] private theorem signedTime_true_val (t : CollarTime) :
    (signedTime true t).val = t.val := rfl

@[simp] private theorem signedTime_false_val (t : CollarTime) :
    (signedTime false t).val = -t.val := rfl

@[simp] private theorem unsigned_signedTime (b : Bool) (t : CollarTime) :
    unsignedTime (signedTime b t) = t := by
  apply Subtype.ext
  cases b <;> simp [unsignedTime, abs_of_nonneg t.property.1]

private theorem signedTime_surj (t : SignedTime) :
    ∃ b, signedTime b (unsignedTime t) = t := by
  by_cases ht : 0 ≤ t.val
  · exact ⟨true, Subtype.ext (by simp [unsignedTime, abs_of_nonneg ht])⟩
  · exact ⟨false, Subtype.ext (by simp [unsignedTime, abs_of_neg (lt_of_not_ge ht)])⟩

private theorem signedTime_eq_iff {b b' : Bool} {t t' : CollarTime} :
    signedTime b t = signedTime b' t' ↔ t = t' ∧ (b = b' ∨ t = timeZero) := by
  constructor
  · intro h
    have ht : t = t' := by simpa using congrArg unsignedTime h
    subst t'
    refine ⟨rfl, ?_⟩
    by_cases hb : b = b'
    · exact Or.inl hb
    · right
      apply Subtype.ext
      have hv : (signedTime b t).val = (signedTime b' t).val := congrArg Subtype.val h
      cases b <;> cases b'
      · exact (hb rfl).elim
      · change -t.val = t.val at hv
        change t.val = 0
        linarith
      · change t.val = -t.val at hv
        change t.val = 0
        linarith
      · exact (hb rfl).elim
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · apply Subtype.ext
      cases b <;> cases b' <;> simp [timeZero]

private theorem signedTime_closedEmbedding (b : Bool) : IsClosedEmbedding (signedTime b) := by
  have hc : Continuous unsignedTime := continuous_subtype_val.abs.subtype_mk _
  have hd : Continuous (signedTime b) := by
    apply continuous_induced_rng.mpr
    cases b
    · exact continuous_subtype_val.neg
    · exact continuous_subtype_val
  refine ⟨Function.LeftInverse.isEmbedding (unsigned_signedTime b) hc hd, ?_⟩
  cases b
  · have he : range (signedTime false) = {t : SignedTime | t.val ≤ 0} := by
      ext t
      constructor
      · rintro ⟨s, rfl⟩
        simpa using s.property.1
      · intro ht
        exact ⟨unsignedTime t, Subtype.ext (by simp [unsignedTime, abs_of_nonpos (show t.val ≤ 0 from ht)])⟩
    rw [he]
    exact isClosed_le continuous_subtype_val continuous_const
  · have he : range (signedTime true) = {t : SignedTime | 0 ≤ t.val} := by
      ext t
      constructor
      · rintro ⟨s, rfl⟩
        exact s.property.1
      · intro ht
        exact ⟨unsignedTime t, Subtype.ext (by simp [unsignedTime, abs_of_nonneg (show 0 ≤ t.val from ht)])⟩
    rw [he]
    exact isClosed_le continuous_const continuous_subtype_val

private theorem collar_boundary_iff (c : SmoothCollar S) (x : CollarSource S) :
    (c.toHomeomorph x).val ∈ intrinsicBoundary S ↔ x.2 = timeZero := by
  constructor
  · intro h
    let p : intrinsicBoundary S := ⟨_, h⟩
    have he : c.toHomeomorph (p, timeZero) = c.toHomeomorph x :=
      Subtype.ext (c.zero_section p)
    exact (congrArg Prod.snd (c.toHomeomorph.injective he)).symm
  · rintro h
    have he : x = (x.1, timeZero) := Prod.ext rfl h
    rw [he, c.zero_section]
    exact x.1.property

private abbrev collarImage (c : SmoothCollar S) : Set (Double S) :=
  copy S true '' c.neighborhood ∪ copy S false '' c.neighborhood

@[simp] private theorem copy_mem_collarImage (c : SmoothCollar S) (b : Bool) (p : M) :
    copy S b p ∈ collarImage c ↔ p ∈ c.neighborhood := by
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩)
    · rwa [← (copy_eq_iff.mp he).1]
    · rwa [← (copy_eq_iff.mp he).1]
  · intro hp
    cases b
    · exact Or.inr ⟨p, hp, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩

private theorem isOpen_collarImage (c : SmoothCollar S) : IsOpen (collarImage c) := by
  apply quotient_projection.isOpen_preimage.mp
  convert c.isOpen_neighborhood.preimage (continuous_snd : Continuous (Prod.snd : Bool × M → M)) using 1
  ext x
  exact copy_mem_collarImage c x.1 x.2

private def halfCollarProjection (c : SmoothCollar S) (x : Bool × CollarSource S) :
    collarImage c :=
  ⟨copy S x.1 (c.toHomeomorph x.2).val,
    (copy_mem_collarImage c _ _).mpr (c.toHomeomorph x.2).property⟩

private theorem quotient_halfCollarProjection (c : SmoothCollar S) :
    IsQuotientMap (halfCollarProjection c) := by
  let A := projection S ⁻¹' collarImage c
  let e : Bool × CollarSource S ≃ₜ A :=
    { toFun := fun x => ⟨(x.1, (c.toHomeomorph x.2).val),
        (copy_mem_collarImage c _ _).mpr (c.toHomeomorph x.2).property⟩
      invFun := fun y => (y.val.1, c.toHomeomorph.symm
        ⟨y.val.2, (copy_mem_collarImage c _ _).mp y.property⟩)
      left_inv := fun x => by simp
      right_inv := fun y => by apply Subtype.ext; simp
      continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp
        (c.toHomeomorph.continuous.comp continuous_snd))).subtype_mk _
      continuous_invFun := continuous_subtype_val.fst.prodMk (c.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.snd.subtype_mk _)) }
  exact (quotient_projection.restrictPreimage_isOpen (isOpen_collarImage c)).comp e.isQuotientMap

private def halfSignedProjection (x : Bool × CollarSource S) :
    intrinsicBoundary S × SignedTime :=
  (x.2.1, signedTime x.1 x.2.2)

private theorem quotient_halfSignedProjection : IsQuotientMap (@halfSignedProjection _ _ _ _ S) := by
  apply IsClosedMap.isQuotientMap
  · apply bool_closedMap
    intro b
    exact (IsClosedEmbedding.id.prodMap (signedTime_closedEmbedding b)).isClosedMap
  · apply continuous_prod_of_discrete_left.mpr
    intro b
    exact continuous_fst.prodMk ((signedTime_closedEmbedding b).continuous.comp continuous_snd)
  · rintro ⟨q, t⟩
    obtain ⟨b, hb⟩ := signedTime_surj t
    exact ⟨(b, q, unsignedTime t), Prod.ext rfl hb⟩

private theorem same_fibers (c : SmoothCollar S) (x y : Bool × CollarSource S) :
    halfSignedProjection x = halfSignedProjection y ↔
    halfCollarProjection c x = halfCollarProjection c y := by
  have hc : (c.toHomeomorph x.2).val = (c.toHomeomorph y.2).val ↔ x.2 = y.2 :=
    ⟨fun h => c.toHomeomorph.injective (Subtype.ext h), congrArg (fun z => (c.toHomeomorph z).val)⟩
  simp only [halfSignedProjection, Prod.mk.injEq, signedTime_eq_iff, halfCollarProjection,
    Subtype.mk.injEq, copy_eq_iff, hc, collar_boundary_iff]
  rw [Prod.ext_iff, and_assoc]

@[simp] private theorem reflectTime_signedTime (b : Bool) (t : CollarTime) :
    reflectTime (signedTime b t) = signedTime (!b) t := by
  apply Subtype.ext
  cases b <;> simp [reflectTime]

/-- The signed product parametrizes an open neighborhood in the actual quotient. -/
theorem signed_collar : signed_collarType.{u} := by
  intro n a M _ S c
  obtain ⟨e, he⟩ := homeomorph_of_same_fibers quotient_halfSignedProjection
    (quotient_halfCollarProjection c) (same_fibers c)
  have he' (b : Bool) (q : intrinsicBoundary S) (t : CollarTime) :
      (e (q, signedTime b t)).val = copy S b (c.toHomeomorph (q, t)).val :=
    congrArg Subtype.val (he (b, q, t))
  refine ⟨⟨isOpen_collarImage c, e, he'⟩, ?_⟩
  rintro ⟨q, t⟩
  obtain ⟨b, hb⟩ := signedTime_surj t
  rw [← hb, he', reflect_copy, reflectTime_signedTime, he']


private theorem openEmbedding_copy_interior (s : Bool) :
    IsOpenEmbedding (fun x : ↥((intrinsicBoundary S)ᶜ) => copy S s x.val) := by
  refine ⟨(closedEmbedding_copy s).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have he : range (fun x : ↥((intrinsicBoundary S)ᶜ) => copy S s x.val) =
      (range (copy S (!s)))ᶜ := by
    ext p
    obtain ⟨⟨b, x⟩, rfl⟩ := quotient_projection.surjective p
    change (∃ y : ↥((intrinsicBoundary S)ᶜ), copy S s y.val = copy S b x) ↔
      ¬ ∃ y, copy S (!s) y = copy S b x
    simp only [copy_eq_iff, exists_eq_left]
    constructor
    · rintro ⟨y, he, hb⟩
      have hy : x ∉ intrinsicBoundary S := he ▸ y.property
      exact fun h => (by cases s <;> cases b <;> simp_all : False)
    · intro h
      have hx : x ∉ intrinsicBoundary S := fun hx => h (Or.inr hx)
      have hb : b = s := by cases s <;> cases b <;> simp_all
      exact ⟨⟨x, hx⟩, rfl, Or.inl hb.symm⟩
  rw [he]
  exact (closedEmbedding_copy (!s)).isClosed_range.isOpen_compl

open private mem_modelFace_iff_not_mem_interior from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary

private theorem chart_mem_modelInterior (e : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) {p : M} (hp : p ∈ e.source)
    (hi : p ∉ intrinsicBoundary S) : (e p).val ∈ interior (modelSet n a) := by
  exact not_not.mp (mt (mem_modelFace_iff_not_mem_interior (e p)).mpr
    (mt ((Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S e he p hp).mpr) hi))

private theorem range_on_subtype {X Y : Type*} (f : X → Y) (A : Set X) :
    range (fun x : A => f x.val) = f '' A := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem chart_from_open_embeddings {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty X] [Nonempty Y]
    (f : Z → X) (g : Z → Y) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    ∃ d : OpenPartialHomeomorph X Y, d.source = range f ∧ ∀ z, d (f z) = g z := by
  classical
  by_cases hz : Nonempty Z
  · let F := hf.toOpenPartialHomeomorph f
    let G := hg.toOpenPartialHomeomorph g
    refine ⟨F.symm.trans G, ?_, ?_⟩
    · simp [F, G]
    · intro z
      simp only [OpenPartialHomeomorph.trans_apply, F, G,
        hf.toOpenPartialHomeomorph_left_inv, hg.toOpenPartialHomeomorph_apply]
  · let E : OpenPartialHomeomorph X Y :=
      { toFun := fun _ => Classical.arbitrary Y
        invFun := fun _ => Classical.arbitrary X
        source := ∅
        target := ∅
        map_source' := fun _ h => h.elim
        map_target' := fun _ h => h.elim
        left_inv' := fun _ h => h.elim
        right_inv' := fun _ h => h.elim
        open_source := isOpen_empty
        open_target := isOpen_empty
        continuousOn_toFun := continuousOn_empty _
        continuousOn_invFun := continuousOn_empty _ }
    refine ⟨E, ?_, fun z => (hz ⟨z⟩).elim⟩
    change ∅ = range f
    exact (eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨z, _⟩; exact hz ⟨z⟩)).symm

private instance euclideanModelNonempty (k : ℕ) : Nonempty (ModelSpace k .euclidean) :=
  ⟨⟨0, mem_univ _⟩⟩

private abbrev DoubleChart (S : SmoothManifold n a M) := ModelChart n .euclidean (Double S)

private def IsBulkChart (s : Bool) (e : ModelChart n a M) (d : DoubleChart S) : Prop :=
  d.source = copy S s '' (e.source \ intrinsicBoundary S) ∧
  ∀ p ∈ e.source \ intrinsicBoundary S, (d (copy S s p)).val = (e p).val

private def IsSignedChart {c : SmoothCollar S} (j : SignedCollar c)
    (e : ModelChart n a M) (d : DoubleChart S) : Prop :=
  d.source = (fun x => (j.toHomeomorph x).val) '' {x | x.1.val ∈ e.source} ∧
  ∀ x : intrinsicBoundary S × SignedTime, x.1.val ∈ e.source →
    (d (j.toHomeomorph x).val).val = signedCoordinates e x

private theorem exists_bulk_chart (s : Bool) (e : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) : ∃ d, IsBulkChart (S := S) s e d := by
  let : Nonempty (Double S) := ⟨copy S s (e.symm ⟨0, by cases a <;> cases n <;>
    simp [modelSet, halfSpaceSet]⟩)⟩
  let E := e.source \ intrinsicBoundary S
  let f := fun x : E => copy S s x.val
  let g := fun x : E => (Geo06.ManifoldModels.euclideanModelHomeomorph n).symm (e x.val).val
  have hF : IsOpenEmbedding f := by
    let i : E → ↥((intrinsicBoundary S)ᶜ) := inclusion (fun _ hx => hx.2)
    have hi : IsOpenEmbedding i :=
      IsOpenEmbedding.inclusion _ (by
        have heq : (Subtype.val ⁻¹' E : Set ↥((intrinsicBoundary S)ᶜ)) =
            Subtype.val ⁻¹' e.source := by
          ext x
          exact and_iff_left x.property
        rw [heq]
        exact e.open_source.preimage continuous_subtype_val)
    exact (openEmbedding_copy_interior s).comp hi
  have hs : IsOpen E :=
    e.open_source.inter (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isOpen_compl
  have hsub : E ⊆ e.source := fun _ hx => hx.1
  have hE : IsOpen (Subtype.val ⁻¹' E : Set e.source) := hs.preimage continuous_subtype_val
  let q : E → e.source := inclusion hsub
  have hq : IsOpenEmbedding q := IsOpenEmbedding.inclusion hsub hE
  let z : E → ModelSpace n a := fun x => e x.val
  have hz : IsOpenEmbedding z :=
    e.open_target.isOpenEmbedding_subtypeVal.comp (e.toHomeomorphSourceTarget.isOpenEmbedding.comp hq)
  have hint (x : E) : (z x).val ∈ interior (modelSet n a) :=
    chart_mem_modelInterior e he x.property.1 x.property.2
  let w : E → interior (modelSet n a) := fun x => ⟨(z x).val, hint x⟩
  have hw : IsOpenEmbedding w := by
    let i : interior (modelSet n a) → ModelSpace n a := inclusion interior_subset
    apply (IsOpenEmbedding.of_comp_iff w (g := i) ?_).mp hz
    exact IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val)
  have hg : IsOpenEmbedding g := (Geo06.ManifoldModels.euclideanModelHomeomorph n).symm.isOpenEmbedding.comp
    (isOpen_interior.isOpenEmbedding_subtypeVal.comp hw)
  obtain ⟨d, hd, h⟩ := chart_from_open_embeddings f g hF hg
  refine ⟨d, hd.trans ?_, ?_⟩
  · exact range_on_subtype _ _
  · intro p hp
    exact congrArg Subtype.val (h ⟨p, hp⟩)

private def snocHomeomorph (k : ℕ) : (Euclidean k × ℝ) ≃ₜ Euclidean (k + 1) where
  toFun x := Fin.snoc x.1 x.2
  invFun z := (fun i => z i.castSucc, z (Fin.last k))
  left_inv x := by simp
  right_inv z := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using (continuous_snd : Continuous (Prod.snd : Euclidean k × ℝ → ℝ))
    · simpa [Function.comp_def] using (continuous_apply j).comp
        (continuous_fst : Continuous (Prod.fst : Euclidean k × ℝ → Euclidean k))
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply _)

private theorem signedCoordinates_snoc {k : ℕ} {S : SmoothManifold (k + 1) a M}
    (e : ModelChart (k + 1) a M) (x : intrinsicBoundary S × SignedTime) :
    signedCoordinates e x = Fin.snoc (fun i : Fin k => (e x.1.val).val i.castSucc) x.2.val := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [signedCoordinates]
  · have hj : j.val ≠ k := Nat.ne_of_lt j.isLt
    simp [signedCoordinates, hj]

private theorem collarCoordinates_snoc {k : ℕ} {S : SmoothManifold (k + 1) a M}
    (e : ModelChart (k + 1) a M) (x : CollarSource S) :
    collarCoordinates e x = Fin.snoc (fun i : Fin k => (e x.1.val).val i.castSucc) x.2.val := by
  rfl

private theorem exists_signed_chart_succ {k : ℕ} {S : SmoothManifold (k + 1) a M}
    {c : SmoothCollar S} (j : SignedCollar c) (e : ModelChart (k + 1) a M)
    (hface : Nonempty {q : intrinsicBoundary S // q.val ∈ e.source} →
      ∃ b, IsFaceRestriction S e b) :
    ∃ d, IsSignedChart j e d := by
  classical
  let : Nonempty (Double S) := ⟨copy S true (e.symm ⟨0, by cases a <;>
    simp [modelSet, halfSpaceSet]⟩)⟩
  let Q := {q : intrinsicBoundary S | q.val ∈ e.source}
  let X := {x : intrinsicBoundary S × SignedTime | x.1.val ∈ e.source}
  let f := fun x : X => (j.toHomeomorph x.val).val
  have hX : IsOpen X := e.open_source.preimage (continuous_subtype_val.comp continuous_fst)
  have hf : IsOpenEmbedding f := j.isOpen_image.isOpenEmbedding_subtypeVal.comp
    (j.toHomeomorph.isOpenEmbedding.comp hX.isOpenEmbedding_subtypeVal)
  by_cases hQ : Nonempty Q
  · obtain ⟨b, hb⟩ := hface hQ
    let r : X ≃ₜ (Q × SignedTime) :=
      { toFun := fun x => (⟨x.val.1, x.property⟩, x.val.2)
        invFun := fun x => ⟨(x.1.val, x.2), x.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
        continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
    let h : Q ≃ₜ b.source := Homeomorph.setCongr hb.1.symm
    let w : Q → Euclidean k := fun q => (b q.val).val
    have hw : IsOpenEmbedding w :=
      (Geo06.ManifoldModels.euclideanModelHomeomorph k).isOpenEmbedding.comp
        (b.open_target.isOpenEmbedding_subtypeVal.comp
          (b.toHomeomorphSourceTarget.isOpenEmbedding.comp h.isOpenEmbedding))
    let g : X → ModelSpace (k + 1) .euclidean := fun x =>
      (Geo06.ManifoldModels.euclideanModelHomeomorph (k + 1)).symm
        (snocHomeomorph k (w (r x).1, (r x).2.val))
    have hg : IsOpenEmbedding g :=
      (Geo06.ManifoldModels.euclideanModelHomeomorph (k + 1)).symm.isOpenEmbedding.comp
        ((snocHomeomorph k).isOpenEmbedding.comp
          ((hw.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).comp r.isOpenEmbedding))
    obtain ⟨d, hd, heq⟩ := chart_from_open_embeddings f g hf hg
    refine ⟨d, hd.trans (range_on_subtype (fun x => (j.toHomeomorph x).val) X), ?_⟩
    intro x hx
    have hv := congrArg Subtype.val (heq ⟨x, hx⟩)
    change (d (j.toHomeomorph x).val).val = Fin.snoc _ x.2.val at hv
    rw [hv, signedCoordinates_snoc]
    congr 1
    funext i
    exact hb.2.2 x.1 (by rwa [hb.1]) i
  · have : IsEmpty X := ⟨fun x => hQ ⟨⟨x.val.1, x.property⟩⟩⟩
    let g : X → ModelSpace (k + 1) .euclidean := isEmptyElim
    have hg : IsOpenEmbedding g := .of_isEmpty _
    obtain ⟨d, hd, _⟩ := chart_from_open_embeddings f g hf hg
    exact ⟨d, hd.trans (range_on_subtype (fun x => (j.toHomeomorph x).val) X), fun x hx => (hQ ⟨⟨x.1, hx⟩⟩).elim⟩


private theorem boundary_zero_empty (S : SmoothManifold 0 a M) :
    IsEmpty (intrinsicBoundary S) :=
  ⟨fun x => by simpa [Geo06.IntrinsicBoundary.intrinsicBoundary_zero S] using x.property⟩

private theorem exists_signed_chart {c : SmoothCollar S} (j : SignedCollar c)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) : ∃ d, IsSignedChart j e d := by
  cases n with
  | zero =>
    let : Nonempty (Double S) := ⟨copy S true (e.symm ⟨0, by cases a <;>
      simp [modelSet, halfSpaceSet]⟩)⟩
    have := boundary_zero_empty S
    let X := {x : intrinsicBoundary S × SignedTime | x.1.val ∈ e.source}
    let f : X → Double S := isEmptyElim
    let g : X → ModelSpace 0 .euclidean := isEmptyElim
    obtain ⟨d, hd, _⟩ := chart_from_open_embeddings f g (.of_isEmpty _) (.of_isEmpty _)
    refine ⟨d, ?_, fun x => isEmptyElim x.1⟩
    rw [hd]
    ext p
    constructor
    · rintro ⟨x, _⟩
      exact isEmptyElim x
    · rintro ⟨x, _, _⟩
      exact isEmptyElim x.1
  | succ k =>
    obtain ⟨_, _, _, _, _, hface⟩ := Geo06.IntrinsicBoundary.exists_boundary_smoothManifold S
    exact exists_signed_chart_succ j e (fun h => by
      obtain ⟨b, _, hb⟩ := hface e he h
      exact ⟨b, hb⟩)

private theorem germ_congr_input {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {f g : X → Euclidean k} {h : X → Euclidean l} {x : X}
    (hf : SmoothManifolds.MapData.LocalCoordinateExtension ⊤ f h x) (he : f =ᶠ[nhds x] g) :
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤ g h x := by
  obtain ⟨W, hW, hx, F, hF, h⟩ := hf
  exact ⟨W, hW, he.eq_of_nhds ▸ hx, F, hF, (he.fun_comp F).symm.trans h⟩

private def flipCoordinates (s : Bool) (k : ℕ) (z : Euclidean k) : Euclidean k :=
  fun i => if i.val + 1 = k ∧ s = false then -z i else z i

private theorem flipCoordinates_smooth (s : Bool) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (flipCoordinates s k) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun z : Euclidean k =>
    if i.val + 1 = k ∧ s = false then -z i else z i)
  split_ifs
  · exact (contDiff_apply ℝ (fun _ : Fin k => ℝ) i).neg
  · exact contDiff_apply ℝ (fun _ : Fin k => ℝ) i

@[simp] private theorem flipCoordinates_twice (s : Bool) (k : ℕ) (z : Euclidean k) :
    flipCoordinates s k (flipCoordinates s k z) = z := by
  funext i
  by_cases hi : i.val + 1 = k ∧ s = false <;> simp [flipCoordinates, hi]

private theorem flip_germ {X : Type*} [TopologicalSpace X] {k : ℕ}
    (s : Bool) (f : X → Euclidean k) (x : X) :
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤ f (flipCoordinates s k ∘ f) x :=
  ⟨univ, isOpen_univ, mem_univ _, flipCoordinates s k,
    (flipCoordinates_smooth s k).contDiffOn, Filter.Eventually.of_forall (fun _ => rfl)⟩

private theorem signed_half_coordinates {k : ℕ} {S : SmoothManifold (k + 1) a M}
    (s : Bool) (e : ModelChart (k + 1) a M) (x : CollarSource S) :
    signedCoordinates e (x.1, signedTime s x.2) =
      flipCoordinates s (k + 1) (collarCoordinates e x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases s <;> simp [signedCoordinates, flipCoordinates, collarCoordinates_snoc]
  · have hj : j.val ≠ k := Nat.ne_of_lt j.isLt
    simp [signedCoordinates, flipCoordinates, collarCoordinates_snoc, hj]

private theorem signed_reflected_coordinates (e : ModelChart n a M)
    (x : intrinsicBoundary S × SignedTime) :
    signedCoordinates e (x.1, reflectTime x.2) = flipCoordinates false n (signedCoordinates e x) := by
  funext i
  by_cases hi : i.val + 1 = n <;> simp [signedCoordinates, flipCoordinates, reflectTime, hi]

private theorem reflect_signed {c : SmoothCollar S} (j : SignedCollar c)
    (x : intrinsicBoundary S × SignedTime) :
    reflect S (j.toHomeomorph x).val = (j.toHomeomorph (x.1, reflectTime x.2)).val := by
  rcases x with ⟨q, t⟩
  obtain ⟨b, hb⟩ := signedTime_surj t
  rw [← hb]
  change reflect S (j.toHomeomorph (q, signedTime b (unsignedTime t))).val =
    (j.toHomeomorph (q, reflectTime (signedTime b (unsignedTime t)))).val
  rw [j.on_copy, reflect_copy, reflectTime_signedTime, j.on_copy]

private theorem bulk_mem_iff {s b : Bool} {e : ModelChart n a M} {d : DoubleChart S}
    (hd : IsBulkChart s e d) {x : M} :
    copy S b x ∈ d.source ↔ b = s ∧ x ∈ e.source \ intrinsicBoundary S := by
  rw [hd.1]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨rfl, h⟩ := copy_eq_iff.mp he
    exact ⟨(h.resolve_right hy.2).symm, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

private theorem signed_mem_iff {c : SmoothCollar S} {j : SignedCollar c}
    {e : ModelChart n a M} {d : DoubleChart S} (hd : IsSignedChart j e d)
    (x : intrinsicBoundary S × SignedTime) :
    (j.toHomeomorph x).val ∈ d.source ↔ x.1.val ∈ e.source := by
  rw [hd.1]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← j.toHomeomorph.injective (Subtype.ext he)]
  · exact fun hx => ⟨x, hx, rfl⟩

private theorem signed_copy_mem {c : SmoothCollar S} {j : SignedCollar c}
    {e : ModelChart n a M} {d : DoubleChart S} (hd : IsSignedChart j e d)
    (b : Bool) (x : c.neighborhood) :
    copy S b x.val ∈ d.source ↔ (c.toHomeomorph.symm x).1.val ∈ e.source := by
  let y := c.toHomeomorph.symm x
  have he : (j.toHomeomorph (y.1, signedTime b y.2)).val = copy S b x.val := by
    rw [j.on_copy]
    exact congrArg (fun z : c.neighborhood => copy S b z.val) (c.toHomeomorph.apply_symm_apply x)
  rw [← he, signed_mem_iff hd]

private theorem signed_copy_neighborhood {c : SmoothCollar S} {j : SignedCollar c}
    {e : ModelChart n a M} {d : DoubleChart S} (hd : IsSignedChart j e d)
    {s : Bool} {x : M} (hx : copy S s x ∈ d.source) : x ∈ c.neighborhood := by
  rw [hd.1] at hx
  obtain ⟨y, _, hy⟩ := hx
  exact (copy_mem_collarImage c s x).mp (hy ▸ (j.toHomeomorph y).property)

private theorem bulk_copy_germs {s : Bool} {e g : ModelChart n a M} {d : DoubleChart S}
    (he : e ∈ S.smoothStructure.val) (hg : g ∈ S.smoothStructure.val)
    (hd : IsBulkChart s g d) {p : M} (hp : p ∈ e.source) (hpd : copy S s p ∈ d.source) :
    ChartContDiffAt ⊤ e d (copy S s) p ∧
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤ (fun x => (d (copy S s x)).val) (fun x => (e x).val) p := by
  have hpg := ((bulk_mem_iff hd).mp hpd).2
  have hlocal : (fun x => (g x).val) =ᶠ[nhds p] (fun x => (d (copy S s x)).val) := by
    filter_upwards [(g.open_source.inter
      (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isOpen_compl).mem_nhds hpg] with x hx
    exact (hd.2 x hx).symm
  have h₁ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he g hg) hp hpg.1
  have h₂ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 g hg e he) hpg.1 hp
  exact ⟨SmoothManifolds.LocalCoordinateExtension.congr h₁ hlocal, germ_congr_input h₂ hlocal⟩

private theorem signed_copy_germs_succ {k : ℕ} {S : SmoothManifold (k + 1) a M}
    {c : SmoothCollar S} {j : SignedCollar c} {g e : ModelChart (k + 1) a M}
    {d : DoubleChart S} (hg : g ∈ S.smoothStructure.val) (he : e ∈ S.smoothStructure.val)
    (hd : IsSignedChart j g d) {s : Bool} {p : M} (hp : p ∈ e.source)
    (hpd : copy S s p ∈ d.source) :
    ChartContDiffAt ⊤ e d (copy S s) p ∧
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤ (fun x => (d (copy S s x)).val) (fun x => (e x).val) p := by
  let y : c.neighborhood := ⟨p, signed_copy_neighborhood hd hpd⟩
  let x := c.toHomeomorph.symm y
  have hx : x.1.val ∈ g.source := (signed_copy_mem hd s y).mp hpd
  have hfun : (flipCoordinates s (k + 1) ∘ fun z => collarCoordinates g (c.toHomeomorph.symm z))
      =ᶠ[nhds y] fun z : c.neighborhood => (d (copy S s z.val)).val := by
    have hne := (g.open_source.preimage
      (continuous_subtype_val.comp (continuous_fst.comp c.toHomeomorph.symm.continuous))).mem_nhds hx
    filter_upwards [hne] with z hz
    let v := c.toHomeomorph.symm z
    have hh := hd.2 (v.1, signedTime s v.2) hz
    rw [j.on_copy, signed_half_coordinates s g] at hh
    have hv : c.toHomeomorph v = z := c.toHomeomorph.apply_symm_apply z
    rw [show (c.toHomeomorph (v.1, v.2)).val = z.val by exact congrArg Subtype.val hv] at hh
    exact hh.symm
  have hc := SmoothManifolds.localCoordinateExtension_open_subtype_iff (r := ⊤) c.isOpen_neighborhood
    (fun z => (e z).val) (fun z => (d (copy S s z)).val) y
  have hr := SmoothManifolds.localCoordinateExtension_open_subtype_iff (r := ⊤) c.isOpen_neighborhood
    (fun z => (d (copy S s z)).val) (fun z => (e z).val) y
  have hforward := c.smooth_inverse e g he hg y hp hx
  have hflip := flip_germ s (fun z => collarCoordinates g (c.toHomeomorph.symm z)) y
  have hinverse := c.smooth_forward g e hg he x hx (by simpa [x] using hp)
  have hback := SmoothManifolds.LocalCoordinateExtension.precomp hinverse
    c.toHomeomorph.symm.continuous.continuousAt rfl
  have hflip' := flip_germ s
    (flipCoordinates s (k + 1) ∘ fun z => collarCoordinates g (c.toHomeomorph.symm z)) y
  have hflip'' := SmoothManifolds.LocalCoordinateExtension.congr hflip'
    (Filter.Eventually.of_forall fun z => flipCoordinates_twice s (k + 1)
      (collarCoordinates g (c.toHomeomorph.symm z)))
  have hreverse := SmoothManifolds.LocalCoordinateExtension.comp hback hflip''
  refine ⟨hc.mp (SmoothManifolds.LocalCoordinateExtension.congr
    (SmoothManifolds.LocalCoordinateExtension.comp hflip hforward) hfun), hr.mp ?_⟩
  apply germ_congr_input _ hfun
  apply SmoothManifolds.LocalCoordinateExtension.congr hreverse
  exact Filter.Eventually.of_forall fun z => by
    change (e (c.toHomeomorph (c.toHomeomorph.symm z)).val).val = (e z.val).val
    rw [c.toHomeomorph.apply_symm_apply]

private theorem signed_copy_germs {c : SmoothCollar S} {j : SignedCollar c}
    {g e : ModelChart n a M} {d : DoubleChart S}
    (hg : g ∈ S.smoothStructure.val) (he : e ∈ S.smoothStructure.val)
    (hd : IsSignedChart j g d) {s : Bool} {p : M} (hp : p ∈ e.source)
    (hpd : copy S s p ∈ d.source) :
    ChartContDiffAt ⊤ e d (copy S s) p ∧
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤ (fun x => (d (copy S s x)).val) (fun x => (e x).val) p := by
  cases n with
  | zero =>
    obtain ⟨x, _, _⟩ := hd.1 ▸ hpd
    have := boundary_zero_empty S
    exact isEmptyElim x.1
  | succ k => exact signed_copy_germs_succ hg he hd hp hpd


private theorem germ_from_openEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k l : ℕ} {f : X → Y} (hf : IsOpenEmbedding f)
    {g : Y → Euclidean k} {h : Y → Euclidean l} {x : X}
    (hh : SmoothManifolds.MapData.LocalCoordinateExtension ⊤ (g ∘ f) (h ∘ f) x) :
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤ g h (f x) := by
  obtain ⟨U, hU, hxU, F, hF, he⟩ := hh
  refine ⟨U, hU, hxU, F, hF, ?_⟩
  rw [← hf.map_nhds_eq x]
  exact he

private theorem snoc_product_germ {P : Type*} [TopologicalSpace P] {k : ℕ}
    {p : P × SignedTime} {f g : P → Euclidean k}
    (h : SmoothManifolds.MapData.LocalCoordinateExtension ⊤ f g p.1) :
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤
      (fun x : P × SignedTime => Fin.snoc (f x.1) x.2.val)
      (fun x => Fin.snoc (g x.1) x.2.val) p := by
  obtain ⟨U, hU, hpU, F, hF, he⟩ := h
  let drop : Euclidean (k + 1) → Euclidean k := fun z i => z i.castSucc
  let G : Euclidean (k + 1) → Euclidean (k + 1) := fun z =>
    Fin.snoc (F (drop z)) (z (Fin.last k))
  have hdrop : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) drop :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) i.castSucc
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G (drop ⁻¹' U) := by
    apply contDiffOn_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [G] using
        (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).contDiffOn
          (s := drop ⁻¹' U) (n := ((⊤ : ℕ∞) : ℕ∞ω))
    · have hF' : ContDiffOn ℝ (⊤ : ℕ∞) (F ∘ drop) (drop ⁻¹' U) :=
        hF.comp hdrop.contDiffOn (fun _ hx => hx)
      simpa [G, Function.comp_def] using (contDiffOn_pi.mp hF' j)
  refine ⟨drop ⁻¹' U, hU.preimage hdrop.continuous, ?_, G, hG, ?_⟩
  · simpa [drop] using hpU
  · filter_upwards [he.comp_tendsto (continuous_fst.continuousAt : ContinuousAt Prod.fst p)] with x hx
    change F (f x.1) = g x.1 at hx
    simp [G, drop, hx]

private theorem member_of_compatible_atlas {k : ℕ} {b : ModelKind} {X : Type*}
    [TopologicalSpace X] (B : SmoothManifold k b X) (e : ModelChart k b X)
    (h : ∀ d ∈ B.smoothStructure.val, ContDiffCompatible ⊤ e d) : e ∈ B.smoothStructure.val := by
  have hmax := B.smoothStructure.property
  have hA := hmax.1
  have heq := hmax.2 _ (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas hA)
    (Geo06.SmoothAtlases.subset_maximalExtension hA)
  rw [← heq]
  exact h

private theorem signed_transition_succ {k : ℕ} {S : SmoothManifold (k + 1) a M}
    {c : SmoothCollar S} {j : SignedCollar c} {e₁ e₂ : ModelChart (k + 1) a M}
    {d₁ d₂ : DoubleChart S} (he₁ : e₁ ∈ S.smoothStructure.val) (he₂ : e₂ ∈ S.smoothStructure.val)
    (hd₁ : IsSignedChart j e₁ d₁) (hd₂ : IsSignedChart j e₂ d₂)
    {z : Double S} (hz₁ : z ∈ d₁.source) (hz₂ : z ∈ d₂.source) :
    ChartContDiffAt ⊤ d₁ d₂ id z := by
  obtain ⟨x, hx₁, rfl⟩ := hd₁.1 ▸ hz₁
  have hx₂ := (signed_mem_iff hd₂ x).mp hz₂
  obtain ⟨B, _, hB, _, _, hface⟩ := Geo06.IntrinsicBoundary.exists_boundary_smoothManifold S
  obtain ⟨b₁, hb₁, hf₁⟩ := hface e₁ he₁ ⟨⟨x.1, hx₁⟩⟩
  obtain ⟨b₂, hb₂, hf₂⟩ := hface e₂ he₂ ⟨⟨x.1, hx₂⟩⟩
  have hmem (b : ModelChart k .euclidean (intrinsicBoundary S))
      (hb : b ∈ Specs.Geo06.IntrinsicBoundary.faceRestrictionAtlasValue (intrinsicBoundary S)
        S.smoothStructure.val) : b ∈ B.smoothStructure.val := by
    apply member_of_compatible_atlas
    intro d hd
    rw [hB] at hd
    exact Geo06.SmoothAtlases.contDiffCompatible_symm (hd b hb)
  have h := SmoothManifolds.chartContDiffAt_of_compatible
    (B.smoothStructure.property.1.2 b₁ (hmem b₁ hb₁) b₂ (hmem b₂ hb₂))
    (x := x.1) (by rwa [hf₁.1]) (by rwa [hf₂.1])
  let f := fun y : intrinsicBoundary S × SignedTime => (j.toHomeomorph y).val
  have hf : IsOpenEmbedding f := j.isOpen_image.isOpenEmbedding_subtypeVal.comp j.toHomeomorph.isOpenEmbedding
  have hf₁' : (fun y : intrinsicBoundary S × SignedTime => Fin.snoc (b₁ y.1).val y.2.val)
      =ᶠ[nhds x] (fun y => (d₁ (f y)).val) := by
    filter_upwards [(e₁.open_source.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds hx₁]
      with y hy
    rw [hd₁.2 y hy, signedCoordinates_snoc]
    congr 1
    funext i
    exact hf₁.2.2 y.1 (by rwa [hf₁.1]) i
  have hf₂' : (fun y : intrinsicBoundary S × SignedTime => Fin.snoc (b₂ y.1).val y.2.val)
      =ᶠ[nhds x] (fun y => (d₂ (f y)).val) := by
    filter_upwards [(e₂.open_source.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds hx₂]
      with y hy
    rw [hd₂.2 y hy, signedCoordinates_snoc]
    congr 1
    funext i
    exact hf₂.2.2 y.1 (by rwa [hf₂.1]) i
  exact germ_from_openEmbedding hf
    (germ_congr_input (SmoothManifolds.LocalCoordinateExtension.congr (snoc_product_germ h) hf₂') hf₁')

private theorem signed_transition {c : SmoothCollar S} {j : SignedCollar c}
    {e₁ e₂ : ModelChart n a M} {d₁ d₂ : DoubleChart S}
    (he₁ : e₁ ∈ S.smoothStructure.val) (he₂ : e₂ ∈ S.smoothStructure.val)
    (hd₁ : IsSignedChart j e₁ d₁) (hd₂ : IsSignedChart j e₂ d₂)
    {z : Double S} (hz₁ : z ∈ d₁.source) (hz₂ : z ∈ d₂.source) :
    ChartContDiffAt ⊤ d₁ d₂ id z := by
  cases n with
  | zero =>
    obtain ⟨x, _, _⟩ := hd₁.1 ▸ hz₁
    have := boundary_zero_empty S
    exact isEmptyElim x.1
  | succ k => exact signed_transition_succ he₁ he₂ hd₁ hd₂ hz₁ hz₂


private def generatingAtlas {c : SmoothCollar S} (j : SignedCollar c) :
    Set (DoubleChart S) :=
  {d | (∃ s, ∃ e ∈ S.smoothStructure.val, IsBulkChart s e d) ∨
    ∃ e ∈ S.smoothStructure.val, IsSignedChart j e d}

private theorem generator_copy_germs {c : SmoothCollar S} {j : SignedCollar c}
    {e : ModelChart n a M} {d : DoubleChart S} (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ generatingAtlas j) {s : Bool} {p : M} (hp : p ∈ e.source)
    (hpd : copy S s p ∈ d.source) :
    ChartContDiffAt ⊤ e d (copy S s) p ∧
    SmoothManifolds.MapData.LocalCoordinateExtension ⊤
      (fun x => (d (copy S s x)).val) (fun x => (e x).val) p := by
  rcases hd with ⟨b, g, hg, h⟩ | ⟨g, hg, h⟩
  · have hb := ((bulk_mem_iff h).mp hpd).1
    subst b
    exact bulk_copy_germs he hg h hp hpd
  · exact signed_copy_germs hg he h hp hpd

private theorem generator_transition_interior {c : SmoothCollar S} {j : SignedCollar c}
    {d₁ d₂ : DoubleChart S} (hd₁ : d₁ ∈ generatingAtlas j) (hd₂ : d₂ ∈ generatingAtlas j)
    {s : Bool} {p : M} (hp : p ∉ intrinsicBoundary S)
    (hp₁ : copy S s p ∈ d₁.source) (hp₂ : copy S s p ∈ d₂.source) :
    ChartContDiffAt ⊤ d₁ d₂ id (copy S s p) := by
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  have h₁ := (generator_copy_germs he hd₁ hpe hp₁).2
  have h₂ := (generator_copy_germs he hd₂ hpe hp₂).1
  have h := SmoothManifolds.LocalCoordinateExtension.comp h₂ h₁
  let x : ↥((intrinsicBoundary S)ᶜ) := ⟨p, hp⟩
  exact germ_from_openEmbedding (openEmbedding_copy_interior (S := S) s)
    (g := fun y => (d₁ y).val) (h := fun y => (d₂ y).val) (x := x)
    (SmoothManifolds.LocalCoordinateExtension.precomp (h := Subtype.val) (p := x)
      h continuousAt_subtype_val rfl)

private theorem generator_transition {c : SmoothCollar S} {j : SignedCollar c}
    {d₁ d₂ : DoubleChart S} (hd₁ : d₁ ∈ generatingAtlas j) (hd₂ : d₂ ∈ generatingAtlas j)
    {z : Double S} (hz₁ : z ∈ d₁.source) (hz₂ : z ∈ d₂.source) :
    ChartContDiffAt ⊤ d₁ d₂ id z := by
  obtain ⟨⟨s, p⟩, rfl⟩ := quotient_projection.surjective z
  by_cases hp : p ∈ intrinsicBoundary S
  · rcases hd₁ with ⟨b, e, he, h⟩ | ⟨e, he, h⟩
    · exact (((bulk_mem_iff h).mp hz₁).2.2 hp).elim
    · rcases hd₂ with ⟨b, g, hg, h'⟩ | ⟨g, hg, h'⟩
      · exact (((bulk_mem_iff h').mp hz₂).2.2 hp).elim
      · exact signed_transition he hg h h' hz₁ hz₂
  · exact generator_transition_interior hd₁ hd₂ hp hz₁ hz₂

private theorem generator_atlas {c : SmoothCollar S} (j : SignedCollar c) :
    IsContDiffAtlas ⊤ (generatingAtlas j) := by
  refine ⟨?_, fun _ h₁ _ h₂ => SmoothManifolds.contDiffCompatible_of_germs
    (fun _ => generator_transition h₁ h₂) (fun _ => generator_transition h₂ h₁)⟩
  intro z
  obtain ⟨⟨s, p⟩, rfl⟩ := quotient_projection.surjective z
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  by_cases hp : p ∈ intrinsicBoundary S
  · obtain ⟨d, hd⟩ := exists_signed_chart j e he
    let q : intrinsicBoundary S := ⟨p, hp⟩
    have hh := j.on_copy s q timeZero
    rw [c.zero_section] at hh
    refine ⟨d, Or.inr ⟨e, he, hd⟩, ?_⟩
    change copy S s p ∈ d.source
    rw [← hh]
    exact (signed_mem_iff hd _).mpr hpe
  · obtain ⟨d, hd⟩ := exists_bulk_chart s e he
    exact ⟨d, Or.inl ⟨s, e, he, hd⟩, (bulk_mem_iff hd).mpr ⟨rfl, hpe, hp⟩⟩

private theorem reflection_germ_bulk {e : ModelChart n a M}
    {d₁ d₂ : DoubleChart S} {s : Bool} (hd₁ : IsBulkChart s e d₁)
    (hd₂ : IsBulkChart (!s) e d₂) {p : M} (hp : p ∈ e.source \ intrinsicBoundary S) :
    ChartContDiffAt ⊤ d₁ d₂ (reflect S) (copy S s p) := by
  let f : ↥((intrinsicBoundary S)ᶜ) → Double S := fun x => copy S s x.val
  let x : ↥((intrinsicBoundary S)ᶜ) := ⟨p, hp.2⟩
  have h : (fun y => (d₁ (f y)).val) =ᶠ[nhds x] (fun y => (d₂ (reflect S (f y))).val) := by
    filter_upwards [(e.open_source.preimage continuous_subtype_val).mem_nhds hp.1] with y hy
    change (d₁ (copy S s y.val)).val = (d₂ (reflect S (copy S s y.val))).val
    rw [reflect_copy, hd₁.2 y.val ⟨hy, y.property⟩, hd₂.2 y.val ⟨hy, y.property⟩]
  exact germ_from_openEmbedding (f := f) (g := fun z => (d₁ z).val)
    (h := fun z => (d₂ (reflect S z)).val) (x := x) (openEmbedding_copy_interior s)
    (SmoothManifolds.LocalCoordinateExtension.congr
      (SmoothManifolds.LocalCoordinateExtension.self ⊤ (fun y => (d₁ (f y)).val) x) h)

private theorem reflection_germ_signed {c : SmoothCollar S} {j : SignedCollar c}
    {e : ModelChart n a M} {d : DoubleChart S} (hd : IsSignedChart j e d)
    (x : intrinsicBoundary S × SignedTime) (hx : x.1.val ∈ e.source) :
    ChartContDiffAt ⊤ d d (reflect S) (j.toHomeomorph x).val := by
  let f := fun y : intrinsicBoundary S × SignedTime => (j.toHomeomorph y).val
  apply germ_from_openEmbedding (j.isOpen_image.isOpenEmbedding_subtypeVal.comp j.toHomeomorph.isOpenEmbedding)
  apply SmoothManifolds.LocalCoordinateExtension.congr (flip_germ false (fun y => (d (f y)).val) x)
  filter_upwards [(e.open_source.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds hx]
    with y hy
  change flipCoordinates false n (d (j.toHomeomorph y).val).val =
    (d (reflect S (j.toHomeomorph y).val)).val
  rw [reflect_signed, hd.2 y hy, hd.2 (y.1, reflectTime y.2) hy, signed_reflected_coordinates]

private theorem reflection_generator_smooth {c : SmoothCollar S} (j : SignedCollar c) :
    ManifoldSmooth (generatingAtlas j) (generatingAtlas j) (reflect S) := by
  intro z
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    (generator_atlas j) (generator_atlas j) (reflect S) z).mpr
  refine ⟨continuous_reflect.continuousAt, ?_⟩
  obtain ⟨d, hd, hz⟩ := (generator_atlas j).1 z
  rcases hd with ⟨s, e, he, hd⟩ | ⟨e, he, hd⟩
  · obtain ⟨p, hp, rfl⟩ := hd.1 ▸ hz
    obtain ⟨d', hd'⟩ := exists_bulk_chart (!s) e he
    refine ⟨d, Or.inl ⟨s, e, he, hd⟩, d', Or.inl ⟨!s, e, he, hd'⟩, hz, ?_,
      reflection_germ_bulk hd hd' hp⟩
    rw [reflect_copy]
    exact (bulk_mem_iff hd').mpr ⟨rfl, hp⟩
  · obtain ⟨x, hx, rfl⟩ := hd.1 ▸ hz
    refine ⟨d, Or.inr ⟨e, he, hd⟩, d, Or.inr ⟨e, he, hd⟩, hz, ?_,
      reflection_germ_signed hd x hx⟩
    rw [reflect_signed]
    exact (signed_mem_iff hd _).mpr hx

/-- The interior and signed-collar coordinates form the double's smooth atlas.
Each closed copy has the induced smooth structure, and reflection is smooth. -/
theorem double_atlas : double_atlasType.{u} := by
  intro n a M _ S c j
  let A := generatingAtlas j
  have hA := generator_atlas j
  let T : SmoothManifold n .euclidean (Double S) :=
    ⟨⟨hausdorff_double, secondCountable_double, A, hA.1⟩,
      ⟨maximalExtension ⊤ A, Geo06.SmoothAtlases.maximalExtension_isMaximal hA⟩⟩
  have hsub : A ⊆ T.smoothStructure.val := Geo06.SmoothAtlases.subset_maximalExtension hA
  refine ⟨T, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s e he
    obtain ⟨d, hd⟩ := exists_bulk_chart s e he
    exact ⟨d, hsub (Or.inl ⟨s, e, he, hd⟩), hd⟩
  · intro e he
    obtain ⟨d, hd⟩ := exists_signed_chart j e he
    exact ⟨d, hsub (Or.inr ⟨e, he, hd⟩), hd⟩
  · intro s p
    have hcont := (continuous_copy (S := S) s).continuousAt (x := p)
    refine ⟨hcont, ?_⟩
    intro e he d hd hp hpd
    obtain ⟨g, hg, hpg⟩ := hA.1 (copy S s p)
    have h₁ := (generator_copy_germs he hg hp hpg).1
    have h₂ := SmoothManifolds.chartContDiffAt_of_compatible
      (T.smoothStructure.property.1.2 g (hsub hg) d hd) hpg hpd
    exact SmoothManifolds.LocalCoordinateExtension.comp
      (SmoothManifolds.LocalCoordinateExtension.precomp (h := copy S s) (p := p) h₂ hcont rfl) h₁
  · intro s d e hd he p hp hpd
    obtain ⟨g, hg, hpg⟩ := hA.1 (copy S s p)
    have h₁ := SmoothManifolds.chartContDiffAt_of_compatible
      (T.smoothStructure.property.1.2 d hd g (hsub hg)) hpd hpg
    exact SmoothManifolds.LocalCoordinateExtension.comp (generator_copy_germs he hg hp hpg).2
      (SmoothManifolds.LocalCoordinateExtension.precomp (h := copy S s) (p := p) h₁
        (continuous_copy (S := S) s).continuousAt rfl)
  · exact (SmoothManifolds.manifoldContDiff_maximalExtension_iff ⊤ _ _
      hA hA (reflect S)).mpr (reflection_generator_smooth j)

/-- The double exists for every ordinary smooth manifold, including the empty
manifold and the empty-boundary case. -/
theorem exists_double : exists_doubleType.{u} := by
  intro n a M _ S
  obtain ⟨c⟩ := Geo06.OrdinaryBoundaryCollar.collar_exists S
  obtain ⟨j, hreflect⟩ := signed_collar S c
  obtain ⟨T, hT⟩ := double_atlas S c j
  exact ⟨c, j, T, hT, hreflect⟩

end Geo06.CollarDouble
