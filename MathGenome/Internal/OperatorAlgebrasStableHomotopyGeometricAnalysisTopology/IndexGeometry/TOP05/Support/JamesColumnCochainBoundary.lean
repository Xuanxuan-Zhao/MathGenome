import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.MayerVietoris
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnCochainBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnNormal
import Mathlib.Algebra.Group.Finsupp

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec HomologicalComplex
variable {n k : ℕ}

lemma same_open [IsEmpty (Shape n k)] : U n k 1 ⊆ U n (k+1) 1 :=
  BoundarySpec.same_open

def back (n k : ℕ) [IsEmpty (Shape n k)] :
    BasedMap (piece n k 1) (piece n (k+1) 1) := BoundarySpec.back n k

lemma empty_layer (n k : ℕ) [IsEmpty (Shape n k)] (G : Type) [AddCommGroup G] (j : ℕ) :
    IsZero (relative n k G j) := by
  have e : (step n k 1).comp (back n k) = .id _ := by
    ext x
    obtain ⟨u,rfl⟩ := mk_quotient.surjective x
    cases u <;> rfl
  have epi : Epi (inclusion n k) := by
    have eq : push (back n k) ≫ inclusion n k = 𝟙 _ := by
      rw [inclusion,Ordinary.push_comp,e,push_identity]
    exact ⟨fun {Z} f g h => by
      have t := congrArg (fun l => push (back n k) ≫ l) h
      simpa only [← Category.assoc,eq,Category.id_comp] using t⟩
  have z := isZero_cokernel_of_epi (inclusion n k)
  exact (homologyFunctor _ _ (deg n j)).map_isZero ((contra G).map_isZero z.op)

lemma shape_bounds (b : Shape n k) (hn : 0 < n) : 0 < k ∧ k ≤ n := by
  have i := b.col ⟨0,hn⟩
  refine ⟨Nat.zero_lt_of_lt i.isLt,?_⟩
  simpa using Fintype.card_le_of_surjective b.col b.onto

lemma concentrated_of_range (hn : 0 < n) (G : Type) [AddCommGroup G]
    (h : ∀ k, 0 < k → k ≤ n → ∀ j, k ≠ j → ∀ x : relative n k G j, x = 0) :
    Concentrated n G := by
  intro k j ne x
  by_cases hk : 0 < k ∧ k ≤ n
  · exact h k hk.1 hk.2 j ne x
  · let : IsEmpty (Shape n k) := ⟨fun b => hk (shape_bounds b hn)⟩
    exact (ModuleCat.subsingleton_of_isZero (empty_layer n k G j)).elim x 0

namespace Boundary
open Opposite

lemma concentrated (hn : 0 < n) (G : Type) [AddCommGroup G] : Concentrated n G := by
  apply concentrated_of_range hn
  intro k hk le j ne x
  obtain ⟨e,_⟩ := sliceEquiv n k hn hk le G j
  apply e.injective
  funext b
  have := modelVanish hn b G (deg n j) (by unfold deg modelDegree; omega)
  exact Subsingleton.elim _ _

lemma shapeFinite (n k : ℕ) : Finite (Shape n k) :=
  Finite.of_injective Shape.col (by
    rintro ⟨a,h,g⟩ ⟨b,l,z⟩ e
    cases (show a = b from e)
    rfl)

variable (G : Type) [AddCommGroup G]

def restrict (n k : ℕ) :
    relative n k G k →+ (∀ b : Shape n k, modelH b G (deg n k)) where
  toFun x b := Excision.res G (deg n k) (slice b) x
  map_zero' := funext fun b => map_zero (Excision.res G (deg n k) (slice b)).hom
  map_add' x y := funext fun b => map_add (Excision.res G (deg n k) (slice b)).hom x y

abbrev Frames (n : ℕ) := ∀ k (b : Shape n k), modelH b G (deg n k) ≃+ G

def basis (hn : 0 < n) (E : Frames G n) (k : ℕ) :
    relative n k G k ≃+ (Shape n k →₀ G) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI := shapeFinite n k
  exact (AddEquiv.ofBijective (restrict G n k)
    (Excision.restrict_bij n k G (deg n k))).trans
      ((AddEquiv.piCongrRight (E k)).trans Finsupp.addEquivFunOnFinite.symm)

lemma basis_apply (hn : 0 < n) (E : Frames G n) (x : relative n k G k) (b : Shape n k) :
    basis G hn E k x b = E k b (Excision.res G (deg n k) (slice b) x) := rfl

lemma frames_exist (hn : 0 < n) : Nonempty (Frames G n) := by
  choose z hz using fun k (b : Shape n k) => modelGenerator hn b
  exact ⟨fun k b => (hz k b G).choose⟩

open Excision P202Specs.RelativeSingularChains Topology
variable (b : Shape n k)

abbrev modelSeq := ShortComplex.cokernelSequence (R.map (modelInclusion b))
abbrev coSeq := (modelSeq b).op.map (contra G)

lemma modelShort : (coSeq G b).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  exact (Ordinary.bothOfSplit (modelSeq b)
    (splitPair (modelInclusion b) Subtype.val_injective (fun _ => Iff.rfl)) G).2.choose

def toStage : modelSeq b ⟶ sequence n k :=
  ShortComplex.homMk (R.map (sliceStarMap b)) (R.map (sliceMap b)) (slice b)
    (slice_square b).symm (cokernel.π_desc _ _ _).symm

def connect := (modelShort G b).δ _ _ (adjacent n k)

lemma natural (hs : (dual n k G).ShortExact)
    (x : (dual n k G).X₃.homology (deg n (k+1))) :
    res G (deg n k) (slice b) (hs.δ _ _ (adjacent n k) x) =
      connect G b (res G (deg n (k+1)) (R.map (sliceStarMap b)) x) := by
  let φ := (contra G).mapShortComplex.map (ShortComplex.opMap (toStage b))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologySequence.δ_naturality φ hs (modelShort G b) _ _ (adjacent n k))) x

def deeper : Set (MStar b) :=
  {v | chart b 1 (insert b v.val) ∈ U n (k+2) 1}

lemma deeper_open : IsOpen (deeper b) :=
  (open_U n (k+2) 1).preimage (((chart_open b 1).continuous.comp
    (insert_cont b 1)).comp continuous_subtype_val)

lemma on_ray (v : MStar b) :
    v ∉ deeper b ↔ ∃ (c : b.Cut) (t : ℝ), 0 < t ∧ v.val.1 = c.ray t := by
  let u := insert b v.val
  have h : b.normal u.val.1.val = v.val.1 := congrArg Prod.fst (retract b v.val)
  have hl : k+1 ≤ (levels u.val.1.val).card :=
    (b.punctured u.property).mp (h.symm ▸ v.property)
  change chart b 1 u ∉ U n (k+2) 1 ↔ _
  rw [show chart b 1 u ∈ U n (k+2) 1 ↔ k+2 ≤ (levels u.val.1.val).card from mem_U]
  constructor
  · intro out
    obtain ⟨a,t,ht,e⟩ := Shape.Cut.realize_ray ((b.singleSplit_iff u.property).mpr (by omega))
    exact ⟨a,t,ht,h.symm.trans e.symm⟩
  · rintro ⟨c,t,ht,e⟩
    have hz := (b.singleSplit_iff u.property).mp ((h.trans e).symm ▸ c.split ht)
    omega

variable {b} (c : b.Cut)

def sector : Set (MStar b) :=
  {v | act c.shuffle (insert b v.val).val ∈ domain c.refined 1}

lemma sector_open : IsOpen (sector c) :=
  (c.refined.open_patch.preimage (continuous_subtype_val.comp continuous_fst)).preimage
    ((act_cont c.shuffle).comp (continuous_subtype_val.comp
      ((insert_cont b 1).comp continuous_subtype_val)))

lemma sector_ray {v : MStar b} {t : ℝ} (ht : 0 < t) (e : v.val.1 = c.ray t) :
    v ∈ sector c :=
  c.sorted_patch (insert b v.val).property ht ((congrArg Prod.fst (retract b v.val)).trans e)

lemma sector_unique {v : MStar b} (h : v ∈ sector c) {a : b.Cut} {t : ℝ}
    (ht : 0 < t) (e : v.val.1 = a.ray t) : c = a := by
  let u := insert b v.val
  have hp : u.val.1.val ∘ c.shuffle ∈ c.refined.patch := h
  have he : b.normal u.val.1.val = a.ray t := (congrArg Prod.fst (retract b v.val)).trans e
  have cross (i l) (hi : i ∈ c.L) (hl : b.col l = c.j) (ho : l ∉ c.L) :
      i ∈ a.L ∧ l ∉ a.L := by
    have eq := (c.within i hi).trans hl.symm
    have lt := (c.index_order i l).mpr (.inr ⟨eq,hi,ho⟩)
    have hor : (u.val.1.val i).1 < (u.val.1.val l).1 := by
      obtain ⟨i,rfl⟩ := c.shuffle.surjective i
      obtain ⟨l,rfl⟩ := c.shuffle.surjective l
      exact hp.1 i l lt
    exact ((a.index_order i l).mp ((a.horizontal u.property ht he i l).mp hor)).resolve_left
      (by simp [eq]) |>.2
  obtain ⟨i,hi⟩ := c.left
  obtain ⟨l,hl,ho⟩ := c.right
  have ej := (c.within i hi).symm.trans (a.within i (cross i l hi hl ho).1)
  apply Shape.Cut.ext ej
  ext j
  exact ⟨fun hj => (cross j l hj hl ho).1,fun hj => by_contra fun hn =>
    (cross i j hi ((a.within j hj).trans ej.symm) hn).2 hj⟩

lemma cutFinite (b : Shape n k) : Finite b.Cut :=
  Finite.of_injective (fun a : b.Cut => (a.j,a.L))
    (fun _ _ h => Shape.Cut.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def sub (P : Pair.{0}) (s : Set P.space) : Pair.{0} :=
  ⟨TopCat.of s,Subtype.val ⁻¹' P.subspace⟩

def subInc (P : Pair.{0}) (s : Set P.space) : sub P s ⟶ P :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩

lemma subOpen {P : Pair.{0}} {s : Set P.space} (h : IsOpen s) : OpenPair (subInc P s) :=
  ⟨h.isOpenEmbedding_subtypeVal,fun _ => Iff.rfl⟩

abbrev off (b : Shape n k) := subInc (modelStarPair b) (deeper b)
abbrev wedgeIn := subInc (modelStarPair b) (sector c)
abbrev localOff := subInc (sub (modelStarPair b) (sector c))
  (Subtype.val ⁻¹' deeper b)

def localToOff : sub (sub (modelStarPair b) (sector c)) (Subtype.val ⁻¹' deeper b) ⟶
    sub (modelStarPair b) (deeper b) :=
  ⟨TopCat.ofHom ⟨fun v => ⟨v.val.val,v.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩

def sectorMap := induce (localOff c) (off b) (localToOff c) (wedgeIn c) (PairMap.ext _ _ rfl)

lemma sectorBij (b : Shape n k) (d : ℤ) :
    Function.Bijective (fun x : Coh G d (off b) => fun a : b.Cut => res G d (sectorMap a) x) := by
  classical
  letI := cutFinite b
  letI := Fintype.ofFinite b.Cut
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  obtain ⟨x,hx,ux⟩ := assemble (localOff (b := b))
    (fun a => subOpen ((deeper_open b).preimage continuous_subtype_val))
    localToOff G d y Finset.univ (off b) (subOpen (deeper_open b))
    (fun a _ => wedgeIn a) (fun a _ => subOpen (sector_open a))
    (fun _ _ => PairMap.ext _ _ rfl)
    (by
      rintro a _ v ⟨w,e⟩
      exact ⟨⟨v,show v.val ∈ deeper b from (show w.val = v.val from e) ▸ w.property⟩,rfl⟩)
    (by
      intro a _ l _ v w e ne
      suffices h : v.val ∈ deeper b from ⟨⟨v,h⟩,rfl⟩
      by_contra out
      obtain ⟨r,t,ht,er⟩ := (on_ray b v.val).mp out
      have hw : v.val ∈ sector l := (show v.val = w.val from e).symm ▸ w.property
      exact ne ((sector_unique a v.property ht er).trans (sector_unique l hw ht er).symm))
    (by
      intro v
      by_cases h : v ∈ deeper b
      · exact Or.inl ⟨⟨v,h⟩,rfl⟩
      obtain ⟨a,t,ht,e⟩ := (on_ray b v).mp h
      exact Or.inr ⟨a,Finset.mem_univ _,⟨v,sector_ray a ht e⟩,rfl⟩)
  exact ⟨x,funext fun a => hx a (Finset.mem_univ _),fun z hz => ux z (fun a _ => congrFun hz a)⟩

def sortedPoint (v : sector c) : domain c.refined 1 :=
  ⟨act c.shuffle (insert b v.val.val).val,v.property⟩

lemma chart_eq (v : sector c) :
    chart b 1 (insert b v.val.val) = chart c.refined 1 (sortedPoint c v) :=
  fiber.mpr ⟨c.shuffle,rfl⟩

def sortedMap : sub (modelStarPair b) (sector c) ⟶ patch c.refined :=
  ⟨TopCat.ofHom ⟨sortedPoint c,((act_cont c.shuffle).comp (continuous_subtype_val.comp
    ((insert_cont b 1).comp (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _⟩,
    by
      rintro v ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := c.shuffle.surjective i
      exact ⟨j,hi⟩⟩

lemma off_sorted (v : sector c) :
    v.val ∈ deeper b ↔ (flatten c.refined (sortedPoint c v)).1 ≠ 0 := by
  change chart b 1 (insert b v.val.val) ∈ U n (k+2) 1 ↔ _
  rw [chart_eq]
  exact mem_U.trans (c.refined.punctured (sortedPoint c v).property).symm

def sortedAway :
    sub (sub (modelStarPair b) (sector c)) (Subtype.val ⁻¹' deeper b) ⟶ away c.refined :=
  ⟨TopCat.ofHom ⟨fun v => ⟨sortedPoint c v.val,(off_sorted c v.val).mp v.property⟩,
    ((sortedMap c).map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun v h => (sortedMap c).mapsTo (show v.val ∈ _ from h)⟩

def toPatch := induce (localOff c) (inc c.refined) (sortedAway c) (sortedMap c)
  (PairMap.ext _ _ rfl)

def flattenMap (b : Shape n k) := induce (inc b) (modelInclusion b) (flat' b) (flat b)
  (PairMap.ext _ _ rfl)

def linearMap := toPatch c ≫ flattenMap c.refined

lemma coordinates (v : sector c) :
    (flat c.refined).map ((sortedMap c).map v) =
      ((c.normalEquiv v.val.val.1).2,v.val.val.2 ∘ c.shuffle) := by
  have h := coordinate_change c (insert b v.val.val) (sortedPoint c v) rfl
  rw [retract] at h
  exact h

lemma retract_map (b : Shape n k) : localMap b ≫ flattenMap b = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (R.map (modelInclusion b)))).mp
  unfold localMap flattenMap
  have eq : ins b ≫ flat b = 𝟙 _ :=
    PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext (retract b)))
  rw [induce_π_assoc,induce_π,← Category.assoc,← R.map_comp,eq,R.map_id,
    Category.id_comp,Category.comp_id]

def deepMap (b : Shape n k) :
    sub (modelStarPair b) (deeper b) ⟶ Shrink.Squeeze.pair n (k+2) :=
  ⟨TopCat.ofHom ⟨fun v => Sum.inl ⟨chart b 1 (insert b v.val.val),v.property⟩,
    continuous_inl.comp ((((chart_open b 1).continuous.comp (insert_cont b 1)).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)⟩,
    fun v h => (fat_iff _).mpr h⟩

def starMap (b : Shape n k) := induce (off b) (up n (k+1)) (deepMap b) (sliceStarAug b)
  (PairMap.ext _ _ rfl)

lemma sector_comp :
    sectorMap c ≫ starMap b = toPatch c ≫ inclusionMap c.refined := by
  apply (cancel_epi (cokernel.π (R.map (localOff c)))).mp
  unfold sectorMap starMap toPatch inclusionMap
  have eq : wedgeIn c ≫ sliceStarAug b = sortedMap c ≫ chartMap c.refined :=
    PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun x =>
      congrArg Sum.inl (Subtype.ext (chart_eq c x))))
  rw [induce_π_assoc,induce_π,induce_π_assoc,induce_π,← Category.assoc,← R.map_comp,
    eq,R.map_comp,Category.assoc]

abbrev pull (b : Shape n k) := starMap b ≫ collapseMap n (k+1)

lemma pull_π (b : Shape n k) :
    cokernel.π (R.map (off b)) ≫ pull b =
      R.map (sliceStarMap b) ≫ cokernel.π (inclusion n (k+1)) := by
  unfold pull starMap collapseMap
  rw [induce_π_assoc,cokernel.π_desc,← Category.assoc,← R.map_comp]
  rfl

lemma flat_res (b : Shape n k) (d : ℤ) (x : Coh G d (inc b)) :
    res G d (flattenMap b) (res G d (localMap b) x) = x := by
  apply (bij (local_iso b G) d).1
  rw [← res_comp,retract_map]
  rw [res,op_id,(H G d).map_id]
  rfl

lemma sector_res (d : ℤ) (x : (H G d).obj (op (sequence n (k+1)).X₃)) :
    res G d (sectorMap c) (res G d (pull b) x) =
      res G d (linearMap c) (res G d (slice c.refined) x) := by
  rw [← res_comp,pull,← Category.assoc,sector_comp,Category.assoc,
    ← full_slice,linearMap,res_comp d (toPatch c),res_comp d (toPatch c)]
  apply congrArg (fun y => res G d (toPatch c) y)
  have h := res_comp (G := G) d (localMap c.refined) (inclusionMap c.refined ≫ collapseMap n (k+1)) x
  exact (flat_res G c.refined d _).symm.trans
    (congrArg (fun y => res G d (flattenMap c.refined) y) h.symm)

def forget (b : Shape n k) := cokernel.π (R.map (off b))

def total (b : Shape n k) : Coh G (deg n (k+1)) (off b) →+ modelH b G (deg n k) :=
  (connect G b).hom.toAddMonoidHom.comp (res G (deg n (k+1)) (forget b)).hom.toAddMonoidHom

lemma total_eq (b : Shape n k) (hs : (dual n k G).ShortExact)
    (x : relative n (k+1) G (k+1)) :
    res G (deg n k) (slice b)
      (hs.δ _ _ (adjacent n k) (homologyMap (dual n (k+1) G).f (deg n (k+1)) x)) =
        total G b (res G (deg n (k+1)) (pull b) x) := by
  rw [natural]
  change connect G b (res G _ (R.map (sliceStarMap b))
    (res G _ (cokernel.π (inclusion n (k+1))) x)) =
      connect G b (res G _ (cokernel.π (R.map (off b))) (res G _ (pull b) x))
  rw [← res_comp (deg n (k+1)) (cokernel.π (R.map (off b))),pull_π,res_comp]
  rfl

open Classical in
def rayClass (x : modelH c.refined G (deg n (k+1))) : Coh G (deg n (k+1)) (off b) :=
  (Equiv.ofBijective _ (sectorBij G b (deg n (k+1)))).symm
    (Pi.single c (res G (deg n (k+1)) (linearMap c) x))

open Classical in
lemma rayClass_res (x : modelH c.refined G (deg n (k+1))) (a : b.Cut) :
    res G (deg n (k+1)) (sectorMap a) (rayClass G c x) =
      Pi.single (M := fun r : b.Cut => Coh G (deg n (k+1)) (localOff r)) c
        (res G (deg n (k+1)) (linearMap c) x) a :=
  congrFun ((Equiv.ofBijective _ (sectorBij G b (deg n (k+1)))).apply_symm_apply
    (Pi.single c (res G (deg n (k+1)) (linearMap c) x))) a

lemma ray_sum (b : Shape n k) [Fintype b.Cut] (x : relative n (k+1) G (k+1)) :
    res G (deg n (k+1)) (pull b) x =
      ∑ a : b.Cut, rayClass G a (res G (deg n (k+1)) (slice a.refined) x) := by
  classical
  apply (sectorBij G b (deg n (k+1))).1
  funext a
  change res G _ (sectorMap a) (res G _ (pull b) x) =
    (res G (deg n (k+1)) (sectorMap a)).hom (∑ r : b.Cut,
      rayClass G r (res G (deg n (k+1)) (slice r.refined) x))
  rw [sector_res,map_sum,Finset.sum_eq_single a]
  · exact ((rayClass_res G a _ a).trans (Pi.single_eq_same _ _)).symm
  · intro r _ ne
    exact (rayClass_res G r _ a).trans (Pi.single_eq_of_ne ne.symm _)
  · simp


lemma collect [Fintype b.Cut] (d : Shape n (k+1)) (x : G) :
    (∑ a : b.Cut, ((-1 : ℤ)^a.j.val) • (Finsupp.single d x a.refined)) =
      ∑ j : Fin k, ((-1 : ℤ)^j.val) •
        (Nat.card {a : b.Cut // a.j = j ∧ a.refined = d} • x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun a : b.Cut => a.j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_const,Finset.smul_sum,
    ← Finset.filter_filter]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2,Finsupp.single_apply]
  by_cases h : a.refined = d <;> simp [h,Ne.symm,eq_comm]

def Oriented (E : Frames G n) : Prop :=
  ∀ k (b : Shape n k) (c : b.Cut) (x : modelH c.refined G (deg n (k+1))),
    E k b (total G b (rayClass G c x)) =
      ((-1 : ℤ)^c.j.val) • E (k+1) c.refined x

theorem of_oriented (hn : 0 < n) (E : Frames G n) (he : Oriented G E)
    (hs : ∀ k, (dual n k G).ShortExact)
    (k : ℕ) (b : Shape n k) (d : Shape n (k+1)) (x : G) :
    basis G hn E k ((hs k).δ _ _ (adjacent n k)
      (homologyMap (dual n (k+1) G).f (deg n (k+1))
        ((basis G hn E (k+1)).symm (Finsupp.single d x)))) b =
      ∑ j : Fin k, ((-1 : ℤ)^j.val) •
        (Nat.card {a : b.Cut // a.j = j ∧ a.refined = d} • x) := by
  classical
  letI := cutFinite b
  letI := Fintype.ofFinite b.Cut
  rw [basis_apply,total_eq,ray_sum,map_sum,map_sum,← collect G (b := b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [he,← basis_apply G hn E,AddEquiv.apply_symm_apply]

theorem reduction (h : ∀ (n : ℕ), 0 < n → ∀ (A : Type) [AddCommGroup A],
    ∃ E : Frames A n, Oriented A E) : BoundarySpec.result := by
  intro n hn A _ hs
  obtain ⟨E,he⟩ := h n hn A
  exact ⟨basis A hn E,of_oriented A hn E he hs⟩


namespace Coeff
variable {G : Type} [AddCommGroup G] (g : G)

def post (K : Ch.{0}) : (contra ℤ).obj (op K) ⟶ (contra G).obj (op K) where
  f i := ModuleCat.ofHom
    { toFun := fun a => (LinearMap.toSpanSingleton ℤ G g).comp (show K.X i →ₗ[ℤ] ℤ from a)
      map_add' := by intro a b; ext x; exact map_add (LinearMap.toSpanSingleton ℤ G g) _ _
      map_smul' := by intro r a; ext x; exact map_smul (LinearMap.toSpanSingleton ℤ G g) _ _ }
  comm' i j _ := rfl

abbrev change (K : Ch.{0}) (d : ℤ) := homologyMap (post g K) d

lemma natural {K L : Ch.{0}} (f : K ⟶ L) (d : ℤ) (x : (H ℤ d).obj (op L)) :
    res G d f (change g L d x) = change g K d (res ℤ d f x) := by
  have eq : post g L ≫ (contra G).map f.op = (contra ℤ).map f.op ≫ post g K := rfl
  have e := congrArg (fun l => homologyMap l d) eq
  rw [homologyMap_comp,homologyMap_comp] at e
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

def mapSeq (b : Shape n k) : coSeq ℤ b ⟶ coSeq G b :=
  ShortComplex.homMk (post g _) (post g _) (post g _) rfl rfl

lemma total_change (b : Shape n k) (x : Coh ℤ (deg n (k+1)) (off b)) :
    total G b (change g _ _ x) = change g (modelChains b) _ (total ℤ b x) := by
  change connect G b (res G _ (forget b) (change g _ _ x)) = _
  rw [natural]
  have e := HomologySequence.δ_naturality (mapSeq g b) (modelShort ℤ b) (modelShort G b)
    _ _ (adjacent n k)
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e)
    (res ℤ (deg n (k+1)) (forget b) x)).symm

lemma ray_change (x : modelH c.refined ℤ (deg n (k+1))) :
    rayClass G c (change g (modelChains c.refined) _ x) =
      change g (Cok (off b)) _ (rayClass ℤ c x) := by
  classical
  apply (sectorBij G b (deg n (k+1))).1
  funext a
  dsimp only
  refine (rayClass_res G c _ a).trans (Eq.trans ?_ (natural g (sectorMap a) _ (rayClass ℤ c x)).symm)
  refine Eq.trans ?_ (congrArg (fun t => change g (Cok (localOff a)) (deg n (k+1)) t) (rayClass_res ℤ c x a).symm)
  by_cases h : a = c
  · subst a
    rw [Pi.single_eq_same,Pi.single_eq_same]
    exact natural g (linearMap c) _ x
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h]
    exact (map_zero (change g (Cok (localOff a)) (deg n (k+1))).hom).symm

variable (b : Shape n k)
abbrev Cycle := (modelChains b).cycles (deg n k)

def evalAt {z : Cycle b} (hz : UniversalEvaluation b z) (A : Type) [AddCommGroup A] :
    modelH b A (deg n k) ≃+ A := (hz A).choose

lemma eval_change {z : Cycle b} (hz : UniversalEvaluation b z)
    (x : modelH b ℤ (deg n k)) :
    evalAt b hz G (change g (modelChains b) (deg n k) x) = evalAt b hz ℤ x • g := by
  let i := deg n k
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((modelDual b ℤ).homologyπ i)).mp inferInstance x
  let f := post g (modelChains b)
  have ha : change g (modelChains b) i ((modelDual b ℤ).homologyπ i a) =
      (modelDual b G).homologyπ i (cyclesMap f i a) :=
    congrArg (fun l => l a) (homologyπ_naturality f i)
  have hb : (modelDual b G).iCycles i (cyclesMap f i a) =
      f.f i ((modelDual b ℤ).iCycles i a) :=
    congrArg (fun l => l a) (cyclesMap_i f i)
  unfold evalAt
  erw [ha,(hz G).choose_spec,(hz ℤ).choose_spec,hb]
  rfl


def scale (u : ℤˣ) (A : Type) [AddCommGroup A] : A ≃+ A where
  toFun x := (u : ℤ) • x
  invFun x := (↑u⁻¹ : ℤ) • x
  left_inv x := by dsimp only; rw [← mul_smul,Units.inv_mul,one_smul]
  right_inv x := by dsimp only; rw [← mul_smul,Units.mul_inv,one_smul]
  map_add' _ _ := smul_add _ _ _

lemma lift_frame (hn : 0 < n) (e : modelH b ℤ (deg n k) ≃+ ℤ)
    (A : Type) [AddCommGroup A] :
    ∃ f : modelH b A (deg n k) ≃+ A, ∀ (y : A) (x : modelH b ℤ (deg n k)),
      f (change y (modelChains b) (deg n k) x) = e x • y := by
  obtain ⟨z,hz⟩ := modelGenerator hn b
  let t := (evalAt b hz ℤ).symm.trans e
  have ht (i : ℤ) : t i = i * t 1 := by
    simpa only [zsmul_eq_mul,mul_one,Int.cast_id] using map_zsmul t i (1 : ℤ)
  have hu : IsUnit (t 1) :=
    ⟨Units.mkOfMulEqOne (t 1) (t.symm 1) (by rw [mul_comm,← ht,AddEquiv.apply_symm_apply]),rfl⟩
  refine ⟨(evalAt b hz A).trans (scale hu.unit A),?_⟩
  intro y x
  change t 1 • evalAt b hz A (change y (modelChains b) (deg n k) x) = e x • y
  rw [eval_change,← mul_smul,mul_comm,← ht]
  simp [t]

/-- The standard positive-axis convention may differ by a unit at each degree. -/
def IntegralSigns (n : ℕ) : Prop :=
  ∃ (E : Frames ℤ n) (u : ℕ → ℤˣ), ∀ k (b : Shape n k) (c : b.Cut),
    E k b (total ℤ b (rayClass ℤ c ((E (k+1) c.refined).symm 1))) =
      (u k : ℤ) * (-1 : ℤ)^c.j.val

def adjust (u : ℕ → ℤˣ) : ℕ → ℤˣ
  | 0 => 1
  | i+1 => adjust u i * u i

lemma oriented (hn : 0 < n) (h : IntegralSigns n) (A : Type) [AddCommGroup A] :
    ∃ E : Frames A n, Oriented A E := by
  obtain ⟨E,u,hs⟩ := h
  choose F hF using fun k (b : Shape n k) => lift_frame b hn (E k b) A
  refine ⟨fun k b => (F k b).trans (scale (adjust u k) A),?_⟩
  intro k b c x
  let y := F (k+1) c.refined x
  let w := (E (k+1) c.refined).symm 1
  have hx : change y (modelChains c.refined) (deg n (k+1)) w = x := by
    apply (F (k+1) c.refined).injective
    rw [hF,show E (k+1) c.refined w = 1 from AddEquiv.apply_symm_apply _ _,one_smul]
  change (adjust u k : ℤ) • F k b (total A b (rayClass A c x)) =
    ((-1 : ℤ)^c.j.val) • ((adjust u (k+1) : ℤ) • y)
  rw [← hx,ray_change,total_change,hF,hs,show adjust u (k+1) = adjust u k * u k from rfl,Units.val_mul,← mul_smul,← mul_smul]
  congr 1
  ring

theorem of_integral (h : ∀ n, 0 < n → IntegralSigns n) : BoundarySpec.result :=
  reduction fun n hn A _ => oriented hn (h n hn) A

end Coeff

/-- The actual sector lies on the positive side of the displacement coordinate. -/
lemma positive (v : sector c) : 0 < (c.normalEquiv v.val.val.1).1 := by
  let u := insert b v.val.val
  have hp : u.val.1.val ∘ c.shuffle ∈ c.refined.patch := v.property
  have lt := (c.index_order c.ℓ c.ρ).mpr
    (.inr ⟨c.ℓ_col.trans c.ρ_col.symm,c.ℓ_mem,c.ρ_out⟩)
  have ord (i l : Fin n) (h : c.index i < c.index l) :
      (u.val.1.val i).1 < (u.val.1.val l).1 := by
    obtain ⟨i,rfl⟩ := c.shuffle.surjective i
    obtain ⟨l,rfl⟩ := c.shuffle.surjective l
    exact hp.1 i l h
  have e : b.normal u.val.1.val = v.val.val.1 := congrArg Prod.fst (retract b v.val.val)
  change 0 < b.offset v.val.val.1 c.ρ - b.offset v.val.val.1 c.ℓ
  rw [← e,Shape.Cut.offset_eq,Shape.Cut.offset_eq,c.ρ_col,c.ℓ_col,sub_pos,sub_lt_sub_iff_right]
  exact ord _ _ lt

def axis (c : b.Cut) : Set (MStar b) :=
  {v | 0 < (c.normalEquiv v.val.1).1 ∧ (c.normalEquiv v.val.1).2 = 0}

lemma axis_iff (v : MStar b) : v ∈ axis c ↔ ∃ t, 0 < t ∧ v.val.1 = c.ray t := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨_,h,c.normalEquiv.injective ?_⟩
    exact (show c.normalEquiv v.val.1 = ((c.normalEquiv v.val.1).1,0) from Prod.ext rfl e).trans
      (c.transition_ray (c.normalEquiv v.val.1).1).symm
  · rintro ⟨t,h,e⟩
    change 0 < (c.transition v.val.1).1 ∧ (c.transition v.val.1).2 = 0
    rw [e,c.transition_ray]
    exact ⟨h,rfl⟩

lemma axis_sector : axis c ⊆ sector c := by
  intro v h
  obtain ⟨t,ht,e⟩ := (axis_iff c v).mp h
  exact sector_ray c ht e

lemma axis_complement (v : sector c) : v.val ∉ axis c ↔ v.val ∈ deeper b := by
  rw [off_sorted]
  have e : (flatten c.refined (sortedPoint c v)).1 = (c.normalEquiv v.val.val.1).2 :=
    congrArg Prod.fst (coordinates c v)
  rw [e]
  exact not_congr (and_iff_right (positive c v))


abbrev avoid := subInc (modelStarPair b) (axis c)ᶜ

lemma avoid_open : IsOpen (axis c)ᶜ := by
  have cont : Continuous (fun v : MStar b => c.normalEquiv v.val.1) :=
    c.normalEquiv.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val.fst
  have eq : (axis c)ᶜ =
      {v : MStar b | (c.normalEquiv v.val.1).1 < 0} ∪
      {v : MStar b | (c.normalEquiv v.val.1).2 ≠ 0} := by
    ext v
    simp only [Set.mem_compl_iff,axis,Set.mem_setOf_eq,Set.mem_union]
    constructor
    · intro h
      by_cases he : (c.normalEquiv v.val.1).2 = 0
      · left
        exact lt_of_le_of_ne (le_of_not_gt fun ht => h ⟨ht,he⟩)
          (fun h0 => v.property (c.normalEquiv.injective
            ((show c.normalEquiv v.val.1 = 0 from Prod.ext h0 he).trans (map_zero c.normalEquiv).symm)))
      · exact Or.inr he
    · rintro (h|h) ⟨ht,he⟩
      · exact lt_asymm ht h
      · exact h he
  rw [eq]
  exact (isOpen_lt cont.fst continuous_const).union (isOpen_ne_fun cont.snd continuous_const)

lemma deep_avoid : deeper b ⊆ (axis c)ᶜ := by
  intro v h ha
  exact ((axis_complement c ⟨v,axis_sector c ha⟩).mpr h) ha

def toAvoid : sub (modelStarPair b) (deeper b) ⟶ sub (modelStarPair b) (axis c)ᶜ :=
  ⟨TopCat.ofHom ⟨Set.inclusion (deep_avoid c),continuous_inclusion _⟩,fun _ h => h⟩

def extendMap := induce (off b) (avoid c) (toAvoid c) (𝟙 _) (PairMap.ext _ _ rfl)

def axisMap := induce (localOff c) (avoid c) (localToOff c ≫ toAvoid c) (wedgeIn c)
  (PairMap.ext _ _ rfl)

lemma axis_bij (d : ℤ) : Function.Bijective (res G d (axisMap c)) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  obtain ⟨x,hx,ux⟩ := assemble (fun _ : Unit => localOff c)
    (fun _ => subOpen ((deeper_open b).preimage continuous_subtype_val))
    (fun _ => localToOff c ≫ toAvoid c) G d (fun _ => y)
    Finset.univ (avoid c) (subOpen (avoid_open c))
    (fun _ _ => wedgeIn c) (fun _ _ => subOpen (sector_open c))
    (fun _ _ => PairMap.ext _ _ rfl)
    (by
      rintro _ _ v ⟨w,e⟩
      have h : v.val ∉ axis c := (show w.val = v.val from e) ▸ w.property
      exact ⟨⟨v,(axis_complement c v).mp h⟩,rfl⟩)
    (fun i _ j _ _ _ _ ne => (ne (Subsingleton.elim i j)).elim)
    (by
      intro v
      by_cases h : v ∈ axis c
      · exact Or.inr ⟨(),Finset.mem_univ _,⟨v,axis_sector c h⟩,rfl⟩
      exact Or.inl ⟨⟨v,h⟩,rfl⟩)
  exact ⟨x,hx () (Finset.mem_univ _),fun z hz => ux z (fun _ _ => hz)⟩

lemma other_axis (a : b.Cut) (ne : a ≠ c) :
    sectorMap a ≫ extendMap c = 0 := by
  have sub' : sector a ⊆ (axis c)ᶜ := by
    intro v hv ha
    obtain ⟨t,ht,eq⟩ := (axis_iff c v).mp ha
    exact ne (sector_unique a hv ht eq)
  let f : sub (modelStarPair b) (sector a) ⟶ sub (modelStarPair b) (axis c)ᶜ :=
    ⟨TopCat.ofHom ⟨Set.inclusion sub',continuous_inclusion _⟩,fun _ h => h⟩
  have eq : wedgeIn a = f ≫ avoid c := PairMap.ext _ _ rfl
  apply (cancel_epi (cokernel.π (R.map (localOff a)))).mp
  unfold sectorMap extendMap
  rw [induce_π_assoc,induce_π,R.map_id,Category.id_comp,eq,R.map_comp,Category.assoc,
    cokernel.condition,comp_zero,comp_zero]


/-- Cohomological extension by zero from one open ray. -/
def supported (x : modelH c.refined G (deg n (k+1))) :
    Coh G (deg n (k+1)) (avoid c) :=
  (Equiv.ofBijective _ (axis_bij G c (deg n (k+1)))).symm
    (res G (deg n (k+1)) (linearMap c) x)

lemma supported_res (x : modelH c.refined G (deg n (k+1))) :
    res G (deg n (k+1)) (axisMap c) (supported G c x) =
      res G (deg n (k+1)) (linearMap c) x :=
  (Equiv.ofBijective _ (axis_bij G c (deg n (k+1)))).apply_symm_apply _

lemma extend_supported (x : modelH c.refined G (deg n (k+1))) :
    res G (deg n (k+1)) (extendMap c) (supported G c x) = rayClass G c x := by
  classical
  apply (sectorBij G b (deg n (k+1))).1
  funext a
  dsimp only
  rw [← res_comp,rayClass_res]
  by_cases h : a = c
  · subst a
    have eq : sectorMap c ≫ extendMap c = axisMap c := factor (Category.comp_id _)
    rw [eq,Pi.single_eq_same,supported_res]
  · rw [other_axis c a h,Pi.single_eq_of_ne h,res,op_zero,(H G _).map_zero]
    rfl

lemma total_supported (x : modelH c.refined G (deg n (k+1))) :
    total G b (rayClass G c x) =
      connect G b (res G (deg n (k+1)) (cokernel.π (R.map (avoid c))) (supported G c x)) := by
  have eq : forget b ≫ extendMap c = cokernel.π (R.map (avoid c)) := by
    unfold forget extendMap
    rw [induce_π,R.map_id,Category.id_comp]
  rw [← extend_supported,← eq,res_comp]
  rfl


namespace Negative
open scoped unitInterval

abbrev complement := sub (modelStarPair b) (axis c)ᶜ

def includeMap := avoid c ≫ modelInclusion b

def move (t : I) (v : M b) : M b :=
  ((1-t.val) • v.1 + t.val • c.ray (-1),v.2)

lemma move_cont : Continuous (fun p : I × M b => move c p.1 p.2) :=
  (((continuous_const.sub continuous_fst.subtype_val).smul continuous_snd.fst).add
    (continuous_fst.subtype_val.smul continuous_const)).prodMk continuous_snd.snd

lemma start (v : M b) : move c 0 v = v := by simp [move]
lemma finish (v : M b) : move c 1 v = (c.ray (-1),v.2) := by simp [move]

lemma not_nonneg (v : (complement c).space) (t : I) (s : ℝ) (hs : 0 ≤ s) :
    (move c t v.val.val).1 ≠ c.ray s := by
  intro h
  have e := congrArg c.transition h
  change c.transition ((1-t.val) • v.val.val.1 + t.val • c.ray (-1)) = _ at e
  rw [map_add,map_smul,map_smul,c.transition_ray,c.transition_ray] at e
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    smul_zero,add_zero] at h₁ h₂
  have hlt : 0 < 1 - t.val := by
    by_contra! hle
    have ht : t.val = 1 := by linarith [t.property.2]
    rw [ht] at h₁
    linarith
  have hz : (c.transition v.val.val.1).2 = 0 :=
    (smul_eq_zero.mp h₂).resolve_left hlt.ne'
  have hp : 0 < (c.transition v.val.val.1).1 := by
    have nn : 0 ≤ (c.transition v.val.val.1).1 := by
      by_contra! hneg
      linarith [mul_neg_of_pos_of_neg hlt hneg,t.property.1]
    exact nn.lt_of_ne fun h0 => v.val.property (c.transition_inj
      ((show c.transition v.val.val.1 = 0 from Prod.ext h0.symm hz).trans
        (map_zero c.transition).symm))
  exact v.property ⟨hp,hz⟩

def path (t : I) (v : (complement c).space) : (complement c).space :=
  ⟨⟨move c t v.val.val,by
    have z : c.ray 0 = 0 := by funext i; simp [Shape.Cut.ray]
    exact fun h => not_nonneg c v t 0 le_rfl (h.trans z.symm)⟩,by
      intro h
      obtain ⟨s,hs,e⟩ := (axis_iff c _).mp h
      exact not_nonneg c v t s hs.le e⟩

def inverse : modelPair b ⟶ complement c := by
  have nz : c.ray (-1) ≠ 0 := by
    intro h
    have e := c.transition_ray (-1)
    rw [h,map_zero] at e
    have e' : (0 : ℝ) = -1 := congrArg Prod.fst e
    norm_num at e'
  have out (v : M b) : (⟨(c.ray (-1),v.2),nz⟩ : MStar b) ∉ axis c := by
    intro h
    have ht : 0 < (c.transition (c.ray (-1))).1 := h.1
    rw [c.transition_ray] at ht
    norm_num at ht
  exact ⟨TopCat.ofHom ⟨fun v => ⟨⟨(c.ray (-1),v.2),nz⟩,out v⟩,
    ((continuous_const.prodMk continuous_snd).subtype_mk _).subtype_mk _⟩,fun _ h => h⟩

open P202Specs.PrismHomotopy

def ambient : PairHomotopy (𝟙 (modelPair b)) (inverse c ≫ includeMap c) :=
  ⟨⟨⟨fun p => move c p.1 p.2,move_cont c⟩,start c,finish c⟩,fun _ x => x.property⟩

def punctured : PairHomotopy (𝟙 (complement c)) (includeMap c ≫ inverse c) :=
  ⟨⟨⟨fun p => path c p.1 p.2,
     (((move_cont c).comp (continuous_fst.prodMk (continuous_snd.subtype_val.subtype_val))).subtype_mk _).subtype_mk _⟩,
     fun x => Subtype.ext (Subtype.ext (start c x.val.val)),
     fun x => Subtype.ext (Subtype.ext (finish c x.val.val))⟩,fun _ x => x.property⟩

lemma iso : isoOnGroups (R.map (includeMap c)) G := by
  obtain ⟨_,_,h,_⟩ := JointTopology.Singular.relative ℤ ℤ (punctured c)
  obtain ⟨_,_,l,_⟩ := JointTopology.Singular.relative ℤ ℤ (ambient c)
  change Homotopy (R.map (includeMap c ≫ inverse c)) (R.map (𝟙 _)) at h
  change Homotopy (R.map (inverse c ≫ includeMap c)) (R.map (𝟙 _)) at l
  rw [R.map_comp,R.map_id] at h l
  exact Ordinary.isoOfEquiv ⟨R.map (includeMap c),R.map (inverse c),h,l⟩ G

end Negative

namespace AxisLES

lemma diagram {A B C V W : ModuleCat.{0} ℤ}
    (p : A ⟶ B) (q : B ⟶ C) (f : V ⟶ B) (g : B ⟶ W)
    (inv : Function.Bijective (p ≫ q))
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (lef : Function.Exact f q) (rig : Function.Exact p g) :
    Function.Bijective (f ≫ g) := by
  constructor
  · intro x y e
    have h : g (f x - f y) = 0 := by rw [map_sub,sub_eq_zero]; exact e
    obtain ⟨a,ha⟩ := (rig _).mp h
    have hx : q (f x) = 0 := (lef _).mpr ⟨_,rfl⟩
    have hy : q (f y) = 0 := (lef _).mpr ⟨_,rfl⟩
    have az : a = 0 := inv.1 (by
      change q (p a) = q (p 0)
      rw [ha,map_sub,hx,hy,map_zero,map_zero,sub_zero])
    rw [az,map_zero] at ha
    exact hf (sub_eq_zero.mp ha.symm)
  · intro w
    obtain ⟨y,rfl⟩ := hg w
    obtain ⟨a,ha⟩ := inv.2 (q y)
    have eq : q (y - p a) = 0 := by rw [map_sub,sub_eq_zero]; exact ha.symm
    obtain ⟨v,hv⟩ := (lef _).mp eq
    have z : g (p a) = 0 := (rig _).mpr ⟨_,rfl⟩
    exact ⟨v,by change g (f v) = _; rw [hv,map_sub,z,sub_zero]⟩

abbrev D := (ShortComplex.cokernelSequence (R.map (avoid c))).op.map (contra G)

lemma shortD : (D G c).ShortExact :=
  shortExact_of_degreewise_shortExact _ (Ordinary.bothOfSplit _
    (subOpen (avoid_open c)).split G).2.choose

abbrev p (d : ℤ) := homologyMap (coSeq G b).g d
abbrev q (d : ℤ) := homologyMap (D G c).g d

lemma composite (d : ℤ) : Function.Bijective (p G (b := b) d ≫ q G c d) := by
  have h := bij (Negative.iso G c) d
  unfold Negative.includeMap at h
  rw [R.map_comp] at h
  have e : res G d (R.map (avoid c) ≫ R.map (modelInclusion b)) =
      p G (b := b) d ≫ q G c d := by
    rw [res,op_comp,(H G d).map_comp]
    rfl
  rw [e] at h
  exact h

lemma inject (d : ℤ) : Function.Injective (homologyMap (D G c).f d) := by
  have he : Epi (q G c (d-1)) := (ModuleCat.epi_iff_surjective _).mpr
    (fun x => by
      obtain ⟨a,ha⟩ := (composite G c (d-1)).2 x
      exact ⟨p G (b := b) (d-1) a,ha⟩)
  have rel : (ComplexShape.up ℤ).Rel (d-1) d := by simp [ComplexShape.up_Rel]
  have eq : (shortD G c).δ _ _ rel = 0 := by
    apply (cancel_epi (q G c (d-1))).mp
    rw [comp_zero]
    exact (shortD G c).comp_δ _ _ rel
  exact (ModuleCat.mono_iff_injective _).mp
    (((shortD G c).homology_exact₁ _ _ rel).mono_g eq)

include c in
lemma surject : Function.Surjective (connect G b) := by
  have hm : Mono (p G (b := b) (deg n k)) := (ModuleCat.mono_iff_injective _).mpr
    (fun x y e => (composite G c (deg n k)).1 (congrArg (fun z => q G c (deg n k) z) e))
  have eq : homologyMap (coSeq G b).f (deg n k) = 0 := by
    apply (cancel_mono (p G (b := b) (deg n k))).mp
    rw [zero_comp]
    unfold p
    rw [← homologyMap_comp,(coSeq G b).zero,homologyMap_zero]
  exact (ModuleCat.epi_iff_surjective _).mp
    (((modelShort G b).homology_exact₁ _ _ (adjacent n k)).epi_f eq)

lemma connecting_bij :
    Function.Bijective (res G (deg n (k+1)) (cokernel.π (R.map (avoid c))) ≫ connect G b) := by
  apply diagram (p G (b := b) (deg n (k+1))) (q G c (deg n (k+1)))
    (homologyMap (D G c).f (deg n (k+1))) (connect G b) (composite G c _)
    (inject G c _) (surject G c)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((shortD G c).homology_exact₂ _)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((modelShort G b).homology_exact₃ _ _ (adjacent n k))

end AxisLES

namespace Half
open scoped unitInterval
open P202Specs.PrismHomotopy
abbrev T := Set.Ioi (0 : ℝ)
def lifted (P : Pair.{0}) : Pair.{0} :=
  ⟨TopCat.of (T × P.space), Prod.snd ⁻¹' P.subspace⟩

def project (P : Pair.{0}) : lifted P ⟶ P :=
  ⟨TopCat.ofHom ⟨Prod.snd,continuous_snd⟩,fun _ h => h⟩

def unit (P : Pair.{0}) : P ⟶ lifted P :=
  ⟨TopCat.ofHom ⟨fun x => (⟨1,(show (0 : ℝ) < 1 from zero_lt_one)⟩,x),(continuous_const (y := (⟨1,(show (0 : ℝ) < 1 from zero_lt_one)⟩ : T))).prodMk (continuous_id (X := P.space))⟩,fun _ h => h⟩

def shrink (t : I) (s : T) : T :=
  ⟨(1-t.val)*s.val+t.val,by
    change (0 : ℝ) < (1-t.val)*s.val+t.val
    rcases t.property.1.eq_or_lt with h|h
    · rw [← h]; simpa using (show (0 : ℝ) < s.val from s.property)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2)
        (le_of_lt s.property)) h⟩

def slide (P : Pair.{0}) : PairHomotopy (𝟙 (lifted P)) (project P ≫ unit P) :=
  ⟨⟨⟨fun p => (shrink p.1 p.2.1,p.2.2),
    ((((continuous_const.sub continuous_fst.subtype_val).mul continuous_snd.fst.subtype_val).add
      continuous_fst.subtype_val).subtype_mk _).prodMk continuous_snd.snd⟩,
    fun x => Prod.ext (Subtype.ext (by simp [shrink]; rfl)) rfl,
    fun x => Prod.ext (Subtype.ext (by simp [shrink]; rfl)) rfl⟩,fun _ x => x.property⟩

lemma projIso (P : Pair.{0}) : isoOnGroups (R.map (project P)) G := by
  obtain ⟨_,_,h,_⟩ := JointTopology.Singular.relative ℤ ℤ (slide P)
  change Homotopy (R.map (project P ≫ unit P)) (R.map (𝟙 _)) at h
  rw [R.map_comp,R.map_id] at h
  have e : unit P ≫ project P = 𝟙 _ := PairMap.ext _ _ rfl
  exact Ordinary.isoOfEquiv ⟨R.map (project P),R.map (unit P),h,by
    rw [← R.map_comp,e,R.map_id]⟩ G

def liftInc (b : Shape n k) : lifted (modelStarPair b) ⟶ lifted (modelPair b) :=
  ⟨TopCat.ofHom ⟨fun p => (p.1,p.2.val),continuous_fst.prodMk continuous_snd.subtype_val⟩,
    fun _ h => h⟩

lemma liftOpen (b : Shape n k) : OpenPair (liftInc b) :=
  ⟨IsOpenEmbedding.id.prodMap
    (isOpen_ne_fun (continuous_fst : Continuous (Prod.fst : M b → b.Normal))
      continuous_const).isOpenEmbedding_subtypeVal,fun _ => Iff.rfl⟩

def projection (b : Shape n k) := induce (liftInc b) (modelInclusion b)
  (project (modelStarPair b)) (project (modelPair b)) (PairMap.ext _ _ rfl)

lemma projectionIso (b : Shape n k) : isoOnGroups (projection b) G :=
  compare (liftOpen b).split
    (splitPair (modelInclusion b) Subtype.val_injective (fun _ => Iff.rfl)) (by rw [← R.map_comp,← R.map_comp]; exact R.congr_map (PairMap.ext _ _ rfl))
    (projIso G _) (projIso G _)

def ambient : M b ≃ₜ ℝ × M c.refined where
  toFun v := ((c.normalEquiv v.1).1,(c.normalEquiv v.1).2,v.2 ∘ c.shuffle)
  invFun w := (c.normalEquiv.symm (w.1,w.2.1),w.2.2 ∘ c.shuffle.symm)
  left_inv v := by simp [Function.comp_def]
  right_inv w := by simp [Function.comp_def]
  continuous_toFun := by
    have h := c.normalEquiv.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_fst (Y := Fin n → Spaces.sphere 1))
    exact h.fst.prodMk (h.snd.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_snd))
  continuous_invFun := c.normalEquiv.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_fst.prodMk continuous_snd.fst) |>.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_snd.snd)

def enter : sub (modelStarPair b) (sector c) ⟶ lifted (modelPair c.refined) :=
  ⟨TopCat.ofHom ⟨fun v => (⟨(c.normalEquiv v.val.val.1).1,positive c v⟩,
    (flat c.refined).map ((sortedMap c).map v)),
    (((ambient c).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).fst.subtype_mk _).prodMk
      ((flat c.refined).map.hom.continuous.comp (sortedMap c).map.hom.continuous)⟩,
    fun v h => (flat c.refined).mapsTo ((sortedMap c).mapsTo h)⟩

lemma enter_open : OpenPair (enter c) := by
  constructor
  · let g : T × M c.refined → ℝ × M c.refined := Prod.map Subtype.val id
    have hg : IsOpenEmbedding g := isOpen_Ioi.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    apply IsOpenEmbedding.of_comp _ hg
    have e : g ∘ (enter c).map = ambient c ∘ Subtype.val ∘ Subtype.val := by
      funext v
      exact Prod.ext rfl (coordinates c v)
    rw [e]
    exact (ambient c).isOpenEmbedding.comp
      ((isOpen_ne_fun continuous_fst continuous_const).isOpenEmbedding_subtypeVal.comp
        (sector_open c).isOpenEmbedding_subtypeVal)
  · intro v
    refine ⟨?_,fun h => (enter c).mapsTo h⟩
    rintro ⟨i,hi⟩
    exact ⟨c.shuffle i,hi⟩

def enterOff : sub (sub (modelStarPair b) (sector c)) (Subtype.val ⁻¹' deeper b) ⟶
    lifted (modelStarPair c.refined) :=
  ⟨TopCat.ofHom ⟨fun v => (((enter c).map v.val).1,
      (flat' c.refined).map ((sortedAway c).map v)),
    ((enter c).map.hom.continuous.comp continuous_subtype_val).fst.prodMk
      ((flat' c.refined).map.hom.continuous.comp (sortedAway c).map.hom.continuous)⟩,
    fun v h => (flat' c.refined).mapsTo ((sortedAway c).mapsTo h)⟩

def enterMap := induce (localOff c) (liftInc c.refined) (enterOff c) (enter c)
  (PairMap.ext _ _ rfl)


lemma covers (w : (lifted (modelPair c.refined)).space) :
    w ∈ Set.range (liftInc c.refined).map ∨ w ∈ Set.range (enter c).map := by
  rcases w with ⟨t,v,l⟩
  by_cases h : v = 0
  · subst v
    right
    have ne : c.ray t.val ≠ 0 := by
      intro e
      have he := c.transition_ray t.val
      rw [e,map_zero] at he
      exact (show 0 < t.val from t.property).ne (congrArg Prod.fst he)
    let w : MStar b := ⟨(c.ray t.val,l ∘ c.shuffle.symm),ne⟩
    let u : sector c := ⟨w,sector_ray c t.property rfl⟩
    have e : c.normalEquiv u.val.val.1 = (t.val,0) := c.transition_ray t.val
    refine ⟨u,Prod.ext (Subtype.ext (congrArg Prod.fst e)) ?_⟩
    exact (coordinates c u).trans (Prod.ext (congrArg Prod.snd e)
      (show (l ∘ c.shuffle.symm) ∘ c.shuffle = l by funext i; simp [Function.comp_def]))
  · exact Or.inl ⟨(t,⟨(v,l),h⟩),rfl⟩

lemma enterBij (d : ℤ) : Function.Bijective (res G d (enterMap c)) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  obtain ⟨x,hx,ux⟩ := assemble (fun _ : Unit => localOff c)
    (fun _ => subOpen ((deeper_open b).preimage continuous_subtype_val))
    (fun _ => enterOff c) G d (fun _ => y)
    Finset.univ (liftInc c.refined) (liftOpen _)
    (fun _ _ => enter c) (fun _ _ => enter_open c)
    (fun _ _ => PairMap.ext _ _ rfl)
    (by
      rintro _ _ v ⟨w,e⟩
      have h : ((enter c).map v).2.1 ≠ 0 := by rw [← e]; exact w.2.property
      exact ⟨⟨v,(off_sorted c v).mpr h⟩,rfl⟩)
    (fun i _ j _ _ _ _ ne => (ne (Subsingleton.elim i j)).elim)
    (fun v => (covers c v).imp_right fun h => ⟨(),Finset.mem_univ _,h⟩)
  exact ⟨x,hx () (Finset.mem_univ _),fun z hz => ux z (fun _ _ => hz)⟩

lemma linearBij (d : ℤ) : Function.Bijective (res G d (linearMap c)) := by
  have eq : enterMap c ≫ projection c.refined = linearMap c := by
    apply (cancel_epi (cokernel.π (R.map (localOff c)))).mp
    unfold linearMap enterMap projection toPatch flattenMap
    rw [induce_π_assoc,induce_π,induce_π_assoc,induce_π,← Category.assoc,← R.map_comp,
      ← Category.assoc,← R.map_comp]
    rfl
  rw [← eq]
  have e : res G d (enterMap c ≫ projection c.refined) =
      res G d (projection c.refined) ≫ res G d (enterMap c) := by
    rw [res,op_comp,(H G d).map_comp]
  rw [e]
  exact (enterBij G c d).comp (bij (projectionIso G c.refined) d)

end Half

/-- Every individual summand of the geometric connecting map is invertible. -/
theorem ray_bij :
    Function.Bijective (fun x : modelH c.refined G (deg n (k+1)) =>
      total G b (rayClass G c x)) := by
  have h : Function.Bijective (supported G c) :=
    (Equiv.ofBijective _ (axis_bij G c (deg n (k+1)))).symm.bijective.comp
      (Half.linearBij G c (deg n (k+1)))
  simp only [total_supported]
  exact (AxisLES.connecting_bij G c).comp h


def rayEquiv : modelH c.refined G (deg n (k+1)) ≃+ modelH b G (deg n k) :=
  let d := deg n (k+1)
  let r := AddEquiv.ofBijective (res G d (linearMap c)).hom.toAddMonoidHom (Half.linearBij G c d)
  let a := AddEquiv.ofBijective (res G d (axisMap c)).hom.toAddMonoidHom (axis_bij G c d)
  let s := AddEquiv.ofBijective
    (res G d (cokernel.π (R.map (avoid c))) ≫ connect G b).hom.toAddMonoidHom
    (AxisLES.connecting_bij G c)
  r.trans (a.symm.trans s)

lemma rayEquiv_apply (x : modelH c.refined G (deg n (k+1))) :
    rayEquiv G c x = total G b (rayClass G c x) := by
  rw [total_supported]
  have eq : (AddEquiv.ofBijective
      (res G (deg n (k+1)) (axisMap c)).hom.toAddMonoidHom (axis_bij G c _)).symm
      (res G (deg n (k+1)) (linearMap c) x) = supported G c x := by
    apply (axis_bij G c _).1
    rw [supported_res]
    exact AddEquiv.apply_symm_apply (AddEquiv.ofBijective
      (res G (deg n (k+1)) (axisMap c)).hom.toAddMonoidHom (axis_bij G c _)) _
  rw [← eq]
  rfl

lemma ray_unit (E : Frames ℤ n) :
    IsUnit (E k b (total ℤ b (rayClass ℤ c ((E (k+1) c.refined).symm 1)))) := by
  rw [← rayEquiv_apply]
  let e := (E (k+1) c.refined).symm.trans ((rayEquiv ℤ c).trans (E k b))
  have ht (i : ℤ) : e i = i * e 1 := by
    simpa only [zsmul_eq_mul,mul_one,Int.cast_id] using map_zsmul e i (1 : ℤ)
  exact ⟨Units.mkOfMulEqOne (e 1) (e.symm 1) (by rw [mul_comm,← ht,AddEquiv.apply_symm_apply]),rfl⟩


def normalized (E : Frames ℤ n) : ℤ :=
  E k b (rayEquiv ℤ c ((E (k+1) c.refined).symm 1)) * (-1 : ℤ)^c.j.val

lemma normalized_unit (E : Frames ℤ n) : IsUnit (normalized c E) := by
  unfold normalized
  rw [rayEquiv_apply]
  exact (ray_unit c E).mul ((isUnit_one.neg).pow _)

/-- Only relative signs within the same layer need to be compared. -/
def Coherent (E : Frames ℤ n) : Prop :=
  ∀ k (a b : Shape n k) (s : a.Cut) (t : b.Cut), normalized s E = normalized t E

lemma integral_of_coherent (E : Frames ℤ n) (h : Coherent E) : Coeff.IntegralSigns n := by
  classical
  have all (k : ℕ) : ∃ u : ℤˣ, ∀ (b : Shape n k) (c : b.Cut), normalized c E = ↑u := by
    by_cases ex : ∃ a : Shape n k, Nonempty a.Cut
    · obtain ⟨a,⟨s⟩⟩ := ex
      exact ⟨(normalized_unit s E).unit,fun b c => h k b a c s⟩
    · exact ⟨1,fun b c => (ex ⟨b,⟨c⟩⟩).elim⟩
  choose u hu using all
  refine ⟨E,u,?_⟩
  intro k b c
  rw [← hu k b c,normalized,rayEquiv_apply,mul_assoc,← mul_pow]
  simp

lemma integral_one : Coeff.IntegralSigns 1 := by
  obtain ⟨E⟩ := frames_exist ℤ (show 0 < 1 by decide)
  apply integral_of_coherent E
  intro k a b s t
  have := shape_bounds a (by decide)
  have := shape_bounds s.refined (by decide)
  omega

theorem of_coherent (h : ∀ n, 2 ≤ n → ∃ E : Frames ℤ n, Coherent E) :
    BoundarySpec.result := by
  apply Coeff.of_integral
  intro n hn
  by_cases e : n = 1
  · subst n; exact integral_one
  obtain ⟨E,he⟩ := h n (by omega)
  exact integral_of_coherent E he

end Boundary
end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative.Boundary
set_option linter.all false
open OrdinarySpec HomologicalComplex Opposite Excision
open P202Specs.RelativeSingularChains

namespace LocalDegree
open P202Specs.MayerVietoris P202.MayerVietoris
open P202Specs.SingularChains

abbrev A := theoryFunctor.{0,0} ℤ .ordinary

lemma acyclic (X : TopCat.{0}) [Nonempty X] [ContractibleSpace X]
    (n : ℤ) (hn : n ≠ 0) : IsZero ((sing.obj X).homology n) := by
  obtain ⟨x,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let p : X ⟶ P202Specs.SingularDegreeZero.point :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let q : P202Specs.SingularDegreeZero.point ⟶ X :=
    TopCat.ofHom (ContinuousMap.const _ x)
  have hpq : TopCat.Homotopy (p ≫ q) (𝟙 X) :=
    H.symm
  have hqp : TopCat.Homotopy (q ≫ p) (𝟙 _) := ContinuousMap.Homotopy.refl _
  haveI := (P202.PrismHomotopy.homologyIso ℤ ℤ p q hpq hqp n).1
  exact (asIso ((P202Specs.SingularChains.homologyFunctor ℤ ℤ n).map p)).isZero_iff.mpr
    (P202.SingularDegreeZero.pointOrdinaryOther ℤ ℤ n hn)

/-- A map exchanging the two open sets introduces a minus on the intersection
in the Mayer–Vietoris presentation. -/
lemma exchange (C : CoverPair.{0,0}) (f : C.pair ⟶ C.pair)
    (l : Set.MapsTo f.map C.left C.right) (r : Set.MapsTo f.map C.right C.left)
    (n : ℤ) (hl : IsZero ((A.obj C.leftPair).homology n))
    (hr : IsZero ((A.obj C.rightPair).homology n))
    (hi : TopCat.Homotopy (pieceMap f (B := C.left ∩ C.right) (D := C.left ∩ C.right)
      (fun _ h => ⟨r h.2,l h.1⟩)).map (𝟙 _)) :
    homologyMap (A.map f) n = -𝟙 _ := by
  let a := pieceMap f l
  let b := pieceMap f r
  let i : C.intersectionPair ⟶ C.intersectionPair :=
    pieceMap f (fun _ h => ⟨r h.2,l h.1⟩)
  let m : middle A C ⟶ middle A C :=
    biprod.desc (A.map a ≫ biprod.inr) (A.map b ≫ biprod.inl)
  have h : chainFirst A C ≫ m = (-A.map i) ≫ chainFirst A C := by
    have e : C.toLeft ≫ a = i ≫ C.toRight := PairMap.ext _ _ rfl
    have e' : C.toRight ≫ b = i ≫ C.toLeft := PairMap.ext _ _ rfl
    apply biprod.hom_ext <;>
      simp [chainFirst,m,biprod.lift_desc,-CategoryTheory.Functor.map_comp,← A.map_comp,e,e']
  have g : chainSum A C ≫ A.map f = m ≫ chainSum A C := by
    have e : C.leftInclusion ≫ f = a ≫ C.rightInclusion := PairMap.ext _ _ rfl
    have e' : C.rightInclusion ≫ f = b ≫ C.leftInclusion := PairMap.ext _ _ rfl
    apply biprod.hom_ext' <;> simp [chainSum,m,-CategoryTheory.Functor.map_comp,← A.map_comp,e,e']
  let S := presentation A C
  let φ : S ⟶ S := ShortComplex.homMk (-A.map i) m
    (cokernel.map _ _ _ _ h) h.symm (cokernel.π_desc _ _ _).symm
  have eq : comparison A C ≫ A.map f = φ.τ₃ ≫ comparison A C := by
    apply (cancel_epi (cokernel.π (chainFirst A C))).mp
    change _ = cokernel.π _ ≫ cokernel.map _ _ _ _ h ≫ comparison A C
    rw [cokernel.π_desc_assoc]
    simp only [comparison,cokernel.π_desc_assoc,cokernel.π_desc,g]
    rw [Category.assoc,cokernel.π_desc]
  haveI : Mono (chainFirst A C) := absolute_chainFirst_mono ℤ _ (Or.inl rfl) C
  have hs := presentation_shortExact A C
  have z : IsZero (S.X₂.homology n) := by
    apply (middleHomologyIso A C n).isZero_iff.mpr
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biprod.hom_ext
    · exact hl.eq_of_tgt _ _
    · exact hr.eq_of_tgt _ _
  have rel : (ComplexShape.down ℤ).Rel n (n-1) := by simp [ComplexShape.down_Rel]
  haveI := hs.mono_δ n _ rel z
  have ii : homologyMap (A.map i) (n-1) = 𝟙 _ := by
    have e := (P202.PrismHomotopy.ordinaryPrism ℤ ℤ hi).homologyMap_eq (n-1)
    change homologyMap (sing.map (𝟙 _)) _ = homologyMap (A.map i) _ at e
    rw [← e,sing.map_id,homologyMap_id]
    rfl
  have neg : homologyMap φ.τ₃ n = -𝟙 _ := by
    apply (cancel_mono (hs.δ _ _ rel)).mp
    rw [← HomologySequence.δ_naturality φ hs hs _ _ rel]
    change _ ≫ homologyMap (-A.map i) _ = _
    rw [homologyMap_neg,ii,Preadditive.comp_neg,Preadditive.neg_comp,Category.comp_id,
      Category.id_comp]
  haveI := (ordinary_comparison_properties ℤ C).2 n
  apply (cancel_epi (homologyMap (comparison A C) n)).mp
  rw [← homologyMap_comp,eq,homologyMap_comp,neg,Preadditive.comp_neg,Preadditive.neg_comp,
    Category.id_comp,Category.comp_id]

open scoped unitInterval
variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
def punct (W : Type) [TopologicalSpace W] [Zero W] : Pair.{0} :=
  ⟨TopCat.of W,{x | x ≠ 0}⟩

def mirror : (ℝ × V) ≃ₗ[ℝ] (ℝ × V) :=
  (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ V)

variable {V}
def side (a : ℝ) : Set (punct (ℝ × V)).sub :=
  {x | x.val.2 ≠ 0 ∨ 0 < a * x.val.1}

lemma side_open (a : ℝ) : IsOpen (side (V := V) a) :=
  (isOpen_ne_fun continuous_subtype_val.snd continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst))

lemma side_ne {a : ℝ} (x : ℝ × V) (h : x.2 ≠ 0 ∨ 0 < a * x.1) : x ≠ 0 := by
  rintro rfl
  simp at h

lemma side_contract (a : ℝ) (ha : a ≠ 0) : ContractibleSpace (side (V := V) a) := by
  let w : ℝ × V := (a,0)
  have hw : 0 < a * w.1 := mul_self_pos.mpr ha
  let f (t : I) (x : side (V := V) a) := (1 - t.val) • (show ℝ × V from x.val.val) + t.val • w
  have hf (t : I) (x : side (V := V) a) : (f t x).2 ≠ 0 ∨ 0 < a * (f t x).1 := by
    by_cases ht : t.val = 1
    · simp only [f,ht,sub_self,zero_smul,one_smul,zero_add]; exact Or.inr hw
    have lt := sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
    rcases x.property with h|h
    · left
      change (1 - t.val) • x.val.val.2 + t.val • (0 : V) ≠ 0
      rw [smul_zero,add_zero]
      exact smul_ne_zero lt.ne' h
    · right
      change 0 < a * ((1-t.val)*x.val.val.1 + t.val*w.1)
      nlinarith only [mul_pos lt h,mul_nonneg t.property.1 hw.le]
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨⟨w,side_ne w (Or.inr hw)⟩,Or.inr hw⟩,⟨{
    toFun := fun p => ⟨⟨f p.1 p.2,side_ne _ (hf _ _)⟩,hf _ _⟩
    continuous_toFun := ?_
    map_zero_left := fun x => Subtype.ext (Subtype.ext (by simp [f]))
    map_one_left := fun x => Subtype.ext (Subtype.ext (by simp [f])) }⟩⟩
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hc : Continuous (fun p : I × side (V := V) a => (show ℝ × V from p.2.val.val)) :=
    continuous_snd.subtype_val.subtype_val
  exact (((continuous_const (y := (1:ℝ))).sub continuous_fst.subtype_val).smul hc).add
    (continuous_fst.subtype_val.smul (continuous_const (y := w)))

variable (V)
def cover : CoverPair.{0,0} :=
  CoverPair.ofSets ⟨(punct (ℝ × V)).sub,∅⟩ (side 1) (side (-1))
    (side_open _) (side_open _) (by
      apply Set.eq_univ_of_forall
      intro x
      by_cases h : x.val.2 = 0
      · have ne : x.val.1 ≠ 0 := fun he => x.property (Prod.ext he h)
        rcases lt_or_gt_of_ne ne with hl|hl
        · exact Or.inr (Or.inr (by simpa using hl))
        · exact Or.inl (Or.inr (by simpa using hl))
      · exact Or.inl (Or.inl h))

variable {V}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

def linear (e : V ≃ₗ[ℝ] W) : punct V ⟶ punct W :=
  ⟨TopCat.ofHom ⟨e,e.toLinearMap.continuous_of_finiteDimensional⟩,
    fun x h => fun g => h (e.injective (g.trans (map_zero e).symm))⟩

def onStar (e : V ≃ₗ[ℝ] V) : (⟨(punct V).sub,∅⟩ : Pair) ⟶ ⟨(punct V).sub,∅⟩ :=
  ⟨(linear e).restrict,fun _ h => h.elim⟩

variable (V)
lemma left_right : Set.MapsTo (onStar (mirror V)).map (cover V).left (cover V).right := by
  intro x h
  change x.val.2 ≠ 0 ∨ 0 < (-1:ℝ) * -x.val.1
  change x.val.2 ≠ 0 ∨ 0 < (1:ℝ) * x.val.1 at h
  simpa using h

lemma right_left : Set.MapsTo (onStar (mirror V)).map (cover V).right (cover V).left := by
  intro x h
  change x.val.2 ≠ 0 ∨ 0 < (1:ℝ) * -x.val.1
  change x.val.2 ≠ 0 ∨ 0 < (-1:ℝ) * x.val.1 at h
  simpa using h

lemma inter_nonzero (x : (cover V).intersectionPair.space) : x.val.val.2 ≠ 0 := by
  have h : (x.val.val.2 ≠ 0 ∨ 0 < (1:ℝ) * x.val.val.1) ∧
    (x.val.val.2 ≠ 0 ∨ 0 < (-1:ℝ) * x.val.val.1) := x.property
  intro e
  linarith [h.1.resolve_left (not_not.mpr e),h.2.resolve_left (not_not.mpr e)]

def interH : TopCat.Homotopy
    (pieceMap (onStar (mirror V)) (B := (cover V).left ∩ (cover V).right)
      (D := (cover V).left ∩ (cover V).right)
      (fun _ h => ⟨right_left V h.2,left_right V h.1⟩)).map (𝟙 _) where
  toFun p := ⟨⟨((2*p.1.val-1)*p.2.val.val.1,p.2.val.val.2),
    fun h => inter_nonzero V p.2 (congrArg Prod.snd h)⟩,
    Or.inl (inter_nonzero V p.2),Or.inl (inter_nonzero V p.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((((continuous_const.mul continuous_fst.subtype_val).sub continuous_const).mul
      continuous_snd.subtype_val.subtype_val.fst).prodMk continuous_snd.subtype_val.subtype_val.snd)
  map_zero_left x := Subtype.ext (Subtype.ext (Prod.ext (by
    change (2*(0:ℝ)-1)*x.val.val.1 = -x.val.val.1
    ring) rfl))
  map_one_left x := Subtype.ext (Subtype.ext (Prod.ext (by
    change (2*(1:ℝ)-1)*x.val.val.1 = x.val.val.1
    ring) rfl))

lemma mirror_neg (n : ℤ) (hn : 2 ≤ n) :
    homologyMap (R.map (linear (mirror V))) n = -𝟙 _ := by
  have z (a : ℝ) (ha : a ≠ 0) :
      IsZero ((sing.obj (TopCat.of (side (V := V) a))).homology (n-1)) := by
    letI := side_contract (V := V) a ha
    exact acyclic _ _ (by omega)
  have neg := exchange (cover V) (onStar (mirror V)) (left_right V) (right_left V)
    (n-1) (z 1 one_ne_zero) (z (-1) (by norm_num)) (interH V)
  let P := punct (ℝ × V)
  let S := P202Specs.RelativeSingularChains.sequence sing P
  have hs : S.ShortExact := shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.sequence_shortExact sing P)
  have rel : (ComplexShape.down ℤ).Rel n (n-1) := by simp [ComplexShape.down_Rel]
  haveI := hs.mono_δ _ _ rel (acyclic (TopCat.of (ℝ × V)) n (by omega))
  apply (cancel_mono (hs.δ _ _ rel)).mp
  let φ : S ⟶ S := sequenceMap sing (linear (mirror V))
  change homologyMap φ.τ₃ n ≫ _ = _
  rw [← HomologySequence.δ_naturality φ hs hs _ _ rel]
  change _ ≫ homologyMap (A.map (onStar (mirror V))) (n-1) = _
  erw [neg,Preadditive.comp_neg,Preadditive.neg_comp,Category.comp_id]


variable {V}
abbrev obj (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℤ) :=
  (R.obj (punct V)).homology n

def action (n : ℤ) (e : V ≃ₗ[ℝ] W) : obj V n ⟶ obj W n :=
  homologyMap (R.map (linear e)) n

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

lemma action_trans (n : ℤ) (e : V ≃ₗ[ℝ] W) (f : W ≃ₗ[ℝ] U) :
    action n (e.trans f) = action n e ≫ action n f := by
  have h : linear (e.trans f) = linear e ≫ linear f := PairMap.ext _ _ rfl
  unfold action
  rw [h,R.map_comp,homologyMap_comp]

lemma action_id (n : ℤ) : action n (LinearEquiv.refl ℝ V) = 𝟙 _ := by
  have h : linear (LinearEquiv.refl ℝ V) = 𝟙 _ := PairMap.ext _ _ rfl
  unfold action
  rw [h,R.map_id,homologyMap_id]

lemma conjugate (n : ℤ) (e : V ≃ₗ[ℝ] W) (f : W ≃ₗ[ℝ] W)
    (h : action n f = 𝟙 _) : action n (e.trans (f.trans e.symm)) = 𝟙 _ := by
  rw [action_trans,action_trans,h,Category.id_comp,← action_trans,
    LinearEquiv.self_trans_symm,action_id]

open Matrix Matrix.SpecialLinearGroup
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma diag_decomp {i j : ι} (h : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    diag2n h a ha = SpecialLinearGroup.transvection h a *
      SpecialLinearGroup.transvection h.symm (- a⁻¹) *
      SpecialLinearGroup.transvection h a *
      SpecialLinearGroup.transvection h (-1) *
      SpecialLinearGroup.transvection h.symm 1 *
      SpecialLinearGroup.transvection h (-1) := by
  apply SpecialLinearGroup.toLin'_injective
  ext x s
  simp only [map_mul,LinearEquiv.mul_apply,SpecialLinearGroup.toLin'_apply,
    SpecialLinearGroup.transvection_coe,diag2n_coe,Matrix.toLin'_apply,Matrix.add_mulVec,
    Matrix.one_mulVec,Matrix.single_mulVec_eq,Pi.add_apply,Pi.single_apply,Matrix.mulVec_diagonal]
  by_cases hs : s = i
  · subst s; simp [h,h.symm]; field_simp; ring
  by_cases ht : s = j
  · subst s; simp [h,h.symm]; field_simp; ring
  simp [hs,ht]

lemma transvection_action (n : ℤ) {i j : ι} (h : i ≠ j) (a : ℝ) :
    action n (SpecialLinearGroup.toLin' (SpecialLinearGroup.transvection h a)) = 𝟙 _ := by
  let T (t : I) := SpecialLinearGroup.toLin' (SpecialLinearGroup.transvection h (t.val * a))
  have hc : Continuous (fun p : I × (ι → ℝ) => T p.1 p.2) := by
    simp only [T,SpecialLinearGroup.toLin'_apply,SpecialLinearGroup.transvection_coe,
      Matrix.toLin'_apply,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec_eq]
    fun_prop
  let H : P202Specs.PrismHomotopy.PairHomotopy (𝟙 (punct (ι → ℝ)))
      (linear (SpecialLinearGroup.toLin' (SpecialLinearGroup.transvection h a))) :=
    ⟨⟨⟨fun p => T p.1 p.2,hc⟩,
      fun x => by simp [T,SpecialLinearGroup.transvection_coeff_zero]; rfl,
      fun x => by simp [T]; rfl⟩,
      fun t x => (linear (T t)).mapsTo x.property⟩
  obtain ⟨_,_,k,_⟩ := JointTopology.Singular.relative ℤ ℤ H
  have eq := k.homologyMap_eq n
  change action n _ = homologyMap (R.map (𝟙 _)) _ at eq
  rw [eq,R.map_id,homologyMap_id]

lemma sl_ind [Nontrivial ι] (P : SpecialLinearGroup ι ℝ → Prop)
    (ht : ∀ (i j : ι) (h : i ≠ j) a, P (SpecialLinearGroup.transvection h a))
    (hm : ∀ a b, P a → P b → P (a*b)) (f : SpecialLinearGroup ι ℝ) : P f := by
  refine diagonal_transvection_induction' P f ?_ ht hm
  intro i j h a ha
  rw [diag_decomp h a ha]
  exact hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (ht _ _ h a)
    (ht _ _ h.symm (-a⁻¹))) (ht _ _ h a)) (ht _ _ h (-1))) (ht _ _ h.symm 1)) (ht _ _ h (-1))

lemma action_mul (n : ℤ) (x y : V ≃ₗ[ℝ] V) :
    action n (x*y) = action n y ≫ action n x := action_trans n y x

lemma sl_ind_map [Nontrivial ι] {L : Type} [Monoid L] (g : SpecialLinearGroup ι ℝ →* L) (P : L → Prop)
    (mul : ∀ a b, P a → P b → P (a*b))
    (ht : ∀ i j (h : i ≠ j) t, P (g (SpecialLinearGroup.transvection h t)))
    (f : SpecialLinearGroup ι ℝ) : P (g f) := by
  apply sl_ind (fun x => P (g x)) ht _ f
  intro a b ha hb
  rw [map_mul]; exact mul _ _ ha hb

lemma action_closed (n : ℤ) (x y : V ≃ₗ[ℝ] V) (hx : action n x = 𝟙 _) (hy : action n y = 𝟙 _) :
    action n (x*y) = 𝟙 _ := by rw [action_mul,hx,hy,Category.id_comp]

lemma sl_action [Nontrivial ι] (n : ℤ) (f : SpecialLinearGroup ι ℝ) :
    action n (SpecialLinearGroup.toLin' f) = 𝟙 _ := by
  exact sl_ind_map (SpecialLinearGroup.toLin' (n := ι) (R := ℝ))
    (fun x => action n x = 𝟙 _) (action_closed n) (fun _ _ h a => transvection_action n h a) f

lemma action_det_one (n : ℤ) (e : V ≃ₗ[ℝ] V) (hm : 2 ≤ Module.finrank ℝ V)
    (he : LinearMap.det e.toLinearMap = 1) : action n e = 𝟙 _ := by
  let m := Module.finrank ℝ V
  letI : Nontrivial (Fin m) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  let b := (Module.finBasis ℝ V).equivFun
  let g := (b.symm.trans e).trans b
  have hdet : LinearMap.det g.toLinearMap = 1 :=
    (LinearMap.det_conj e.toLinearMap b).trans he
  let f : SpecialLinearGroup (Fin m) ℝ :=
    ⟨LinearMap.toMatrix' g.toLinearMap,by rw [LinearMap.det_toMatrix',hdet]⟩
  have h : SpecialLinearGroup.toLin' f = g := by
    apply LinearEquiv.toLinearMap_injective
    change Matrix.toLin' (LinearMap.toMatrix' g.toLinearMap) = _
    exact LinearMap.toMatrix'.symm_apply_apply _
  have eq := sl_action n f
  rw [h] at eq
  have hc := conjugate n b g eq
  have re : b.trans (g.trans b.symm) = e := by ext x; simp [g]
  rw [re] at hc
  exact hc

lemma mirror_det : LinearMap.det (mirror V).toLinearMap = -1 := by
  change LinearMap.det (LinearMap.prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    (LinearMap.id : V →ₗ[ℝ] V)) = _
  rw [LinearMap.det_prodMap,← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ),
    LinearMap.det_smul]
  simp

lemma action_det_neg (n : ℤ) (hn : 2 ≤ n) (e : V ≃ₗ[ℝ] V)
    (hm : 2 ≤ Module.finrank ℝ V) (he : LinearMap.det e.toLinearMap = -1) :
    action n e = -𝟙 _ := by
  let W := Fin (Module.finrank ℝ V - 1) → ℝ
  let b : V ≃ₗ[ℝ] ℝ × W := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,Module.finrank_self]
    simp only [W,Module.finrank_pi,Fintype.card_fin]
    omega)
  let f := (b.trans (mirror W)).trans b.symm
  have hf : LinearMap.det f.toLinearMap = -1 :=
    (LinearMap.det_conj (mirror W).toLinearMap b.symm).trans mirror_det
  have h : action n f = -𝟙 _ := by
    have h0 : action n (mirror W) = -𝟙 _ := mirror_neg W n hn
    unfold f
    rw [action_trans,action_trans,h0,Preadditive.comp_neg,Category.comp_id,
      Preadditive.neg_comp,← action_trans,LinearEquiv.self_trans_symm,action_id]
  have hd : LinearMap.det (e.trans f).toLinearMap = 1 := by
    rw [← LinearEquiv.comp_coe,LinearMap.det_comp,hf,he]; norm_num
  have ht := action_det_one n _ hm hd
  rw [action_trans,h,Preadditive.comp_neg,Category.comp_id] at ht
  exact neg_eq_iff_eq_neg.mp ht
end LocalDegree

variable {n k : ℕ} {b d : Shape n k}

abbrev Coord (b d : Shape n k) := (b.Normal ≃ₗ[ℝ] d.Normal) × Equiv.Perm (Fin n)

namespace Coord

def full (e : Coord b d) : modelPair b ⟶ modelPair d :=
  ⟨TopCat.ofHom ⟨fun x => (e.1 x.1,x.2 ∘ e.2),
    (e.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_fst).prodMk
      (continuous_pi fun i => (continuous_apply _).comp continuous_snd)⟩,
    by
      rintro x ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := e.2.surjective i
      exact ⟨j,hi⟩⟩

def star (e : Coord b d) : modelStarPair b ⟶ modelStarPair d :=
  ⟨TopCat.ofHom ⟨fun x => ⟨(full e).map x.val,
    fun h => x.property (e.1.injective (h.trans (map_zero e.1).symm))⟩,
    ((full e).map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun x hx => (full e).mapsTo (show x.val ∈ _ from hx)⟩

def chains (e : Coord b d) := induce (modelInclusion b) (modelInclusion d)
  (star e) (full e) (PairMap.ext _ _ rfl)

def trans {a : Shape n k} (e : Coord b d) (f : Coord d a) : Coord b a :=
  (e.1.trans f.1, f.2.trans e.2)

def inverse (e : Coord b d) : Coord d b := (e.1.symm,e.2.symm)

lemma comp {a : Shape n k} (e : Coord b d) (f : Coord d a) :
    chains e ≫ chains f = chains (trans e f) := factor (PairMap.ext _ _ rfl)

lemma self (e : Coord b d) : chains e ≫ chains (inverse e) = 𝟙 _ := by
  have eq : full e ≫ full (inverse e) = 𝟙 _ := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Prod.ext (e.1.symm_apply_apply _) (funext fun i =>
      congrArg x.2 (e.2.apply_symm_apply i))
  apply (cancel_epi (cokernel.π (R.map (modelInclusion b)))).mp
  unfold chains
  rw [induce_π_assoc,induce_π,← Category.assoc,← R.map_comp,eq,R.map_id,
    Category.id_comp,Category.comp_id]

abbrev Group (b : Shape n k) := modelH b ℤ (deg n k)
def pull (e : Coord b d) : Group d ≃+ Group b where
  toFun := res ℤ (deg n k) (chains e)
  invFun := res ℤ (deg n k) (chains (inverse e))
  map_add' := map_add (res ℤ (deg n k) (chains e)).hom
  left_inv x := by
    have eq : chains (inverse e) ≫ chains e = 𝟙 _ := self (inverse e)
    exact (res_comp (G := ℤ) (deg n k) (chains (inverse e)) (chains e) x).symm.trans (by
      rw [eq,res,op_id,(H ℤ _).map_id]; rfl)
  right_inv x := (res_comp (G := ℤ) (deg n k) (chains e) (chains (inverse e)) x).symm.trans (by
    rw [self,res,op_id,(H ℤ _).map_id]; rfl)

lemma pull_trans {a : Shape n k} (e : Coord b d) (f : Coord d a) (x : Group a) :
    pull (trans e f) x = pull e (pull f x) := by
  have h := res_comp (G := ℤ) (deg n k) (chains e) (chains f) x
  rw [comp] at h
  exact h

open Normal LocalDegree
abbrev Space (b : Shape n k) := b.Normal × (Fin n → ℝ)
def perm (s : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x := x ∘ s
  invFun x := x ∘ s.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def combined (e : Coord b d) : Space b ≃ₗ[ℝ] Space d := e.1.prodCongr (perm e.2)

variable (a : Normal.Stretch)

def pt (b : Shape n k) : ↥((F b)ᶜ : Set (M b)) :=
  ⟨a.center b,fun h => a.fatOut b h rfl⟩

def labelCoord : Normal.E 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [Normal.E])

def chart (b : Shape n k) : ↥((F b)ᶜ : Set (M b)) ≃ₜ Space b :=
  (localChart b).trans ((Homeomorph.addRight (-(localChart b (pt a b)))).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.piCongrRight fun _ => labelCoord.toHomeomorph)))

lemma chart_zero (b : Shape n k) : chart a b (pt a b) = 0 := by
  simp [chart]
  exact Prod.ext rfl (funext fun _ => map_zero labelCoord)

def spaceIso (b : Shape n k) : (Normal.cut b (pt a b)).excised ≅ punct (Space b) :=
  P202.ThomClass.pairIsoOfHomeomorph _ _ (chart a b) (by
    intro x
    change x.val ≠ (pt a b).val ↔ chart a b x ≠ 0
    rw [← chart_zero a b,ne_eq,ne_eq,(chart a b).injective.eq_iff,Subtype.val_inj])

def punctMap (e : Coord b b) :
    puncture b (a.center b) ⟶ puncture b (a.center b) :=
  ⟨(full e).map,by
    intro x hx h
    change (e.1 x.1,x.2 ∘ e.2) = (0,fun _ => a.mid) at h
    apply hx
    refine Prod.ext (e.1.injective ((congrArg Prod.fst h).trans (map_zero e.1).symm)) ?_
    funext i
    obtain ⟨j,rfl⟩ := e.2.surjective i
    exact congrFun (congrArg Prod.snd h) j⟩

def moveLive (e : Coord b b) (x : ↥((F b)ᶜ : Set (M b))) : ↥((F b)ᶜ : Set (M b)) :=
  ⟨(full e).map x.val, fun ⟨i,hi⟩ => x.property ⟨e.2 i,hi⟩⟩

def liveMap (e : Coord b b) :
    (Normal.cut b (pt a b)).excised ⟶ (Normal.cut b (pt a b)).excised :=
  ⟨TopCat.ofHom ⟨moveLive e,
    ((full e).map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun x h => (punctMap a e).mapsTo (show x.val ∈ _ from h)⟩

lemma chart_square (e : Coord b b) : liveMap a e ≫ (spaceIso a b).hom =
    (spaceIso a b).hom ≫ linear (combined e) := by
  apply PairMap.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change chart a b ((liveMap a e).map x) = combined e (chart a b x)
  apply Prod.ext
  · change e.1 x.val.1 + -(0 : b.Normal) = e.1 (x.val.1 + -0)
    simp
  · rfl

open P202Specs.RelativeFundamentalClass.Triple

variable [NeZero n]
def modelIso (b : Shape n k) (i : ℤ) :
    (modelChains b).homology i ≅ (R.obj (puncture b (a.center b))).homology i :=
  compareTriple b (a.outside b) (a.fatOut b) (a.starOut b) (a.jIso b) i

lemma comparison_square (e : Coord b b) (i : ℤ) :
    homologyMap (chains e) i ≫ (modelIso a b i).hom =
      (modelIso a b i).hom ≫ homologyMap (R.map (punctMap a e)) i := by
  let g := R.map (tripleProjection (a.fatOut b))
  have h : R.map (modelInclusion b) ≫ g = 0 := by
    have he : modelInclusion b = a.j b ≫ tripleInclusion (F b) (a.outside b) := PairMap.ext _ _ rfl
    rw [he,R.map_comp,Category.assoc]
    exact (congrArg (fun z => R.map (a.j b) ≫ z) (triple_zero sing (a.fatOut b))).trans
      (comp_zero)
  let q := cokernel.desc _ g h
  have sq : chains e ≫ q = q ≫ R.map (punctMap a e) := by
    apply (cancel_epi (cokernel.π (R.map (modelInclusion b)))).mp
    unfold chains q
    rw [induce_π_assoc,cokernel.π_desc,cokernel.π_desc_assoc]
    unfold g
    rw [← R.map_comp,← R.map_comp]
    exact R.congr_map (PairMap.ext _ _ rfl)
  change homologyMap (chains e) i ≫ homologyMap q i = homologyMap q i ≫ _
  rw [← homologyMap_comp,sq,homologyMap_comp]

include a in
lemma homology_action (e : Coord b b) (i : ℤ) (s : ℤ)
    (h : action i (combined e) = s • 𝟙 _) :
    homologyMap (chains e) i = s • 𝟙 _ := by
  let C := Normal.cut b (pt a b)
  have hc : homologyMap (R.map (liveMap a e)) i = s • 𝟙 _ := by
    have eq := congrArg (fun g => homologyMap (R.map g) i) (chart_square a e)
    simp only [R.map_comp,homologyMap_comp] at eq
    apply (cancel_mono (homologyMap (R.map (spaceIso a b).hom) i)).mp
    unfold action at h
    rw [eq,h,Preadditive.comp_zsmul,Preadditive.zsmul_comp,Category.comp_id,Category.id_comp]
  have he : C.inclusion ≫ punctMap a e = liveMap a e ≫ C.inclusion := PairMap.ext _ _ rfl
  have hp : homologyMap (R.map (punctMap a e)) i = s • 𝟙 _ := by
    haveI : QuasiIso (R.map C.inclusion) := JointTopology.Singular.ordinaryExcision ℤ C
    apply (cancel_epi (homologyMap (R.map C.inclusion) i)).mp
    erw [← homologyMap_comp,← R.map_comp,he,R.map_comp,homologyMap_comp,hc,
      Preadditive.comp_zsmul,Preadditive.zsmul_comp,Category.comp_id,Category.id_comp]
  apply (cancel_mono (modelIso a b i).hom).mp
  rw [comparison_square,hp,Preadditive.comp_zsmul,Preadditive.zsmul_comp,Category.comp_id,Category.id_comp]

lemma induced_functional (K : Ch.{0}) (i : ℤ)
    (x : ((contra ℤ).obj (op K)).cycles i) :
    ∃ f : K.homology i ⟶ ModuleCat.of ℤ ℤ,
    ∀ z : K.cycles i, f (K.homologyπ i z) =
      (show K.X i →ₗ[ℤ] ℤ from ((contra ℤ).obj (op K)).iCycles i x) (K.iCycles i z) := by
  let v : K.X i ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (show K.X i →ₗ[ℤ] ℤ from ((contra ℤ).obj (op K)).iCycles i x)
  let S := K.sc i
  have hv : S.f ≫ v = 0 := by
    have eq := congrArg (fun f => f x) (((contra ℤ).obj (op K)).iCycles_d i
      ((ComplexShape.down ℤ).prev i))
    exact ModuleCat.hom_ext eq
  have he : S.toCycles ≫ S.iCycles ≫ v = 0 := by
    rw [← Category.assoc,ShortComplex.toCycles_i,hv]
  refine ⟨S.descHomology _ he,fun z => ?_⟩
  exact congrArg (fun f => f z) (S.π_descHomology _ he)

lemma pull_smul (hn : 0 < n) (e : Coord b b) (s : ℤ)
    (h : homologyMap (chains e) (deg n k) = s • 𝟙 _) (x : Group b) :
    pull e x = s • x := by
  let i := deg n k
  let K := modelChains b
  obtain ⟨z,hz⟩ := modelGenerator hn b
  obtain ⟨u,hu⟩ := hz ℤ
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((modelDual b ℤ).homologyπ i)).mp inferInstance x
  let f := (contra ℤ).map (chains e).op
  apply u.injective
  have hy : pull e ((modelDual b ℤ).homologyπ i y) =
      (modelDual b ℤ).homologyπ i (cyclesMap f i y) :=
    congrArg (fun l => l y) (homologyπ_naturality f i)
  have hf : (modelDual b ℤ).iCycles i (cyclesMap f i y) =
      f.f i ((modelDual b ℤ).iCycles i y) :=
    congrArg (fun l => l y) (cyclesMap_i f i)
  have hz' : K.iCycles i (cyclesMap (chains e) i z) = (chains e).f i (K.iCycles i z) :=
    congrArg (fun l => l z) (cyclesMap_i (chains e) i)
  have hs : K.homologyπ i (cyclesMap (chains e) i z) = s • K.homologyπ i z := by
    have eq := homologyπ_naturality (chains e) i
    rw [show homologyMap (chains e) i = s • 𝟙 _ from h] at eq
    exact congrArg (fun l => l z) eq.symm
  obtain ⟨l,hl⟩ := induced_functional K i y
  erw [hy,map_zsmul,hu,hu,hf]
  have t := congrArg (fun v => l v) hs
  rw [hl,map_zsmul,hl,hz'] at t
  exact t
lemma pull_sign (hn : 2 ≤ n) (e : Coord b b) (s : ℤˣ)
    (h : LinearMap.det (combined e).toLinearMap = (s.val : ℝ)) (x : Group b) :
    pull e x = s.val • x := by
  have hm : 2 ≤ Module.finrank ℝ (Space b) := by
    rw [Module.finrank_prod]
    change 2 ≤ Module.finrank ℝ (b.Free → ℝ) + Module.finrank ℝ (Fin n → ℝ)
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin]
    omega
  have hi : 2 ≤ deg n k := by
    have hk := (shape_bounds b (by omega)).2
    unfold deg; omega
  obtain ⟨a⟩ := Normal.stretchExists
  apply pull_smul (by omega)
  apply homology_action a
  rcases Int.units_eq_one_or s with rfl|rfl
  · simpa using action_det_one (deg n k) (combined e) hm (by simpa using h)
  · simpa using action_det_neg (deg n k) hi (combined e) hm (by simpa using h)

open Half
variable (s : b.Cut) (t : d.Cut) (e : Coord s.refined t.refined)

def lift : Coord b d :=
  ⟨s.normalEquiv.trans (((LinearEquiv.refl ℝ ℝ).prodCongr e.1).trans t.normalEquiv.symm),
    t.shuffle.symm.trans (e.2.trans s.shuffle)⟩

lemma lift_eq (v : b.Normal) :
    t.normalEquiv ((lift s t e).1 v) =
      ((s.normalEquiv v).1,e.1 (s.normalEquiv v).2) :=
  t.normalEquiv.apply_symm_apply _

def changeOff : sub (modelStarPair b) (axis s)ᶜ ⟶ sub (modelStarPair d) (axis t)ᶜ :=
  ⟨TopCat.ofHom ⟨fun v => ⟨(star (lift s t e)).map v.val, by
    intro h
    change 0 < (t.normalEquiv ((lift s t e).1 v.val.val.1)).1 ∧
      (t.normalEquiv ((lift s t e).1 v.val.val.1)).2 = 0 at h
    rw [lift_eq] at h
    exact v.property ⟨h.1,e.1.injective (h.2.trans (map_zero _).symm)⟩⟩,
    by apply Continuous.subtype_mk; exact ((star (lift s t e)).map.hom.continuous.comp continuous_subtype_val)⟩,
    fun v h => (star (lift s t e)).mapsTo (show v.val ∈ _ from h)⟩

def changeAxis := induce (avoid s) (avoid t) (changeOff s t e)
  (star (lift s t e)) (PairMap.ext _ _ rfl)

def fromHalf : lifted (modelPair s.refined) ⟶ modelStarPair b :=
  ⟨TopCat.ofHom ⟨fun v => ⟨(ambient s).symm (v.1.val,v.2),by
      intro h
      have he : (v.1.val,v.2.1) = (0 : ℝ × s.refined.Normal) :=
        (s.normalEquiv.apply_symm_apply _).symm.trans
          ((congrArg s.normalEquiv h).trans (map_zero _))
      exact v.1.property.ne' (congrArg Prod.fst he)⟩,
    by apply Continuous.subtype_mk; exact ((ambient s).symm.continuous.comp (continuous_fst.subtype_val.prodMk continuous_snd))⟩,by
      rintro v ⟨i,h⟩
      refine ⟨s.shuffle i,?_⟩
      change v.2.2 (s.shuffle.symm (s.shuffle i)) = _
      rwa [Equiv.symm_apply_apply]⟩

def fromStar : lifted (modelStarPair s.refined) ⟶ sub (modelStarPair b) (axis s)ᶜ :=
  ⟨TopCat.ofHom ⟨fun v => ⟨(fromHalf s).map ((liftInc s.refined).map v),by
    intro h
    have he : (s.normalEquiv (s.normalEquiv.symm (v.1.val,v.2.val.1))).2 = 0 := h.2
    rw [LinearEquiv.apply_symm_apply] at he
    exact v.2.property he⟩,
    by apply Continuous.subtype_mk; exact ((fromHalf s).map.hom.continuous.comp (liftInc s.refined).map.hom.continuous)⟩,
    fun v h => (fromHalf s).mapsTo ((liftInc s.refined).mapsTo h)⟩

def fromMap := induce (liftInc s.refined) (avoid s) (fromStar s) (fromHalf s)
  (PairMap.ext _ _ rfl)

lemma entered : enterMap s ≫ fromMap s = axisMap s := by
  apply factor
  apply PairMap.ext
  ext v : 1
  apply Subtype.ext
  apply (ambient s).injective
  exact ((ambient s).apply_symm_apply _).trans (Prod.ext rfl (coordinates s v))

lemma projected : enterMap s ≫ Half.projection s.refined = linearMap s := by
  apply (cancel_epi (cokernel.π (R.map (localOff s)))).mp
  unfold linearMap enterMap Half.projection toPatch flattenMap
  rw [induce_π_assoc,induce_π,induce_π_assoc,induce_π,← Category.assoc,← R.map_comp,
    ← Category.assoc,← R.map_comp]
  rfl

lemma supported_half (x : Group s.refined) :
    res ℤ (deg n (k+1)) (fromMap s) (supported ℤ s x) =
      res ℤ (deg n (k+1)) (Half.projection s.refined) x := by
  apply (enterBij ℤ s _).1
  rw [← res_comp, ← res_comp, entered, projected,supported_res]

def productMap {P Q : Pair.{0}} (f : P ⟶ Q) : lifted P ⟶ lifted Q :=
  ⟨TopCat.ofHom ⟨fun v => (v.1,f.map v.2),
    continuous_fst.prodMk (f.map.hom.continuous.comp continuous_snd)⟩,fun _ h => f.mapsTo h⟩

def productChains {a z : Shape n k} (f : Coord a z) :=
  induce (liftInc a) (liftInc z) (productMap (star f)) (productMap (full f)) (PairMap.ext _ _ rfl)

lemma project_comp {a z : Shape n k} (f : Coord a z) :
    Half.projection a ≫ chains f = productChains f ≫ Half.projection z := by
  apply (cancel_epi (cokernel.π (R.map (liftInc a)))).mp
  unfold Half.projection chains productChains
  rw [induce_π_assoc,induce_π,induce_π_assoc,induce_π,← Category.assoc,← R.map_comp,
    ← Category.assoc,← R.map_comp]
  rfl

lemma half_comp :
    fromMap s ≫ changeAxis s t e = productChains e ≫ fromMap t := by
  have he : fromHalf s ≫ star (lift s t e) = productMap (full e) ≫ fromHalf t := by
    apply PairMap.ext
    ext v : 1
    apply Subtype.ext
    apply Prod.ext
    · apply t.normalEquiv.injective
      change t.normalEquiv ((lift s t e).1 (s.normalEquiv.symm (v.1.val,v.2.1))) =
        t.normalEquiv (t.normalEquiv.symm (v.1.val,e.1 v.2.1))
      rw [lift_eq,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    · funext i
      change v.2.2 (s.shuffle.symm (s.shuffle (e.2 (t.shuffle.symm i)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  apply (cancel_epi (cokernel.π (R.map (liftInc s.refined)))).mp
  unfold fromMap changeAxis productChains
  rw [induce_π_assoc,induce_π,induce_π_assoc,induce_π,← Category.assoc,← R.map_comp,
    ← Category.assoc,← R.map_comp,he]

lemma support_comp (x : Group t.refined) :
    res ℤ (deg n (k+1)) (changeAxis s t e) (supported ℤ t x) =
      supported ℤ s (pull e x) := by
  apply (axis_bij ℤ s _).1
  rw [← entered,res_comp,res_comp,← res_comp _ (fromMap s),half_comp,res_comp,supported_half,supported_half]
  congr 1
  change _ = res ℤ (deg n (k+1)) (Half.projection s.refined) (res ℤ (deg n (k+1)) (chains e) x)
  rw [← res_comp _ (productChains e),← res_comp _ (Half.projection s.refined),project_comp]

def seqMap (f : Coord b d) : modelSeq b ⟶ modelSeq d :=
  ShortComplex.homMk (R.map (star f)) (R.map (full f)) (chains f)
    (by change R.map (star f) ≫ R.map (modelInclusion d) = R.map (modelInclusion b) ≫ R.map (full f); rw [← R.map_comp,← R.map_comp]; rfl) (induce_π _ _ _ _ _).symm

lemma pull_ray (x : Group t.refined) :
    pull (lift s t e) (rayEquiv ℤ t x) = rayEquiv ℤ s (pull e x) := by
  rw [rayEquiv_apply,rayEquiv_apply,total_supported,total_supported,← support_comp,
    ← res_comp]
  have eq : cokernel.π (R.map (avoid s)) ≫ changeAxis s t e =
      R.map (star (lift s t e)) ≫ cokernel.π (R.map (avoid t)) := induce_π _ _ _ _ _
  rw [eq,res_comp]
  let φ := (contra ℤ).mapShortComplex.map (ShortComplex.opMap (seqMap (lift s t e)))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologySequence.δ_naturality φ (modelShort ℤ d) (modelShort ℤ b) _ _ (adjacent n k)))
    (res ℤ (deg n (k+1)) (cokernel.π (R.map (avoid t))) (supported ℤ t x))

end Coord
end IndexGeometry.TOP05.JamesBonds.Charts.Relative.Boundary

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative.Boundary
set_option linter.all false
open OrdinarySpec HomologicalComplex Opposite Excision
open P202Specs.RelativeSingularChains

variable {n k : ℕ} {b d : Shape n k}
namespace Coord
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Whole (n : ℕ) := Vec n × Vec n
def splitCoord (b : Shape n k) : Whole n ≃ₗ[ℝ] Vec k × Space b where
  toFun x := (x.1 ∘ b.anchor,b.normal (fun i => (x.1 i,0)),x.2)
  invFun y := (fun i => y.1 (b.col i) + b.offset y.2.1 i,y.2.2)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [Function.comp_apply]
    rw [Shape.Cut.offset_eq]
    simp [Shape.ends]
  right_inv y := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · simp [Function.comp_def,Shape.offset]
    · simp [Shape.normal,Shape.ends,Shape.offset,i.property]
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    simp [Shape.normal,Shape.ends]; ring
  map_smul' r x := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    simp [Shape.normal,Shape.ends,mul_sub]

def extend (f : Coord b d) : Whole n ≃ₗ[ℝ] Whole n :=
  (splitCoord b).trans (((LinearEquiv.refl ℝ (Vec k)).prodCongr (combined f)).trans
    (splitCoord d).symm)

lemma det_self (f : Coord b b) :
    LinearMap.det (extend f).toLinearMap = LinearMap.det (combined f).toLinearMap := by
  refine (LinearMap.det_conj
    (LinearMap.prodMap (LinearMap.id : Vec k →ₗ[ℝ] Vec k) (combined f).toLinearMap)
    (splitCoord b).symm).trans ?_
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]

lemma det_perm (p : Equiv.Perm (Fin n)) :
    LinearMap.det (perm p).toLinearMap = (p.sign.val : ℝ) := by
  have eq : LinearMap.toMatrix' (perm p).toLinearMap =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix p id := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (Pi.single j 1 : Vec n) (p i) = _
    simp [Pi.single_apply,Matrix.one_apply]
  rw [← LinearMap.det_toMatrix',eq,Matrix.det_permute,Matrix.det_one,mul_one]

def repack (V : Type) [AddCommGroup V] [Module ℝ V] :
    (Vec k × ℝ × V) ≃ₗ[ℝ] Vec (k+1) × V where
  toFun x := (Fin.cons (α := fun _ => ℝ) x.2.1 x.1,x.2.2)
  invFun y := (y.1 ∘ Fin.succ,y.1 0,y.2)
  left_inv x := by simp [Function.comp_def]
  right_inv y := by
    refine Prod.ext (funext fun i => ?_) rfl
    cases i using Fin.cases <;> simp
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) rfl
    cases i using Fin.cases <;> simp
  map_smul' r x := by
    refine Prod.ext (funext fun i => ?_) rfl
    cases i using Fin.cases <;> simp

variable (s : b.Cut) (t : d.Cut) (e : Coord s.refined t.refined)
def expand : Whole n ≃ₗ[ℝ] Vec (k+1) × Space s.refined :=
  (splitCoord b).trans (((LinearEquiv.refl ℝ (Vec k)).prodCongr
    ((s.normalEquiv.prodCongr (perm s.shuffle)).trans
      (LinearEquiv.prodAssoc ℝ _ _ _))).trans (repack _))

def move : Whole n ≃ₗ[ℝ] Whole n := (expand s).trans (splitCoord s.refined).symm

variable [NeZero n]
lemma lift_factor : (extend (lift s t e)).trans (move t) =
    (move s).trans (extend e) := by
  apply LinearEquiv.ext
  intro x
  unfold extend move expand
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  apply congrArg (splitCoord t.refined).symm
  apply Prod.ext
  · exact congrArg (fun z : ℝ × t.refined.Normal => Fin.cons (α := fun _ => ℝ) z.1 ((splitCoord b) x).1) (Coord.lift_eq s t e ((splitCoord b) x).2.1)
  · apply Prod.ext
    · exact congrArg Prod.snd (Coord.lift_eq s t e _)
    · funext i
      change x.2 (s.shuffle (e.2 (t.shuffle.symm (t.shuffle i)))) = _
      rw [Equiv.symm_apply_apply]
      rfl

lemma triangular {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (f : (X × Y) ≃ₗ[ℝ] X × Y) (g : X →ₗ[ℝ] X)
    (h : ∀ x, (f (x,0)).1 = g x) (u : ∀ x, (f x).2 = x.2) :
    LinearMap.det f.toLinearMap = LinearMap.det g := by
  classical
  let a := Module.Free.chooseBasis ℝ X
  let b := Module.Free.chooseBasis ℝ Y
  let l := (LinearMap.fst ℝ X Y) ∘ₗ f.toLinearMap ∘ₗ (LinearMap.inr ℝ X Y)
  have eq : LinearMap.toMatrix (a.prod b) (a.prod b) f.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix a a g) (LinearMap.toMatrix b a l)
        0 (LinearMap.toMatrix b b LinearMap.id) := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply,Module.Basis.prod_apply,l,h,u,Finsupp.single_apply,Matrix.one_apply,eq_comm]
  rw [← LinearMap.det_toMatrix (a.prod b),eq,Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,LinearMap.det_id,mul_one]
def shear (i j : Fin n) (r : ℝ) : Vec n →ₗ[ℝ] Vec n :=
  LinearMap.transvection (LinearMap.proj i) (Pi.single j r : Vec n)

lemma shear_apply (i j : Fin n) (r : ℝ) (x : Vec n) (l : Fin n) :
    shear i j r x l = x l + x i * (if l = j then r else 0) := by
  simp [shear,LinearMap.transvection.apply,Pi.single_apply]

lemma shear_det {i j : Fin n} (h : i ≠ j) (r : ℝ) :
    LinearMap.det (shear i j r) = 1 := by
  rw [shear,LinearMap.transvection.det]
  simp [Pi.single_apply,h]

def centerMap : Vec (k+1) →ₗ[ℝ] Vec (k+1) :=
  shear s.j.succ s.j.castSucc (if b.anchor s.j ∈ s.L then 0 else 1) ∘ₗ
    shear s.j.castSucc s.j.succ (-1)

lemma center_det : LinearMap.det (centerMap s) = 1 := by
  have ne : s.j.succ ≠ s.j.castSucc := by intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at this; omega
  rw [centerMap,LinearMap.det_comp,shear_det ne,shear_det ne.symm,one_mul]

lemma center_head (x : Vec (k+1)) :
    centerMap s x s.j.succ = x s.j.succ - x s.j.castSucc := by
  have ne : s.j.succ ≠ s.j.castSucc := by intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at this; omega
  simp [centerMap,shear_apply,ne,sub_eq_add_neg]

lemma center_tail (x : Vec (k+1)) (i : Fin k) :
    centerMap s x (s.j.succ.succAbove i) = x (s.index (b.anchor i)) := by
  have ne : s.j.castSucc ≠ s.j.succ := by intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at this; omega
  rcases lt_trichotomy i s.j with h|rfl'|h
  · have a : i.castSucc ≠ s.j.succ := by intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at this; omega
    simp [Fin.succAbove_succ_of_le _ _ h.le,centerMap,shear_apply,Shape.Cut.index,h,
      h.ne,a]
  · subst i
    rw [Fin.succAbove_succ_of_le _ _ le_rfl]
    by_cases hm : b.anchor s.j ∈ s.L <;>
      simp [centerMap,shear_apply,Shape.Cut.index,hm,ne] <;> ring
  · have a : i.succ ≠ s.j.castSucc := by intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at this; omega
    have hm : b.anchor i ∉ s.L := fun m => h.ne ((s.within _ m).symm.trans (b.anchor_col _))
    simp [Fin.succAbove_succ_of_lt _ _ h,centerMap,shear_apply,Shape.Cut.index,
      h.not_gt,hm,h.ne',a]

def shuf := (perm s.shuffle.symm).prodCongr (perm s.shuffle.symm)
def rotate := (perm s.j.succ.cycleRange).prodCongr (LinearEquiv.refl ℝ (Space s.refined))
def arrange := (splitCoord s.refined).symm.trans ((shuf s).trans ((expand s).trans (rotate s)))

lemma arrange_snd (x : Vec (k+1) × Space s.refined) : (arrange s x).2 = x.2 := by
  obtain ⟨y,rfl⟩ := (splitCoord s.refined).surjective x
  unfold arrange
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · let z : Plane n := fun i => (y.1 (s.shuffle.symm i),0)
    change (s.transition (b.normal z)).2 = s.refined.normal (fun i => (y.1 i,0))
    rw [s.transition_normal]
    simp [z,Function.comp_def]
  · funext i
    change y.2 (s.shuffle.symm (s.shuffle i)) = _
    rw [Equiv.symm_apply_apply]
    rfl

lemma arrange_fst (x : Vec (k+1)) : (arrange s (x,0)).1 = centerMap s x := by
  let y := shuf s ((splitCoord s.refined).symm (x,0))
  have hy (i : Fin n) : y.1 i = x (s.index i) := by
    change x (s.index (s.shuffle (s.shuffle.symm i))) + s.refined.offset 0 _ = _
    simp [Shape.offset]
  let z : Plane n := fun i => (y.1 i,0)
  let a := (s.normalEquiv (b.normal z)).1
  have ha : a = x s.j.succ - x s.j.castSucc := by
    change b.offset (b.normal z) s.ρ - b.offset (b.normal z) s.ℓ = _
    rw [Shape.Cut.offset_eq,Shape.Cut.offset_eq,s.ρ_col,s.ℓ_col,sub_sub_sub_cancel_right]
    change y.1 s.ρ - y.1 s.ℓ = _
    rw [hy,hy]
    simp [Shape.Cut.index,s.ρ_col,s.ℓ_col,s.ρ_out,s.ℓ_mem]
  funext i
  change Fin.cons (α := fun _ => ℝ) a (y.1 ∘ b.anchor) (s.j.succ.cycleRange i) = _
  induction i using Fin.succAboveCases s.j.succ with
  | x => rw [Fin.cycleRange_self,Fin.cons_zero,ha,center_head]
  | p i => rw [Fin.cycleRange_succAbove,Fin.cons_succ,Function.comp_apply,hy,center_tail]

lemma det_trans {X : Type} [AddCommGroup X] [Module ℝ X] (f g : X ≃ₗ[ℝ] X) :
    LinearMap.det (f.trans g).toLinearMap =
    LinearMap.det g.toLinearMap * LinearMap.det f.toLinearMap :=
  LinearMap.det_comp _ _

lemma det_shuf : LinearMap.det (shuf s).toLinearMap = 1 := by
  change LinearMap.det (LinearMap.prodMap (perm s.shuffle.symm).toLinearMap
    (perm s.shuffle.symm).toLinearMap) = _
  rw [LinearMap.det_prodMap,det_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign s.shuffle.symm) with he|he <;> rw [he] <;> norm_num

def sign (s : b.Cut) : ℤˣ := (-1)^s.j.val

lemma det_rotate : LinearMap.det (rotate s).toLinearMap = -((sign s).val : ℝ) := by
  change LinearMap.det (LinearMap.prodMap (perm s.j.succ.cycleRange).toLinearMap
    (LinearMap.id : Space s.refined →ₗ[ℝ] Space s.refined)) = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one,det_perm,Fin.sign_cycleRange]
  simp [sign,pow_succ]

lemma det_move : LinearMap.det (move s).toLinearMap = -((sign s).val : ℝ) := by
  have ha := (triangular (arrange s) (centerMap s) (arrange_fst s) (arrange_snd s)).trans
    (center_det s)
  have h : arrange s = ((splitCoord s.refined).symm.trans
      (((shuf s).trans (move s)).trans (splitCoord s.refined))).trans (rotate s) := by
    apply LinearEquiv.ext
    intro x
    simp only [arrange,move,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rw [h,det_trans,det_rotate] at ha
  have hc : LinearMap.det ((splitCoord s.refined).symm.trans
      (((shuf s).trans (move s)).trans (splitCoord s.refined))).toLinearMap =
      LinearMap.det ((shuf s).trans (move s)).toLinearMap :=
    LinearMap.det_conj ((shuf s).trans (move s)).toLinearMap (splitCoord s.refined)
  rw [hc,det_trans,det_shuf,mul_one] at ha
  rcases Int.units_eq_one_or (sign s) with he|he <;> simp [he] at ha ⊢ <;> linarith

lemma lift_det (r : ℤˣ) (hr : LinearMap.det (extend e).toLinearMap = (r.val : ℝ)) :
    LinearMap.det (extend (lift s t e)).toLinearMap = ((sign s * r * sign t).val : ℝ) := by
  have h := congrArg (fun z => LinearMap.det (LinearEquiv.toLinearMap z)) (lift_factor s t e)
  rw [det_trans,det_trans,det_move,det_move,hr] at h
  rw [Units.val_mul,Units.val_mul,Int.cast_mul,Int.cast_mul]
  rcases Int.units_eq_one_or (sign t) with ht|ht <;> rw [ht] at h ⊢ <;> norm_num at h ⊢ <;> linarith

lemma only_top (a z : Shape n n) : a = z := by
  have strict (x : Shape n n) : StrictMono x.col :=
    x.mono.strictMono_of_injective
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨x.onto,rfl⟩).1
  have h := (strict a).eq_of_range_eq (strict z)
    (a.onto.range_eq.trans z.onto.range_eq.symm)
  cases a; cases z; congr

def chooseCut (b : Shape n k) (h : k < n) : b.Cut := by
  let i : b.Free := Classical.choice (Fintype.card_pos_iff.mp (by rw [b.free_card]; omega))
  exact ⟨b.col i.val,{b.anchor (b.col i.val)},by
    intro j hj
    rw [Finset.mem_singleton] at hj
    exact hj.symm ▸ b.anchor_col _,
    Finset.singleton_nonempty _,i.val,rfl,by simpa using i.property⟩

variable (F : Frames ℤ n)

def orient (k : ℕ) (b : Shape n k) : Group b ≃+ ℤ :=
  if h : k < n then
    let c := chooseCut b h
    (rayEquiv ℤ c).symm.trans
      ((orient (k+1) c.refined).trans (Coeff.scale (sign c) ℤ))
  else F k b
termination_by n-k

lemma selected (h : k < n) (x : Group (chooseCut b h).refined) :
    orient F k b (rayEquiv ℤ (chooseCut b h) x) =
      (sign (chooseCut b h)).val * orient F (k+1) (chooseCut b h).refined x := by
  rw [orient,dif_pos h]
  simp only [AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

def Compatible (k : ℕ) : Prop :=
  ∀ a z : Shape n k, ∃ f : Coord a z, ∃ r : ℤˣ,
    LinearMap.det (extend f).toLinearMap = (r.val : ℝ) ∧
    ∀ x : Group z, orient F k a (pull f x) = r.val * orient F k z x

lemma sq_sign (u : ℤˣ) : u.val * u.val = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num

lemma compatible (hn : 2 ≤ n) (k : ℕ) : Compatible F k := by
  intro a z
  by_cases h : k < n
  · let c := chooseCut a h
    let l := chooseCut z h
    obtain ⟨f,r,hr,hf⟩ := compatible hn (k+1) c.refined l.refined
    refine ⟨lift c l f,sign c * r * sign l,lift_det c l f r hr,?_⟩
    intro x
    obtain ⟨y,rfl⟩ := (rayEquiv ℤ l).surjective x
    rw [pull_ray,selected,selected,hf,Units.val_mul,Units.val_mul]
    change (sign c).val * (r.val * _) = _ * ((sign l).val * _)
    linear_combination - (sign c).val * r.val * orient F (k+1) l.refined y * sq_sign (sign l)
  · have he : k = n := le_antisymm (shape_bounds a (by omega)).2 (by omega)
    subst k
    obtain rfl := only_top a z
    let f : Coord a a := (LinearEquiv.refl ℝ _,Equiv.refl _)
    have hf : LinearMap.det (combined f).toLinearMap = ((1 : ℤˣ).val : ℝ) := by
      change LinearMap.det (LinearMap.id : Space a →ₗ[ℝ] Space a) = _
      simp
    refine ⟨f,1,(det_self f).trans hf,fun x => ?_⟩
    rw [pull_sign hn f 1 hf]
    simp
termination_by n-k

lemma normalized_one (hn : 2 ≤ n) (c : b.Cut) :
    normalized c (orient F) = 1 := by
  have hk : k < n := (shape_bounds c.refined (by omega)).2
  let l := chooseCut b hk
  let x := (orient F (k+1) c.refined).symm 1
  obtain ⟨f,r,hr,hf⟩ := compatible F hn (k+1) l.refined c.refined
  have hd := (det_self (lift l c f)).symm.trans (lift_det l c f r hr)
  have he := pull_ray l c f x
  rw [pull_sign hn _ _ hd] at he
  have ha := congrArg (orient F k b) he
  rw [map_zsmul,zsmul_eq_mul,selected,hf,Units.val_mul,Units.val_mul] at ha
  have hx : orient F (k+1) c.refined x = 1 := AddEquiv.apply_symm_apply _ _
  rw [hx,mul_one] at ha
  have hu : (sign c).val = (-1 : ℤ)^c.j.val := by simp [sign]
  unfold normalized
  rw [← hu]
  apply mul_left_cancel₀ (show (sign l).val * r.val ≠ 0 from
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  rw [mul_one]
  exact (show (sign l).val * r.val * (orient F k b (rayEquiv ℤ c x) * (sign c).val) =
    (sign l).val * r.val * (sign c).val * orient F k b (rayEquiv ℤ c x) by ring).trans ha

end Coord
end IndexGeometry.TOP05.JamesBonds.Charts.Relative.Boundary

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative

theorem cochainBoundary : BoundarySpec.result := by
  apply Boundary.of_coherent
  intro n hn
  let : NeZero n := ⟨by omega⟩
  obtain ⟨F⟩ := Boundary.frames_exist ℤ (show 0 < n by omega)
  exact ⟨Boundary.Coord.orient F,fun k a b s t =>
    (Boundary.Coord.normalized_one F hn s).trans (Boundary.Coord.normalized_one F hn t).symm⟩

end IndexGeometry.TOP05.JamesBonds.Charts.Relative
