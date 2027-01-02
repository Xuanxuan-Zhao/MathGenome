import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomAvoidance
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GenericPieces
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Topology.Baire.BaireMeasurable

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelWitness
namespace PC2D1.FND06.GenericPieces
open FND05.SequenceTrees GroundCodes MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped symmDiff

local instance coinProb : IsProbabilityMeasure coin := by unfold coin; infer_instance

private lemma matchPrefix (x y : Cantor) (n : ℕ) :
    ∃ s, flip s x = fun i => if i < n then y i else x i := by
  refine ⟨(Finset.range n).filter (fun i => x i ≠ y i), ?_⟩
  funext i
  by_cases h : i < n <;> cases hx : x i <;> cases hy : y i <;>
    simp [flip, h, hx, hy]

/-- Replacing any finite prefix by zeros leaves the event unchanged,
so Kolmogorov’s law applies to the independent coordinate σ-algebras. -/
theorem zeroOne_conditional : Expected.zeroOne := by
  intro B hB inv
  let m := fun i : ℕ => MeasurableSpace.comap (fun x : Cantor => x i) inferInstance
  have hi : iIndepFun (fun (i : ℕ) (x : Cantor) => x i) coin := by
    unfold coin
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) => b) (fun _ => measurable_id)
  apply measure_zero_or_one_of_measurableSet_limsup_atTop (s := m)
    (fun i => measurable_iff_comap_le.mp (measurable_pi_apply i)) hi
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  let f := fun (x : Cantor) (i : ℕ) => if i < n then false else x i
  have eq : f ⁻¹' B = B := by
    ext x
    obtain ⟨s,hs⟩ := matchPrefix x (fun _ => false) n
    change f x ∈ B ↔ x ∈ B
    rw [show f x = flip s x from hs.symm]
    exact Set.ext_iff.mp (inv s) x
  have mf : @Measurable Cantor Cantor (⨆ i, ⨆ (_ : i ≥ n), m i) _ f := by
    let : MeasurableSpace Cantor := ⨆ i, ⨆ (_ : i ≥ n), m i
    apply Measurable.of_eval
    intro i
    by_cases h : i < n
    · simp only [f, ite_eq_left h]
      exact measurable_const
    · simp only [f, ite_eq_right h]
      exact measurable_iff_comap_le.mpr
        (le_iSup_of_le i (le_iSup_of_le (le_of_not_gt h) le_rfl))
  exact eq ▸ (mf hB : MeasurableSet[⨆ i, ⨆ (_ : i ≥ n), m i] (f ⁻¹' B))

private lemma approxOpen {B : Set Cantor} (hb : MeasurableSet B) (hp : ¬ IsMeagre B) :
    ∃ U : Set Cantor, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U \ B) := by
  obtain ⟨U,ho,he⟩ := BaireMeasurableSet.iff_residualEq_isOpen.mp hb.baireMeasurableSet
  rw [Filter.eventuallyEqSet_iff] at he
  refine ⟨U,ho,?_,?_⟩
  · by_contra hn
    apply hp
    change ∀ᶠ x in residual Cantor, x ∉ B
    filter_upwards [he] with x hx h
    exact hn ⟨x,hx.mp h⟩
  · change ∀ᶠ x in residual Cantor, x ∉ U \ B
    filter_upwards [he] with x hx h
    exact h.2 (hx.mpr h.1)

private lemma flip_cont (s : Finset ℕ) : Continuous (flip s) := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun b : Bool => if i ∈ s then !b else b)).comp
    (continuous_apply i)

private lemma flip_twice (s : Finset ℕ) : Function.Involutive (flip s) := by
  intro x
  funext i
  by_cases h : i ∈ s <;> simp [flip,h]

private lemma flip_open (s : Finset ℕ) : IsOpenMap (flip s) := by
  let e : Cantor ≃ₜ Cantor :=
    ⟨⟨flip s, flip s, flip_twice s, flip_twice s⟩,flip_cont s, flip_cont s⟩
  exact e.isOpenMap

lemma saturation_measurable {B : Set Cantor} (hb : MeasurableSet B) :
    MeasurableSet (saturation B) :=
  MeasurableSet.iUnion fun s => hb.preimage (flip_cont s).measurable

private lemma stable (B : Set Cantor) (s : Finset ℕ) (x : Cantor) (hx : x ∈ saturation B) :
    flip s x ∈ saturation B := by
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨s ∆ t, ?_⟩
  have e : flip (s ∆ t) (flip s x) = flip t x := by
    funext i
    by_cases h : i ∈ s <;> by_cases k : i ∈ t <;>
      simp [flip, Finset.mem_symmDiff, h,k]
  exact (mem_preimage.mpr (e.symm ▸ (show flip t x ∈ B from ht)))

theorem flips_conditional : Expected.flips := by
  intro I B hb hp
  cases I
  · apply (prob_compl_eq_zero_iff (μ := coin) (saturation_measurable hb)).mpr
    apply (zeroOne_conditional _ (saturation_measurable hb) ?_).resolve_left
    · intro hz
      apply hp
      apply measure_mono_null _ hz
      intro x hx
      exact mem_iUnion.mpr ⟨∅, by change flip ∅ x ∈ B; rw [show flip ∅ x = x by funext i; simp [flip]]; exact hx⟩
    · intro s
      ext x
      exact ⟨fun h => (flip_twice s x) ▸ stable B s _ h,stable B s x⟩
  · obtain ⟨U,ho,⟨y,hy⟩,hm⟩ := approxOpen hb hp
    obtain ⟨_,⟨z,n,rfl⟩,_,hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hy ho
    apply IsMeagre.mono _ (isMeagre_iUnion (fun s =>
      IsMeagre.preimage_of_isOpenMap (flip_cont s) (flip_open s) hm))
    intro x hx
    obtain ⟨s,he⟩ := matchPrefix x z n
    refine mem_iUnion.mpr ⟨s, hs ?_,fun h => hx (mem_iUnion.mpr ⟨s,h⟩)⟩
    rw [he, PiNat.mem_cylinder_iff]
    exact fun i hi => ite_eq_left hi

lemma countablePieces {I : Ideal} {F : Set (Set Cantor)}
    (hm : ∀ B ∈ F, MeasurableSet B) (hp : ∀ B ∈ F, ¬ negligible I B)
    (hd : F.Pairwise Disjoint) : F.Countable := by
  rw [← countable_coe_iff]
  cases I
  · have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := coin)
      (As := fun b : F => b.val) (fun b => hm _ b.property)
      (fun a b h => hd a.property b.property (fun e => h (Subtype.ext e)))
    apply countable_univ_iff.mp
    exact hc.mono (fun b _ => pos_of_ne_zero (hp _ b.property))
  · choose U ho hn he using fun b : F => approxOpen (hm _ b.property) (hp _ b.property)
    have d : Pairwise (Function.onFun Disjoint U) := by
      intro a b hab
      have h := hd a.property b.property (fun e => hab (Subtype.ext e))
      apply Set.disjoint_left.mpr
      intro x ha hb
      apply not_isMeagre_of_isOpen ((ho a).inter (ho b)) ⟨x,ha,hb⟩
      apply IsMeagre.mono _ ((he a).union (he b))
      intro y hy
      by_cases hy' : y ∈ a.val
      · exact Or.inr ⟨hy.2,Set.disjoint_left.mp h hy'⟩
      · exact Or.inl ⟨hy.1,hy'⟩
    exact d.countable_of_isOpen_disjoint ho hn

lemma smallSubset {I : Ideal} {S T : Set Cantor} (h : S ⊆ T) (ht : negligible I T) :
    negligible I S := by
  cases I
  · exact measure_mono_null h ht
  · exact IsMeagre.mono h ht

theorem pieces_conditional : Expected.pieces := by
  intro I A H
  let good := fun B : Set Cantor => MeasurableSet B ∧ ¬ negligible I B ∧ (B ⊆ A ∨ B ⊆ Aᶜ)
  let S : Set (Set (Set Cantor)) := {F | (∀ B ∈ F, good B) ∧ F.Pairwise Disjoint}
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc h
    refine ⟨⋃₀ c, ⟨?_,?_⟩,fun s hs => subset_sUnion_of_mem hs⟩
    · intro B hb
      obtain ⟨s,hs,hb⟩ := mem_sUnion.mp hb
      exact (hc hs).1 _ hb
    · intro B hb C hC ne
      obtain ⟨s,hs,hb⟩ := mem_sUnion.mp hb
      obtain ⟨t,ht,hC⟩ := mem_sUnion.mp hC
      obtain ⟨u,hu,h1,h2⟩ := h.directedOn s hs t ht
      exact (hc hu).2 (h1 hb) (h2 hC) ne
  obtain ⟨F,⟨hf,hd⟩,maxF⟩ := zorn_subset S chain
  have cnt := countablePieces (I := I) (fun b h => (hf b h).1)
    (fun b h => (hf b h).2.1) hd
  have hr : negligible I (⋃₀ F)ᶜ := by
    by_contra hn
    obtain ⟨C,hm,hp,hs,ha⟩ := H _ (MeasurableSet.sUnion cnt
      (fun b h => (hf b h).1)).compl hn
    have ins : insert C F ∈ S := by
      refine ⟨?_, hd.insert_of_symm ?_⟩
      · intro b hb
        rcases hb with rfl | hb
        · exact ⟨hm,hp,ha⟩
        · exact hf b hb
      · intro b hb _
        exact Set.disjoint_left.mpr fun x hx hy => hs hx (mem_sUnion.mpr ⟨b,hb,hy⟩)
    have hc : C ∈ F := maxF ins (Set.subset_insert C F) (Set.mem_insert _ _)
    apply hp
    have eq : C = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hs hx (mem_sUnion.mpr ⟨C,hc,hx⟩)
    rw [eq]
    cases I <;> simp [negligible, IsMeagre]
  let T := {b ∈ F | b ⊆ A}
  refine ⟨⋃₀ T, MeasurableSet.sUnion (cnt.mono (show T ⊆ F from fun _ h => h.1))
    (fun b h => (hf b h.1).1), smallSubset ?_ hr⟩
  intro x hx hu
  obtain ⟨b,hb,hx'⟩ := mem_sUnion.mp hu
  rcases Set.mem_symmDiff.mp hx with h | h
  · rcases (hf b hb).2.2 with ha | ha
    · exact h.2 (mem_sUnion.mpr ⟨b,⟨hb,ha⟩,hx'⟩)
    · exact ha hx' h.1
  · obtain ⟨d,hd',hx''⟩ := mem_sUnion.mp h.1
    exact h.2 (hd'.2 hx'')

lemma hull {I : Ideal} {S : Set Cantor} (h : negligible I S) :
    ∃ T, S ⊆ T ∧ MeasurableSet T ∧ negligible I T := by
  cases I
  · exact exists_measurable_superset_of_null h
  · obtain ⟨F,hf,hc,rfl⟩ := isMeagre_iff_eq_countable_union_isNowhereDense.mp h
    let _ : Countable F := hc.to_subtype
    refine ⟨⋃ b : F, closure b.val, ?_, MeasurableSet.iUnion (fun _ =>
      isClosed_closure.measurableSet), isMeagre_iUnion fun b => (hf _ b.property).closure.isMeagre⟩
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_sUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,subset_closure hx⟩

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open ForceAtomic ForceData BorelForcing BorelForcing.Avoidance
universe u

private lemma graphTest (j k : ZFSet.{u}) :
    MeasurableSet {x : Cantor | graphValue Vmem (graph x) j k} := by
  let D := fun i : ℕ => {b : Bool | kuratowski Vmem j k
    (ZFSet.pair (numeral i) (numeral b.toNat))}
  have e : {x : Cantor | graphValue Vmem (graph x) j k} =
      ⋃ i : ℕ, (fun x : Cantor => x i) ⁻¹' D i := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨i,h⟩
    · rintro ⟨i,hi⟩
      exact ⟨ZFSet.pair (numeral i) (numeral (x i).toNat),ZFSet.mem_range.mpr ⟨i,rfl⟩,hi⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => (measurable_pi_apply i)
    (Set.toFinite (D i)).measurableSet

open Core.Absolute
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
variable {W : Set ZFSet.{u}} [Nonempty W] {o a : W}

private lemma omegaDigits (hw : ground W) (ho : leastInductive (rel W) o) :
    ∀ x, x ∈ o.val ↔ ∃ n, numeral n = x := by
  obtain ⟨tr,Z⟩ := groundZF W hw
  have h := omegaUp (E := Vmem) ambient (S := W) tr ho
    (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  have ind : inductiveSet Vmem (ZFSet.range numeral.{u}) := by
    constructor
    · exact ⟨_,ZFSet.mem_range_self 0,fun x => ZFSet.notMem_empty x⟩
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    refine ⟨numeral (i+1),ZFSet.mem_range.mpr ⟨i+1,rfl⟩,fun t => ?_⟩
    simp only [Vmem,numeral,ZFSet.mem_insert_iff,or_comm]
  intro x
  refine ⟨fun hx => ZFSet.mem_range.mp (h.2 _ ind x hx), ?_⟩
  rintro ⟨n,rfl⟩
  induction n with
  | zero =>
    obtain ⟨z,hz,he⟩ := h.1.1
    change (∅ : ZFSet) ∈ o.val
    exact (ZFSet.eq_empty z |>.mpr he) ▸ hz
  | succ n ih =>
    obtain ⟨y,hy,hs⟩ := h.1.2 _ ih
    have e : y = numeral (n+1) := by
      apply ZFSet.ext
      intro t
      exact (hs t).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
    exact e ▸ hy

private lemma countOmega (hw : ground W) (ho : leastInductive (rel W) o) :
    {i : W | rel W i o}.Countable := by
  apply ((Set.countable_range numeral.{u}).preimage
    (Subtype.val_injective (p := fun x => x ∈ W))).mono
  exact fun i hi => (omegaDigits hw ho i.val).mp hi

private lemma measurableExists {α : Type*} {S : Set α} (cnt : S.Countable)
    (P : α → Cantor → Prop) (h : ∀ i ∈ S, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∃ i, i ∈ S ∧ P i x} := by
  rw [show {x | ∃ i, i ∈ S ∧ P i x} = ⋃ i ∈ S, {x | P i x} by ext; simp]
  exact MeasurableSet.biUnion cnt h

private lemma constAnd (p : Prop) {Q : Cantor → Prop} (h : p → MeasurableSet {x | Q x}) :
    MeasurableSet {x | p ∧ Q x} := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp]

def realization (o : W) (c : Code W) : Set Cantor :=
  {x | Holds Vmem o.val (liftCode c) (graph x)}

theorem realizationBorel (hw : ground W) (ho : leastInductive (rel W) o)
    {c : Code W} (hc : Valid (rel W) o c) : MeasurableSet (realization o c) := by
  choose v hv he using fun x : Cantor => evaluate hw ho hc (graph x)
  have cnt := countOmega hw ho
  have cn : {j : W | rel W j c.nodes}.Countable := cnt.mono (fun j hj => hc.2.1 j hj)
  rw [show realization o c = {x | v x c.root} from Set.ext he]
  by_contra bad
  obtain ⟨i,hi,bi,minimal_i⟩ := Avoidance.minimal hw ho hc
    (fun j => ¬ MeasurableSet {x | v x j}) _ hc.1 bad
  have fire : MeasurableSet {x | Fires o c (graph x) (v x) i} := by
    apply MeasurableSet.union
    · refine measurableExists cn (fun j x => graphValue (rel W) c.edges j i ∧ v x j) ?_
      intro j hj
      exact constAnd _ fun edge => by
        by_contra hn
        exact minimal_i j hj hn edge
    · refine measurableExists cnt (fun j x => graphValue (rel W) c.indices i j ∧
        ∃ k, rel W k o ∧ graphValue (rel W) c.digits i k ∧ graphValue Vmem (graph x) j.val k.val) ?_
      intro j _
      apply constAnd
      intro _
      refine measurableExists cnt (fun k x => graphValue (rel W) c.digits i k ∧
        graphValue Vmem (graph x) j.val k.val) ?_
      intro k _
      exact constAnd _ fun _ => graphTest _ _
  apply bi
  by_cases hn : rel W i c.neg
  · convert fire.compl using 1
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,hv x i hi,hn,not_true_eq_false,iff_false]
  · convert fire using 1
    ext x
    simp only [Set.mem_ofPred_eq,hv x i hi,hn,not_false_eq_true,iff_true]

private lemma numeralInj : Function.Injective numeral.{u} := by
  have lt (i j : ℕ) (h : i < j) : numeral.{u} i ∈ numeral j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [numeral,ZFSet.mem_insert_iff]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
      · exact Or.inl (congrArg numeral e)
      · exact Or.inr (ih e)
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (ZFSet.mem_irrefl _ (e ▸ lt i j h : numeral.{u} j ∈ numeral j)).elim
  · exact h
  · exact (ZFSet.mem_irrefl _ (e ▸ lt j i h : numeral.{u} j ∈ numeral j)).elim

private lemma orderedPair (x y z : ZFSet.{u}) :
    kuratowski Vmem x y z ↔ ZFSet.pair x y = z := by
  have two (a b c : ZFSet.{u}) : twoSet Vmem a b c ↔ c = {a,b} := by
    constructor
    · intro h
      exact ZFSet.ext fun t => (h t).trans (by simp)
    · rintro rfl t
      simp [Vmem]
  simp [kuratowski,two,ZFSet.pair,eq_comm]

private lemma readGraph (x : Cantor) (j k : ZFSet.{u}) :
    graphValue Vmem (graph x) j k ↔ ∃ i, numeral i = j ∧ numeral (x i).toNat = k := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨i,ZFSet.pair_inj.mp ((orderedPair _ _ _).mp h).symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,(orderedPair _ _ _).mpr rfl⟩

lemma graphBinary (hw : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (x : Cantor) : finiteSeq Vmem a.val o.val (graph x) := by
  have dom := omegaDigits hw ho
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro j
    change j ∈ o.val ↔ _
    simp only [dom,readGraph]
    exact ⟨fun ⟨i,h⟩ => ⟨_,i,h,rfl⟩,fun ⟨_,i,h,_⟩ => ⟨i,h⟩⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := (dom j).mp hj
    refine ⟨_,(readGraph _ _ _).mpr ⟨i,rfl,rfl⟩,?_⟩
    intro y hy
    obtain ⟨k,hk,rfl⟩ := (readGraph _ _ _).mp hy
    rw [numeralInj hk]
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,(dom _).mpr ⟨i,rfl⟩,_,(orderedPair _ _ _).mpr rfl⟩
  · intro j y hy
    obtain ⟨i,_,rfl⟩ := (readGraph _ _ _).mp hy
    obtain ⟨z,hz,b,hb,ha'⟩ := ha
    have tr := (groundZF W hw).1
    have ez : z.val = numeral 0 := (ZFSet.eq_empty _).mpr (voidUp tr hz)
    have eb : b.val = numeral 1 := by
      apply ZFSet.ext
      intro t
      rw [← show insert z.val z.val = numeral 1 by rw [ez]; rfl,ZFSet.mem_insert_iff]
      exact (nextUp tr hb t).trans or_comm
    apply (nextUp tr ha' _).mpr
    cases x i
    · exact Or.inl ((nextUp tr hb _).mpr (Or.inr ez.symm))
    · exact Or.inr eb.symm

lemma flipPreserves (s : Finset ℕ) : MeasurePreserving (flip s) coin coin := by
  refine ⟨(flip_cont s).measurable,?_⟩
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let μ := fun _ : ℕ => bernoulliMeasure true false p
  let f := fun (i : ℕ) (b : Bool) => if i ∈ s then !b else b
  have mf : ∀ i, Measurable (f i) := fun i => measurable_of_finite _
  have hp : unitInterval.symm p = p := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    norm_num [p]
  change (Measure.infinitePi μ).map (fun x i => f i (x i)) = Measure.infinitePi μ
  rw [Measure.infinitePi_map_pi μ mf]
  apply congrArg Measure.infinitePi
  funext i
  unfold μ bernoulliMeasure
  rw [Measure.map_add _ _ (mf i),Measure.map_smul _ (mf i).aemeasurable,
    Measure.map_smul _ (mf i).aemeasurable,Measure.map_dirac,Measure.map_dirac,hp]
  by_cases h : i ∈ s <;> simp [f,h,add_comm]

lemma flipSmall {I : Ideal} {S : Set Cantor} (s : Finset ℕ) (h : negligible I S) :
    negligible I (flip s ⁻¹' S) := by
  cases I
  · exact (flipPreserves s).preimage_null h
  · exact IsMeagre.preimage_of_isOpenMap (flip_cont s) (flip_open s) h

def tableFor (o : W) (S : Set Cantor) :=
  ∃ t : W, incl (rel W) t o ∧
    ∀ x : Cantor, x ∈ S ↔ D01_13.Holds Vmem o.val t.val (graph x)

lemma witnessPiece (wit : BorelWitness.Expected.witness.{u})
    (hw : ground W) (ord : ∀ b, isOrdSet Vmem b → b ∈ W)
    (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    {I : Ideal} {x : Cantor} (hx : Avoids I W o a (graph x))
    {S : Set Cantor} (ht : tableFor o S) (hs : x ∈ S) :
    ∃ c : Code W, Valid (rel W) o c ∧ ¬ GroundCodes.Small (rel W) o a I c ∧
      MeasurableSet (realization o c) ∧ x ∈ realization o c ∧ realization o c ⊆ S := by
  obtain ⟨t,ti,te⟩ := ht
  obtain ⟨c,hc,hx',sub⟩ := wit W hw ord o a t ho ha ti I _ hx ((te x).mp hs)
  exact ⟨c,hc,fun h => hx.2 c hc h hx',realizationBorel hw ho hc,hx',
    fun z hz => (te z).mpr (sub _ (graphBinary hw ho ha z) hz)⟩

open C02_01
local instance : PolishSpace Bool :=
  (Continuous.isClosedEmbedding (continuous_of_discreteTopology (f := Bool.toNat))
    (by intro a b h; cases a <;> cases b <;> simp_all)).polishSpace

lemma sigmaTest {A B : Set Cantor} (ha : Projective.sigma 2 A)
    (hb : MeasurableSet B) {f : Cantor → Cantor} (hf : Measurable f) :
    Projective.sigma 2 (f ⁻¹' (B ∩ A)) := by
  change Analytic.project Analytic.coanalytic A at ha
  change Analytic.project Analytic.coanalytic _
  obtain ⟨D,hd,rfl⟩ := ha
  let g := fun p : Cantor × Baire => (f p.1,p.2)
  have mg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
  let E : Set (Cantor × Baire) := (f ∘ Prod.fst) ⁻¹' B
  have me : MeasurableSet E := hb.preimage (hf.comp measurable_fst)
  refine ⟨E ∩ g ⁻¹' D, ?_,?_⟩
  · change Analytic.analytic (E ∩ g ⁻¹' D)ᶜ
    rw [compl_inter, ← preimage_compl]
    have h1 := analytic_of_borel me.compl
    have h2 := analytic_preimage (A := Dᶜ) mg hd
    rw [Set.union_eq_iUnion]
    apply analytic_iUnion
    rintro (_|_)
    · exact h2
    · exact h1
  · ext x
    constructor
    · rintro ⟨h,⟨⟨y,z⟩,hz,e⟩⟩
      change y = f x at e
      subst y
      exact ⟨(x,z),⟨h,hz⟩,rfl⟩
    · rintro ⟨⟨y,z⟩,⟨h,hz⟩,rfl⟩
      exact ⟨h,⟨(f y,z),hz,rfl⟩⟩

lemma sigmaBorel {B : Set Cantor} (hb : MeasurableSet B) : Projective.sigma 2 B := by
  change Analytic.project Analytic.coanalytic _
  refine ⟨Prod.fst ⁻¹' B,analytic_of_borel (hb.preimage measurable_fst).compl,?_⟩
  exact (image_preimage_eq _ (fun x => ⟨(x,default),rfl⟩)).symm

/-- A common constructible ground for countably many section tables.
Proved below by tablesOfGround and groundCanonical. -/
def commonTables : Prop :=
  ∀ (ι : Type) [Countable ι] (D : ι → Set Cantor), (∀ i, Projective.sigma 2 (D i)) →
    ∃ r : ZFSet.{u}, r ⊆ ZFSet.omega ∧
      let Lr := Constructible.relativeL Vmem Absolute.canonical r
      ground Lr ∧ (∀ b, isOrdSet Vmem b → b ∈ Lr) ∧
      ∀ w : Lr, leastInductive (rel Lr) w → ∀ i, tableFor w (D i)

def smallReflection : Prop :=
  ∀ (M : Set ZFSet.{u}), ground M → ∀ w b : M, leastInductive (rel M) w →
    Two (rel M) b → ∀ c, Valid (rel M) w c → ∀ I, negligible I (realization w c) →
      GroundCodes.Small (rel M) w b I c

private lemma extraction (wit : BorelWitness.Expected.witness.{u})
    (coding : commonTables.{u}) (reflection : smallReflection.{u})
    (I : Ideal) {ι : Type} [Countable ι] (D : ι → Set Cantor)
    (hD : ∀ i, Projective.sigma 2 (D i)) :
    ∃ r : ZFSet.{u}, r ⊆ ZFSet.omega ∧ ∀ x ∈ generics I r, ∀ i, x ∈ D i →
      ∃ C, MeasurableSet C ∧ ¬ negligible I C ∧ C ⊆ D i := by
  obtain ⟨r,hr,hw,ord,ht⟩ := coding ι D hD
  refine ⟨r,hr,?_⟩
  rintro x ⟨w,b,ho,ha,hx⟩ i hi
  let _ : Nonempty (Constructible.relativeL Vmem Absolute.canonical r) := ⟨w⟩
  obtain ⟨c,hc,pos,hm,_,hs⟩ := witnessPiece wit hw ord ho ha hx (ht w ho i) hi
  exact ⟨_,hm,fun h => pos (reflection _ hw w b ho ha c hc I h),hs⟩

lemma sigmaReduction (wit : BorelWitness.Expected.witness.{u})
    (coding : commonTables.{u}) (reflection : smallReflection.{u}) : Expected.sigma.{u} := by
  intro I h A ha
  apply pieces_conditional
  intro B hb hp
  obtain ⟨r,hr,get⟩ := extraction wit coding reflection I
    (fun _ : Unit => B ∩ A) (fun _ => sigmaTest ha hb measurable_id)
  by_cases hx : ∃ x ∈ generics I r, x ∈ B ∩ A
  · obtain ⟨x,hx,hs⟩ := hx
    obtain ⟨C,hm,hp',sub⟩ := get x hx () hs
    exact ⟨C,hm,hp',fun _ h => (sub h).1,.inl fun _ h => (sub h).2⟩
  obtain ⟨T,ht,hm,hs⟩ := hull (h r hr)
  refine ⟨B \ T,hb.diff hm,?_,sdiff_subset,.inr ?_⟩
  · intro hn
    apply hp
    have hu : negligible I (T ∪ (B \ T)) := by
      cases I
      · exact measure_union_null hs hn
      · exact IsMeagre.union hs hn
    exact smallSubset (sdiff_subset_iff.mp Subset.rfl) hu
  · intro x hxb hxa
    exact hxb.2 (ht (fun g => hx ⟨x,g,hxb.1,hxa⟩))

/-- Include all flipped tests and the exceptional set in the same parameter.
This lets us pull a positive piece back by the chosen involution. -/
lemma deltaReduction (wit : BorelWitness.Expected.witness.{u})
    (coding : commonTables.{u}) (reflection : smallReflection.{u}) : Expected.delta.{u} := by
  intro I h A ha
  apply pieces_conditional
  intro B hb hp
  let side := fun b : Bool => if b then A else Aᶜ
  let D : Option (Finset ℕ × Bool) → Set Cantor
    | none => (saturation B)ᶜ
    | some (s,b) => flip s ⁻¹' (B ∩ side b)
  have hd : ∀ i, Projective.sigma 2 (D i) := by
    rintro (_|⟨s,b⟩)
    · exact sigmaBorel (saturation_measurable hb).compl
    · have hside : Projective.sigma 2 (side b) := by
        cases b
        · exact ha.2
        · exact ha.1
      exact sigmaTest hside hb (flip_cont s).measurable
  obtain ⟨r,hr,get⟩ := extraction wit coding reflection I D hd
  obtain ⟨x,hx⟩ := h r hr
  have mem : x ∈ saturation B := by
    by_contra hn
    obtain ⟨_,_,pos,sub⟩ := get x hx none hn
    exact pos (smallSubset sub (flips_conditional I B hb hp))
  obtain ⟨s,hs⟩ := mem_iUnion.mp mem
  obtain ⟨b,hb'⟩ : ∃ b, flip s x ∈ side b := by
    by_cases h' : flip s x ∈ A
    · exact ⟨true,h'⟩
    · exact ⟨false,h'⟩
  obtain ⟨C,hm,pos,sub⟩ := get x hx (some (s,b)) ⟨hs,hb'⟩
  have inc : flip s ⁻¹' C ⊆ B ∩ side b := by
    intro y hy
    have g : flip s (flip s y) ∈ B ∩ side b := sub hy
    rwa [flip_twice s y] at g
  refine ⟨_,hm.preimage (flip_cont s).measurable,?_,fun _ h => (inc h).1,?_⟩
  · intro hn
    apply pos
    apply smallSubset _ (flipSmall s hn)
    intro y hy
    change flip s (flip s y) ∈ C
    rwa [flip_twice s y]
  · cases b
    · exact Or.inr fun _ h => (inc h).2
    · exact Or.inl fun _ h => (inc h).2


open Core.Recursion RankSearch RankSearch.Internal
open private universeZFC zfc from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
open private testIff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_13

private lemma codeRelation (R : ℕ → ℕ → Prop) :
    ∃ G : ZFSet.{u}, (∀ i j, graphValue Vmem G i j ↔
      ∃ k l, numeral k = i ∧ numeral l = j ∧ R k l) ∧
      ∀ z, Vmem z G → ∃ k l, kuratowski Vmem (numeral k) (numeral l) z := by
  let S := {p : ℕ × ℕ // R p.1 p.2}
  let f := fun p : S => ZFSet.pair (numeral.{u} p.val.1) (numeral p.val.2)
  refine ⟨ZFSet.range f,?_,?_⟩
  · intro i j
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
      obtain ⟨e,g⟩ := ZFSet.pair_inj.mp ((orderedPair _ _ _).mp h).symm
      exact ⟨_,_,e,g,p.property⟩
    · rintro ⟨k,l,rfl,rfl,h⟩
      exact ⟨f ⟨(k,l),h⟩,ZFSet.mem_range_self _,(orderedPair _ _ _).mpr rfl⟩
  · intro z hz
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨p.val.1,p.val.2,(orderedPair _ _ _).mpr rfl⟩

private lemma codeFunction (hw : ground W) (ho : leastInductive (rel W) o)
    (y : Baire) : ∃ Y, Maps Vmem Y o.val o.val ∧
      ∀ i, graphValue Vmem Y (numeral i) (numeral (y i)) := by
  obtain ⟨G,hg,all⟩ := codeRelation.{u} (fun i j => y i = j)
  have dom := omegaDigits hw ho
  have ev (i) := (hg _ _).mpr ⟨i,y i,rfl,rfl,rfl⟩
  refine ⟨G,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,ev⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := (dom x).mp hx
      exact ⟨_,ev i⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,_,e,_⟩ := (hg _ _).mp hj
      exact (dom x).mpr ⟨i,e⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (dom x).mp hx
    refine ⟨_,ev i,?_⟩
    intro z hz
    obtain ⟨k,l,hk,rfl,rfl⟩ := (hg _ _).mp hz
    rw [numeralInj hk]
  · intro z hz
    obtain ⟨k,l,he⟩ := all z hz
    exact ⟨_,(dom _).mpr ⟨k,rfl⟩,_,he⟩
  · intro x z hz
    obtain ⟨_,l,_,e,_⟩ := (hg _ _).mp hz
    exact (dom _).mpr ⟨l,e⟩

private lemma wfCode (hw : ground W) (ho : leastInductive (rel W) o)
    {R : ℕ → ℕ → Prop} {G : ZFSet.{u}}
    (hg : ∀ i j, graphValue Vmem G i j ↔ ∃ k l, numeral k = i ∧ numeral l = j ∧ R k l) :
    minimalProperty Vmem o.val G ↔ WellFounded R := by
  have dom := omegaDigits hw ho
  rw [WellFounded.wellFounded_iff_has_min]
  constructor
  · rintro h S ⟨i,hi⟩
    let f := fun j : S => numeral.{u} j.val
    have sub : incl Vmem (ZFSet.range f) o.val := by
      intro x hx
      obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
      exact (dom _).mpr ⟨j.val,rfl⟩
    obtain ⟨z,hz,minz⟩ := h _ sub ⟨f ⟨i,hi⟩,ZFSet.mem_range_self _⟩
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨j.val,j.property,fun k hk r => minz (f ⟨k,hk⟩)
      (ZFSet.mem_range_self _) ((hg _ _).mpr ⟨k,j.val,rfl,rfl,r⟩)⟩
  · rintro h B sub ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := (dom _).mp (sub _ hx)
    obtain ⟨j,hj,m⟩ := h {n | Vmem (numeral n) B} ⟨i,hx⟩
    refine ⟨_,hj,?_⟩
    intro y hy e
    obtain ⟨k,l,rfl,hl,er⟩ := (hg _ _).mp e
    exact m k hy (numeralInj hl ▸ er)

lemma readsTable (hw : ground W) (ho : leastInductive (rel W) o)
    {d : Set ℕ} {t : W} (ht : ∀ n, Vmem (numeral n) t.val ↔ n ∈ d) (x : Cantor) :
    D01_13.Holds Vmem o.val t.val (graph x) ↔
    ∃ y, WellFounded (Triggered d (fun i => (x i).toNat) y) := by
  have dom := omegaDigits hw ho
  obtain ⟨tr,Z⟩ := groundZF W hw
  have h := omegaUp (E := Vmem) ambient (S := W) tr ho
    (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  have nums : D01_13.Numerals Vmem o.val numeral :=
    ⟨fun i => ZFSet.notMem_empty i,fun n j => ZFSet.mem_insert_iff.trans or_comm,
      fun i => (dom _).mpr ⟨i,rfl⟩⟩
  let a := fun i => (x i).toNat
  obtain ⟨X,mX,dx⟩ := codeFunction hw ho a
  have gx : Maps Vmem (graph x) o.val o.val := by
    have eq (i j) : graphValue Vmem (graph x) i j ↔ graphValue Vmem X i j := by
      constructor
      · intro h'
        obtain ⟨k,rfl,rfl⟩ := (readGraph _ _ _).mp h'
        exact dx k
      · intro h'
        obtain ⟨k,rfl⟩ := (dom i).mp ((mX.1.1.1 i).mpr ⟨j,h'⟩)
        exact (readGraph _ _ _).mpr ⟨k,rfl,(mX.1.1.2 _ (nums.2.2 k)).unique (dx k) h'⟩
    refine ⟨⟨?_,?_⟩,fun i j e => mX.2 i j ((eq _ _).mp e)⟩
    · simp only [eq]
      exact mX.1.1
    intro z hz
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,nums.2.2 k,_,(orderedPair _ _ _).mpr rfl⟩
  rw [← testIff universeZFC ZFSet.mem_wf h nums ht gx]
  constructor
  · rintro ⟨Y,hy,b,y,db,_,G,g,w⟩
    have e : a = b := by
      funext i
      apply numeralInj.{u}
      exact (gx.1.1.2 _ (nums.2.2 i)).unique
        ((readGraph _ _ _).mpr ⟨i,rfl,rfl⟩) (db i)
    subst b
    exact ⟨y,(wfCode hw ho g).mp w⟩
  · rintro ⟨y,hy⟩
    obtain ⟨Y,mY,dy⟩ := codeFunction hw ho y
    obtain ⟨G,g,_⟩ := codeRelation.{u} (Triggered d a y)
    exact ⟨Y,mY,a,y,fun i => (readGraph _ _ _).mpr ⟨i,rfl,rfl⟩,dy,G,g,(wfCode hw ho g).mpr hy⟩

open FND05 OracleBlocks
private lemma pack {ι : Type} [Countable ι] (d : ι → Set ℕ) :
    ∃ X : Set ℕ, ∀ i, Oracle.turingLE (d i) X := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let X := {n : ℕ | ∃ i, n.unpair.1 = f i ∧ n.unpair.2 ∈ d i}
  refine ⟨X,fun i => ?_⟩
  obtain ⟨e,he⟩ := ((Generated.pr _ (Primrec₂.natPair.comp
    (Primrec.const (f i)) Primrec.id)).bind Generated.ask).uniform
  refine ⟨e,fun n => ?_⟩
  have h : Nat.pair (f i) n ∈ X ↔ n ∈ d i := by
    simp [X,hf.eq_iff]
  simp only [he,Part.bind_some,id_eq]
  by_cases hn : n ∈ d i
  · simp [Oracle.characteristic,Oracle.bit,hn,h.mpr hn]
  · simp [Oracle.characteristic,Oracle.bit,hn,mt h.mp hn]

def realGround : Prop :=
  ∀ r : ZFSet.{u}, (∀ x ∈ r, ∃ n, numeral n = x) →
    let Lr := Constructible.relativeL Vmem Absolute.canonical r
    ground Lr ∧ (∀ b, isOrdSet Vmem b → b ∈ Lr) ∧ r ∈ Lr

lemma tablesOfGround (g : realGround.{u}) : commonTables.{u} := by
  intro ι _ D hd
  have normal (i : ι) : ∃ d, ∀ x, x ∈ D i ↔
      ∃ y, WellFounded (Triggered d (fun n => (x n).toNat) y) := by
    obtain ⟨B,⟨z,hz⟩,hB⟩ := (RankSearch.cantor _).mp (hd i)
    obtain ⟨d,_,he⟩ := (RankSearch.faithful _ _).mp hz
    exact ⟨d,fun x => (hB x).trans (he _)⟩
  choose d he using normal
  obtain ⟨X,hX⟩ := pack d
  let r := ZFSet.range (fun n : X => numeral.{u} n.val)
  have nr : ∀ x ∈ r, ∃ n, numeral n = x := by
    intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨n.val,rfl⟩
  obtain ⟨hw,ord,hr⟩ := g r nr
  refine ⟨r,?_,hw,ord,?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := nr x hx
    clear hx
    induction n with
    | zero => exact ZFSet.omega_zero
    | succ n ih => exact ZFSet.omega_succ ih
  let M := Constructible.relativeL Vmem Absolute.canonical r
  intro w ho i
  let _ : Nonempty M := ⟨w⟩
  let ν := fun n => (⟨numeral n,(groundZF M hw).1 _ _ ((omegaDigits hw ho _).mpr ⟨n,rfl⟩)
    w.property⟩ : M)
  have nums : D01_13.Numerals (rel M) w ν := by
    refine ⟨fun x => ZFSet.notMem_empty x.val,?_,fun n => (omegaDigits hw ho _).mpr ⟨n,rfl⟩⟩
    intro n x
    exact ZFSet.mem_insert_iff.trans (or_comm.trans (or_congr Iff.rfl (show x.val = (ν n).val ↔ x = ν n from Subtype.val_inj)))
  have eq : {n | rel M (ν n) ⟨r,hr⟩} = X := by
    ext n
    change numeral n ∈ r ↔ n ∈ X
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨j,h⟩ => (show j.val = n from numeralInj h) ▸ j.property,
      fun h => ⟨⟨n,h⟩,rfl⟩⟩
  obtain ⟨t,ti,ht⟩ := D01_13.computeTable (rel M) (zfc hw) w ho ν nums ⟨r,hr⟩ (d i)
    (by rw [eq]; exact hX i)
  exact ⟨t,ti,fun x => (he i x).trans (readsTable hw ho (t := t) ht x).symm⟩

open Core.Constructible Core.Truth Codes
open private realModel from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible

private lemma canonicalAgreement (S : Set ZFSet.{u}) [Nonempty S]
    (hs : Core.innerModel Vmem Core.ZF S) : Agreement Vmem S Absolute.canonical := by
  have z : modelsZF (sub Vmem S) := fun σ h => hs.2.2 σ h
  have V : modelsZF Vmem.{u} := ambient
  obtain ⟨T,ht,pow⟩ := powerFragment.{u+1}
  obtain ⟨w,hi,ho,p⟩ := pow _ V S hs.1 (fun σ h => z σ (ht h))
  obtain ⟨L,hl,syn⟩ := syntaxFinite.{u+1}
  obtain ⟨D,l,r,c,I,A⟩ := syn _ V S hs.1 (fun σ h => z σ (hl h)) w hi ho
  have C : Context D Absolute.canonical := ⟨V,ho,l,r⟩
  obtain ⟨⟨⟨res,pad⟩,norm⟩,sep⟩ := sectionResourcesReal.mp (sectionResourcesZF z)
  simp only [resources,sat_inf] at res
  obtain ⟨⟨⟨pairing,sup⟩,f⟩,g⟩ := res
  have tb := tablesOfSupply (weakInside V hs.1 A) hi (by rintro (_|_); exact f; exact g)
  have pa := padSupplyReal.mp pad w hi _ A.1.empty
  exact ⟨w,hi,ho,p,⟨D,l,r,c,I,A,evaluationOfTables hs.1 C A pairing p tb⟩,
    stagesOfOperation V hs.1 hi ho sup (operationUp hs.1 C A pairing p tb pa hi norm sep)⟩


private lemma groundCanonical : realGround.{u} := by
  intro r hr
  have V : modelsZF Vmem.{u} := ambient
  let w := ZFSet.range numeral.{u}
  have hw : leastInductive Vmem w := by
    constructor
    · refine ⟨⟨_,ZFSet.mem_range_self 0,fun x => ZFSet.notMem_empty x⟩,?_⟩
      intro x hx
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨numeral (i+1),ZFSet.mem_range.mpr ⟨i+1,rfl⟩,
        fun t => ZFSet.mem_insert_iff.trans or_comm⟩
    intro b hb x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    clear hx
    induction i with
    | zero =>
      obtain ⟨z,hz,he⟩ := hb.1
      change Vmem ∅ b
      exact ((ZFSet.eq_empty z).mpr he) ▸ hz
    | succ i ih =>
      obtain ⟨y,hy,hs⟩ := hb.2 _ ih
      have e : y = numeral (i+1) :=
        ZFSet.ext fun t => (hs t).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
      exact e ▸ hy
  obtain ⟨D,l,rep,_⟩ := canonicalWorks V hw
  have C : Context D Absolute.canonical := ⟨V,hw,l,rep⟩
  obtain ⟨m,mem⟩ := realModel C canonicalAgreement (r := r)
    (fun x hx => ZFSet.mem_range.mpr (hr x hx))
  refine ⟨Or.inr ?_,fun b h => m.2.1 b ((Reflection.ordIff Vmem b).mpr h),mem⟩
  obtain ⟨c,_,eq⟩ := Verify.towerOf (hierarchyLaws C false true r)
  change Core.classSet Vmem c = Constructible.relativeL Vmem Absolute.canonical r at eq
  exact ⟨c,eq.symm,(definableInnerModel_iff Vmem Core.ZFC c).mpr (by rw [eq]; exact m)⟩

private lemma memNumeral {z : ZFSet.{u}} {n : ℕ} :
    z ∈ numeral n ↔ ∃ i : Fin n, numeral i.val = z := by
  induction n with
  | zero => simp [numeral]
  | succ n ih =>
    rw [numeral,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨Fin.last _,rfl⟩
      · exact ⟨i.castSucc,rfl⟩
    · rintro ⟨i,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with h|h
      · exact Or.inl (congrArg numeral h)
      · exact Or.inr ⟨⟨i,h⟩,rfl⟩

private lemma bitEq {b c : Bool} (e : numeral.{u} b.toNat = numeral c.toNat) : b = c := by
  have h := numeralInj e
  cases b <;> cases c <;> simp_all

private lemma memTwo (hw : ground W) (ha : Two (rel W) a) (z : ZFSet.{u}) :
    z ∈ a.val ↔ ∃ b : Bool, numeral b.toNat = z := by
  obtain ⟨e,he,b,hb,ha'⟩ := ha
  have tr := (groundZF W hw).1
  have ez : e.val = numeral 0 := (ZFSet.eq_empty _).mpr (voidUp tr he)
  have eb : b.val = numeral 1 := by
    apply ZFSet.ext
    intro t
    rw [← show insert e.val e.val = numeral 1 by rw [ez]; rfl,ZFSet.mem_insert_iff]
    exact (nextUp tr hb t).trans or_comm
  constructor
  · intro hz
    rcases (nextUp tr ha' z).mp hz with h | h
    · rcases (nextUp tr hb z).mp h with h'|h'
      · exact (voidUp tr he z h').elim
      · exact ⟨false,ez.symm.trans h'.symm⟩
    · exact ⟨true,eb.symm.trans h.symm⟩
  · rintro ⟨b',rfl⟩
    apply (nextUp tr ha' _).mpr
    cases b'
    · exact Or.inl ((nextUp tr hb _).mpr (Or.inr ez.symm))
    · exact Or.inr eb.symm

private abbrev Bits (n : ℕ) := Fin n → Bool
private def cutBits (x : Cantor) (n : ℕ) : Bits n := fun i => x i.val
private def extendBits {n : ℕ} (b : Bits n) : Cantor :=
  fun i => if h : i < n then b ⟨i,h⟩ else false

private noncomputable def seg {n : ℕ} (b : Bits n) : ZFSet.{u} :=
  ZFSet.range (fun i : Fin n => ZFSet.pair (numeral i.val) (numeral (b i).toNat))

private lemma segRead {n : ℕ} (b : Bits n) (x y : ZFSet.{u}) :
    graphValue Vmem (seg b) x y ↔ ∃ i : Fin n, numeral i.val = x ∧ numeral (b i).toNat = y := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨i,ZFSet.pair_inj.mp ((orderedPair _ _ _).mp h).symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,(orderedPair _ _ _).mpr rfl⟩

private lemma segFinite (hw : ground W) (ha : Two (rel W) a) {n : ℕ} (b : Bits n) :
    finiteSeq Vmem a.val (numeral n) (seg b) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro x
    change x ∈ numeral n ↔ _
    simp only [memNumeral,segRead]
    exact ⟨fun ⟨i,h⟩ => ⟨_,i,h,rfl⟩,fun ⟨_,i,h,_⟩ => ⟨i,h⟩⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := memNumeral.mp hj
    refine ⟨_,(segRead _ _ _).mpr ⟨i,rfl,rfl⟩,?_⟩
    intro y hy
    obtain ⟨k,hk,rfl⟩ := (segRead _ _ _).mp hy
    rw [Fin.ext (numeralInj hk)]
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,memNumeral.mpr ⟨i,rfl⟩,_,(orderedPair _ _ _).mpr rfl⟩
  · intro j y hy
    obtain ⟨i,_,rfl⟩ := (segRead _ _ _).mp hy
    exact (memTwo hw ha _).mpr ⟨_,rfl⟩

private lemma segOnto (hw : ground W) (ha : Two (rel W) a) {n : ℕ} {s : ZFSet.{u}}
    (hs : finiteSeq Vmem a.val (numeral n) s) : ∃ b : Bits n, seg b = s := by
  have dig (i : Fin n) : ∃ b : Bool, graphValue Vmem s (numeral i.val) (numeral b.toNat) := by
    obtain ⟨y,hy⟩ := (hs.1.1.1 _).mp (memNumeral.mpr ⟨i,rfl⟩)
    obtain ⟨b,rfl⟩ := (memTwo hw ha _).mp (hs.2 _ _ hy)
    exact ⟨b,hy⟩
  choose b hb using dig
  refine ⟨b,ZFSet.ext fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨z,hz,e⟩ := hb i
    rw [(orderedPair _ _ _).mp e]
    exact hz
  · intro hz
    obtain ⟨x,hx,y,e⟩ := hs.1.2 z hz
    obtain ⟨i,rfl⟩ := memNumeral.mp hx
    have ey := (hs.1.1.2 _ hx).unique (hb i) ⟨z,hz,e⟩
    subst y
    exact ZFSet.mem_range.mpr ⟨i,(orderedPair _ _ _).mp e⟩

private lemma segIncl {n : ℕ} (b : Bits n) (x : Cantor) :
    incl Vmem (seg.{u} b) (graph x) ↔ cutBits x n = b := by
  constructor
  · intro h
    funext i
    have hh : graphValue Vmem (graph.{u} x) (numeral i.val) (numeral (b i).toNat) := by
      obtain ⟨z,hz,e⟩ := (segRead.{u} b _ _).mpr ⟨i,rfl,rfl⟩
      exact ⟨z,h _ hz,e⟩
    obtain ⟨j,hj,e⟩ := (readGraph _ _ _).mp hh
    exact bitEq ((numeralInj hj) ▸ e : numeral.{u} (x i.val).toNat = numeral (b i).toNat)
  · rintro rfl z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.mem_range.mpr ⟨i.val,rfl⟩

private lemma cutExtend {n : ℕ} (b : Bits n) : cutBits (extendBits b) n = b := by
  funext i
  simp [cutBits,extendBits]

private lemma segInj {n : ℕ} : Function.Injective (@seg.{u} n) := by
  intro b c h
  have g := (segIncl.{u} b _).mpr (cutExtend b)
  rw [h,segIncl,cutExtend] at g
  exact g

private lemma cutCylinder (x : Cantor) (n : ℕ) :
    {y | cutBits y n = cutBits x n} = PiNat.cylinder x n := by
  ext y
  rw [PiNat.mem_cylinder_iff]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h _ i.isLt⟩

private lemma cutOpen {n : ℕ} (b : Bits n) : IsOpen {x | cutBits x n = b} := by
  have h := PiNat.isOpen_cylinder (fun _ => Bool) (extendBits b) n
  rwa [← cutCylinder,cutExtend] at h

private lemma prefixIncl (x : Cantor) {n k : ℕ} (h : n ≤ k) :
    incl Vmem (seg.{u} (cutBits x n)) (seg (cutBits x k)) := by
  intro z hz
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
  exact ZFSet.mem_range.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt h⟩,rfl⟩

private lemma wordBits (hw : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) {s} (hs : GroundCodes.Word Vmem o.val a.val s) :
    ∃ n, ∃ b : Bits n, seg b = s := by
  obtain ⟨k,hk,h⟩ := hs
  obtain ⟨n,rfl⟩ := (omegaDigits hw ho _).mp hk
  exact ⟨n,segOnto hw ha h⟩

private lemma denseOpen (hw : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) {U} (ht : OpenTable Vmem o.val a.val U)
    (hd : DenseTable Vmem o.val a.val U) :
    IsMeagre {x : Cantor | ¬ Inside Vmem U (graph x)} := by
  let T := {x : Cantor | Inside Vmem U (graph x)}
  have op : IsOpen T := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨s,hs,h⟩
    obtain ⟨n,b,rfl⟩ := wordBits hw ho ha (ht s hs)
    exact ⟨_, fun y hy => ⟨_,hs,(segIncl b y).mpr hy⟩,cutOpen b,(segIncl b x).mp h⟩
  have de : Dense T := by
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨x,hx⟩
    obtain ⟨_,⟨z,n,rfl⟩,_,sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hv
    obtain ⟨t,wt,inc,s,hs,hst⟩ := hd (seg (cutBits z n))
      ⟨_,(omegaDigits hw ho _).mpr ⟨n,rfl⟩,segFinite hw ha _⟩
    obtain ⟨k,b,rfl⟩ := wordBits hw ho ha wt
    have e := (segIncl.{u} b _).mpr (cutExtend b)
    refine ⟨extendBits b,sub ?_,s,hs,fun j hj => e _ (hst j hj)⟩
    rw [← cutCylinder]
    exact (segIncl.{u} _ _).mp (fun j hj => e _ (inc j hj))
  exact (show IsNowhereDense Tᶜ by
    rw [IsNowhereDense,op.isClosed_compl.closure_eq,interior_compl,de.closure_eq,compl_univ]).isMeagre

private lemma categoryPositive (hw : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) {c : Code W}
    (hp : Positive Vmem o.val a.val .meager (liftCode c)) :
    ¬ IsMeagre (realization o c) := by
  rintro hm
  obtain ⟨s,hs,f,hf,sub⟩ := hp
  obtain ⟨n,b,rfl⟩ := wordBits hw ho ha hs
  have ex (i : ℕ) := hf.1.1.2 _ ((omegaDigits hw ho _).mpr ⟨i,rfl⟩)
  choose U hu uniq using ex
  have sm (i : ℕ) : IsMeagre {x : Cantor | ¬ Inside Vmem (U i) (graph x)} := by
    obtain ⟨ht,hd⟩ := hf.2 _ ((omegaDigits hw ho _).mpr ⟨i,rfl⟩) _ (hu i)
    exact denseOpen hw ho ha ht hd
  apply not_isMeagre_of_isOpen (cutOpen b) ⟨extendBits b,cutExtend b⟩
  apply IsMeagre.mono _ (hm.union (isMeagre_iUnion sm))
  intro x hx
  by_cases h : Covered Vmem o.val .meager f (graph x)
  · obtain ⟨j,hj,V,hv,hn⟩ := h
    obtain ⟨i,rfl⟩ := (omegaDigits hw ho _).mp hj
    rw [uniq i V hv] at hn
    exact Or.inr (mem_iUnion.mpr ⟨i,hn⟩)
  exact Or.inl (sub _ (graphBinary hw ho ha x) ((segIncl _ _).mpr hx) h)

private lemma cutMass {k : ℕ} (b : Bits k) :
    coin.real {x | cutBits x k = b} = (1/2 : ℝ)^k := by
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let μ := bernoulliMeasure true false p
  have m (i : Bool) : μ.real {i} = 1/2 := by
    cases i <;> rw [bernoulliMeasure_real_apply p (measurableSet_singleton _)] <;>
      norm_num [p]
  have e : {x | cutBits x k = b} = PiNat.cylinder (extendBits b) k := by
    rw [← cutCylinder,cutExtend]
  rw [e,PiNat.cylinder_eq_pi,measureReal_def]
  unfold coin
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),ENNReal.toReal_prod]
  exact (Finset.prod_congr rfl (fun i _ => m (extendBits b i))).trans (by simp)

private abbrev Available (U : ZFSet.{u}) (k : ℕ) :=
  {b : Bits k // ¬ Inside Vmem U (seg b)}

private lemma countAvailable (hw : ground W) (ha : Two (rel W) a)
    (U : ZFSet.{u}) (n k : ℕ) [Fintype (Available U k)]
    (h : Fits Vmem (finiteSeq Vmem a.val (numeral k))
      (Copies Vmem a.val (numeral n) (fun t =>
        finiteSeq Vmem a.val (numeral k) t ∧ ¬ Inside Vmem U t))) :
    2^k ≤ 2^n * Fintype.card (Available U k) := by
  obtain ⟨f,hf,inj⟩ := h
  have send (b : Bits k) : ∃ p : Bits n × Available U k,
      graphValue Vmem f (seg b) (ZFSet.pair (seg p.1) (seg p.2.val)) := by
    obtain ⟨z,⟨s,hs,t,⟨ht,a'⟩,hz⟩,e⟩ := hf _ (segFinite hw ha b)
    obtain ⟨v,rfl⟩ := segOnto hw ha hs
    obtain ⟨w,rfl⟩ := segOnto hw ha ht
    exact ⟨(v,⟨w,a'⟩),((orderedPair _ _ _).mp hz).symm ▸ e⟩
  choose g hg using send
  have ig : Function.Injective g := by
    intro b c e
    have hb := hg b
    rw [e] at hb
    exact segInj (inj _ _ _ (segFinite hw ha b) (segFinite hw ha c) hb (hg c))
  simpa only [Fintype.card_prod,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    using Fintype.card_le_of_injective g ig

/-- The surviving length-k cylinders have total mass at least 2⁻ⁿ
by the injection in Thick. Their decreasing intersection avoids U. -/
private lemma nullPositive (hw : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) {c : Code W}
    (hp : Positive Vmem o.val a.val .null (liftCode c)) :
    coin (realization o c) ≠ 0 := by
  classical
  obtain ⟨U,tab,⟨m,hm,th⟩,sub⟩ := hp
  obtain ⟨n,rfl⟩ := (omegaDigits hw ho _).mp hm
  let E := fun k : ℕ => {x : Cantor | ¬ Inside Vmem U (seg (cutBits x k))}
  have anti : Antitone E := by
    intro i j hij x hx
    rintro ⟨s,hs,inc⟩
    exact hx ⟨s,hs,fun z hz => prefixIncl x hij _ (inc z hz)⟩
  have eq (k : ℕ) : E k = ⋃ b : Available U k, {x | cutBits x k = b.val} := by
    ext x
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨⟨_,h⟩,rfl⟩
    · rintro ⟨b,h⟩
      change cutBits x k = b.val at h
      change ¬ Inside Vmem U (seg (cutBits x k))
      rw [h]
      exact b.property
  have meas (k : ℕ) : MeasurableSet (E k) := by
    rw [eq]
    exact MeasurableSet.iUnion fun b => (cutOpen b.val).measurableSet
  have lower (k : ℕ) : (1/2 : ℝ)^n ≤ coin.real (E k) := by
    have cnt := countAvailable hw ha U n k (th _ ((omegaDigits hw ho _).mpr ⟨k,rfl⟩))
    have cr : (2:ℝ)^k ≤ 2^n * (Fintype.card (Available U k) : ℝ) := by exact_mod_cast cnt
    rw [eq,measureReal_iUnion_fintype (μ := coin)
      (f := fun b : Available U k => {x | cutBits x k = b.val}) _
      (fun b => (cutOpen b.val).measurableSet) (fun _ => measure_ne_top _ _)]
    · simp only [cutMass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_pow,one_pow,
        ← mul_div_assoc,mul_one]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        rw [one_mul,mul_comm (Fintype.card (Available U k) : ℝ)]
        exact cr)
    · intro b d h
      exact Set.disjoint_left.mpr fun x hb hd => h (Subtype.ext
        ((show cutBits x k = b.val from hb).symm.trans hd))
  have ss : (⋂ k, E k) ⊆ realization o c := by
    intro x hx
    apply sub _ (graphBinary hw ho ha x)
    rintro ⟨s,hs,inc⟩
    obtain ⟨k,b,rfl⟩ := wordBits hw ho ha (tab s hs)
    exact mem_iInter.mp hx k ⟨_,hs,by rw [(segIncl _ _).mp inc]; exact fun _ h => h⟩
  have lim := tendsto_measure_iInter_atTop (μ := coin)
    (fun k => (meas k).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  have bound := ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim)
    (b := (1/2 : ℝ)^n) (Eventually.of_forall lower)
  intro hz
  rw [measure_mono_null ss hz,ENNReal.toReal_zero] at bound
  exact (not_lt_of_ge bound) (by positivity)

lemma reflectSmall : smallReflection.{u} := by
  intro M hw w b ho ha c hc I hs
  let _ : Nonempty M := ⟨w⟩
  obtain ⟨tr,Z⟩ := groundZF M hw
  have model : SetTheory.transitiveModel Vmem M Core.ZFC :=
    ⟨⟨w.val,w.property⟩,tr,zfc hw⟩
  have vo := omegaUp (E := Vmem) ambient (S := M) tr ho
    (fun n hn => ((omegaOrder _ Z w ho).2 n hn).2.2.1)
  have va : Two Vmem b.val := by
    obtain ⟨x,hx,y,hy,hb⟩ := ha
    exact ⟨_,voidUp tr hx,_,nextUp tr hy,nextUp tr hb⟩
  have vc := (interpretation _ universeZFC M model w ho c).1.mp hc
  apply (ideals _ universeZFC M model w b ho ha c hc I).1.mpr
  by_contra hn
  have pos := (GroundCodes.regularity _ universeZFC _ _ vo va _ vc I).mp hn
  cases I
  · exact nullPositive hw ho ha (c := c) pos hs
  · exact categoryPositive hw ho ha (c := c) pos hs

theorem delta_conditional (wit : BorelWitness.Expected.witness.{u}) : Expected.delta.{u} :=
  deltaReduction wit (tablesOfGround groundCanonical) reflectSmall

theorem sigma_conditional (wit : BorelWitness.Expected.witness.{u}) : Expected.sigma.{u} :=
  sigmaReduction wit (tablesOfGround groundCanonical) reflectSmall

theorem delta : Expected.delta.{u} :=
  delta_conditional.{u} BorelWitness.witness.{u}

theorem flips : Expected.flips := flips_conditional

theorem pieces : Expected.pieces := pieces_conditional

theorem sigma : Expected.sigma.{u} :=
  sigma_conditional.{u} BorelWitness.witness.{u}

theorem zeroOne : Expected.zeroOne := zeroOne_conditional

end PC2D1.FND06.GenericPieces
