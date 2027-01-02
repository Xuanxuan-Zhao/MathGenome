import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_06
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GenericObstruction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BinaryTransport
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelForcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GenericObstruction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GenericPieces
namespace PC2D1.FND06.D01_06
open FND05.SequenceTrees GenericPieces GroundCodes Projective MeasureTheory Set
open scoped symmDiff
attribute [local instance] cantorPolish

theorem sameCoin : coin = Binary.coin := by
  unfold coin Binary.coin Binary.bitLaw
  apply congrArg Measure.infinitePi
  funext i
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have h : unitInterval.symm p = p := by
    ext
    norm_num [p]
  change ProbabilityTheory.bernoulliMeasure true false p =
    ProbabilityTheory.bernoulliMeasure false true p
  rw [ProbabilityTheory.bernoulliMeasure_def, ProbabilityTheory.bernoulliMeasure_def, h, add_comm]

open Binary (binary bad)

open Classical in
noncomputable def decode (y : ℝ) : Cantor :=
  fun n => if y ∈ binary '' {x : Cantor | x n = true} then true else false

lemma measurable_decode : Measurable decode := by
  apply Measurable.of_eval
  intro n
  exact Measurable.ite (Binary.image_borel
    ((measurableSet_singleton true).preimage (measurable_pi_apply n)))
    measurable_const measurable_const

lemma decode_binary {x : Cantor} (hx : x ∉ bad) : decode (binary x) = x := by
  funext n
  have h : binary x ∈ binary '' {y : Cantor | y n = true} ↔ x n = true := by
    constructor
    · rintro ⟨y,hy,e⟩
      rw [Binary.unique hx e.symm]
      exact hy
    · exact fun h => ⟨x,h,rfl⟩
  simp [decode,h]

lemma pull_decode (I : Ideal) (A : Set Cantor) (h : lineRegular I (decode ⁻¹' A)) :
    regular I A := by
  have sub (b : Set ℝ) : A ∆ (binary ⁻¹' b) ⊆
      (binary ⁻¹' ((decode ⁻¹' A) ∆ b)) ∪ bad := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inr hb
    left
    simpa only [Set.symmDiff_def,mem_preimage,mem_union,mem_sdiff,decode_binary hb] using hx
  cases I with
  | null =>
    obtain ⟨b,hb,e⟩ := h
    refine ⟨_,hb.preimage Binary.cont.measurable,?_⟩
    change coin _ = 0
    rw [sameCoin]
    exact measure_mono_null (sub b)
      (measure_union_null (Binary.pre_null e) (Binary.bad_count.measure_zero _))
  | meager =>
    obtain ⟨b,hb,e⟩ := h
    exact ⟨_,hb.preimage Binary.cont.measurable,
      ((Binary.pre_meagre e).union Binary.bad_meagre).mono (sub b)⟩

lemma patchLine (I : Ideal) (A : Set ℝ)
    (h : ∀ z : ℤ, regular I ((fun x => (z : ℝ) + binary x) ⁻¹' A)) :
    lineRegular I A := by
  cases I with
  | null =>
    apply (Binary.lineTransport A).1.mpr
    intro z
    rw [← sameCoin]
    exact h z
  | meager => exact (Binary.lineTransport A).2.mpr h

theorem transfer_conditional : Expected.transfer := by
  intro I
  refine ⟨⟨fun h A hA => pull_decode I A (h _ (D01_01.delta_preimage 2 measurable_decode hA)),
    fun h A hA => patchLine I A fun z => h _ (D01_01.delta_preimage 2
      (measurable_const.add Binary.cont.measurable) hA)⟩,
    ⟨fun h A hA => pull_decode I A (h _ (D01_01.sigma_preimage 2 measurable_decode hA)),
    fun h A hA => patchLine I A fun z => h _ (D01_01.sigma_preimage 2
      (measurable_const.add Binary.cont.measurable) hA)⟩⟩

open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Omega ForceData ForceAtomic
open private realModel from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

open LevelCertificates (V vn RealCode)
open Core.Truth Core.Constructible Codes

lemma numeral_vn (n : ℕ) : GenericPieces.numeral n = vn n := by
  induction n with
  | zero =>
    apply ZFSet.ext
    intro x
    rw [GenericPieces.numeral, vn, ZFSet.mem_range]
    simp
  | succ n ih =>
    rw [GenericPieces.numeral, ih]
    apply ZFSet.ext
    intro x
    have mem (k : ℕ) : x ∈ vn k ↔ ∃ i < k, vn i = x := by
      rw [vn, ZFSet.mem_range]
      exact ⟨fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩,fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩⟩
    rw [ZFSet.mem_insert_iff,mem,mem]
    constructor
    · rintro (rfl | ⟨i,h,e⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,h,e⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
      · exact Or.inl e.symm
      · exact Or.inr ⟨i,l,e⟩

lemma omega_eq : ZFSet.omega = ZFSet.range GenericPieces.numeral.{0} := by
  have eq (n : ℕ) : ZFSet.mk (PSet.ofNat n) = GenericPieces.numeral.{0} n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [GenericPieces.numeral, ← ih]; rfl
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_range]
  constructor
  · induction x using Quotient.inductionOn with
    | _ a =>
      rintro ⟨⟨n⟩,h⟩
      exact ⟨n, (eq n).symm.trans (ZFSet.sound h).symm⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact ZFSet.omega_zero
    | succ n ih => exact ZFSet.omega_succ ih

lemma omegaLeast : leastInductive Vmem (ZFSet.omega : V) := by
  rw [omega_eq]
  refine ⟨⟨⟨GenericPieces.numeral 0,ZFSet.mem_range_self 0,ZFSet.notMem_empty⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨GenericPieces.numeral (n+1),ZFSet.mem_range_self (n+1),fun _ => ZFSet.mem_insert_iff.trans or_comm⟩
  · intro a ha x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    clear hx
    induction n with
    | zero =>
      obtain ⟨z,hz,h⟩ := ha.1
      exact (show z = GenericPieces.numeral 0 from ZFSet.ext fun t =>
        iff_of_false (h t) (ZFSet.notMem_empty t)) ▸ hz
    | succ n ih =>
      obtain ⟨y,hy,h⟩ := ha.2 _ ih
      have e : y = GenericPieces.numeral (n+1) := ZFSet.ext fun t =>
        (h t).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
      exact e ▸ hy

private lemma canonicalAgreement (S : Set V) [Nonempty S]
    (K : Core.innerModel Vmem Core.ZF S) : Agreement Vmem S canonical := by
  have H : modelsZF Vmem.{0} := ambient
  obtain ⟨_,ht,t⟩ := powerFragment.{1}
  obtain ⟨o,hi,ho,p⟩ := t Vmem H S K.1 (fun σ h => K.2.2 σ (ht h))
  obtain ⟨_,hl,l⟩ := syntaxFinite.{1}
  obtain ⟨D,lw,rep,cs,I,A⟩ := l Vmem H S K.1 (fun σ h => K.2.2 σ (hl h)) o hi ho
  have C : Context D canonical := ⟨H,ho,lw,rep⟩
  obtain ⟨⟨⟨res,pad⟩,norm⟩,sep⟩ := sectionResourcesReal.mp (sectionResourcesZF K.2.2)
  simp only [resources,sat_inf] at res
  obtain ⟨⟨⟨pairing,sup⟩,f⟩,g⟩ := res
  have tb := tablesOfSupply (weakInside H K.1 A) hi (by rintro (_|_); exact f; exact g)
  have pa := padSupplyReal.mp pad o hi _ A.1.empty
  exact ⟨o,hi,ho,p,⟨D,lw,rep,cs,I,A,evaluationOfTables K.1 C A pairing p tb⟩,
    stagesOfOperation H K.1 hi ho sup (operationUp K.1 C A pairing p tb pa hi norm sep)⟩


lemma model_world (r : V) (hr : r ⊆ ZFSet.omega) : Core.innerModel Vmem Core.ZFC (world r) ∧ ForceData.ground (world r) := by
  have H : modelsZF Vmem.{0} := ambient
  obtain ⟨D,l,rep,_⟩ := canonicalWorks H omegaLeast
  have C : Context D canonical := ⟨H,omegaLeast,l,rep⟩
  have k := (realModel C canonicalAgreement (r := r) (fun _ h => hr h)).1
  obtain ⟨c,_,e⟩ := Verify.towerOf (hierarchyLaws C false true r)
  refine ⟨k,Or.inr ⟨c,e.symm,(definableInnerModel_iff Vmem Core.ZFC c).mpr ?_⟩⟩
  change Core.innerModel Vmem Core.ZFC (JointFoundations.FND02.classSet Vmem c)
  rw [e]
  exact k

open BorelForcing
open private universeZFC zfc from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra

lemma coordinates {W : Set V} (h : ForceData.ground W)
    {o a : W} (ho : leastInductive (rel W) o) (ha : Two (rel W) a) :
    o.val = ZFSet.omega ∧ a.val = GenericPieces.numeral 2 := by
  let : Nonempty W := ⟨o⟩
  obtain ⟨d,Z⟩ := groundZF W h
  have hw := omegaUp (E := Vmem) ambient (S := W) d (o := o) ho
    (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  refine ⟨ZFSet.ext fun t => ⟨hw.2 _ omegaLeast.1 t,omegaLeast.2 _ hw.1 t⟩,?_⟩
  obtain ⟨z,hz,b,hb,e⟩ := ha
  have tr : Down Vmem W := d
  have zero : z.val = ∅ := ZFSet.ext fun t =>
    iff_of_false (voidUp tr hz t) (ZFSet.notMem_empty t)
  have succ {i j : W} (hij : nextSet (rel W) i j) : j.val = insert i.val i.val :=
    ZFSet.ext fun t => (nextUp tr hij t).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
  rw [succ e,succ hb,zero]
  rfl

lemma pair_spec (i j : V) : kuratowski Vmem i j (ZFSet.pair i j) := by
  exact ⟨{i},fun t => by simp [Vmem],{i,j},fun _ => ZFSet.mem_pair,fun _ => ZFSet.mem_pair⟩

lemma graphSeq (x : Cantor) :
    finiteSeq Vmem (GenericPieces.numeral 2 : V) ZFSet.omega (GenericPieces.graph x) := by
  let N := GenericPieces.numeral.{0}
  have val (i y : V) : graphValue Vmem (GenericPieces.graph x) i y ↔
      ∃ n, N n = i ∧ N (x n).toNat = y := by
    constructor
    · rintro ⟨p,hp,k⟩
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hp
      exact ⟨n,ZFSet.pair_inj.mp ((pairExists Vmem ambient _ _).unique k (pair_spec i y))⟩
    · rintro ⟨n,rfl,rfl⟩
      exact ⟨_,ZFSet.mem_range_self n,pair_spec _ _⟩
  rw [omega_eq]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    exact ⟨fun hi => (ZFSet.mem_range.mp hi).elim fun n e =>
      ⟨_,(val _ _).mpr ⟨n,e,rfl⟩⟩,fun ⟨y,h⟩ =>
      ZFSet.mem_range.mpr ((val i y).mp h |>.imp fun _ e => e.1)⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hi
    refine ⟨_,(val _ _).mpr ⟨n,rfl,rfl⟩,?_⟩
    intro y hy
    obtain ⟨m,e,rfl⟩ := (val _ _).mp hy
    have lt {i j : ℕ} (l : i < j) : N i ∈ N j := by
      rw [show N j = vn j from numeral_vn j,vn,ZFSet.mem_range]
      exact ⟨⟨i,l⟩,(numeral_vn i).symm⟩
    rcases lt_trichotomy m n with l|rfl|l
    · exact (ZFSet.mem_irrefl _ (show N n ∈ N n by simpa only [show N m = N n from e] using lt l)).elim
    · rfl
    · exact (ZFSet.mem_irrefl _ (show N n ∈ N n by simpa only [show N m = N n from e] using lt l)).elim
  · intro p hp
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨_,ZFSet.mem_range_self n,_,pair_spec _ _⟩
  · intro i y h
    obtain ⟨n,_,rfl⟩ := (val _ _).mp h
    cases x n <;> simp [Vmem,N,GenericPieces.numeral]

lemma worldCoordinates (r : V) (hr : r ⊆ ZFSet.omega) :
    ∃ o a : world r, leastInductive (rel (world r)) o ∧ Two (rel (world r)) a := by
  obtain ⟨K,h⟩ := model_world r hr
  let : Nonempty (world r) := ⟨⟨_,K.2.1 _ ((JointFoundations.FND02.Reflection.ordIff _ _).mpr
    (Verify.omegaOrd ambient omegaLeast))⟩⟩
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists _ (groundZF _ h).2
  obtain ⟨z,hz,v⟩ := ho.1.1
  obtain ⟨b,hb,t⟩ := ho.1.2 _ hz
  obtain ⟨a,_,s⟩ := ho.1.2 _ hb
  exact ⟨o,a,ho,z,v,b,t,s⟩

theorem forcingTest_conditional : Expected.forcingTest := by
  intro I r hr
  obtain ⟨o,a,ho,ha⟩ := worldCoordinates r hr
  have h := (model_world r hr).2
  let : Nonempty (world r) := ⟨o⟩
  obtain ⟨B,pres,_,_,_,cyl,corr⟩ := borelForcing _ h o a ho ha I
  refine ⟨o,a,ho,ha,B,pres,cyl,corr,?_⟩
  intro x
  obtain ⟨eo,ea⟩ := coordinates h ho ha
  constructor
  · rintro ⟨w,b,hw,hb,hx⟩
    obtain ⟨ew,eb⟩ := coordinates h hw hb
    have e : w = o := Subtype.ext (ew.trans eo.symm)
    have f : b = a := Subtype.ext (eb.trans ea.symm)
    subst w b
    exact corr.1 _ hx
  · rintro ⟨G,⟨hg,read⟩,_⟩
    obtain ⟨y,⟨hy,ry,_⟩,_⟩ := (corr.2 G hg).2.2
    have seq : finiteSeq Vmem a.val o.val (GenericPieces.graph x) := by
      rw [ea,eo]
      exact graphSeq x
    have e : GenericPieces.graph x = y := ZFSet.ext fun z =>
      (recoverReal h ho cyl seq read z).trans (recoverReal h ho cyl hy.1 ry z).symm
    exact ⟨o,a,ho,ha,e.symm ▸ hy⟩

namespace Words
open PiNat
abbrev N := GenericPieces.numeral.{0}
abbrev Wd (k : ℕ) := Fin k → Bool

lemma memN {x : V} {k : ℕ} : x ∈ N k ↔ ∃ i : Fin k, N i = x := by
  simp only [N,numeral_vn]
  conv => lhs; rw [vn,ZFSet.mem_range]

lemma injN : Function.Injective N := by
  intro i j e
  rcases lt_trichotomy i j with h|rfl|h
  · exact (ZFSet.mem_irrefl _ (memN.mpr ⟨⟨i,h⟩,e⟩ : N j ∈ N j)).elim
  · rfl
  · exact (ZFSet.mem_irrefl _ (memN.mpr ⟨⟨j,h⟩,e.symm⟩ : N i ∈ N i)).elim

noncomputable def word {k : ℕ} (w : Wd k) :=
  ZFSet.range fun i : Fin k => ZFSet.pair (N i) (N (w i).toNat)

lemma pairVal {f i y : V} : graphValue Vmem f i y ↔ ZFSet.pair i y ∈ f := by
  exact ⟨fun ⟨p,h,k⟩ => ((pairExists Vmem ambient _ _).unique k (pair_spec i y)) ▸ h,
    fun h => ⟨_,h,pair_spec _ _⟩⟩

variable {k l : ℕ}

lemma value (w : Wd k) (i : Fin k) (y : V) :
    graphValue Vmem (word w) (N i) y ↔ N (w i).toNat = y := by
  rw [pairVal,word,ZFSet.mem_range]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨e,t⟩ := ZFSet.pair_inj.mp h
    rwa [show j = i from Fin.ext (injN e)] at t
  · rintro rfl
    exact ⟨i,rfl⟩

lemma validWord (w : Wd k) : finiteSeq Vmem (N 2) (N k) (word w) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := memN.mp hx
      exact ⟨_,(value w i _).mpr rfl⟩
    · rintro ⟨y,h⟩
      obtain ⟨i,e⟩ := ZFSet.mem_range.mp (pairVal.mp h)
      exact memN.mpr ⟨i,(ZFSet.pair_inj.mp e).1⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := memN.mp hx
    exact ⟨_,(value w i _).mpr rfl,fun _ h => ((value w i _).mp h).symm⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨_,memN.mpr ⟨i,rfl⟩,_,pair_spec _ _⟩
  · intro x y h
    obtain ⟨i,e⟩ := ZFSet.mem_range.mp (pairVal.mp h)
    rw [← (ZFSet.pair_inj.mp e).2]
    cases w i <;> simp [Vmem,N,GenericPieces.numeral]

lemma allWords {s : V} (h : finiteSeq Vmem (N 2) (N k) s) : ∃ w : Wd k, word w = s := by
  have digit (i : Fin k) : ∃ b : Bool, graphValue Vmem s (N i) (N b.toNat) := by
    obtain ⟨y,hy⟩ := (h.1.1.1 _).mp (memN.mpr ⟨i,rfl⟩)
    obtain ⟨j,rfl⟩ := memN.mp (h.2 _ _ hy)
    fin_cases j
    · exact ⟨false,hy⟩
    · exact ⟨true,hy⟩
  choose w hw using digit
  refine ⟨w,ZFSet.ext fun p => ?_⟩
  rw [word,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact pairVal.mp (hw i)
  · intro hp
    obtain ⟨x,hx,y,hy⟩ := h.1.2 _ hp
    obtain ⟨i,rfl⟩ := memN.mp hx
    have e := (h.1.1.2 _ hx).unique (hw i) (show graphValue Vmem s _ y from ⟨_,hp,hy⟩)
    exact ⟨i,(pairExists Vmem ambient _ _).unique (pair_spec _ _) (e.symm ▸ hy)⟩

def extend (w : Wd k) : Cantor := fun i => if h : i < k then w ⟨i,h⟩ else false
def takeBits (x : Cantor) (k : ℕ) : Wd k := fun i => x i

lemma word_incl (w : Wd k) (x : Cantor) :
    incl Vmem (word w) (GenericPieces.graph x) ↔ takeBits x k = w := by
  constructor
  · intro h
    funext i
    obtain ⟨j,e⟩ := ZFSet.mem_range.mp (h _ (ZFSet.mem_range_self (f :=
      fun t : Fin k => ZFSet.pair (N t) (N (w t).toNat)) i))
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
    have t : j = i := injN a
    subst j
    have u := injN b
    change x i = w i
    cases hx : x i <;> cases hw : w i <;> simp_all
  · rintro rfl p hp
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hp
    exact ZFSet.mem_range_self (f := fun j => ZFSet.pair (N j) (N (x j).toNat)) i.val

lemma takeExtend (w : Wd k) : takeBits (extend w) k = w := by
  funext i
  simp [takeBits,extend]

lemma injWord : Function.Injective (word (k := k)) := by
  intro u v h
  have e := (word_incl u (extend u)).mpr (takeExtend u)
  rw [h,word_incl,takeExtend] at e
  exact e

lemma prefixIncl {x : Cantor} (h : k ≤ l) :
    incl Vmem (word (takeBits x k)) (word (takeBits x l)) := by
  intro p hp
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hp
  exact ZFSet.mem_range.mpr ⟨i.castLE h,rfl⟩

def opened (U : V) : Set Cantor := {x | Inside Vmem U (GenericPieces.graph x)}

lemma take_iff (x y : Cantor) :
    takeBits y k = takeBits x k ↔ y ∈ PiNat.cylinder x k := by
  rw [PiNat.mem_cylinder_iff]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.isLt⟩

lemma ofWord {s : V} (h : Word Vmem ZFSet.omega (N 2) s) :
    ∃ k, ∃ w : Wd k, word w = s := by
  obtain ⟨n,hn,t⟩ := h
  rw [omega_eq] at hn
  obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp hn
  exact ⟨k,allWords t⟩

lemma opened_iff {U : V} (ht : OpenTable Vmem ZFSet.omega (N 2) U) (x : Cantor) :
    x ∈ opened U ↔ ∃ k, Inside Vmem U (word (takeBits x k)) := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨k,w,rfl⟩ := ofWord (ht s hs)
    rw [word_incl] at h
    exact ⟨k,_,h.symm ▸ hs,fun _ e => e⟩
  · rintro ⟨k,s,hs,h⟩
    exact ⟨s,hs,fun i e => (word_incl _ _).mpr rfl i (h i e)⟩

lemma openTable_open {U : V} (ht : OpenTable Vmem ZFSet.omega (N 2) U) :
    IsOpen (opened U) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k,h⟩ := (opened_iff ht x).mp hx
  refine ⟨PiNat.cylinder x k,?_,PiNat.isOpen_cylinder (fun _ => Bool) _ _,PiNat.self_mem_cylinder _ _⟩
  intro y hy
  exact (opened_iff ht y).mpr ⟨k,by rw [(take_iff x y).mpr hy]; exact h⟩

lemma denseTable_dense {U : V} (hd : DenseTable Vmem ZFSet.omega (N 2) U) :
    Dense (opened U) := by
  rw [dense_iff_inter_open]
  intro s hs hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨k,hk⟩ := Binary.inside hs hx
  have h : Word Vmem ZFSet.omega (N 2) (word (takeBits x k)) := by
    rw [omega_eq]
    exact ⟨_,ZFSet.mem_range_self k,validWord _⟩
  obtain ⟨t,ht,inc,u,hu,v⟩ := hd _ h
  obtain ⟨l,w,rfl⟩ := ofWord ht
  have e := (word_incl w _).mpr (takeExtend w)
  exact ⟨extend w,hk ((take_iff x _).mp ((word_incl _ _).mp (fun i a => e i (inc i a)))),
    u,hu,fun i a => e i (v i a)⟩

open scoped ENNReal
open Classical in
noncomputable def selected (U : V) (k : ℕ) :=
  {w : Wd k // Inside Vmem U (word w)}

open Classical in
noncomputable instance (U : V) (k : ℕ) : Fintype (selected U k) := by
  unfold selected
  infer_instance

lemma count (U : V) (n k : ℕ) (h : MassBound Vmem ZFSet.omega (N 2) U (N n)) :
    2^n * Fintype.card (selected U k) ≤ 2^k := by
  have hfit := h (N k) (by rw [omega_eq]; exact ZFSet.mem_range_self k)
  obtain ⟨f,tot,inj⟩ := hfit
  let P := Wd n × selected U k
  let encode (p : P) := ZFSet.pair (word p.1) (word p.2.val)
  have ex (p : P) : ∃ v : Wd k, graphValue Vmem f (encode p) (word v) := by
    obtain ⟨y,hy,e⟩ := tot (encode p) ⟨_,validWord p.1,_,⟨validWord p.2.val,p.2.property⟩,
      pair_spec _ _⟩
    obtain ⟨v,rfl⟩ := allWords hy
    exact ⟨v,e⟩
  choose g hg using ex
  have gi : Function.Injective g := by
    intro p q e
    have eq := inj (encode p) (encode q) (word (g q)) 
      ⟨_,validWord p.1,_,⟨validWord p.2.val,p.2.property⟩,pair_spec _ _⟩
      ⟨_,validWord q.1,_,⟨validWord q.2.val,q.2.property⟩,pair_spec _ _⟩ (e ▸ hg p) (hg q)
    obtain ⟨i,j⟩ := ZFSet.pair_inj.mp eq
    exact Prod.ext (injWord i) (Subtype.ext (injWord j))
  simpa [P,Wd,Fintype.card_fun] using Fintype.card_le_of_injective g gi

lemma mass (U : V) (n : ℕ) (ht : OpenTable Vmem ZFSet.omega (N 2) U)
    (h : MassBound Vmem ZFSet.omega (N 2) U (N n)) :
    Binary.coin (opened U) ≤ (1/2 : ℝ≥0∞)^n := by
  let L (k : ℕ) := {x : Cantor | Inside Vmem U (word (takeBits x k))}
  have m : Monotone L := by
    rintro i j hij x ⟨s,hs,t⟩
    exact ⟨s,hs,fun p e => prefixIncl (x := x) hij p (t p e)⟩
  have e : opened U = ⋃ k, L k := by
    ext x
    rw [mem_iUnion,opened_iff ht]
    rfl
  rw [e,m.measure_iUnion]
  apply iSup_le
  intro k
  let C (w : selected U k) := PiNat.cylinder (extend w.val) k
  have sub : L k ⊆ ⋃ w, C w := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨takeBits x k,hx⟩,(take_iff _ _).mp (takeExtend _).symm⟩
  refine (measure_mono sub).trans ((measure_iUnion_le C).trans ?_)
  simp only [C,Binary.cyl_mass,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,div_pow,one_pow]
  field_simp
  have b : (2 : ℝ)^n * Fintype.card (selected U k) ≤ 2^k := by exact_mod_cast count U n k h
  nlinarith

lemma coverSmall (I : GroundCodes.Ideal) {f : V}
    (h : Cover Vmem ZFSet.omega (N 2) I f) :
    negligible I {x : Cantor | Covered Vmem ZFSet.omega I f (GenericPieces.graph x)} := by
  have hn (n : ℕ) : Vmem (N n) (ZFSet.omega : V) := by
    rw [omega_eq]
    exact ZFSet.mem_range_self n
  choose U hu using fun n => (h.1.1.1 _).mp (hn n)
  cases I with
  | null =>
    change coin _ = 0
    rw [sameCoin]
    apply Binary.null_of_boxes
    intro n
    obtain ⟨t,b⟩ := h.2 _ (hn n) _ (hu n)
    refine le_trans (measure_mono ?_) (mass (U n) n t b)
    exact fun x hx => hx _ (hn n) _ (hu n)
  | meager =>
    have sm (n : ℕ) : IsMeagre (opened (U n))ᶜ := by
      obtain ⟨t,b⟩ := h.2 _ (hn n) _ (hu n)
      apply IsNowhereDense.isMeagre
      rw [IsNowhereDense,(openTable_open t).isClosed_compl.closure_eq]
      exact (denseTable_dense b).interior_compl
    apply (isMeagre_iUnion sm).mono
    rintro x ⟨i,hi,u,g,neg⟩
    rw [omega_eq] at hi
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hi
    have e := (h.1.1.2 _ (hn n)).unique g (hu n)
    exact mem_iUnion.mpr ⟨n,e ▸ neg⟩
end Words

open GenericObstruction (sourceUnion inL interpretation graphOf omegaV groundCircuit)
open Words (N)

lemma omegaV_eq : omegaV = ZFSet.omega := by
  rw [omega_eq]
  exact congrArg ZFSet.range (funext fun n => (numeral_vn n).symm)

lemma graphOf_eq (x : Cantor) : graphOf x = GenericPieces.graph x := by
  unfold graphOf GenericPieces.graph
  apply congrArg ZFSet.range
  funext n
  cases h : x n <;> simp [numeral_vn]

lemma negligible_mono {I : GroundCodes.Ideal} {A B : Set Cantor} (e : A ⊆ B)
    (h : negligible I B) : negligible I A := by
  cases I with
  | null => exact measure_mono_null e h
  | meager => exact IsMeagre.mono e h

lemma smallInterpretation {I : GroundCodes.Ideal} {c : Code V}
    (h : GroundCodes.Small Vmem ZFSet.omega (N 2) I c) :
    negligible I (interpretation c) := by
  obtain ⟨f,hf,sub⟩ := h
  refine negligible_mono ?_ (Words.coverSmall I hf)
  intro x hx
  change Holds _ omegaV c (graphOf x) at hx
  rw [omegaV_eq,graphOf_eq] at hx
  exact sub _ (graphSeq x) hx

def parameter (r : V) : RealCode := fun n => N n ∈ r

/-- Only containment of the canonical-program hierarchy in the external
predicate hierarchy is needed for necessity. -/
def IncludedLevels : Prop := ∀ r : V, r ⊆ ZFSet.omega → ∀ z ∈ world r, inL (parameter r) z

lemma nongeneric_subset (levels : IncludedLevels) (I : GroundCodes.Ideal)
    (r : V) (hr : r ⊆ ZFSet.omega) : (generics I r)ᶜ ⊆ sourceUnion I (parameter r) := by
  intro x hx
  obtain ⟨o,a,ho,ha⟩ := worldCoordinates r hr
  let : Nonempty (world r) := ⟨o⟩
  have h := (model_world r hr).2
  obtain ⟨eo,ea⟩ := coordinates h ho ha
  have tr : SetTheory.transitiveModel Vmem (world r) Core.ZFC :=
    ⟨⟨o,o.property⟩,(groundZF _ h).1,zfc h⟩
  by_contra hn
  apply hx
  refine ⟨o,a,ho,ha,?_,?_⟩
  · rw [eo,ea]
    exact graphSeq x
  intro c hc hs ht
  have valid := (GroundCodes.interpretation Vmem universeZFC _ tr o ho c).1.mp hc
  have small := (GroundCodes.ideals Vmem universeZFC _ tr o a ho ha c hc I).1.mp hs
  rw [eo,ea] at small
  rw [eo] at valid ht
  have l (b : world r) := levels r hr _ b.property
  apply hn
  refine ⟨liftCode c,⟨l _,l _,l _,l _,l _,l _,?_⟩,smallInterpretation small,?_⟩
  · rw [omegaV_eq]
    exact valid
  · change Holds _ omegaV _ (graphOf x)
    rw [omegaV_eq,graphOf_eq]
    exact ht

theorem criteria_of_levels (levels : IncludedLevels)
    (ex : GenericObstruction.Expected.sourceExistence)
    (sm : GenericObstruction.Expected.sourceSmallness)
    (d : GenericPieces.Expected.delta.{0})
    (s : GenericPieces.Expected.sigma.{0}) : Expected.criteria := by
  intro I
  have D : (∀ A : Set Cantor, delta 2 A → regular I A) ↔ someGeneric I := by
    refine ⟨fun h r hr => ?_,d I⟩
    obtain ⟨x,hx⟩ := ex I h (parameter r)
    exact ⟨x,by_contra fun hn => hx (nongeneric_subset levels I r hr hn)⟩
  have S : (∀ A : Set Cantor, sigma 2 A → regular I A) ↔ almostAllGeneric I :=
    ⟨fun h r hr => negligible_mono (nongeneric_subset levels I r hr) (sm I h _),s I⟩
  exact ⟨D,S,(transfer_conditional I).1.trans D,(transfer_conditional I).2.trans S⟩

namespace Translation
open LevelCertificates (F)
open GenericObstruction (setTruth definables levelAt)
open Codes (Tree Var)
local notation "Env" => (Codes.Var → V)
def bindAt (ρ : Env) (d : ℕ) (z : V) : Env :=
  Function.update ρ (.inr d) z

def sat (m r : V) : Tree → ℕ → Env → Prop
  | .bot, _, _ => False
  | .equal a b, _, ρ => ρ a = ρ b
  | .mem a b, _, ρ => ρ a ∈ ρ b
  | .unary a, _, ρ => ρ a ∈ r
  | .imp p q, d, ρ => sat m r p d ρ → sat m r q d ρ
  | .all p, d, ρ => ∀ z : V, z ∈ m → sat m r p (d+1) (bindAt ρ d z)

def slot (d : ℕ) (a : Var) : ℕ :=
  match a with
  | .inl i => d+i
  | .inr j => d-1-j

def name (d i : ℕ) : Var :=
  if i < d then .inr (d-1-i) else .inl (i-d)

def Bounded (p : Tree) (d l : ℕ) :=
  stat .levels 0 p ≤ d ∧ stat .width 0 p ≤ l

def FitsVar (a : Var) (d l : ℕ) :=
  varStat .levels 0 a ≤ d ∧ varStat .width 0 a ≤ l

def Linked (d l : ℕ) (v : List V) (ρ : Env) :=
  v.length = d+l ∧ ∀ a, FitsVar a d l → v[slot d a]? = some (ρ a)

lemma fitsName {i d l : ℕ} (h : i < d+l) : FitsVar (name d i) d l ∧ slot d (name d i) = i := by
  unfold name
  split <;> simp [FitsVar,varStat,slot] <;> omega

lemma linkedCons {d l : ℕ} {v : List V} {ρ : Env} (h : Linked d l v ρ) (x : V) :
    Linked (d+1) l (x::v) (bindAt ρ d x) := by
  refine ⟨by rw [List.length_cons,h.1]; omega,?_⟩
  rintro (i|i) hi
  · have e := h.2 (.inl i) (by simpa [FitsVar,varStat] using hi)
    simpa [slot,bindAt, Nat.succ_add] using e
  · by_cases u : i = d
    · subst i
      simp [slot,bindAt]
    · simp [FitsVar,varStat] at hi
      have e := h.2 (.inr i) (by simp [FitsVar,varStat]; omega)
      have ne : (Sum.inr i : Var) ≠ .inr d := by simp [u]
      rw [bindAt,Function.update_of_ne ne,show slot (d+1) (.inr i) = slot d (.inr i) + 1 by
        simp [slot]; omega,List.getElem?_cons_succ]
      exact e

lemma pred_iff {r : V} (hr : r ⊆ ZFSet.omega) (x : V) :
    (∃ k, x = vn k ∧ parameter r k) ↔ x ∈ r := by
  simp only [parameter,N,numeral_vn]
  constructor
  · rintro ⟨k,rfl,h⟩
    exact h
  · intro hx
    have h := hr hx
    rw [omega_eq] at h
    obtain ⟨k,e⟩ := ZFSet.mem_range.mp h
    rw [numeral_vn] at e
    exact ⟨k,e.symm,e.symm ▸ hx⟩

def toF : Tree → ℕ → F
  | .bot, _ => .conj (.eq 0 0) (.neg (.eq 0 0))
  | .equal a b,d => .eq (slot d a) (slot d b)
  | .mem a b,d => .mem (slot d a) (slot d b)
  | .unary a,d => .pred (slot d a)
  | .imp p q,d => .neg (.conj (toF p d) (.neg (toF q d)))
  | .all p,d => .neg (.ex (.neg (toF p (d+1))))

lemma toF_spec {m r : V} (hr : r ⊆ ZFSet.omega) (p : Tree)
    {d l v ρ} (hv : Linked d l v ρ) (hp : Bounded p d l) :
    setTruth m.toSet (parameter r) (toF p d) v ↔ sat m r p d ρ := by
  induction p generalizing d v ρ with
  | bot => simp [sat,toF,setTruth]
  | equal a b =>
    simp [Bounded,stat] at hp
    simp [sat,toF,setTruth,hv.2 a ⟨hp.1.1,hp.2.1⟩,hv.2 b ⟨hp.1.2,hp.2.2⟩]
    exact eq_comm
  | mem a b =>
    simp [Bounded,stat] at hp
    simp [sat,toF,setTruth,hv.2 a ⟨hp.1.1,hp.2.1⟩,hv.2 b ⟨hp.1.2,hp.2.2⟩]
  | unary a =>
    simp [Bounded,stat] at hp
    simp [sat,toF,setTruth,hv.2 a hp,pred_iff hr]
  | imp p q ih jh =>
    simp [Bounded,stat] at hp
    simp [sat,toF,setTruth,ih hv ⟨hp.1.1,hp.2.1⟩,jh hv ⟨hp.1.2,hp.2.2⟩]
  | all p ih =>
    simp [Bounded,stat] at hp
    have e (x : V) := ih (linkedCons hv x) (by unfold Bounded; omega)
    simp [sat,toF,setTruth,e]
    rfl

lemma readName {d l : ℕ} {v ρ} (hv : Linked d l v ρ) {i : ℕ} (h : i < d+l) :
    v[i]? = some (ρ (name d i)) := by
  obtain ⟨a,b⟩ := fitsName h
  simpa only [b] using hv.2 _ a

lemma fromF {m r : V} (hr : r ⊆ ZFSet.omega) (p : F) (d l : ℕ) :
    ∃ t, Bounded t d l ∧ ∀ v ρ, Linked d l v ρ →
      (setTruth m.toSet (parameter r) p v ↔ sat m r t d ρ) := by
  induction p generalizing d with
  | eq i j | mem i j =>
    by_cases hi : i < d+l
    · by_cases hj : j < d+l
      · have a := (fitsName hi).1
        have b := (fitsName hj).1
        first
        | refine ⟨Tree.equal (name d i) (name d j),?_,?_⟩
          · exact ⟨max_le a.1 b.1,max_le a.2 b.2⟩
          · intro v ρ hv
            simp [sat,setTruth,readName hv hi,readName hv hj]
            exact eq_comm
        | refine ⟨Tree.mem (name d i) (name d j),?_,?_⟩
          · exact ⟨max_le a.1 b.1,max_le a.2 b.2⟩
          · intro v ρ hv
            simp [sat,setTruth,readName hv hi,readName hv hj]
      · refine ⟨.bot,by simp [Bounded,stat],fun v ρ hv => ?_⟩
        simp [sat,setTruth,List.getElem?_eq_none (show v.length ≤ j by rw [hv.1]; omega)]
    · refine ⟨.bot,by simp [Bounded,stat],fun v ρ hv => ?_⟩
      simp [sat,setTruth,List.getElem?_eq_none (show v.length ≤ i by rw [hv.1]; omega)]
  | pred i =>
    by_cases hi : i < d+l
    · refine ⟨.unary (name d i),?_,fun v ρ hv => ?_⟩
      · simpa [Bounded,stat,FitsVar] using (fitsName hi).1
      · simp [sat,setTruth,readName hv hi,pred_iff hr]
    · refine ⟨.bot,by simp [Bounded,stat],fun v ρ hv => ?_⟩
      simp [sat,setTruth,List.getElem?_eq_none (show v.length ≤ i by rw [hv.1]; omega)]
  | neg p ih =>
    obtain ⟨a,b,h⟩ := ih d
    exact ⟨.imp a .bot,by simpa [Bounded,stat] using b,fun v ρ hv => by
      simp [sat,setTruth,h v ρ hv]⟩
  | conj p q ih jh =>
    obtain ⟨a,b,h⟩ := ih d
    obtain ⟨c,f,g⟩ := jh d
    refine ⟨.imp (.imp a (.imp c .bot)) .bot,?_,fun v ρ hv => ?_⟩
    · simp [Bounded,stat,b.1,b.2,f.1,f.2]
    · simp [sat,setTruth,h v ρ hv,g v ρ hv]
  | ex p ih =>
    obtain ⟨a,b,h⟩ := ih (d+1)
    refine ⟨.imp (.all (.imp a .bot)) .bot,?_,fun v ρ hv => ?_⟩
    · simp [Bounded,stat,b.1,b.2]
    · have he (x : V) := h _ _ (linkedCons hv x)
      simp [sat,setTruth,he]
      rfl

open private Section SyntaxOK Edges Pad stepClause from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private emptySeq makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02

variable {D : Machine Vmem.{0} ZFSet.omega} (C : Context D canonical)
local notation "η" => D.ops.num
variable {m r e a g s b : V}
include C

lemma standard (n : ℕ) : (η n).val = N n := by
  induction n with
  | zero => exact ZFSet.ext fun t => iff_of_false (C.Lw.empty t) (ZFSet.notMem_empty t)
  | succ n ih =>
    change _ = insert (N n) (N n)
    rw [← ih]
    exact ZFSet.ext fun t => (C.Lw.next (η n) t).trans (or_comm.trans ZFSet.mem_insert_iff.symm)

lemma onto : Function.Surjective D.ops.num := by
  intro i
  have hi : i.val ∈ (ZFSet.omega : V) := i.property
  have hi : i.val ∈ ZFSet.range N := (congrArg (fun t : V => i.val ∈ t) omega_eq).mp hi
  obtain ⟨n,h⟩ := ZFSet.mem_range.mp hi
  exact ⟨n,Subtype.ext ((standard C n).trans h)⟩

structure Assignment (D : Machine Vmem.{0} ZFSet.omega) (m s b : V)
    (d l : ℕ) (ρ : Env) : Prop where
  free : finiteSeq Vmem m ZFSet.omega s
  bound : finiteSeq Vmem m (D.ops.num d).val b
  arg : ∀ i < l, graphValue Vmem s (D.ops.num i).val (ρ (.inl i))
  localArg : ∀ i < d, graphValue Vmem b (D.ops.num i).val (ρ (.inr i))

variable {d l : ℕ} {ρ : Env}

lemma read (h : Assignment D m s b d l ρ) (u : Var) (hu : FitsVar u d l) (x : V) :
    readVar D s b (η (varCode u)) x ↔ ρ u = x := by
  have left (j : ℕ) : D.ops.pair D.ops.zero (η j) = η (Nat.pair 0 j) :=
    C.Lw.standardPair 0 j
  have right (j : ℕ) : D.ops.pair (D.ops.succ (η j)) D.ops.zero = η (Nat.pair (j+1) 0) :=
    C.Lw.standardPair (j+1) 0
  cases u with
  | inl i =>
    simp [FitsVar,varStat] at hu
    have z := h.arg i (by omega)
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨j,rfl⟩ := onto C j
      simp [left,right,varCode,C.Lw.inject.eq_iff] at hj
      obtain ⟨rfl,t⟩ := hj
      exact (h.free.1.1.2 _ (η _).property).unique z t
    · rintro rfl
      exact ⟨η i,.inl ⟨left i,z⟩⟩
  | inr i =>
    simp [FitsVar,varStat] at hu
    have z := h.localArg i (by omega)
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨j,rfl⟩ := onto C j
      simp [left,right,varCode,C.Lw.inject.eq_iff] at hj
      obtain ⟨rfl,t⟩ := hj
      exact (h.bound.1.1.2 _ ((C.Lw.lt_num ..).mpr (by omega))).unique z t
    · rintro rfl
      exact ⟨η i,.inr ⟨right i,z⟩⟩

omit C in
lemma typed (h : Assignment D m s b d l ρ) (u : Var) (hu : FitsVar u d l) :
    ρ u ∈ m := by
  cases u with
  | inl i =>
    simp [FitsVar,varStat] at hu
    exact h.free.2 _ _ (h.arg i (by omega))
  | inr i =>
    simp [FitsVar,varStat] at hu
    exact h.bound.2 _ _ (h.localArg i (by omega))

lemma extendAssignment (h : Assignment D m s b d l ρ) (x : V) (hx : x ∈ m) :
    ∃ u, appended Vmem b (η d).val x u ∧ Assignment D m s u (d+1) l (bindAt ρ d x) := by
  obtain ⟨u,⟨hu,f⟩,_⟩ := (((finiteSequences Vmem C.H _ C.ho m).2 _
    (η d).property).2 b h.bound).2.2 x hx _ (C.Lw.next _)
  refine ⟨u,hu,h.free,f,fun i hi => ?_,fun i hi => ?_⟩
  · simpa [bindAt] using h.arg i hi
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · simp only [bindAt,Function.update_self]
      exact ⟨_,(hu _).mpr (.inr (pair_spec _ _)),pair_spec _ _⟩
    · obtain ⟨p,hp,k⟩ := h.localArg i lt
      rw [bindAt,Function.update_of_ne (by simp [lt.ne])]
      exact ⟨p,(hu p).mpr (.inl hp),k⟩

set_option maxHeartbeats 1200000 in
lemma evalTree (hg : Graph D true m e a g) (he : Edges Vmem m e)
    (ha : ∀ z, z ∈ a ↔ z ∈ m ∧ z ∈ r)
    (p : Tree) (hp : Bounded p d l) (h : Assignment D m s b d l ρ) :
    Truth.Holds Vmem g (η (code p)).val s b ↔ sat m r p d ρ := by
  induction p generalizing d ρ b
  case bot => exact iff_of_false (botFalse C hg _ _) id
  all_goals
    have un (t x y : ℕ) (ok : D.accepts true (η d) (η (node t x y))) :
        Truth.Holds Vmem g (η (node t x y)).val s b ↔
          Branch D m e a g (η d) s b (η t) (η x) (η y) := by
      rw [holdsStep C hg ok h.free h.bound,show η (node t x y) = D.ops.mkNode (η t) (η x) (η y) by
        rw [Ops.mkNode,C.Lw.standardPair,C.Lw.standardPair]; rfl,nodeBranch C]
    have ok := (C.Lw.accept_num true d _).mpr ((treeAgreement.2.2 ..).mpr
      ⟨_,rfl,hp.1,.inl rfl⟩)
    simp only [code] at ok ⊢
    rw [un _ _ _ ok]
    simp [Bounded,stat] at hp
    simp only [Branch,C.Lw.inject.eq_iff,sat]
  case equal u v =>
    simp [read C h u ⟨hp.1.1,hp.2.1⟩,read C h v ⟨hp.1.2,hp.2.2⟩]
  case mem u v =>
    have i : FitsVar u d l := ⟨hp.1.1,hp.2.1⟩
    have j : FitsVar v d l := ⟨hp.1.2,hp.2.2⟩
    simp [read C h u i,read C h v j]
    rw [Words.pairVal]
    refine (he _).trans ?_
    constructor
    · rintro ⟨x,_,y,_,l',k⟩
      obtain ⟨rfl,rfl⟩ := (pairEquality Vmem C.H _ _ _ _ _ _ (pair_spec _ _) k).mp rfl
      exact l'
    · exact fun t => ⟨_,typed h u i,_,typed h v j,t,pair_spec _ _⟩
  case unary u =>
    have i : FitsVar u d l := hp
    simp [read C h u i,Vmem,ha,typed h u i]
  case imp p q ih jh =>
    simp [ih ⟨hp.1.1,hp.2.1⟩ h,jh ⟨hp.1.2,hp.2.2⟩ h]
  case all p ih =>
    simp
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    obtain ⟨u,app,hu⟩ := extendAssignment C h x hx
    rw [← ih hp hu]
    exact ⟨fun ⟨v,hv,t⟩ => (show v = u from ZFSet.ext fun z =>
      (hv z).trans (app z).symm) ▸ t,fun t => ⟨_,app,t⟩⟩

def Tuple (D : Machine Vmem.{0} ZFSet.omega) (t : V) (v : List V) :=
  ∀ i : Fin v.length, graphValue Vmem t (D.ops.num i.val).val v[i]

def initial (x : V) (v : List V) : Env :=
  Sum.elim (fun i => (x::v).getD i x) (fun _ => x)

omit C in
lemma linkInitial (x : V) (v : List V) : Linked 0 (v.length+1) (x::v) (initial x v) := by
  refine ⟨by simp,?_⟩
  rintro (i|i) hi
  · simp [FitsVar,varStat] at hi
    have u : i < (x::v).length := by simp; omega
    simp [initial,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u]
  · simp [FitsVar,varStat] at hi

lemma evalPad {t x : V} {v : List V} (ht : Tuple D t v)
    (hs : Pad Vmem ZFSet.omega D.ops.zero.val m (η v.length).val t x s)
    (hf : finiteSeq Vmem m (η v.length).val t)
    (ok : StructureOK Vmem true m e a) (he : Edges Vmem m e)
    (ha : ∀ z, z ∈ a ↔ z ∈ m ∧ z ∈ r)
    {p : Tree} (hp : Bounded p 0 (v.length+1)) :
    TrueAt Vmem canonical true m e a (η (code p)).val s ↔ sat m r p 0 (initial x v) := by
  obtain ⟨g,hg,_⟩ := graphExists C true m e a
  rw [trueSpec C ok hg]
  apply evalTree C hg he ha p hp
  refine ⟨hs.1.1,emptySeq C m,?_,by simp⟩
  rintro (_|i) hi
  · exact hs.1.2
  have l := (C.Lw.lt_num i v.length).mpr (Nat.lt_of_succ_lt_succ hi)
  obtain ⟨u,_,hu,q⟩ := hs.2 _ (η i).property
  have eq : u = (η (i+1)).val := ZFSet.ext fun y => (hu y).trans (C.Lw.next (η i) y).symm
  subst u
  obtain ⟨_,z,_,hz,h⟩ := q.resolve_right (fun w => w.1 l)
  have lt := Nat.lt_of_succ_lt_succ hi
  have ez := (hf.1.1.2 _ l).unique hz (ht ⟨i,lt⟩)
  subst z
  simpa [initial,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt] using h

lemma syntaxTree (k : ℕ) (p : Tree) :
    SyntaxOK D true (η k) (η (code p)) ↔ Bounded p 0 (k+1) := by
  change (D.accepts true (η 0) (η (code p)) ∧
    ¬ Vmem (η (k+1)).val (D.compute .width (η 0) (η 0) (η (code p))).val) ↔ _
  rw [C.Lw.accept_num,treeAgreement.2.2,C.Lw.compute_num,C.Lw.lt_num,treeAgreement.2.1]
  simp [treeAgreement.1.eq_iff,fits,Bounded,result]

lemma sections {y : V} (hr : r ⊆ ZFSet.omega)
    (ok : StructureOK Vmem true m e a) (he : Edges Vmem m e)
    (ha : ∀ z, z ∈ a ↔ z ∈ m ∧ z ∈ r) :
    Section D canonical true m e a y ↔ y ∈ definables (parameter r) m.toSet := by
  have test {v : List V} {t : V} (hf : finiteSeq Vmem m (η v.length).val t)
      (ht : Tuple D t v) (hv : ∀ u ∈ v, u ∈ m.toSet)
      {p : Tree} (hp : Bounded p 0 (v.length+1)) (x : V) (hx : x ∈ m) :
      (∃ s, Pad Vmem ZFSet.omega D.ops.zero.val m (η v.length).val t x s ∧
        TrueAt Vmem canonical true m e a (η (code p)).val s) ↔ sat m r p 0 (initial x v) := by
    refine ⟨fun ⟨_,hs,h⟩ => (evalPad C ht hs hf ok he ha hp).mp h,fun h => ?_⟩
    let w : Fin v.length → {z // Vmem z m} := fun i => ⟨v[i],hv _ (List.getElem_mem _)⟩
    obtain ⟨s,hs⟩ := Verify.paddedSeq C w ht ⟨x,hx⟩
    exact ⟨s,hs,(evalPad C ht hs hf ok he ha hp).mpr h⟩
  constructor
  · rintro ⟨k,c,syn,t,hf,h⟩
    obtain ⟨k,rfl⟩ := onto C k
    obtain ⟨c,rfl⟩ := onto C c
    obtain ⟨p,rfl,_⟩ := (treeAgreement.2.2 true 0 c).mp ((C.Lw.accept_num ..).mp syn.1)
    have hp := (syntaxTree C k p).mp syn
    choose w hw using fun i : Fin k => (hf.1.1.1 _).mp ((C.Lw.lt_num i k).mpr i.isLt)
    let v := List.ofFn w
    have len : v.length = k := List.length_ofFn
    have hv : ∀ z ∈ v, z ∈ m.toSet := by
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact hf.2 _ _ (hw i)
    have ht : Tuple D t v := by
      intro i
      simpa [v] using! hw (i.cast len)
    refine ⟨toF p 0,v,hv,fun x => (h x).trans (and_congr_right fun hx => ?_)⟩
    have b : Bounded p 0 (v.length+1) := by rwa [len]
    have u := test (by rw [len]; exact hf) ht hv b x hx
    rw [len] at u
    exact u.trans (toF_spec hr p (linkInitial x v) b).symm
  · rintro ⟨q,v,hv,h⟩
    obtain ⟨p,hp,ev⟩ := fromF (m := m) hr q 0 (v.length+1)
    let w : Fin v.length → {z // Vmem z m} := fun i => ⟨v[i],hv _ (List.getElem_mem _)⟩
    obtain ⟨t,hf,ht⟩ := makeSeq C w
    refine ⟨_,_,(syntaxTree C _ p).mpr hp,t,hf,fun x => (h x).trans (and_congr_right fun hx => ?_)⟩
    exact (ev _ _ (linkInitial x v)).trans (test hf ht hv hp x hx).symm

lemma operation_eq {u : V} (hr : r ⊆ ZFSet.omega)
    (op : Core.Constructible.operation Vmem canonical true r m u) :
    u.toSet = definables (parameter r) m.toSet := by
  ext y
  rcases (stepClause C true ![r,m,u] 0 1 2).mp op with ⟨hm,h⟩|⟨ne,a,ha,e,he,q⟩
  · change voidSet Vmem m at hm
    change ∀ y, Vmem y u ↔ y = m at h
    refine (h y).trans ⟨?_,?_⟩
    · rintro rfl
      exact ⟨.eq 0 0,[],by simp,fun z => iff_of_false (hm z) (fun t => hm z t.1)⟩
    · rintro ⟨p,v,_,hv⟩
      exact ZFSet.ext fun z => iff_of_false (fun hz => hm z ((hv z).mp hz).1) (hm z)
  · change ∀ z, z ∈ a ↔ z ∈ m ∧ z ∈ r at ha
    have ok : StructureOK Vmem true m e a := by
      refine ⟨ne,?_,fun _ z hz => ((ha z).mp hz).1⟩
      intro t ht
      obtain ⟨x,hx,z,hz,_,k⟩ := (he t).mp ht
      exact ⟨x,hx,z,hz,k⟩
    exact (q y).trans (sections C hr ok he ha)

omit C in
lemma ordinal {i : V} (hi : isOrdSet Vmem i) : i.IsOrdinal := by
  refine ⟨fun x hx y hy => hi.1 x hx y hy,?_⟩
  intro y z w yz zw wi
  have zi := hi.1 w wi z zw
  exact hi.2.2.2.2 y (hi.1 z zi y yz) z zi w wi ⟨yz,zw⟩

open private nextOrd nextEx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

omit C in
lemma memLevel (r : RealCode) (i : Ordinal.{0}) (x : V) :
    x ∈ levelAt r i ↔ ∃ j < i, x ∈ definables r (levelAt r j) := by
  rw [levelAt]
  exact ⟨fun ⟨j,h,t⟩ => ⟨j,h,t⟩,fun ⟨j,h,t⟩ => ⟨j,h,t⟩⟩

lemma level_eq (hr : r ⊆ ZFSet.omega) {i : V}
    (h : level Vmem canonical false true r i m) :
    m.toSet = levelAt (parameter r) i.rank := by
  have L := hierarchyLaws C false true r
  suffices ∀ α : Ordinal.{0}, ∀ i m : V, i.rank = α →
      level Vmem canonical false true r i m → m.toSet = levelAt (parameter r) α from
    this _ i m rfl h
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro i m eq h
    subst α
    obtain ⟨oi,_,zero,prev,lim,_⟩ := L.2.1 i m h
    ext x
    rw [memLevel]
    constructor
    · intro hx
      by_cases z : voidSet Vmem i
      · exact ((show voidSet Vmem m from zero z) x hx).elim
      by_cases suc : ∃ j, nextSet Vmem j i
      · obtain ⟨j,hj⟩ := suc
        have ji : j ∈ i := (hj j).mpr (.inr rfl)
        obtain ⟨n,hn,_⟩ := L.1 j (ordMember oi ji)
        have lt := ZFSet.rank_lt_of_mem ji
        refine ⟨j.rank,lt,?_⟩
        rw [← ih j.rank lt j n rfl hn,← operation_eq C hr ((prev j n ji hn).2.2 hj)]
        exact hx
      · obtain ⟨j,ji,n,hn,xn⟩ := (lim ⟨z,suc⟩ x).mp hx
        have lt := ZFSet.rank_lt_of_mem ji
        have mem : x ∈ levelAt (parameter r) j.rank := by
          rw [← ih j.rank lt j n rfl hn]
          exact xn
        obtain ⟨β,hβ,t⟩ := (memLevel _ _ _).mp mem
        exact ⟨β,hβ.trans lt,t⟩
    · rintro ⟨β,hβ,t⟩
      let j := β.toZFSet
      have ji : j ∈ i := by
        have v := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
        rwa [(ordinal oi).toZFSet_rank_eq] at v
      have oj := ordMember oi ji
      obtain ⟨n,hn,_⟩ := L.1 j oj
      obtain ⟨k,hk⟩ := nextEx C.H j
      have ok := nextOrd C.H oj hk
      obtain ⟨u,hu,_⟩ := L.1 k ok
      have jk := (hk j).mpr (Or.inr rfl)
      have op := (L.2.1 k u hu).2.2.2.1 j n jk hn
      rw [← ih β hβ j n (Ordinal.rank_toZFSet β) hn,← operation_eq C hr (op.2.2 hk)] at t
      have sub : k ⊆ i := by
        intro y hy
        rcases (hk y).mp hy with yj|rfl
        · exact oi.1 j ji y yj
        · exact ji
      rcases ((ordinal ok).subset_iff_eq_or_mem (ordinal oi)).mp sub with rfl|ki
      · have same := (L.1 k ok).unique hu h
        exact same ▸ t
      · exact (prev k u ki hu).1 x t

lemma included : IncludedLevels := by
  intro r hr x hx
  obtain ⟨i,m,h,xm⟩ := hx
  exact ⟨i.rank,by rw [← level_eq C hr h]; exact xm⟩
end Translation

theorem criteria_conditional
    (ex : GenericObstruction.Expected.sourceExistence)
    (sm : GenericObstruction.Expected.sourceSmallness)
    (d : GenericPieces.Expected.delta.{0})
    (s : GenericPieces.Expected.sigma.{0}) : Expected.criteria := by
  obtain ⟨D,l,rep,_⟩ := canonicalWorks ambient omegaLeast
  have C : Context D canonical := ⟨ambient,omegaLeast,l,rep⟩
  exact criteria_of_levels (Translation.included C) ex sm d s

end PC2D1.FND06.D01_06

theorem _root_.«PC2D1».«FND06».«D01_06».«criteria» : _root_.«PC2D1».«FND06».«D01_06».«Expected».«criteria» :=
  @_root_.«PC2D1».«FND06».«D01_06».«criteria_conditional» (@_root_.«PC2D1».«FND06».«GenericObstruction».«sourceExistence») (@_root_.«PC2D1».«FND06».«GenericObstruction».«sourceSmallness») (@_root_.«PC2D1».«FND06».«GenericPieces».«delta».{0}) (@_root_.«PC2D1».«FND06».«GenericPieces».«sigma».{0})
theorem _root_.«PC2D1».«FND06».«D01_06».«forcingTest» : _root_.«PC2D1».«FND06».«D01_06».«Expected».«forcingTest» :=
  @_root_.«PC2D1».«FND06».«D01_06».«forcingTest_conditional»
theorem _root_.«PC2D1».«FND06».«D01_06».«transfer» : _root_.«PC2D1».«FND06».«D01_06».«Expected».«transfer» :=
  @_root_.«PC2D1».«FND06».«D01_06».«transfer_conditional»
