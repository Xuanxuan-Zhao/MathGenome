import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hulls
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Mansfield
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CountableLevels
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CantorTransfer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_08

namespace PC2D1.FND06.D01_05
open FND05.SequenceTrees Projective
universe u v

theorem ofBaire (h : ∀ r A, RankSearch.Sigma12 (some r) A → PerfectSetProperty A) :
    SigmaPSP.{u} := by
  intro X _ _ A hA
  borelize X
  obtain ⟨f,hf,_,hs⟩ := CantorTransfer.borel_copy hA
  obtain ⟨r,hr⟩ := (RankSearch.bold _).mp hs
  rcases h r _ hr with hc | ⟨g,hg,hs⟩
  · exact .inl (Set.countable_of_injective_of_countable_image hf.injective.injOn hc)
  · exact .inr (CantorTransfer.transfer hf g hg hs)

theorem pointclasses_conditional : Expected.pointclasses.{u} := by
  constructor
  · intro h X _ _ A ha
    exact h A (D01_01.promotion 1 (A := A) (.inr ha)).1
  intro h X _ _ A ha
  obtain ⟨P,hP,rfl⟩ := (sigma_succ 1 A).mp ha
  obtain ⟨G,hG,hs,hu⟩ := C05_08.uniformization P hP
  rcases h G hG with hc | ⟨f,hf,hr⟩
  · left
    apply (hc.image Prod.fst).mono
    rintro _ ⟨⟨x,y⟩,hp,rfl⟩
    obtain ⟨z,hz,_⟩ := hu x ⟨y,hp⟩
    exact ⟨(x,z),hz,rfl⟩
  · have hi : Function.Injective (Prod.fst ∘ f) := by
      intro a b he
      apply hf.injective
      have uniq : ∀ x y z, (x,y) ∈ G → (x,z) ∈ G → y = z :=
        fun x y z hy hz => (hu x ⟨y,hs hy⟩).unique hy hz
      apply Prod.ext he
      apply uniq (f a).1
      · exact hr (Set.mem_range_self a)
      · change (f a).1 = (f b).1 at he
        rw [he]
        exact hr (Set.mem_range_self b)
    right
    refine ⟨_, ((continuous_fst.comp hf.continuous).isClosedEmbedding hi).isEmbedding, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,hs (hr (Set.mem_range_self x)),rfl⟩

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Absolute Core.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {S : Set M}

omit [Nonempty M] in
private theorem liftInjection (d : Down E S) {a b : S}
    (h : injectsInto (sub E S) a b) : injectsInto E a.val b.val := by
  obtain ⟨f,hf,into,inj⟩ := h
  refine ⟨f.val,(graphIff d f a).mp hf,?_,?_⟩
  · intro x y h
    obtain ⟨hx,hy⟩ := valueMem d (f := f) h
    exact into ⟨x,hx⟩ ⟨y,hy⟩ ((valueIff d _ _ _).mpr h)
  · intro x y z h g
    obtain ⟨hx,hz⟩ := valueMem d (f := f) h
    obtain ⟨hy,_⟩ := valueMem d (f := f) g
    exact congrArg Subtype.val (inj ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
      ((valueIff d _ _ _).mpr h) ((valueIff d _ _ _).mpr g))

theorem compareOmegaOne (Z : modelsZF E) (I : Core.innerModel E Core.ZFC S)
    (w l : S) (k : M) (hl : isSuccessorCardinal (sub E S) w l)
    (hk : isSuccessorCardinal E w.val k) : E l.val k ∨ l.val = k := by
  let : Nonempty S := ⟨w⟩
  have W : modelsZF (sub E S) := fun σ h => I.2.2 σ (Set.mem_insert_of_mem _ h)
  let K : S := ⟨k,I.2.1 k ((Reflection.ordIff E k).mpr hk.2.1.1)⟩
  have ok := (ordIff Z I.1 K).mpr hk.2.1.1
  have large : ¬ injectsInto (sub E S) K w :=
    fun h => (successorBounds E Z _ _ hk).1 (liftInjection I.1 h)
  exact ((successorBounds _ W _ _ hl).2.1 K ok large).imp id (congrArg Subtype.val)

/-- Use the order type of the inner reals to count them externally. -/
theorem countReals [Nonempty S] (Z : modelsZF E) (w a : S) {c : Form (Fin 3)}
    (R : CountableLevels.RealOrder (sub E S) w a c)
    (k : M) (hk : isSuccessorCardinal E w.val k)
    (small : ∀ l : S, isSuccessorCardinal (sub E S) w l → E l.val k)
    (hw : Countable {x // E x w.val}) :
    Countable {x : S // setIncl (sub E S) x w} := by
  obtain ⟨A,l,f,hA,hl,_,_,_,fn,ran,inj,_⟩ := R
  obtain ⟨g,hg,into,one⟩ := ((successorBounds _ Z _ _ hk).2.2 _).mp (small l hl) |>.2
  let D := {x : S // setIncl (sub E S) x w}
  have val (x : D) := (fn x.val ((hA _).mpr x.property)).exists
  let idx (x : D) := (val x).choose
  have mem (x : D) : E (idx x).val l.val := (ran _).mpr ⟨x.val,(val x).choose_spec⟩
  have out (x : D) := (hg.1.2 _ (mem x)).exists
  let code : D → {x // E x w.val} := fun x =>
    ⟨(out x).choose,into _ _ (out x).choose_spec⟩
  apply Function.Injective.countable (f := code)
  intro x y e
  have eq : (out x).choose = (out y).choose := congrArg Subtype.val e
  have same : idx x = idx y := Subtype.ext
    (one _ _ _ (out x).choose_spec (eq.symm ▸ (out y).choose_spec))
  exact Subtype.ext (inj _ _ (idx x) (val x).choose_spec
    (show graphValue (sub E S) f y.val (idx x) by rw [same]; exact (val y).choose_spec))

theorem codedDichotomy_conditional : Expected.codedDichotomy.{u} := by
  obtain ⟨P,_,h⟩ := Mansfield.recursive.{u}
  refine ⟨P,?_⟩
  intro N _ F H o ho
  obtain ⟨b,levels⟩ := h F H o ho
  refine ⟨b,?_⟩
  intro r hr
  obtain ⟨laws,mem,_,agree⟩ := levels r hr
  refine ⟨laws,mem,?_⟩
  intro D L rep onto ν A ha
  obtain ⟨_,d,_,hd,sem,edges,dich⟩ := (agree D L rep onto).2 A ha
  exact ⟨d,hd,sem,edges,dich⟩

open LevelCertificates

theorem vnInjective : Function.Injective vn := by
  have ne (i j : ℕ) (lt : i < j) : vn i ≠ vn j := by
    have mem : vn i ∈ vn j := by
      have aux (z : V) : z ∈ vn j ↔ ∃ k : Fin j, vn k.val = z := by rw [vn, ZFSet.mem_range]
      exact (aux _).mpr ⟨⟨i,lt⟩,rfl⟩
    intro eq
    exact ZFSet.mem_irrefl _ (eq ▸ mem : vn j ∈ vn j)
  intro i j h
  exact le_antisymm (le_of_not_gt fun lt => ne j i lt h.symm)
    (le_of_not_gt fun lt => ne i j lt h)

theorem realGraphInjective : Function.Injective realGraph := by
  intro x y eq
  funext i
  have m : ZFSet.pair (vn i) (vn (x i)) ∈ realGraph y := by
    rw [← eq]
    exact ZFSet.mem_range_self (f := fun j => ZFSet.pair (vn j) (vn (x j))) i
  obtain ⟨j,hj⟩ := ZFSet.mem_range.mp m
  obtain ⟨e,h⟩ := ZFSet.pair_inj.mp hj
  obtain rfl := vnInjective e
  exact vnInjective h.symm

theorem ofCountableGraphs (dich : Expected.dichotomy)
    (small : ∀ r, {g | g ∈ inner r ∧ g ∈ Set.range realGraph}.Countable) :
    SigmaPSP.{u} := by
  apply ofBaire
  intro r A hA
  rcases dich r A hA with subA | copy
  · left
    apply Set.countable_of_injective_of_countable_image realGraphInjective.injOn
    apply (small r).mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨subA x hx,Set.mem_range_self x⟩
  · exact .inr copy


open FirstOrder FirstOrder.Language Core.Recursion RankSearch.Internal
open Codes Codes.Grid Core.Truth
open private realModel from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible

theorem ambient : SetTheory.models memV Core.ZFC := by
  let _ := Core.interpret memV
  let _ : V ⊨ Core.ZFC := ambientZFC
  intro σ h
  exact Theory.realize_sentence_of_mem Core.ZFC h (M := V)

theorem ambientZF : modelsZF memV := fun σ h => ambient σ (Set.mem_insert_of_mem _ h)

theorem vnMem (z : V) (n : ℕ) : z ∈ vn n ↔ ∃ k < n, vn k = z := by
  rw [vn, ZFSet.mem_range]
  exact ⟨fun ⟨i,e⟩ => ⟨_,i.isLt,e⟩,fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩⟩

theorem vnNext (n : ℕ) : nextSet memV (vn n) (vn (n+1)) := by
  intro z
  simp only [memV,vnMem]
  constructor
  · rintro ⟨i,h,rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a|a
    · exact .inl ⟨i,a,rfl⟩
    · exact .inr (congrArg vn a)
  · rintro (⟨i,h,rfl⟩|rfl)
    · exact ⟨i,Nat.lt_succ_of_lt h,rfl⟩
    · exact ⟨n,Nat.lt_succ_self _,rfl⟩

theorem vnZero : voidSet memV (vn 0) := by
  intro z h
  obtain ⟨i,hi,_⟩ := (vnMem _ _).mp h
  exact Nat.not_lt_zero i hi

theorem numMem (n : ℕ) : memV (vn n) naturals := ZFSet.mem_range_self (f := vn) n

theorem least : leastInductive memV naturals := by
  refine ⟨⟨⟨_,numMem 0,vnZero⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨_,numMem _,vnNext n⟩
  rintro a ⟨⟨z,hz,ez⟩,step⟩ x hx
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
  induction n with
  | zero =>
    have e : z = vn 0 := ZFSet.ext fun y => iff_of_false (ez y) (vnZero y)
    exact e ▸ hz
  | succ n ih =>
    obtain ⟨y,hy,s⟩ := step _ (ih (numMem n))
    have e : y = vn (n+1) := ZFSet.ext fun t => (s t).trans (vnNext n t).symm
    exact e ▸ hy

theorem digits {D : Machine memV naturals} (L : D.Laws) (n : ℕ) :
    (D.ops.num n).val = vn n := by
  induction n with
  | zero => exact ZFSet.ext fun y => iff_of_false (L.empty y) (vnZero y)
  | succ n ih =>
    have s : nextSet memV (vn n) (D.ops.num (n+1)).val := ih ▸ L.next (D.ops.num n)
    exact ZFSet.ext fun t => (s t).trans (vnNext n t).symm

theorem ontoDigits {D : Machine memV naturals} (L : D.Laws) :
    Function.Surjective D.ops.num := by
  intro i
  obtain ⟨n,h⟩ := ZFSet.mem_range.mp i.property
  exact ⟨n,Subtype.ext ((digits L n).trans h)⟩

theorem valueReal (x : Baire) (i : ℕ) :
    graphValue memV (realGraph x) (vn i) (vn (x i)) :=
  (ExternalGround.values _ _ _).mpr
    (ZFSet.mem_range_self (f := fun j => ZFSet.pair (vn j) (vn (x j))) i)

theorem mapsReal (x : Baire) : Maps memV (realGraph x) naturals naturals := by
  have val (a b) (h : graphValue memV (realGraph x) a b) :
      ∃ i, vn i = a ∧ vn (x i) = b := by
    obtain ⟨i,e⟩ := ZFSet.mem_range.mp ((ExternalGround.values _ _ _).mp h)
    exact ⟨i,ZFSet.pair_inj.mp e⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro a
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
      exact ⟨_,valueReal x i⟩
    · rintro ⟨b,h⟩
      obtain ⟨i,rfl,_⟩ := val _ _ h
      exact numMem i
  · intro a h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    refine ⟨_,valueReal x i,?_⟩
    intro y hy
    obtain ⟨j,e,rfl⟩ := val _ _ hy
    rw [vnInjective e]
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,numMem i,vn (x i),(ExternalGround.pairs _ _ _).mpr rfl⟩
  · intro a b h
    obtain ⟨i,_,rfl⟩ := val _ _ h
    exact numMem _

theorem readReal {X : V} (h : Maps memV X naturals naturals) :
    ∃ x, X = realGraph x := by
  have dig (i : ℕ) : ∃ n, graphValue memV X (vn i) (vn n) := by
    obtain ⟨z,hz⟩ := (h.1.1.2 _ (numMem i)).exists
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp (h.2 _ _ hz)
    exact ⟨n,hz⟩
  choose x hx using dig
  refine ⟨x,ZFSet.ext fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨a,ha,b,p⟩ := h.1.2 z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    have e := (h.1.1.2 _ (numMem i)).unique (hx i) ⟨z,hz,p⟩
    exact ZFSet.mem_range.mpr ⟨i,(congrArg (ZFSet.pair (vn i)) e).trans
      ((ExternalGround.pairs _ _ _).mp p).symm⟩
  · intro hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact (ExternalGround.values _ _ _).mp (hx i)

theorem minimalIff {R : V} {T : ℕ → ℕ → Prop}
    (e : ∀ i j, graphValue memV R (vn i) (vn j) ↔ T i j) :
    minimalProperty memV naturals R ↔ WellFounded T := by
  constructor
  · intro h
    apply WellFounded.wellFounded_iff_has_min.mpr
    rintro s ⟨i,hi⟩
    let b := ZFSet.range fun j : s => vn j.val
    have mem (j : s) : memV (vn j.val) b :=
      ZFSet.mem_range_self (f := fun j : s => vn j.val) j
    have inc : incl memV b naturals := by
      intro x hx
      obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
      exact numMem _
    obtain ⟨x,hx,m⟩ := h b inc ⟨_,mem ⟨i,hi⟩⟩
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨j.val,j.property,fun k hk t => m _ (mem ⟨k,hk⟩) ((e _ _).mpr t)⟩
  · rintro h b inc ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp (inc x hx)
    obtain ⟨j,hj,m⟩ := h.has_min {n | memV (vn n) b} ⟨i,hx⟩
    refine ⟨_,hj,?_⟩
    intro y hy
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp (inc y hy)
    exact fun g => m k hy ((e _ _).mp g)

/-- Keep the canonical program fixed when assembling the finite fragment. -/
theorem canonicalFragment :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ Core.ZF ∧
    ∀ {X : Type u} [Nonempty X] (R : X → X → Prop), modelsZF R →
    ∀ (U : Set X) [Nonempty U], Down R U → Models (sub R U) T →
      Agreement R U canonical := by
  classical
  obtain ⟨T,hT,pow⟩ := powerFragment.{u}
  obtain ⟨B,hB,res⟩ := Core.Absolute.extract.{u} sectionResources (fun _ H => sectionResourcesZF H)
  obtain ⟨F,hF,syn⟩ := syntaxFinite.{u}
  refine ⟨T ∪ (B ∪ F),?_,?_⟩
  · rw [Finset.coe_union,Finset.coe_union]
    exact Set.union_subset hT (Set.union_subset hB hF)
  intro X _ R Z U _ d m
  obtain ⟨o,hi,ho,p⟩ := pow R Z U d (fun σ h => m σ (Finset.mem_union_left _ h))
  have b := res (sub R U) (fun σ h => m σ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
  obtain ⟨D,l,r,cs,I,A⟩ := syn R Z U d
    (fun σ h => m σ (Finset.mem_union_right _ (Finset.mem_union_right _ h))) o hi ho
  obtain ⟨⟨⟨s,pad⟩,norm⟩,sep⟩ := sectionResourcesReal.mp b
  simp only [resources,sat_inf] at s
  obtain ⟨⟨⟨pairing,sup⟩,f⟩,g⟩ := s
  have C : Context D canonical := ⟨Z,ho,l,r⟩
  have tb := tablesOfSupply (weakInside Z d A) hi (by rintro (_|_); exact f; exact g)
  have pa := padSupplyReal.mp pad o hi _ A.1.empty
  refine ⟨o,hi,ho,p,⟨D,l,r,cs,I,A,evaluationOfTables d C A pairing p tb⟩,?_⟩
  exact stagesOfOperation Z d hi ho sup (operationUp d C A pairing p tb pa hi norm sep)

noncomputable def bits (s : Set ℕ) : V := ZFSet.range fun i : s => vn i.val

theorem bitsIncl (s : Set ℕ) : setIncl memV (bits s) naturals := by
  intro z h
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  exact numMem _

theorem bitsIff (s : Set ℕ) (i : ℕ) : memV (vn i) (bits s) ↔ i ∈ s := by
  rw [memV,bits,ZFSet.mem_range]
  exact ⟨fun ⟨j,e⟩ => vnInjective e ▸ j.property, fun h => ⟨⟨i,h⟩,rfl⟩⟩

theorem innerFacts (s : Set ℕ) :
    Core.innerModel memV Core.ZFC (inner s) ∧ bits s ∈ inner s := by
  obtain ⟨T,hT,agree⟩ := canonicalFragment.{1}
  obtain ⟨D,l,r,_⟩ := canonicalWorks ambientZF least
  have C : Context D canonical := ⟨ambientZF,least,l,r⟩
  exact realModel C (fun U _ m => agree memV ambientZF U m.1
    (fun σ h => m.2.2 σ (hT h))) (bitsIncl s)

open FND05 Mansfield.OracleCoding

def traceV (x : V) : Set ℕ := {i | memV (vn i) x}

theorem tableInInner {s t : Set ℕ} (h : Oracle.turingLE t s) :
    ∃ d ∈ inner s, traceV d = t := by
  obtain ⟨D,l,r,_⟩ := canonicalWorks ambientZF least
  obtain ⟨I,m⟩ := innerFacts s
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd,b⟩ := build ambient least I m e
  have tr : traceOf D (bits s) = s := by
    ext i
    change memV (D.ops.num i).val (bits s) ↔ _
    rw [digits l,bitsIff]
  refine ⟨d,hd,Set.ext fun i => ?_⟩
  have c := correct ambientZF least l r (ontoDigits l) (bits s) e d b i
  rw [tr] at c
  change memV (D.ops.num i).val d ↔ _ at c
  rw [digits l] at c
  have bit : Oracle.characteristic t i = 1 ↔ i ∈ t := by
    simp [Oracle.characteristic,Oracle.bit]
  exact c.trans ⟨fun a => bit.mp (Part.mem_unique (he i) a),
    fun a => (bit.mpr a) ▸ (show Oracle.characteristic t i ∈ Oracle.phi e s i from he i)⟩

theorem sectionIff {d R : V} {x y : Baire}
    (rel : SectionRel memV naturals d (realGraph x) (realGraph y) R) :
    minimalProperty memV naturals R ↔ WellFounded (RankSearch.Triggered (traceV d) x y) := by
  obtain ⟨D,l,r,_⟩ := canonicalWorks ambientZF least
  have dig (z : Baire) (i : ℕ) :
      graphValue memV (realGraph z) (D.ops.num i).val (D.ops.num (z i)).val := by
    rw [digits l,digits l]
    exact valueReal z i
  apply minimalIff
  intro i j
  have edge := RankSearch.agreement memV ambient naturals least D l r (ontoDigits l)
    d _ _ (mapsReal x) (mapsReal y) x y (dig x) (dig y) i j
  simp only [digits l] at edge
  exact (rel _ _).trans ((and_iff_right (numMem i)).trans
    ((and_iff_right (numMem j)).trans edge))

theorem projectionIff (d : V) (x : Baire) :
    Mansfield.Projection memV naturals d (realGraph x) ↔
      ∃ y, WellFounded (RankSearch.Triggered (traceV d) x y) := by
  constructor
  · rintro ⟨_,Y,hY,R,rel,m⟩
    obtain ⟨y,rfl⟩ := readReal hY
    exact ⟨y,(sectionIff rel).mp m⟩
  · rintro ⟨y,h⟩
    obtain ⟨R,_,rel⟩ := ExternalGround.relations naturals naturals
      (Edge memV naturals d (realGraph x) (realGraph y))
    exact ⟨mapsReal x,_,mapsReal y,R,rel,(sectionIff rel).mpr h⟩

noncomputable def binary (c : Cantor) := bits {i | c i = true}

theorem binaryInj : Function.Injective binary := by
  intro c b h
  funext i
  have e : c i = true ↔ b i = true := by
    change i ∈ {j | c j = true} ↔ i ∈ {j | b j = true}
    rw [← bitsIff,← bitsIff]
    exact iff_of_eq (congrArg (memV (vn i)) h)
  exact Bool.eq_iff_iff.mpr e

theorem copyOut {A : Set Baire}
    (h : Mansfield.CantorCopy memV naturals (realGraph '' A)) :
    ∃ f : Cantor → Baire, Topology.IsEmbedding f ∧ Set.range f ⊆ A := by
  obtain ⟨B,F,pow,g,into,inj,agree⟩ := h
  have val (c : Cantor) : ∃ x ∈ A, graphValue memV F (binary c) (realGraph x) := by
    obtain ⟨X,hX⟩ := (g.1.2 (binary c) ((pow _).mpr (bitsIncl _))).exists
    obtain ⟨x,hx,rfl⟩ := into _ _ hX
    exact ⟨x,hx,hX⟩
  choose f hf hv using val
  have hi : Function.Injective f := by
    intro c b e
    apply binaryInj
    exact inj _ _ _ (hv c) (by rw [e]; exact hv b)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro c
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := f c i))
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) c (i+1)).mem_nhds
      (PiNat.self_mem_cylinder c (i+1))] with b hb
    have eq : ∀ z, memV z (vn (i+1)) → (memV z (binary c) ↔ memV z (binary b)) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := (vnMem _ _).mp hz
      simp only [binary,bitsIff,Set.mem_ofPred_eq,PiNat.mem_cylinder_iff.mp hb j hj]
    have v := agree _ _ _ _ (hv c) (hv b) _ (numMem (i+1)) eq (vn i)
      ((vnMem _ _).mpr ⟨i,Nat.lt_succ_self _,rfl⟩) _ (valueReal (f c) i)
    exact vnInjective (((mapsReal (f b)).1.1.2 _ (numMem i)).unique v (valueReal (f b) i))
  exact ⟨f,(hc.isClosedEmbedding hi).isEmbedding,Set.range_subset_iff.mpr hf⟩

theorem dichotomy_conditional : Expected.dichotomy := by
  intro r A hA
  obtain ⟨t,ht,test⟩ := (RankSearch.faithful (some r) A).mp hA
  obtain ⟨d,hd,et⟩ := tableInInner (s := r) ht
  have eq (X : V) : X ∈ realGraph '' A ↔ Mansfield.Projection memV naturals d X := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [projectionIff,et]
      exact (test x).mp hx
    · intro h
      obtain ⟨x,rfl⟩ := readReal h.1
      exact ⟨x,(test x).mpr (by rw [← et]; exact (projectionIff _ _).mp h),rfl⟩
  rcases Mansfield.inner memV ambient naturals least _ (innerFacts r).1 d hd _ eq with h|h
  · exact .inl fun x hx => h ⟨x,hx,rfl⟩
  · exact .inr (copyOut h)

open Core.Canonical Core.Constructible CountableLevels
open private innerCoverage from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CountableLevels
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- The image under an internal injection codes each internal subset. -/
theorem countSubsets (Z : modelsZF E) {p w : M} (inj : injectsInto E p w)
    (small : Countable {a // setIncl E a w}) : Countable {a // setIncl E a p} := by
  obtain ⟨f,hf,into,one⟩ := inj
  let q : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) (some none) none
  let v : Fin 1 → M := fun _ => f
  have spec (x y) : instanceRel E q v x y ↔ graphValue E f x y :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) =>
      i.elim y (fun j => j.elim x v)) (some (some 0)) (some none) none).2.1
  let D := {a // setIncl E a p}
  have image (a : D) : ∃ b : {b // setIncl E b w},
      ∀ y, E y b.val ↔ ∃ x, E x a.val ∧ graphValue E f x y := by
    obtain ⟨b,hb,_⟩ := exactImage E Z q v a.val (fun x hx => by
      simp only [spec]
      exact hf.1.2 x (a.property x hx))
    simp only [spec] at hb
    have subB : setIncl E b w := by
      intro y hy
      obtain ⟨x,_,g⟩ := (hb y).mp hy
      exact into _ _ g
    exact ⟨⟨b,subB⟩,hb⟩
  choose code hc using image
  have recover (a b : D) (eq : code a = code b) : setIncl E a.val b.val := by
    intro x hx
    obtain ⟨y,hy⟩ := (hf.1.2 x (a.property x hx)).exists
    have h := (hc a y).mpr ⟨x,hx,hy⟩
    rw [eq] at h
    obtain ⟨z,hz,g⟩ := (hc b y).mp h
    exact one z x y g hy ▸ hz
  apply Function.Injective.countable (f := code)
  intro a b eq
  exact Subtype.ext (extSet Z fun x => ⟨recover a b eq x,recover b a eq.symm x⟩)

theorem innerOrder (s : Set ℕ) [Nonempty (inner s)] (w : inner s) (eq : w.val = naturals) :
    leastInductive (sub memV (inner s)) w ∧
    ∃ a c, RealOrder (sub memV (inner s)) w a c := by
  obtain ⟨I,m⟩ := innerFacts s
  let J := sub memV (inner s)
  have Z : modelsZF J := fun σ h => I.2.2 σ (Set.mem_insert_of_mem _ h)
  have ac : Core.satisfies J Core.choiceAx default := I.2.2 _ (Set.mem_insert _ _)
  obtain ⟨T,hT,h⟩ := canonicalFragment.{1}
  obtain ⟨o,ho,ho',_,_,st⟩ := h memV ambientZF (inner s) I.1 (fun σ hn => Z σ (hT hn))
  have ow : o = w := Subtype.ext (by
    rw [eq]
    exact extSet ambientZF fun x => ⟨ho'.2 _ least.1 x,least.2 _ ho'.1 x⟩)
  subst o
  let a : inner s := ⟨bits s,m⟩
  have ha : setIncl J a w := fun x hx => show memV x.val w.val from
    eq.symm ▸ bitsIncl s x.val hx
  obtain ⟨D,l,r,_⟩ := canonicalWorks ambientZF least
  have C : Context D canonical := ⟨ambientZF,least,l,r⟩
  let : Nonempty (PC2D1.FND06.Constructible.relativeL memV canonical (bits s)) := ⟨a⟩
  have cov := innerCoverage (hierarchyLaws C false true (bits s)) I st m
  obtain ⟨B,L,R,_⟩ := canonicalWorks Z ho
  have K : Context B canonical := ⟨Z,ho,L,R⟩
  obtain ⟨q,Q⟩ := ordersExist.{1} canonical true
  have S := realStages J w a B canonical T K ac ha hT (h J Z) cov
  exact ⟨ho,a,_,realOrder K ac ha _ _ (orderLaws K (Q K a)) (stageBounds K ac ha) S⟩

theorem smallGraphs (gap : OmegaOneGap) (s : Set ℕ) :
    {g | g ∈ inner s ∧ g ∈ Set.range realGraph}.Countable := by
  obtain ⟨w,l,k,eq,hl,hk,lt⟩ := gap s
  let : Nonempty (inner s) := ⟨w⟩
  let J := sub memV (inner s)
  have I := (innerFacts s).1
  have Z : modelsZF J := fun σ h => I.2.2 σ (Set.mem_insert_of_mem _ h)
  have ac : Core.satisfies J Core.choiceAx default := I.2.2 _ (Set.mem_insert _ _)
  obtain ⟨hw,a,c,R⟩ := innerOrder s w eq
  have sm : Countable {x // memV x w.val} := by
    rw [eq]
    apply Function.Surjective.countable (f := fun n => (⟨vn n,numMem n⟩ : {x // memV x naturals}))
    intro x
    obtain ⟨n,e⟩ := ZFSet.mem_range.mp x.property
    exact ⟨n,Subtype.ext e⟩
  have sr := countReals ambientZF w a R k (eq.symm ▸ hk)
    (fun b hb => (successorUnique Z hl hb) ▸ lt) sm
  obtain ⟨p,hp,hcard⟩ := infiniteSquare J Z ac w w hl.1 hw (fun _ => id)
  have cnt := countSubsets Z (sizeInjections Z hcard.2.1).1 sr
  let val : {a // setIncl J a p} → V := fun a => a.val.val
  apply (Set.countable_range val).mono
  rintro X ⟨hX,x,rfl⟩
  let g : inner s := ⟨realGraph x,hX⟩
  have inc : setIncl J g p := by
    intro z hz
    obtain ⟨i,e⟩ := ZFSet.mem_range.mp (show z.val ∈ realGraph x from hz)
    have mem (n) : memV (vn n) w.val := eq.symm ▸ numMem n
    let ν (n) : inner s := ⟨vn n,I.1 _ _ (mem n) w.property⟩
    exact (hp z).mpr ⟨ν i,mem i,ν (x i),mem _,pairDown I.1
      ((ExternalGround.pairs _ _ _).mpr e.symm)⟩
  exact ⟨⟨g,inc⟩,rfl⟩

theorem gapImpliesSigma (gap : OmegaOneGap) : SigmaPSP.{u} :=
  ofCountableGraphs dichotomy_conditional (smallGraphs gap)

theorem gapImpliesCoanalytic (gap : OmegaOneGap) : CoanalyticPSP.{u} :=
  pointclasses_conditional.mp (gapImpliesSigma gap)

/- A witness enumerates a countable well-founded model containing the
level on which the real appears. Its rows also list every real on that
level. This gives a direct alternative to absoluteness of uniformization. -/
namespace Diagrams
open Analytic C02_01
open scoped Classical
local instance : PolishSpace Bool :=
  (Continuous.isClosedEmbedding (continuous_of_discreteTopology (f := Bool.toNat))
    (by intro a b h; cases a <;> cases b <;> simp_all)).polishSpace

abbrev Diagram := (ℕ × ℕ → Bool) × Baire
abbrev Space := Cantor × Diagram
def R (d : Diagram) (i j : ℕ) := d.1 (i,j) = true
def row (d : Diagram) (j : ℕ) : Cantor := fun i => d.1 (d.2 i,j)
def Codes (d : Diagram) (z : ℕ) (s : Set ℕ) :=
  (∀ i, R d (d.2 i) z ↔ i ∈ s) ∧ ∀ j, R d j z → ∃ i, d.2 i = j

def checks (T : Finset L.Sentence) (r : Set ℕ) (p : Space) : Prop :=
  let d := p.2
  (∀ n j, R d j (d.2 n) ↔ ∃ k : ℕ, k < n ∧ d.2 k = j) ∧
  (∀ x y, (∀ t, R d t x ↔ R d t y) → x = y) ∧
  Models (R d) T ∧ ∃ a i m z, Codes d a r ∧ Codes d z {j | p.1 j = true} ∧
    level (R d) canonical false true a i m ∧ R d z m

def cert (T : Finset L.Sentence) (r : Set ℕ) : Set Space :=
  {p | checks T r p ∧ WellFounded (R p.2)}

section
variable {X : Type} [MeasurableSpace X] {p q : X → Prop}

private theorem allM {I : Type} [Countable I] {f : X → I → Prop}
    (h : ∀ i, MeasurableSet {x | f x i}) : MeasurableSet {x | ∀ i, f x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem exM {I : Type} [Countable I] {f : X → I → Prop}
    (h : ∀ i, MeasurableSet {x | f x i}) : MeasurableSet {x | ∃ i, f x i} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem andM (a : MeasurableSet {x | p x}) (b : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := a.inter b

private theorem impM (a : MeasurableSet {x | p x}) (b : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} := by
  simp only [imp_iff_not_or]
  exact a.compl.union b

private theorem iffM (a : MeasurableSet {x | p x}) (b : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ↔ q x} := by
  simp only [iff_iff_implies_and_implies]
  exact andM (impM a b) (impM b a)

private theorem constM (a : Prop) : MeasurableSet {_x : X | a} := by
  by_cases h : a <;> simp [h]

end

theorem rowCont (j : ℕ) : Continuous (fun d : Diagram => row d j) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro d
  have c : Continuous (fun b : Diagram => b.2 i) := (continuous_apply i).comp continuous_snd
  have e := c.continuousAt (x := d) (isOpen_discrete ({d.2 i} : Set ℕ) |>.mem_nhds
    (Set.mem_singleton _))
  have k : Continuous (fun b : Diagram => b.1 (d.2 i,j)) :=
    (continuous_apply _).comp continuous_fst
  apply (k.continuousAt (x := d)).congr
  filter_upwards [e] with b hb
  change b.2 i = d.2 i at hb
  exact congrArg (fun n => b.1 (n,j)) hb.symm

private theorem eqM {Y : Type} [TopologicalSpace Y] [T1Space Y] (f : Space → Y)
    (y : Y) (hc : Continuous f) : MeasurableSet {p | f p = y} :=
  (isClosed_singleton.preimage hc).measurableSet

theorem relM (i j : ℕ) : MeasurableSet {p : Space | R p.2 i j} :=
  eqM (fun p => p.2.1 (i,j)) true (by fun_prop)

theorem formM {α : Type} (q : Form α) (v : α → ℕ) :
    MeasurableSet {p : Space | Core.satisfies (R p.2) q v} := by
  have aux {n} (f : L.BoundedFormula α n) (xs : Fin n → ℕ) :
      MeasurableSet {p : Space | letI := Core.interpret (R p.2)
                                f.Realize v xs} := by
    induction f with
    | falsum => exact constM False
    | equal a b =>
      cases a with
      | func g _ => cases g
      | var i =>
        cases b with
        | func g _ => cases g
        | var j => exact constM (Sum.elim v xs i = Sum.elim v xs j)
    | rel g ts =>
      obtain ⟨rfl⟩ := g
      have varOnly (i : Fin 2) : ∃ j, ts i = .var j := by
        cases ts i with
        | func g _ => cases g
        | var j => exact ⟨j,rfl⟩
      choose t ht using varOnly
      rw [funext ht]
      exact relM (Sum.elim v xs (t 0)) (Sum.elim v xs (t 1))
    | imp _ _ a b => exact impM (a xs) (b xs)
    | all _ a => exact allM fun i => a (Fin.snoc xs i)
  unfold Core.satisfies Formula.Realize
  apply aux

theorem checkM (T : Finset L.Sentence) (r : Set ℕ) :
    MeasurableSet {p : Space | checks T r p} := by
  have coord (n j : ℕ) : MeasurableSet {p : Space | p.2.2 n = j} :=
    eqM (fun p => p.2.2 n) j (by fun_prop)
  have code (z : ℕ) (s : Space → Set ℕ) (h : ∀ i, MeasurableSet {p | i ∈ s p}) :
      MeasurableSet {p | Codes p.2 z (s p)} := by
    apply andM
    · apply allM
      intro i
      apply iffM _ (h i)
      exact eqM (fun p => row p.2 z i) true ((continuous_apply i).comp ((rowCont z).comp continuous_snd))
    · exact allM fun j => impM (relM j z) (exM fun i => coord i j)
  unfold checks
  refine andM (allM fun n => allM fun j => iffM ?_ (exM fun k =>
    andM (constM (k < n)) (coord k j))) (andM ?_ (andM ?_ ?_))
  · have eq : {p : Space | R p.2 j (p.2.2 n)} =
        {p : Space | ∃ k, p.2.2 n = k ∧ R p.2 j k} := by ext; simp
    rw [eq]
    exact exM fun k => andM (coord n k) (relM j k)
  · exact allM fun x => allM fun y => impM (allM fun t =>
      iffM (relM t x) (relM t y)) (constM (x = y))
  · have e : {p : Space | Models (R p.2) T} =
        {p : Space | ∀ q : T, Core.satisfies (R p.2) q.val default} := by
      ext; simp [Models]; exact forall_congr' fun a => forall_congr' fun _ => iff_of_eq (congrArg (Core.satisfies _ a) (Subsingleton.elim _ _))
    rw [e]
    exact allM fun q => formM q.val default
  · refine exM fun a => exM fun i => exM fun m => exM fun z =>
      andM (code a (fun _ => r) (fun j => constM (j ∈ r))) (andM
        (code z (fun p => {j | p.1 j = true}) ?_) (andM (formM _ ![a,i,m]) (relM z m)))
    intro j
    exact eqM (fun p => p.1 j) true (by fun_prop)

theorem certCoanalytic (T : Finset L.Sentence) (r : Set ℕ) : coanalytic (cert T r) := by
  let D : Set (Space × Baire) := {p | ∀ n, R p.1.2 (p.2 (n+1)) (p.2 n)}
  have dm : MeasurableSet D := by
    have eq : D = {p : Space × Baire | ∀ n i j : ℕ,
        p.2 (n+1) = i → p.2 n = j → R p.1.2 i j} := by ext; simp [D]
    rw [eq]
    have ev (n j : ℕ) : MeasurableSet {p : Space × Baire | p.2 n = j} :=
      (isClosed_eq (by fun_prop : Continuous (fun p : Space × Baire => p.2 n))
        (continuous_const (y := j))).measurableSet
    exact allM fun n => allM fun i => allM fun j => impM (ev _ _) (impM (ev _ _)
      ((relM i j).preimage measurable_fst))
  change analytic (cert T r)ᶜ
  have eq : (cert T r)ᶜ = {p | checks T r p}ᶜ ∪ Prod.fst '' D := by
    ext p
    change ¬ (checks T r p ∧ WellFounded (R p.2)) ↔ ¬ checks T r p ∨ _
    rw [not_and_or, wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
    exact or_congr Iff.rfl ⟨fun ⟨⟨f,h⟩⟩ => ⟨(p,f),h,rfl⟩,fun ⟨⟨s,f⟩,h,e⟩ => by
      change s = p at e
      subst s
      exact ⟨⟨f,h⟩⟩⟩
  rw [eq,Set.union_eq_iUnion]
  apply analytic_iUnion
  rintro (_|_)
  · exact analytic_projection (analytic_of_borel dm)
  · exact analytic_of_borel (checkM T r).compl

theorem isoTruth {A : Type u} [Nonempty A] {B : Type v} [Nonempty B]
    {e : A → A → Prop} {f : B → B → Prop} (i : A ≃ B)
    (h : ∀ x y, e x y ↔ f (i x) (i y)) {α : Type} (q : Form α) (s : α → A) :
    Core.satisfies e q s ↔ Core.satisfies f q (i ∘ s) := by
  let _ := Core.interpret e
  let _ := Core.interpret f
  let j : A ≃[L] B := ⟨i,(by intro n g; cases g),(by intro n g x; exact (h _ _).symm)⟩
  exact (j.toElementaryEmbedding.map_formula q s).symm

theorem isoModels {A : Type u} [Nonempty A] {B : Type v} [Nonempty B]
    {e : A → A → Prop} {f : B → B → Prop} (i : A ≃ B)
    (h : ∀ x y, e x y ↔ f (i x) (i y)) (T : Finset L.Sentence) :
    Models e T ↔ Models f T := by
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  exact (isoTruth i h q default).trans (iff_of_eq
    (congrArg (Core.satisfies f q) (Subsingleton.elim _ _)))

theorem levelMap {A : Type u} [Nonempty A] {B : Type v} [Nonempty B]
    {e : A → A → Prop} {f : B → B → Prop} (i : A → B)
    (h : SetTheory.elementary e f i) (a b c : A) :
    level e canonical false true a b c ↔ level f canonical false true (i a) (i b) (i c) := by
  unfold level
  rw [h,show i ∘ ![a,b,c] = ![i a,i b,i c] by funext j; fin_cases j <;> rfl]

def Agrees (T : Finset L.Sentence) :=
  ∀ (U : Set V) [Nonempty U], Down memV U → Models (sub memV U) T →
    Agreement memV U canonical

theorem sound {T : Finset L.Sentence} (agree : Agrees T) {r : Set ℕ} {p : Space}
    (h : p ∈ cert T r) :
    ∃ i m, level memV canonical false true (bits r) i m ∧ binary p.1 ∈ m ∧
      ∀ y : Cantor, binary y ∈ m → ∃ j, row p.2 j = y := by
  obtain ⟨⟨nat,ext,models,a,i,m,z,ha,hz,lev,zm⟩,wf⟩ := h
  obtain ⟨B,c,iso,im,_⟩ := Mostowski.externalCollapse (R p.2) wf ext
  let S := Set.range c
  let f : ℕ ≃ S := Equiv.ofInjective c iso.2.2.1
  let : Nonempty S := ⟨f 0⟩
  have d : Down memV S := by
    rintro x _ hx ⟨j,rfl⟩
    obtain ⟨k,_,e⟩ := (im j x).mp hx
    exact ⟨k,e⟩
  have hf : ∀ j k, R p.2 j k ↔ sub memV S (f j) (f k) := iso.2.2.2
  obtain ⟨_,_,_,_,_,st⟩ := agree S d ((isoModels f hf T).mp models)
  have num (n) : c (p.2.2 n) = vn n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      apply ZFSet.ext
      intro x
      rw [im,vnMem]
      constructor
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨k,hk,rfl⟩ := (nat n j).mp hj
        exact ⟨k,hk,(ih k hk).symm⟩
      · rintro ⟨k,hk,rfl⟩
        exact ⟨_,(nat n _).mpr ⟨k,hk,rfl⟩,ih k hk⟩
  have read {b s} (hb : Codes p.2 b s) : c b = bits s := by
    apply ZFSet.ext
    intro x
    rw [im,bits,ZFSet.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨k,rfl⟩ := hb.2 _ hj
      exact ⟨⟨k,(hb.1 k).mp hj⟩,(num k).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,(hb.1 k.val).mpr k.property,num _⟩
  have up : level memV canonical false true (c a) (c i) (c m) :=
    ((st.2.2.2 false true (f a) (f i)).2.2 (f m)).mp
      ((levelMap f (fun q v => isoTruth f hf q v) a i m).mp lev)
  rw [read ha] at up
  refine ⟨_,_,up,?_,?_⟩
  · change bits {j | p.1 j = true} ∈ c m
    rw [← read hz]
    exact (iso.2.2.2 _ _).mp zm
  · intro y hy
    obtain ⟨j,_,e⟩ := (im m _).mp hy
    refine ⟨j,?_⟩
    funext k
    apply Bool.eq_iff_iff.mpr
    change R p.2 (p.2.2 k) j ↔ _
    rw [iso.2.2.2,num,e]
    exact bitsIff _ _

theorem comparable {T : Finset L.Sentence} (agree : Agrees T) {r : Set ℕ} {p q : Space}
    (hp : p ∈ cert T r) (hq : q ∈ cert T r) :
    (∃ j, row p.2 j = q.1) ∨ (∃ j, row q.2 j = p.1) := by
  obtain ⟨D,l,rep,_⟩ := canonicalWorks ambientZF least
  have C : Context D canonical := ⟨ambientZF,least,l,rep⟩
  have laws := hierarchyLaws C false true (bits r)
  obtain ⟨i,m,hm,x,rows⟩ := sound agree hp
  obtain ⟨j,n,hn,y,cols⟩ := sound agree hq
  have a := laws.2.1 i m hm
  have b := laws.2.1 j n hn
  rcases (ordinalComparison memV ambientZF i j a.1 b.1).1 with lt|eq|gt
  · exact .inr (cols _ ((b.2.2.2.1 i m lt hm).1 _ x))
  · subst j
    exact .inr (cols _ ((laws.1 i a.1).unique hm hn ▸ x))
  · exact .inl (rows _ ((a.2.2.2.1 j n gt hn).1 _ y))

open Cardinal

theorem hullModels {H : Set V} [Nonempty H]
    (el : SetTheory.elementary (sub memV H) memV Subtype.val)
    {T : Finset L.Sentence} (hT : (T : L.Theory) ⊆ Core.ZF) :
    Models (sub memV H) T := by
  intro σ hσ
  let _ := Core.interpret memV
  let _ := Core.interpret (sub memV H)
  have h := el (Formula.relabel (Empty.elim : Empty → Fin 0) σ) default
  have z := ambientZF σ (hT hσ)
  unfold Core.satisfies at h ⊢
  simp only [Formula.realize_relabel] at h
  rw [Subsingleton.elim (default ∘ (Empty.elim : Empty → Fin 0) : Empty → H) default,
    Subsingleton.elim ((Subtype.val ∘ (default : Fin 0 → H)) ∘ Empty.elim : Empty → V) default] at h
  apply h.mpr
  unfold Core.satisfies at z
  exact (iff_of_eq (congrArg (Formula.Realize σ) (Subsingleton.elim _ _))).mp z

theorem complete {T : Finset L.Sentence} (hT : (T : L.Theory) ⊆ Core.ZF)
    {r : Set ℕ} {x : Cantor} (hx : binary x ∈ inner r) : ∃ d, (x,d) ∈ cert T r := by
  obtain ⟨i,m,lev,xm⟩ := hx
  let A := insert (bits r) (insert i (insert m (insert (binary x) (Set.range vn))))
  have ca : A.Countable := ((((Set.countable_range vn).insert _).insert _).insert _).insert _
  obtain ⟨H,ne,inc,size,_,el⟩ := Hulls.membershipHull memV A
  have cnt : Countable H := mk_le_aleph0_iff.mp
    (size.trans (max_le le_rfl (le_aleph0_iff_set_countable.mpr ca)))
  have hn (n : ℕ) : vn n ∈ H := inc (by simp [A])
  have inf : Infinite H := Infinite.of_injective (fun n => (⟨vn n,hn n⟩ : H))
    fun _ _ e => vnInjective (congrArg Subtype.val e)
  let e : ℕ ≃ H := nonempty_equiv_of_countable.some
  let ν (n) := e.symm ⟨vn n,hn n⟩
  have ev (n) : (e (ν n)).val = vn n := congrArg Subtype.val (e.apply_symm_apply _)
  let d : Diagram := (fun ij => decide ((e ij.1).val ∈ (e ij.2).val),ν)
  have rel (a b) : R d a b ↔ sub memV H (e a) (e b) := decide_eq_true_iff
  have edges (a b) : R d a b ↔ (e a).val ∈ (e b).val := rel _ _
  have read (j) (s) (eq : (e j).val = bits s) : Codes d j s := by
    constructor
    · intro n
      change R d (ν n) j ↔ _
      rw [edges,ev,eq]
      exact bitsIff _ _
    · intro z h
      rw [edges,eq] at h
      obtain ⟨k,hk⟩ := ZFSet.mem_range.mp h
      exact ⟨k.val,e.injective (Subtype.ext ((ev k.val).trans hk))⟩
  obtain ⟨a,ea⟩ := e.surjective ⟨bits r,inc (by simp [A])⟩
  obtain ⟨b,eb⟩ := e.surjective ⟨i,inc (by simp [A])⟩
  obtain ⟨c,ec⟩ := e.surjective ⟨m,inc (by simp [A])⟩
  obtain ⟨z,ez⟩ := e.surjective ⟨binary x,inc (by simp [A])⟩
  refine ⟨d,⟨?_,?_,(isoModels e rel T).mpr (hullModels el hT),a,b,c,z,
    read _ _ (congrArg Subtype.val ea),read _ _ (congrArg Subtype.val ez),?_,?_⟩,?_⟩
  · intro n j
    change R d j (ν n) ↔ ∃ k, k < n ∧ ν k = j
    rw [edges,ev,vnMem]
    exact exists_congr fun k => and_congr_right fun _ =>
      ⟨fun h => e.injective (Subtype.ext ((ev k).trans h)),
       fun h => (ev k).symm.trans (congrArg (fun t => (e t).val) h)⟩
  · intro j k h
    apply e.injective
    apply (Hulls.inherited memV ZFSet.mem_wf (fun _ _ => ZFSet.ext) H el).2
    intro t
    obtain ⟨u,rfl⟩ := e.surjective t
    exact (rel _ _).symm.trans ((h u).trans (rel _ _))
  · apply (levelMap e (fun q v => isoTruth e rel q v) _ _ _).mpr
    rw [ea,eb,ec]
    exact (levelMap _ el _ _ _).mpr lev
  · rw [edges,ez,ec]
    exact xm
  · exact (InvImage.wf (fun j => (e j).val) ZFSet.mem_wf).mono fun j k h => (edges j k).mp h

private theorem other {U : Set Cantor} (h : IsOpen U) {x} (hx : x ∈ U) :
    ∃ y ∈ U, y ≠ x := by
  obtain ⟨_,⟨a,n,rfl⟩,ha,subU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx h
  rw [← PiNat.mem_cylinder_iff_eq.mp ha] at subU
  refine ⟨_,subU (PiNat.update_mem_cylinder x n (!(x n))),?_⟩
  intro e
  have eq := congrFun e n
  simp at eq

theorem thin {T : Finset L.Sentence} (agree : Agrees T) {r : Set ℕ}
    (f : Cantor → Space) (cf : Continuous f) (hi : Function.Injective (Prod.fst ∘ f))
    (hf : ∀ x, f x ∈ cert T r) : False := by
  let A (j : ℕ) := {p : Cantor × Cantor | row (f p.1).2 j = (f p.2).1}
  let B : ℕ ⊕ ℕ → Set (Cantor × Cantor) :=
    Sum.elim A (fun j => Prod.swap ⁻¹' A j)
  have cl (j) : IsClosed (A j) :=
    isClosed_eq ((rowCont j).comp (continuous_snd.comp (cf.comp continuous_fst)))
      (continuous_fst.comp (cf.comp continuous_snd))
  have closed (i) : IsClosed (B i) := by
    cases i with
    | inl j => exact cl j
    | inr j => exact (cl j).preimage continuous_swap
  have cover : (⋃ i, B i) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x,y⟩
    rcases comparable agree (hf x) (hf y) with ⟨j,hj⟩|⟨j,hj⟩
    · exact Set.mem_iUnion.mpr ⟨.inl j,hj⟩
    · exact Set.mem_iUnion.mpr ⟨.inr j,hj⟩
  obtain ⟨i,⟨x,y⟩,h⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  have impossible (j : ℕ) (a b : Cantor) (h : (a,b) ∈ interior (A j)) : False := by
    have op := isOpen_interior (s := A j)
    have cv : Continuous (fun z : Cantor => (a,z)) := continuous_const.prodMk continuous_id
    obtain ⟨b',hb',ne⟩ := other (op.preimage cv) (x := b) h
    have e : row (f a).2 j = (f b).1 := interior_subset (s := A j) h
    have e' : row (f a).2 j = (f b').1 := interior_subset (s := A j) hb'
    exact ne (hi (e'.symm.trans e))
  cases i with
  | inl j => exact impossible j x y h
  | inr j =>
    apply impossible j y x
    apply mem_interior_iff_mem_nhds.mpr
    exact (continuous_swap.continuousAt (x := (y,x))).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp h)

theorem onSpace (h : CoanalyticPSP.{u}) (G : Set Space) (hg : coanalytic G) :
    PerfectSetProperty G := by
  let e : ULift.{u} Space ≃ₜ Space := Homeomorph.ulift
  let : PolishSpace (ULift.{u} Space) := e.isClosedEmbedding.polishSpace
  borelize (ULift.{u} Space)
  have h' : coanalytic (e ⁻¹' G) := analytic_preimage e.continuous.measurable
    (show analytic Gᶜ from hg)
  rcases h _ h' with small|⟨f,hf,subG⟩
  · left
    rw [← Set.image_preimage_eq G e.surjective]
    exact small.image _
  · right
    refine ⟨e ∘ f,e.isEmbedding.comp hf,?_⟩
    rintro _ ⟨x,rfl⟩
    exact subG (Set.mem_range_self x)

theorem countBinary (h : CoanalyticPSP.{u}) (r : Set ℕ) :
    {x | binary x ∈ inner r}.Countable := by
  obtain ⟨T,hT,ha⟩ := canonicalFragment.{1}
  have agree : Agrees T := ha memV ambientZF
  obtain ⟨G,hg,subG,unique⟩ := C05_08.uniformization _ (certCoanalytic T r)
  rcases onSpace h G hg with small|⟨f,hf,into⟩
  · apply (small.image Prod.fst).mono
    intro x hx
    obtain ⟨d,hd,_⟩ := unique x (complete hT hx)
    exact ⟨(x,d),hd,rfl⟩
  · have hi : Function.Injective (Prod.fst ∘ f) := by
      intro x y eq
      apply hf.injective
      apply Prod.ext eq
      have hx := into (Set.mem_range_self x)
      apply (unique (f x).1 ⟨(f x).2,subG hx⟩).unique hx
      change (f x).1 = (f y).1 at eq
      rw [eq]
      exact into (Set.mem_range_self y)
    exact (thin agree f hf.continuous hi (fun x => subG (into (Set.mem_range_self x)))).elim

theorem allBits {a : V} (ha : setIncl memV a naturals) :
    ∃ x : Cantor, binary x = a := by
  let x : Cantor := fun i => decide (memV (vn i) a)
  refine ⟨x,ZFSet.ext fun y => ?_⟩
  by_cases hy : memV y naturals
  · obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
    exact (bitsIff _ i).trans (show x i = true ↔ _ from decide_eq_true_iff)
  · exact iff_of_false (fun h => hy (bitsIncl _ _ h)) (fun h => hy (ha _ h))

theorem gap (h : CoanalyticPSP.{u}) : OmegaOneGap := by
  intro r
  have I := (innerFacts r).1
  have wn : naturals ∈ inner r :=
    I.2.1 _ ((JointFoundations.FND02.Reflection.ordIff _ _).mpr (Verify.omegaOrd ambientZF least))
  let w : inner r := ⟨naturals,wn⟩
  let : Nonempty (inner r) := ⟨w⟩
  let J := sub memV (inner r)
  obtain ⟨_,a,c,A,l,f,pow,hl,g,iso⟩ := innerOrder r w rfl
  obtain ⟨_,k,_,hk,_⟩ := firstUncountables memV ambientZF
    (ambient _ (Set.mem_insert _ _)) naturals least
  refine ⟨w,l,k,rfl,hl,hk,?_⟩
  have smallA : A.val.toSet.Countable := by
    apply ((countBinary h r).image binary).mono
    intro x hx
    have mx := I.1 x A.val hx A.property
    have inc := (pow ⟨x,mx⟩).mp hx
    have subX : setIncl memV x naturals := by
      intro y hy
      exact inc ⟨y,I.1 y x hy mx⟩ hy
    obtain ⟨b,hb⟩ := allBits subX
    exact ⟨b,show binary b ∈ inner r from hb.symm ▸ mx,hb⟩
  have smallL : Countable ↥l.val := by
    have cnt : Countable ↥A.val := smallA.to_subtype
    have val (x : ↥A.val) : ∃ y : ↥l.val, graphValue memV f.val x.val y.val := by
      let X : inner r := ⟨x.val,I.1 _ _ x.property A.property⟩
      obtain ⟨y,v⟩ := (g.1.2 X x.property).exists
      exact ⟨⟨y.val,(iso.2.2.2.1 y).mpr ⟨X,v⟩⟩,(valueIff I.1 _ _ _).mp v⟩
    choose F hF using val
    apply Function.Surjective.countable (f := F)
    intro y
    let Y : inner r := ⟨y.val,I.1 _ _ y.property l.property⟩
    obtain ⟨x,v⟩ := (iso.2.2.2.1 Y).mp y.property
    let X : ↥A.val := ⟨x.val,iso.2.1 x Y v⟩
    exact ⟨X,Subtype.ext ((((graphIff I.1 f A).mp g).1.2 _ X.property).unique
      (hF X) ((valueIff I.1 f x Y).mp v))⟩
  obtain ⟨o,ho,G,hG,into,inj⟩ := (ExternalGround.countability _).mpr smallL
  have subO := ho.2 _ least.1
  exact ((successorBounds _ ambientZF _ _ hk).2.2 _).mpr
    ⟨(ordIff ambientZF I.1 l).mp hl.2.1.1,G,hG,
      fun x y v => subO _ (into x y v),inj⟩

end Diagrams

theorem criterion_conditional : Expected.criterion.{u} :=
  ⟨Diagrams.gap,gapImpliesCoanalytic⟩

end PC2D1.FND06.D01_05

universe v8_closure_f706bb3128501a17_u0
theorem _root_.«PC2D1».«FND06».«D01_05».«codedDichotomy» : _root_.«PC2D1».«FND06».«D01_05».«Expected».«codedDichotomy».{v8_closure_f706bb3128501a17_u0} :=
  @_root_.«PC2D1».«FND06».«D01_05».«codedDichotomy_conditional».{v8_closure_f706bb3128501a17_u0}
theorem _root_.«PC2D1».«FND06».«D01_05».«criterion» : _root_.«PC2D1».«FND06».«D01_05».«Expected».«criterion».{v8_closure_f706bb3128501a17_u0} :=
  @_root_.«PC2D1».«FND06».«D01_05».«criterion_conditional».{v8_closure_f706bb3128501a17_u0}
theorem _root_.«PC2D1».«FND06».«D01_05».«dichotomy» : _root_.«PC2D1».«FND06».«D01_05».«Expected».«dichotomy» :=
  @_root_.«PC2D1».«FND06».«D01_05».«dichotomy_conditional»
theorem _root_.«PC2D1».«FND06».«D01_05».«pointclasses» : _root_.«PC2D1».«FND06».«D01_05».«Expected».«pointclasses».{v8_closure_f706bb3128501a17_u0} :=
  @_root_.«PC2D1».«FND06».«D01_05».«pointclasses_conditional».{v8_closure_f706bb3128501a17_u0}
