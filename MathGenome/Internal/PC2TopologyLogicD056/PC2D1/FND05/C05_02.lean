import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.KBOrder

namespace PC2D1.FND05.C05_02
open OracleBlocks
open Lightface SequenceTrees Oracle KBOrder StringCodes C05_01 TreeNormalForm FND04.PairData FND04.Pair
open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
set_option maxHeartbeats 800000

def mix (Z : Set ℕ) (x : ℕ → List ℕ) (s : List ℕ) : List InputRow :=
  (List.range s.length).map fun i => (bit Z i,x i,s.getD i 0)

def sectionTree (Z : Set ℕ) (r e a : ℕ) (x : ℕ → List ℕ) : SequenceTrees.Tree ℕ :=
  ⟨{s | mix Z x s ∈ synchronized r e a}, by
    rintro s _ ⟨u,rfl⟩ h
    apply TreeNormalForm.single.2.1 r e a _ h
    have eq : mix Z x s = (mix Z x (s ++ u)).take s.length := by
      apply List.ext_getElem
      · simp [mix]
      intro i hi _
      have l : i < s.length := by simpa [mix] using hi
      simp [mix,List.getD,l,List.getElem?_append_left l]
    exact eq ▸ List.take_prefix _ _⟩

theorem branch {r} (Z e a) (x : Reals r) :
    (∃ w, w ∈ body (sectionTree Z r e a (fun i => List.ofFn (rows x i)))) ↔
      ∃ w, ∀ n, SequenceTrees.initial (inputs Z x w) n ∈ synchronized r e a := by
  apply exists_congr
  intro w
  apply forall_congr'
  intro n
  have eq : mix Z (fun i => List.ofFn (rows x i)) (SequenceTrees.initial w n) =
      SequenceTrees.initial (inputs Z x w) n := by
    apply List.ext_getElem
    · simp [mix,SequenceTrees.initial]
    intro i _ hi
    have l : i < n := by simpa [SequenceTrees.initial] using hi
    simp [mix,SequenceTrees.initial,inputs,List.getD,l]
  change mix Z (fun i => List.ofFn (rows x i)) (SequenceTrees.initial w n) ∈ synchronized r e a ↔ _
  rw [eq]

def packed (q b d : ℕ) : List InputRow :=
  (List.range (decode q).length).map fun i =>
    (decide (read b i = 1),decode (read d i),read q i)

open Primrec in
theorem packedPR {q b d : ℕ → ℕ} (hq : Primrec q) (hb : Primrec b) (hd : Primrec d) :
    Primrec (fun n => packed (q n) (b n) (d n)) :=
  list_map (list_range.comp (list_length.comp (decode_pr.comp hq)))
    (((Primrec.eq.comp (read_pr.comp (hb.comp fst) snd) (.const 1)).decide).pair
      ((decode_pr.comp (read_pr.comp (hd.comp fst) snd)).pair (read_pr.comp (hq.comp fst) snd))).to₂

def tabulate (q : ℕ) (x : Baire) := code ((List.range (decode q).length).map x)

theorem packedEq (q Z x) :
    packed q (tabulate q (characteristic Z)) (tabulate q (fun i => code (x i))) =
      mix Z x (decode q) := by
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  have e := read_code (decode q) i
  rw [code_decode] at e
  simp [tabulate,read_code,List.getD,h,characteristic,e]

variable {α : Type} {E : Env α}

theorem sectionC {Z : α → Set ℕ} {x : α → ℕ → List ℕ} {r e a q : α → ℕ}
    (hz : RC E (fun p => characteristic (Z p)))
    (hx : RC E (fun p i => code (x p i)))
    (hr : C E r) (he : C E e) (ha : C E a) (hq : C E q) :
    C E (fun p => truth (decode (q p) ∈ (sectionTree (Z p) (r p) (e p) (a p) (x p)).val)) := by
  have l := hq.map (Primrec.list_length.comp decode_pr)
  have t := (hr.pair (he.pair (ha.pair (hq.pair ((l.tab (w := fun p => characteristic (Z p)) hz).pair (l.tab (w := fun p i => code (x p i)) hx))))))
  have j := sndT_pr.comp (sndT_pr.comp sndT_pr)
  have h := syncComp fstT_pr (fstT_pr.comp sndT_pr) (fstT_pr.comp (sndT_pr.comp sndT_pr))
    (packedPR (fstT_pr.comp j) (fstT_pr.comp (sndT_pr.comp j)) (sndT_pr.comp (sndT_pr.comp j)))
  apply (t.map (truthPR h)).eq
  intro p
  simp only [Machine.left,Machine.right,syncTest]
  have hp := packedEq (q p) (Z p) (x p)
  unfold tabulate at hp
  rw [hp]
  rfl

def uniTree (z : Base) (i : ℕ) :=
  sectionTree (oracle z) 0 (fstT i) (sndT i) (fun _ => [])

theorem uniPR : PrimrecPred (fun p : ℕ × ℕ => decode p.2 ∈ (uniTree none p.1).val) := by
  have h := syncComp (.const 0) (fstT_pr.comp fstT_pr) (sndT_pr.comp fstT_pr)
    (packedPR sndT_pr (.const 0) (.const 0))
  apply (h.comp (pairT_pr.comp Primrec.fst Primrec.snd)).of_eq
  intro p
  simp only [Machine.left,Machine.right,syncTest]
  have eq : packed p.2 0 0 = mix (oracle none) (fun _ => []) (decode p.2) := by
    apply List.map_congr_left
    intro i _
    have e := read_code (decode p.2) i
    rw [code_decode] at e
    rw [e]; simp [StringCodes.read,head,oracle,bit,show decode 0 = [] from decode_code []]
  rw [eq]
  rfl

def one {δ : Type} (i : δ) : Fin 1 → δ := fun _ => i
theorem oneNum (i : ℕ) : num (one i) = i := by simp [num,List.ofFn_succ,one,tupleT]
theorem oneReal (x : Baire) : real (one x) = x := by
  funext i
  simp [real,interleave,one]

theorem sigmaEq {m r z} {P Q : Lightface.Relation m r} (h : Sigma11 z P)
    (e : ∀ a x, P a x ↔ Q a x) : Sigma11 z Q := by
  rwa [← show P = Q from funext fun a => funext fun x => propext (e a x)]

theorem mapSigma {m r n t z} {P : Lightface.Relation n t} (h : Sigma11 z P)
    (u : Numbers m → Reals r → Numbers n) (v : Numbers m → Reals r → Reals t)
    (p : C (ctx z m r) (fun b => num (u b.1 b.2)))
    (q : RC (ctx z m r) (fun b => real (v b.1 b.2))) :
    Sigma11 (m := m) (r := r) z (fun a x => P (u a x) (v a x)) := by
  obtain ⟨e,he⟩ := p.program
  obtain ⟨d,hd⟩ := C.program q
  exact sigmaPre u v ⟨⟨e,fun a x => he (a,x)⟩,⟨d,fun a x i => hd ((a,x),i)⟩⟩ h

def U (z : Base) (e i : ℕ) := universal (m := 1) (r := 0) z (Fin.cons e (one i)) Fin.elim0

theorem universalInt (z : Base) (A) (h : Sigma11 z (integers A)) :
    ∃ e, ∀ i, i ∈ A ↔ U z e i := by
  obtain ⟨e,p⟩ := (universality.1 1 0 z).2 _ h
  exact ⟨e,fun i => p (one i) Fin.elim0⟩

theorem uSigma (z : Base) {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Sigma11 z (integers {i | U z (f i) (g i)}) := by
  apply mapSigma (m := 1) (r := 0) (universality.1 1 0 z).1
    (fun a _ => Fin.cons (f (a 0)) (one (g (a 0)))) (fun _ _ => Fin.elim0)
  · have p := (C.input (ctx z 1 0)).eq (v := fun b => b.1 0) fun b => by
      simp [ctx,num,List.ofFn_succ,tupleT]
    apply ((p.map hf).pair (p.map hg)).eq
    intro b
    simp [num,List.ofFn_succ,tupleT,one]
  · exact C.const _ 0

theorem uniIff (z i) : WellFoundedTree (uniTree z i) ↔ ¬ U z (fstT i) (sndT i) := by
  have h := branch (oracle z) (fstT i) (sndT i) (Fin.elim0 : Reals 0)
  unfold U universal
  simp only [Fin.cons_zero,Fin.tail_cons,oneNum]
  apply not_congr
  simpa only [List.ofFn_zero,uniTree] using h

theorem indices : Expected.indices := by
  intro z
  refine ⟨uniTree z,fun h => h.symm ▸ uniPR,?_,?_,?_⟩
  · let D : Env ℕ := ⟨fun _ => oracle z,id⟩
    have t := sectionC (E := D) (Z := fun _ => oracle z) (x := fun _ _ => [])
      (C.last D).query (C.const _ 0) (C.const _ 0) (C.input D).left.left
      (C.input D).left.right (C.input D).right
    obtain ⟨d,h⟩ := t.program
    refine ⟨d,fun i q => ?_⟩
    simpa only [D,id_eq,Machine.left,Machine.right,truth,uniTree] using h (pairT i q)
  · apply sigmaEq (uSigma z fstT_pr sndT_pr)
    intro a x
    simp [integers,uniIff]
  · intro A h
    obtain ⟨e,p⟩ := universalInt z {i | i ∉ A} h
    refine ⟨pairT e,pairT_pr.comp (.const e) .id,fun i => ?_⟩
    simp [uniIff,← p]

theorem separation : Expected.separation := by
  intro z
  let A := {i | ¬ U z i i}
  have h : Pi11 z (integers A) := by
    apply sigmaEq (uSigma z .id .id)
    simp [integers,A]
  have k : ¬ Sigma11 z (integers A) := by
    intro ha
    obtain ⟨e,p⟩ := universalInt z A ha
    exact iff_not_self (p e).symm
  refine ⟨⟨A,h,k⟩,{x | x 0 ∈ A},?_,?_⟩
  · apply mapSigma (m := 0) (r := 1) (P := fun a x => ¬ integers A a x) h
      (fun _ x => one (x 0 0)) (fun _ _ => Fin.elim0)
    · simp only [oneNum]
      exact (parts z 0 1 0).atIndex (C.const _ 0)
    · exact C.const _ 0
  · intro b
    apply k
    apply mapSigma (m := 1) (r := 0) b (fun _ _ => Fin.elim0)
      (fun a _ => one (fun _ => a 0))
    · exact C.const _ 0
    · simp only [oneReal]
      exact (C.input (ctx z 1 0)).lift.eq fun p => by simp [ctx,num,List.ofFn_succ,tupleT]

def field (x : Baire) (i : ℕ) := x (pairT 0 i) = 1
def ltBit (x : Baire) (i j : ℕ) := x (pairT (i+1) j) = 1
def valid (x : Baire) (i j k : ℕ) :=
  x i ≤ 1 ∧
  (ltBit x i j → field x i ∧ field x j) ∧
  ¬ ltBit x i i ∧
  (ltBit x i j → ltBit x j k → ltBit x i k) ∧
  (field x i → field x j → ¬ ltBit x i j → ¬ ltBit x j i → i = j)

def checks (x : Baire) (n : ℕ) := valid x (fstT n) (fstT (sndT n)) (sndT (sndT n))

theorem woIff (x : Baire) : x ∈ wellOrders ↔ (∀ n, checks x n) ∧
    ¬ ∃ y : Baire, ∀ n, ltBit x (y (n+1)) (y n) := by
  let c := ofName {i | x i = 1}
  change (∀ i, x i ≤ 1) ∧ c ∈ WO ↔ _
  rw [descent]
  constructor
  · rintro ⟨b,⟨s,l⟩,d⟩
    have v (i j k) : valid x i j k := by
      refine ⟨b i,s i j,?_,?_,?_⟩
      · intro h
        exact l.irrefl ⟨i,(s i i h).1⟩ h
      · intro h g
        exact l.trans ⟨i,(s i j h).1⟩ ⟨j,(s i j h).2⟩ ⟨k,(s j k g).2⟩ h g
      · intro hi hj f g
        exact congrArg Subtype.val (l.trichotomous ⟨i,hi⟩ ⟨j,hj⟩ f g)
    exact ⟨fun _ => v _ _ _,d⟩
  · rintro ⟨h,d⟩
    have v (i j k) : valid x i j k := by
      simpa only [checks,Machine.left,Machine.right] using h (pairT i (pairT j k))
    exact ⟨fun i => (v i 0 0).1,⟨fun i j => (v i j 0).2.1,{
      irrefl := fun i => (v i 0 0).2.2.1
      trans := fun i j k => (v i j k).2.2.2.1
      trichotomous := fun i j f g => Subtype.ext ((v i j 0).2.2.2.2 i.property j.property f g)
    }⟩,d⟩

def Test (E : Env α) (P : α → Prop) := C E (fun a => truth (P a))
variable {P Q : α → Prop} {f g : α → ℕ}

theorem Test.imp (h : Test E P) (k : Test E Q) : Test E (fun a => P a → Q a) := by
  apply (C.not (C.and h (C.not k))).eq
  intro a
  exact truthEq (by tauto)

theorem eqTest (h : C E f) (k : C E g) : Test E (fun a => f a = g a) := by
  simpa only [Machine.left,Machine.right,Test] using
    (h.pair k).map (truthPR (Primrec.eq.comp fstT_pr sndT_pr))

theorem ltTest {x : α → Baire} (p : RC E x) (h : C E f) (k : C E g) :
    Test E (fun a => ltBit (x a) (f a) (g a)) :=
  eqTest (p.atIndex ((h.map Primrec.succ).pair k)) (C.const _ 1)

theorem checksTest {x : α → Baire} (p : RC E x) (h : C E f) :
    Test E (fun a => checks (x a) (f a)) := by
  have i := h.left
  have j := h.right.left
  have k := h.right.right
  have fi := eqTest (p.atIndex ((C.const _ 0).pair i)) (C.const _ 1)
  have fj := eqTest (p.atIndex ((C.const _ 0).pair j)) (C.const _ 1)
  have ij := ltTest p i j
  have b := (p.atIndex i).map (truthPR (Primrec.nat_le.comp Primrec.id (.const 1)))
  exact C.and b (C.and (ij.imp (C.and fi fj)) (C.and (C.not (ltTest p i i))
    (C.and (ij.imp ((ltTest p j k).imp (ltTest p i k)))
      (fi.imp (fj.imp (Test.imp (C.not ij) (Test.imp (C.not (ltTest p j i)) (eqTest i j))))))))

theorem testArith {m r z} {R : Lightface.Relation m r}
    (h : Test (ctx z m r) (fun b => R b.1 b.2)) : Arithmetic z R := by
  obtain ⟨e,p⟩ := C.program h
  exact Arith.atom ⟨e,fun a x => p (a,x)⟩

theorem woPi (z : Base) : Pi11 z (reals wellOrders) := by
  let D := ctx z 1 2
  have n : C D (fun a => a.1 0) := (C.input D).eq fun a => by
    simp [D,ctx,num,List.ofFn_succ,tupleT]
  have h : Arithmetic (m := 1) (r := 2) z (fun a x => checks (x 1) (a 0)) :=
    testArith (checksTest (parts z 1 2 1) n)
  have k : Arithmetic (m := 1) (r := 2) z
      (fun a x => ltBit (x 1) (x 0 (a 0 + 1)) (x 0 (a 0))) :=
    testArith (ltTest (parts z 1 2 1) ((parts z 1 2 0).atIndex (n.map Primrec.succ))
      ((parts z 1 2 0).atIndex n))
  refine ⟨_,Arith.neg (Arith.conj (allArith h) (Arith.neg (allArith k))),fun a x => ?_⟩
  change (¬ x 0 ∈ wellOrders) ↔ _
  rw [woIff]
  simp only [Fin.cons_zero,show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_succ]
  constructor
  · intro p
    by_cases b : ∀ n, checks (x 0) n
    · obtain ⟨y,hy⟩ := not_not.mp (fun d => p ⟨b,d⟩)
      exact ⟨y,fun h => h.2 hy⟩
    · exact ⟨fun _ => 0,fun h => b h.1⟩
  · rintro ⟨y,u⟩ ⟨b,d⟩
    exact u ⟨b,fun v => d ⟨y,v⟩⟩

def witnessTree (z : Base) (e : ℕ) (x : Baire) :=
  sectionTree (oracle z) 1 e 0 (fun i => [x i])

def orderMap (z : Base) (e : ℕ) (x : Baire) :=
  characteristic (name (kbCode (code '' (witnessTree z e x).val)))

theorem treeC (z e) :
    ∃ d, ∀ x : Reals 1, computes d (inputOracle z x)
      (characteristic (code '' (witnessTree z e (x 0)).val)) := by
  let D : Env (Reals 1 × ℕ) := ⟨fun b => inputOracle z b.1,Prod.snd⟩
  have hz : RC D (fun _ => characteristic (oracle z)) := by
    apply ((C.last D).map Primrec.nat_double).query.eq
    intro a
    simp [D,Env.more,inputOracle,characteristic,evenBit]
  have hx : RC D (fun b => b.1 0) := by
    apply ((C.last D).readReal (Z := fun _ => oracle z)
      (w := fun a => real a.1.1) (fun _ => rfl)).eq
    intro a
    simp [real,interleave]
    exact congrArg (fun j => a.1.1 j a.2) (Subsingleton.elim _ _)
  have hd : RC D (fun b i => code [b.1 0 i]) :=
    C.bin hx (C.const _ 0) cons_pr
  have s := sectionC (E := D) (Z := fun _ => oracle z) (x := fun b i => [b.1 0 i])
    hz hd (C.const _ 1) (C.const _ e) (C.const _ 0) (C.input D)
  obtain ⟨d,p⟩ := s.program
  refine ⟨d,fun x q => ?_⟩
  have eq : truth (decode q ∈ (witnessTree z e (x 0)).val) =
      characteristic (code '' (witnessTree z e (x 0)).val) q := by
    have iff : q ∈ code '' (witnessTree z e (x 0)).val ↔
        decode q ∈ (witnessTree z e (x 0)).val := by
      constructor
      · rintro ⟨s,h,rfl⟩
        simpa using h
      · exact fun h => ⟨_,h,code_decode q⟩
    unfold truth characteristic
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [bit,iff]
  rw [← eq]
  exact p (x,q)

theorem mapProgram (z e) : ∃ d, ∀ x : Reals 1, ∀ i,
    orderMap z e (x 0) i ∈ phi d (inputOracle z x) i := by
  obtain ⟨k,hk⟩ := treeC z e
  obtain ⟨l,hl⟩ := KBOrder.effective.1
  let D : Env (Reals 1 × ℕ) := ⟨fun b => inputOracle z b.1,Prod.snd⟩
  let Y := fun b : Reals 1 × ℕ => code '' (witnessTree z e (b.1 0)).val
  have ask : C D.more (fun b => characteristic (Y b.1) b.2) :=
    (C.const _ k).run (C.last D) (fun b => hk b.1.1 b.2)
  have p : C D (fun b => orderMap z e (b.1 0) b.2) :=
    (C.const D l).simulate (Y := Y) (C.input D) ask (fun b => hl (Y b) b.2)
  obtain ⟨d,h⟩ := p.program
  exact ⟨d,fun x i => h (x,i)⟩

theorem binary (A : Set ℕ) (i) : characteristic A i ≤ 1 := by
  unfold characteristic
  cases bit A i <;> decide

theorem orders : Expected.orders := by
  intro z
  refine ⟨woPi z,?_⟩
  intro A ha
  obtain ⟨e,p⟩ := TreeNormalForm.single.2.2 z _ ha
  refine ⟨orderMap z e,mapProgram z e,fun _ i => binary _ i,fun x => ?_⟩
  have h : x ∉ A ↔ ∃ w, w ∈ body (witnessTree z e x) := by
    have t := branch (oracle z) e 0 (one x)
    simpa only [reals,witnessTree,rows,List.ofFn_succ,List.ofFn_zero,one] using
      (p Fin.elim0 (one x)).trans t.symm
  let T := witnessTree z e x
  have eq : {i | orderMap z e x i = 1} = name (kbCode (code '' T.val)) := by
    ext i
    simp [orderMap,T,characteristic,bit]
  change x ∈ A ↔ (∀ i, orderMap z e x i ≤ 1) ∧ _ ∈ woNames
  rw [eq,(coding.2.2 _),detection]
  exact ⟨fun u => ⟨fun i => binary _ i,fun v => h.mpr v u⟩,
    fun u => Classical.byContradiction fun v => u.2 (h.mp v)⟩

end
end PC2D1.FND05.C05_02
