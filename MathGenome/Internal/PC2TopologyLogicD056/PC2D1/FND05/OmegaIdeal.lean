import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaIdeal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.OmegaIdeal
open PC2D1.FND04 TwoSort RM RMTrees BinaryTrees SequenceTrees Function
open Oracle RMRecords RMOracleBounded RMOracleBounded.Std
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {I : Set (Set ℕ)} [Nonempty I]

theorem diag (ρ : ℕ → ℕ) (η : ℕ → I) (u : ℕ) :
    (RMOracle.diagonal u).Realize I ρ η ↔ ρ 0 ∈ jump (η u).val := by
  have h (r) := (standard I r η u).2.1
  simp [RMOracle.diagonal, Std.ex, Std.conj, Std.eq, h, jump]

theorem computation : Expected.computation := ⟨standard, fun _ _ => diag⟩

theorem jumps_iff : Models I D03.jumps ↔ JumpClosed I := by
  constructor
  · intro h X hx
    let a := RMOracle.diagonal 0
    let u := RMRecords.fresh a.fs
    have hu : u ∉ a.fs := fun e => lt_irrefl _ (RMGraphs.freshGt _ _ e)
    obtain ⟨Y, hy⟩ := (RMLogic.comprehend I a 0 u hu).mp
      (h _ ⟨0,u,hu,rfl⟩) (fun _ => 0) (fun _ => ⟨X,hx⟩)
    have e : Y.val = jump X := Set.ext fun n => by simpa [a,diag] using hy n
    exact e ▸ Y.property
  · rintro h s ⟨u,v,hv,rfl⟩
    apply (RMLogic.comprehend I _ _ _ hv).mpr
    intro ρ η
    exact ⟨⟨_,h _ (η u).property⟩,fun n => by simp [diag]⟩

theorem acaOfBase (h : Models I RCA0) : Models I ACA0 ↔ JumpClosed I := by
  rw [← jumps_iff]
  have d := D03.rangesAndJumps.2.1
  constructor
  · exact fun ha s hs => RMLogic.sound I ha (d.1 s hs)
  · intro hj s hs
    have hm : Models I (RCA0 ∪ D03.jumps) := fun t ht => ht.elim (h t) (hj t)
    exact hs.elim (h s) fun e => RMLogic.sound I hm (d.2 s e)

theorem modelIdeal (h : Models I RCA0) : Ideal I := by
  have comp := (RMLogic.modelsDeltaComprehension I).mp
    (fun s hs => h s (Or.inr hs))
  refine ⟨Set.nonempty_coe_sort.mp inferInstance,?_,?_⟩
  · rintro X hx Y ⟨e,he⟩
    obtain ⟨p,hp,d⟩ := (transcripts 0).2.1
    let η : ℕ → I := fun _ => ⟨X,hx⟩
    have test (r : ℕ → ℕ) : p.Realize I r η ↔ r 2 ∈ phi (r 0) X (r 1) := by
      have g := RMLogic.sound I h d r η
      rw [Formula.iff,Std.conj,Formula.Realize,Formula.Realize] at g
      exact (Iff.intro g.2 g.1).trans (standard I r η 0).1
    let r := fun i : ℕ => if i = 0 then e else 1
    let q := Formula.ex 2 (.conj (.equal (v 2) Arithmetic.zero) (result 0))
    obtain ⟨b,hb,db⟩ := RMGraphs.normal q (.ex 2 (.both (.basic (.equal ..)) (transcripts 0).1))
    have neg (n : ℕ) : b.Realize I (update r 1 n) η ↔ 0 ∈ phi e X n := by
      have g := RMLogic.sound I h db (update r 1 n) η
      rw [Formula.iff,Std.conj,Formula.Realize,Formula.Realize] at g
      refine (Iff.intro g.2 g.1).trans ?_
      have rr (s) := (standard I s η 0).1
      simp [q,Std.ex,Std.conj,Std.eq,rr,r,η]
    have pos (n : ℕ) : p.Realize I (update r 1 n) η ↔ n ∈ Y := by
      rw [test]
      by_cases hn : n ∈ Y <;> simp [hn,r,Part.eq_some_iff.mpr (he n),Oracle.characteristic,bit]
    obtain ⟨U,hu⟩ := comp 1 p b hp hb r η fun n => by
      rw [pos,neg,Part.eq_some_iff.mpr (he n)]
      by_cases hn : n ∈ Y <;> simp [hn,Oracle.characteristic,bit]
    have eqY : U.val = Y := Set.ext fun n => (hu n).trans (pos n)
    exact eqY ▸ U.property
  · intro X hx Y hy
    let η : ℕ → I := update (fun _ => ⟨X,hx⟩) 1 ⟨Y,hy⟩
    let t : Tm := Arithmetic.add (v 1) (v 1)
    let a := boundedEx false 1 (v 0) (.disj
      (.conj (.mem (v 1) 0) (.equal (v 0) t))
      (.conj (.mem (v 1) 1) (.equal (v 0) (Arithmetic.succ t))))
    have ha : Delta0 a := .ex _ _ _ (by simp [v,FirstOrder.Language.Term.varFinset])
      (.imp (.neg (RMGraphs.dc (.mem ..) (.equal ..))) (RMGraphs.dc (.mem ..) (.equal ..)))
    obtain ⟨U,hu⟩ := comp 0 a a.neg (RMGraphs.sd ha) (RMGraphs.sd (.neg ha))
      (fun _ => 0) η fun n => by simp [Formula.Realize]
    have je : U.val = join X Y := by
      ext n
      rw [hu]
      simp only [a,boundedEx,Std.ex,Std.conj,Std.disj,show comparison false = le from rfl,
        rle,Formula.Realize,t,ra,rs,rv,η,join,Set.mem_union,Set.mem_image]
      simp
      grind
    exact je ▸ U.property

theorem basicModel : Models I (Q ∪ {extensionality} ∪ sigmaInduction) := by
  rintro s ((hq|he)|hi)
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    rw [RMLogic.Semantics.validClose]
    simp [Arithmetic.qBodies] at ha
    rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp [Valid,ofArithmetic,HilbertSyntax.Formula.ex,Formula.Realize,Nat.mul_succ]
    intro ρ h; omega
    exact fun _ => rfl
  · have e : s = extensionality := he
    rw [e,extensionality,RMLogic.Semantics.validClose]
    intro ρ η
    simp only [Formula.Realize,Formula.iff,Std.conj,FirstOrder.Language.Term.realize_var,update_self]
    exact fun h => Subtype.ext (Set.ext fun i => ⟨(h i).1,(h i).2⟩)
  · obtain ⟨x,a,_,rfl⟩ := hi
    rw [inductionInstance,RMLogic.Semantics.validClose]
    intro ρ η
    rw [Formula.Realize,Std.conj,Formula.Realize,Formula.Realize]
    rintro ⟨hz,hs⟩ n
    induction n with
    | zero => exact (RMLogic.Semantics.realizeInst I (a:=a) (x:=x) (t:=Arithmetic.zero)
        rfl ρ η).mp hz
    | succ n ih =>
      have e := (RMLogic.Semantics.realizeInst I (a:=a) (x:=x)
        (t:=Arithmetic.succ (.var x)) rfl (update ρ x n) η).mp (hs n ih)
      simpa using e

open OracleBlocks PairData Pair
section Relative
variable {X : Set ℕ} {f g : ℕ → ℕ} {P Q' : ℕ → Prop}

def Rel (X : Set ℕ) (f : ℕ → ℕ) := ∃ F : Family, Generated F ∧ ∀ n, F X n = Part.some (f n)

theorem rel_iff : Rel X f ↔ functionReducible f X := by
  constructor
  · rintro ⟨F,h,e⟩
    obtain ⟨i,hi⟩ := h.uniform
    exact ⟨i,fun n => Part.eq_some_iff.mp ((hi X n).trans (e n))⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,((Generated.pr _ (pairT_pr.comp (.const i) Primrec.id)).bind generatedInterpreter),
      fun n => by simp [Part.eq_some_iff.mpr (hi n)]⟩

theorem Rel.pr (h : Primrec f) : Rel X f := ⟨_,.pr _ h,fun _ => rfl⟩
theorem Rel.comp (h : Rel X f) (k : Rel X g) : Rel X (fun n => f (g n)) := by
  obtain ⟨_,hf,ef⟩ := h
  obtain ⟨_,hg,eg⟩ := k
  exact ⟨_,hg.bind hf,fun n => by simp [eg,ef]⟩

theorem Rel.two {p : ℕ → ℕ → ℕ} (hp : Primrec₂ p) (h : Rel X f) (k : Rel X g) :
    Rel X (fun n => p (f n) (g n)) := by
  obtain ⟨_,hf,ef⟩ := h
  obtain ⟨_,hg,eg⟩ := k
  exact ⟨_,(hf.pair hg).bind (.pr _ (hp.comp fstT_pr sndT_pr)),fun n => by simp [eg,ef]⟩

def flag (p : Prop) : ℕ := by classical exact if p then 1 else 0
def Test (X : Set ℕ) (P : ℕ → Prop) := Rel X (fun n => flag (P n))

theorem Test.congr (h : Test X P) (e : ∀ n, P n ↔ Q' n) : Test X Q' :=
  (funext fun n => propext (e n) : P = Q') ▸ h

theorem Test.neg (h : Test X P) : Test X (fun n => ¬ P n) := by
  have k : Primrec (fun a : ℕ => if a = 0 then 1 else 0 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)
  unfold Test
  convert (Rel.pr k).comp h using 1
  funext n
  by_cases t : P n <;> simp [flag,t]

theorem Test.and (h : Test X P) (k : Test X Q') : Test X (fun n => P n ∧ Q' n) := by
  unfold Test
  convert Rel.two Primrec.nat_mul h k using 1
  funext n
  by_cases t : P n <;> simp [flag,t]
  split_ifs <;> grind

theorem Test.bounded {R : ℕ → ℕ → Prop}
    (hr : Test X (fun z => R (fstT z) (sndT z))) (hf : Primrec f) :
    Test X (fun n => ∀ i < f n, R n i) := by
  obtain ⟨H,hH,eH⟩ := hr
  let G : Family := fun _ _ => Part.some 1
  let K : Family := fun Y z => (H Y (pairT (fstT z) (fstT (sndT z)))).bind
    fun v => Part.some (v * sndT (sndT z))
  have hk : Generated K := by
    have t := (Generated.pr _ (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))).bind hH
    have u := (t.pair (.pr _ (sndT_pr.comp sndT_pr))).bind
      (.pr _ (Primrec.nat_mul.comp fstT_pr sndT_pr))
    simpa [K,Part.bind_assoc] using u
  refine ⟨_,(Generated.pr _ (pairT_pr.comp .id hf)).bind
    (generatedIteration G K (.pr _ (.const 1)) hk),fun n => ?_⟩
  simp only [Part.bind_some,Machine.left,Machine.right]
  generalize f n = l
  induction l with
  | zero => simp [iteration,G,flag]
  | succ l ih =>
    rw [iteration,ih,Part.bind_some]
    have e : (∀ i < l+1, R n i) ↔ R n l ∧ ∀ i < l, R n i := by
      constructor
      · exact fun h => ⟨h l (by omega),fun i hi => h i (by omega)⟩
      · rintro ⟨h,k⟩ i hi
        obtain rfl|hlt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
        · exact h
        · exact k i hlt
    simp only [id_eq,e]
    by_cases t : R n l <;> simp [K,eH,flag,t]
    split_ifs <;> grind

theorem testPR (h : PrimrecPred P) : Test X P := by
  classical
  exact Rel.pr (Primrec.ite h (.const 1) (.const 0))

theorem testChar (A : Set ℕ) : Test X (· ∈ A) ↔ turingLE A X := by
  have e : (fun n => flag (n ∈ A)) = Oracle.characteristic A := by
    funext n
    by_cases t : n ∈ A <;> simp [flag,Oracle.characteristic,bit,t]
  rw [Test,e,rel_iff,turingLE]

def EnvPR (r : ℕ → ℕ → ℕ) := ∀ i, Primrec (fun n => r n i)

theorem EnvPR.extend {r} (hr : EnvPR r) (i : ℕ) :
    EnvPR (fun z => update (r (fstT z)) i (sndT z)) := by
  intro j
  by_cases e : j = i
  · simpa [e] using sndT_pr
  · simpa [update_of_ne e] using (hr j).comp fstT_pr

theorem EnvPR.term {r} (hr : EnvPR r) (t : Tm) : Primrec (fun n => t.realize (r n)) := by
  induction t with
  | var i => exact hr i
  | @func n op args ih =>
    cases op with
    | zero => exact .const 0
    | succ => exact Primrec.succ.comp (ih 0)
    | add => exact Primrec.nat_add.comp (ih 0) (ih 1)
    | mul => exact Primrec.nat_mul.comp (ih 0) (ih 1)

def Good (η : ℕ → I) (a : Formula) :=
  ∃ A ∈ I, ∀ X, turingLE A X → ∀ r, EnvPR r → Test X (fun n => a.Realize I (r n) η)

def limit (d : Bool) (x : ℕ) := if d then x else x+1
theorem limitPR (d : Bool) : Primrec (limit d) := by
  cases d
  · exact Primrec.succ
  · exact Primrec.id

theorem diffLimit (d : Bool) (x y : ℕ) : RMLogic.difference d x y ↔ x < limit d y := by
  cases d
  · change (∃ z : ℕ, z+x=y) ↔ x < y+1
    exact ⟨fun ⟨_,h⟩ => by omega,fun h => ⟨y-x,by omega⟩⟩
  · exact diff x y

theorem deltaGood (h : Ideal I) (η : ℕ → I) {a : Formula} (ha : Delta0 a) : Good η a := by
  induction ha with
  | equal s t =>
    exact ⟨_,(η 0).property,fun _ _ _ hr => testPR (Primrec.eq.comp (hr.term s) (hr.term t))⟩
  | mem t u =>
    refine ⟨_,(η u).property,fun X hx r hr => ?_⟩
    exact Rel.comp ((testChar _).mpr hx) (Rel.pr (hr.term t))
  | cmp d s t =>
    refine ⟨_,(η 0).property,fun X _ r hr => ?_⟩
    apply (testPR (X:=X) (Primrec.nat_lt.comp (hr.term s) ((limitPR d).comp (hr.term t)))).congr
    exact fun n => ((RMLogic.order I d s t (r n) η).trans (diffLimit ..)).symm
  | neg _ ih =>
    obtain ⟨A,ha,k⟩ := ih
    exact ⟨A,ha,fun X e r hr => (k X e r hr).neg⟩
  | imp _ _ ia ib =>
    obtain ⟨A,ha,k⟩ := ia
    obtain ⟨B,hb,l⟩ := ib
    refine ⟨_,h.2.2 A ha B hb,fun X e r hr => ?_⟩
    exact ((k X ((leJoinLeft A B).trans e) r hr).and
      (l X ((leJoinRight A B).trans e) r hr).neg).neg.congr (fun n => by simp [Formula.Realize])
  | @all d i t a ht _ ih =>
    obtain ⟨A,ha,k⟩ := ih
    refine ⟨A,ha,fun X e r hr => ?_⟩
    apply (Test.bounded (R:=fun n j => a.Realize I (update (r n) i j) η)
      (k X e _ (hr.extend i)) ((limitPR d).comp (hr.term t))).congr
    intro n
    simp only [(RMLogic.bounds I d i t a (r n) η ht).1,diffLimit]
  | @ex d i t a ht _ ih =>
    obtain ⟨A,ha,k⟩ := ih
    refine ⟨A,ha,fun X e r hr => ?_⟩
    apply (Test.bounded (R:=fun n j => ¬ a.Realize I (update (r n) i j) η)
      (k X e _ (hr.extend i)).neg ((limitPR d).comp (hr.term t))).neg.congr
    intro n
    simp [(RMLogic.bounds I d i t a (r n) η ht).2,diffLimit]
  | alpha _ ab ih =>
    obtain ⟨A,ha,k⟩ := ih
    exact ⟨A,ha,fun X e r hr => (k X e r hr).congr fun n => RMLogic.alpha I ab (r n) η⟩

def loadWitness (r : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _ => r
  | i::l, z => loadWitness (update r i (fstT z)) l (sndT z)

theorem witnessPR {r} (hr : EnvPR r) {g} (hg : Primrec (g : ℕ → ℕ)) (l : List ℕ) :
    EnvPR (fun n => loadWitness (r n) l (g n)) := by
  induction l generalizing r g with
  | nil => exact hr
  | cons i l ih =>
    apply ih (r:=fun n => update (r n) i (fstT (g n))) _ (sndT_pr.comp hg)
    intro j
    by_cases e : j = i
    · simpa [e] using fstT_pr.comp hg
    · simpa [update_of_ne e] using hr j

theorem witnessIff (a : Formula) (l : List ℕ) (r : ℕ → ℕ) (η : ℕ → I) :
    (l.foldr Formula.ex a).Realize I r η ↔ ∃ z, a.Realize I (loadWitness r l z) η := by
  induction l generalizing r with
  | nil => simp [loadWitness]
  | cons i l ih =>
    simp only [List.foldr_cons,Std.ex,ih,loadWitness]
    exact ⟨fun ⟨x,y,h⟩ => ⟨pairT x y,by simpa using h⟩,fun ⟨z,h⟩ => ⟨_,_,h⟩⟩

theorem sigmaEnum (h : Ideal I) (η : ℕ → I) {p : Formula} (hp : Sigma1 p)
    {r} (hr : EnvPR r) :
    ∃ A ∈ I, ∀ X, turingLE A X → enumerable {n | p.Realize I (r n) η} X := by
  obtain ⟨l,a,ha,rfl⟩ := hp
  obtain ⟨A,hA,k⟩ := deltaGood h η ha
  refine ⟨A,hA,fun X e => (RelativeEnumeration.presentations _ _).2.mpr ?_⟩
  have pr : EnvPR (fun z => r (fstT z)) := fun i => (hr i).comp fstT_pr
  refine ⟨_,(testChar _).mp (k X e _ (witnessPR pr sndT_pr l)),?_⟩
  ext n
  change (∃ j, a.Realize I (loadWitness (r (fstT (pairT n j))) l (sndT (pairT n j))) η) ↔ _
  simp [witnessIff]

theorem idealModel (h : Ideal I) : Models I RCA0 := by
  have d : Models I deltaComprehension := by
    apply (RMLogic.modelsDeltaComprehension I).mpr
    intro x p q hp hq ρ η he
    let r := fun n => update ρ x n
    have hr : EnvPR r := by
      intro i
      by_cases e : i = x
      · simp [r,e]; exact Primrec.id
      · simpa [r,update_of_ne e] using (Primrec.const (ρ i) : Primrec (fun _ : ℕ => ρ i))
    obtain ⟨A,ha,k⟩ := sigmaEnum h η hp hr
    obtain ⟨B,hb,l⟩ := sigmaEnum h η hq hr
    let U := {n | p.Realize I (r n) η}
    have ec : Uᶜ = {n | q.Realize I (r n) η} := by
      ext n
      simp [U,r,he]
    have hu : turingLE U (join A B) := (RelativeEnumeration.decisions.2.2 _ _).mpr
      ⟨k _ (leJoinLeft A B),ec.symm ▸ l _ (leJoinRight A B)⟩
    exact ⟨⟨U,h.2.1 _ (h.2.2 _ ha _ hb) _ hu⟩,fun _ => Iff.rfl⟩
  exact fun s hs => hs.elim (basicModel s) (d s)
end Relative

theorem base : Expected.base := fun _ _ => ⟨modelIdeal,idealModel⟩
theorem arithmetic : Expected.arithmetic := fun _ _ h => acaOfBase (idealModel h)

def leftN (n : ℕ) := n-1 - Nat.sqrt (n-1) * Nat.sqrt (n-1)
def rightN (n : ℕ) := Nat.sqrt (n-1) - leftN n
@[simp] theorem left_pair (x y) : leftN (pairN x y) = x := by
  simp [leftN,pairN,Nat.sqrt_add_eq (x+y) (show x ≤ x+y+(x+y) by omega)]
@[simp] theorem right_pair (x y) : rightN (pairN x y) = y := by
  rw [rightN,left_pair]
  simp [pairN,Nat.sqrt_add_eq (x+y) (show x ≤ x+y+(x+y) by omega)]

theorem pair_inj {x y a b} (e : pairN x y = pairN a b) : x = a ∧ y = b :=
  ⟨by simpa using congrArg leftN e,by simpa using congrArg rightN e⟩

theorem pair_pr : Primrec₂ pairN := by
  have s := Primrec.nat_add.comp (Primrec.fst (α:=ℕ) (β:=ℕ)) Primrec.snd
  exact (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp s s) .fst)).to₂
theorem left_pr : Primrec leftN :=
  let p := Primrec.nat_sub.comp Primrec.id (.const 1)
  let q := Primrec.nat_sqrt.comp p
  Primrec.nat_sub.comp p (Primrec.nat_mul.comp q q)
theorem right_pr : Primrec rightN :=
  Primrec.nat_sub.comp (Primrec.nat_sqrt.comp (Primrec.nat_sub.comp .id (.const 1))) left_pr

def rc (l b d : ℕ) := pairN l (pairN b d)
def dataN (l b d : ℕ) := (List.range l).map (atN b d)
def unpackN (n : ℕ) := dataN (leftN n) (leftN (rightN n)) (rightN (rightN n))
def repackN (n : ℕ) := rc (leftN n) (leftN (rightN n)) (rightN (rightN n))
def Enc (L : List ℕ) (n : ℕ) := repackN n = n ∧ unpackN n = L

@[simp] theorem enc_rc (L l b d) : Enc L (rc l b d) ↔ dataN l b d = L := by
  simp [Enc,repackN,unpackN,rc]

theorem encExists (L : List ℕ) : ∃ n, Enc L n := by
  obtain ⟨b,d,h⟩ := record L.length (fun i => L[i]?.getD 0)
  refine ⟨rc L.length b d,(enc_rc ..).mpr ?_⟩
  apply List.ext_getElem
  · simp [dataN]
  · intro i _ hi
    simp [dataN,h i hi,List.getElem?_eq_getElem hi]

open Classical in
def least (L : List ℕ) := Nat.find (encExists L)
theorem leastEnc (L : List ℕ) : Enc L (least L) := by
  classical
  exact Nat.find_spec (encExists L)
theorem leastLe {L n} (e : Enc L n) : least L ≤ n := by
  classical
  exact Nat.find_min' (encExists L) e

def digits (s : BitWord) := s.map Bool.toNat
def label (s : BitWord) := least (digits s)

theorem repr_iff (s : BitWord) (n : ℕ) : represents s n ↔ Enc (digits s) n := by
  constructor
  · rintro ⟨b,d,rfl,h⟩
    apply (enc_rc ..).mpr
    apply List.ext_getElem
    · simp [dataN,digits]
    · intro i hi _
      simp [dataN,digits]
      exact h ⟨i,by simpa [dataN] using hi⟩
  · intro h
    let b := leftN (rightN n)
    let d := rightN (rightN n)
    have e : dataN (leftN n) b d = digits s := h.2
    have el : leftN n = s.length := by simpa [dataN,digits] using congrArg List.length e
    refine ⟨b,d,by rw [← el]; exact h.1.symm,fun i => ?_⟩
    have w := congrArg (fun L : List ℕ => L[i.val]?) e
    simpa [dataN,digits,List.getElem?_eq_getElem,el,i.isLt,atN] using w

theorem records_eq (T : BitTree) : records T = label '' T.val := by
  ext n
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,le_antisymm (leastLe ((repr_iff s n).mp h.1))
      (h.2 ((repr_iff s _).mpr (leastEnc _)))⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,hs,(repr_iff s _).mpr (leastEnc _),fun _ e => leastLe ((repr_iff s _).mp e)⟩

theorem label_inj : Injective label := by
  intro s t e
  apply BinaryTrees.code_injective
  have a : unpackN (label s) = digits s := (leastEnc _).2
  rw [e] at a
  exact congrArg StringCodes.code (a.symm.trans (leastEnc _).2)

theorem unpack_pr : Primrec unpackN := by
  have b := (left_pr.comp right_pr).comp (Primrec.fst (β:=ℕ))
  have d := (right_pr.comp right_pr).comp (Primrec.fst (β:=ℕ))
  exact Primrec.list_map (Primrec.list_range.comp left_pr)
    (Primrec.nat_mod.comp b (Primrec.nat_add.comp (.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp .snd) d))).to₂

theorem repack_pr : Primrec repackN :=
  pair_pr.comp left_pr (pair_pr.comp (left_pr.comp right_pr) (right_pr.comp right_pr))

def U (f : ℕ → ℕ) := Generated (fun _ n => Part.some (f n))
theorem U.pr {f} (h : Primrec f) : U f := Generated.pr f h
theorem U.comp {f g} (a : U f) (b : U g) : U (fun n => f (g n)) := by
  unfold U at *
  simpa using b.bind a

theorem leastU {L : ℕ → List ℕ} (hL : Primrec L) : U (fun n => least (L n)) := by
  classical
  let p := fun z => Enc (L (fstT z)) (sndT z)
  have hp : PrimrecPred p := (Primrec.eq.comp (repack_pr.comp sndT_pr) sndT_pr).and
    (Primrec.eq.comp (unpack_pr.comp sndT_pr) (hL.comp fstT_pr))
  let g : ℕ → ℕ := fun z => if p z then 0 else 1
  have hg : Primrec g := Primrec.ite hp (.const 0) (.const 1)
  have e : search (fun _ n => Part.some (g n)) = fun (_ : Set ℕ) n => Part.some (least (L n)) := by
    funext X n
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    constructor
    · simp [g,p,leastEnc]
    · intro m hm
      have hn : ¬ Enc (L n) m := fun k => hm.not_ge (leastLe k)
      simp [g,p,hn]
  unfold U; rw [← e]; exact generatedSearch _ (.pr _ hg)

theorem gated {f g : ℕ → ℕ} (hf : U f) (hg : U g) :
    ∃ e, ∀ X : Set ℕ, computes e X (Oracle.characteristic {n | g n = n ∧ f n ∈ X}) := by
  have pr : Primrec (fun z => if fstT z = sndT z then 1 else 0 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp fstT_pr sndT_pr) (.const 1) (.const 0)
  unfold U at *
  have t := (hg.pair (.pr _ .id)).bind (.pr _ pr)
  obtain ⟨e,he⟩ := ((t.pair (hf.bind .ask)).bind
    (.pr _ (Primrec.nat_mul.comp fstT_pr sndT_pr))).uniform
  refine ⟨e,fun X n => ?_⟩
  rw [he]
  by_cases a : g n = n <;> by_cases b : f n ∈ X <;>
    simp [Oracle.characteristic,bit,a,b]

theorem treePrograms : ∃ a b : ℕ, ∀ T : BitTree,
    computes a (BinaryTrees.code '' T.val) (Oracle.characteristic (records T)) ∧
    computes b (records T) (Oracle.characteristic (BinaryTrees.code '' T.val)) := by
  obtain ⟨a,ha⟩ := gated (U.pr (StringCodes.code_pr.comp unpack_pr)) (leastU unpack_pr)
  obtain ⟨b,hb⟩ := gated (leastU StringCodes.decode_pr) (U.pr Primrec.id)
  refine ⟨a,b,fun T => ?_⟩
  rw [records_eq]
  constructor
  · convert ha (BinaryTrees.code '' T.val) using 2
    ext n
    constructor
    · rintro ⟨s,hs,rfl⟩
      have e : unpackN (label s) = digits s := (leastEnc _).2
      rw [Set.mem_ofPred,e]
      exact ⟨rfl,s,hs,rfl⟩
    · rintro ⟨e,s,hs,h⟩
      have t : digits s = unpackN n := by simpa [BinaryTrees.code,digits] using congrArg StringCodes.decode h
      exact ⟨s,hs,by rw [label,t,e]⟩
  · convert hb (label '' T.val) using 2
    ext n
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨rfl,s,hs,by simp [BinaryTrees.code,label,digits]⟩
    · rintro ⟨_,s,hs,h⟩
      have t : digits s = StringCodes.decode n := (leastEnc (digits s)).2.symm.trans
        ((congrArg unpackN h).trans (leastEnc _).2)
      exact ⟨s,hs,by simpa [BinaryTrees.code,digits] using congrArg StringCodes.code t⟩

theorem graphProgram : ∃ c : ℕ, ∀ x : Cantor,
    computes c (asSet x) (Oracle.characteristic (graph x)) := by
  have q := (Generated.pr _ left_pr).bind .ask
  have pr : Primrec (fun z => if pairN (leftN (fstT z)) (sndT z) = fstT z then 1 else 0 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp (pair_pr.comp (left_pr.comp fstT_pr) sndT_pr) fstT_pr)
      (.const 1) (.const 0)
  obtain ⟨c,hc⟩ := (((Generated.pr _ Primrec.id).pair q).bind (.pr _ pr)).uniform
  refine ⟨c,fun x n => ?_⟩
  have h : n ∈ graph x ↔ pairN (leftN n) (x (leftN n)).toNat = n := by
    constructor
    · rintro ⟨i,rfl⟩
      simp
    · exact fun e => ⟨_,e⟩
  rw [hc]
  have b : Oracle.characteristic (asSet x) (leftN n) = (x (leftN n)).toNat := by
    cases e : x (leftN n) <;> simp [Oracle.characteristic,bit,asSet,e]
  simp only [Part.bind_some,Part.map_some,id_eq,Machine.left,Machine.right,b,← h]
  by_cases a : n ∈ graph x <;> simp [Oracle.characteristic,bit,a] <;> exact (by tauto)

section Semantics
variable (ρ : ℕ → ℕ) (η : ℕ → I)

theorem keep (t : Tm) {i : ℕ} (hi : i ∉ t.varFinset) (x : ℕ) :
    t.realize (update ρ i x) = t.realize ρ :=
  FOL.SubProof.termDep _ _ _ (fun j hj => update_of_ne (fun (e : j = i) => hi (e ▸ hj)) _ _)

theorem allLE (i : ℕ) (t : Tm) (a : Formula) (hi : i ∉ t.varFinset) :
    (boundedAll false i t a).Realize I ρ η ↔
      ∀ n ≤ t.realize ρ, a.Realize I (update ρ i n) η := by
  rw [(RMLogic.bounds I false i t a ρ η hi).1]
  simp [diffLimit,limit]

def Same (l b d B D : ℕ) := ∀ i < l, atN b d i = atN B D i

theorem rAgrees (l b d B D : Tm) :
    (agrees l b d B D).Realize I ρ η ↔
    Same (l.realize ρ) (b.realize ρ) (d.realize ρ) (B.realize ρ) (D.realize ρ) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ B.varFinset ∪ D.varFinset
  let i := RMRecords.fresh s
  have h : i ∉ s := fun e => lt_irrefl _ (RMGraphs.freshGt _ _ e)
  have k : i+1 ∉ s := fun e => by have : i+1 < i := RMGraphs.freshGt _ _ e; omega
  simp only [s,Finset.mem_union,not_or] at h k
  unfold RMRecords.agrees
  change (boundedAll true i l (boundedAll false (i+1) b (.imp (RMRecords.read b d (v i) (v (i+1))) (RMRecords.read B D (v i) (v (i+1)))))).Realize I ρ η ↔ _
  rw [(RMLogic.bounds I true i l _ ρ η h.1.1.1.1).1]
  simp only [diff,allLE _ _ (i+1) b _ k.1.1.1.2,Formula.Realize,Std.read,rv,update_self,
    update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i)),keep _ b k.1.1.1.2,keep _ d k.1.1.2,
    keep _ B k.1.2,keep _ D k.2,keep _ b h.1.1.1.2,keep _ d h.1.1.2,keep _ B h.1.2,keep _ D h.2]
  exact ⟨fun e j hj => e j hj _ (Nat.mod_le ..) rfl,
    fun e j hj _ _ r => r.trans (e j hj)⟩

theorem same_data (l b d B D) : Same l b d B D ↔ dataN l b d = dataN l B D := by
  constructor
  · intro h
    exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)
  · intro h i hi
    have e := congrArg (fun L : List ℕ => L[i]?) h
    simpa [dataN,List.getElem?_eq_getElem,hi] using e

theorem rcBound (l b d : ℕ) : b ≤ rc l b d ∧ d ≤ rc l b d := by
  unfold rc pairN
  constructor <;> nlinarith

theorem min_iff (l b d : ℕ) :
    (∀ B ≤ rc l b d, ∀ D ≤ rc l b d, Same l b d B D → rc l b d ≤ rc l B D) ↔
      rc l b d = least (dataN l b d) := by
  constructor
  · intro h
    have e := leastEnc (dataN l b d)
    have k := leastLe ((enc_rc (dataN l b d) l b d).mpr rfl)
    generalize least (dataN l b d) = n at e k ⊢
    have a : ∃ j B D, n = rc j B D := ⟨_,_,_,e.1.symm⟩
    obtain ⟨j,B,D,rfl⟩ := a
    rw [enc_rc] at e
    have he : j = l := by simpa [dataN] using congrArg List.length e
    subst j
    -- use the least property to bound both competing coordinates
    exact le_antisymm (h B ((rcBound ..).1.trans k) D ((rcBound ..).2.trans k) ((same_data ..).mpr e.symm)) k
  · intro e B _ D _ g
    exact e.le.trans (leastLe ((enc_rc ..).mpr ((same_data ..).mp g).symm))

def Canon (l b d : ℕ) := rc l b d = least (dataN l b d)
def Node (A : Set ℕ) (l b d : ℕ) := Canon l b d ∧ rc l b d ∈ A
def InternalTree (A : Set ℕ) := ∀ n ∈ A, ∃ l b d, n = rc l b d ∧ Canon l b d ∧
  ∀ k ≤ l, ∃ B D, Node A k B D ∧ Same k b d B D
def InternalBinary (A : Set ℕ) := ∀ l b d, Node A l b d →
  ∀ i < l, 0 = atN b d i ∨ 1 = atN b d i
def InternalInfinite (A : Set ℕ) := ∀ l, ∃ b d, Node A l b d
def TotalGraph (G : Set ℕ) := ∀ i, ∃ y, pairN i y ∈ G ∧ ∀ z, pairN i z ∈ G → z = y
def InternalPath (A G : Set ℕ) := TotalGraph G ∧
  ∀ l, ∃ b d, Node A l b d ∧ ∀ i < l, pairN i (atN b d i) ∈ G

theorem rPair (x y : Tm) : (RM.pair x y).realize ρ = pairN (x.realize ρ) (y.realize ρ) := rfl
theorem rCode (l b d : Tm) :
    (recordCode l b d).realize ρ = rc (l.realize ρ) (b.realize ρ) (d.realize ρ) := rfl

theorem rCanon (l b d : Tm) :
    (canonical l b d).Realize I ρ η ↔ Canon (l.realize ρ) (b.realize ρ) (d.realize ρ) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset
  let i := RMRecords.fresh s
  have h : i ∉ s := fun e => lt_irrefl _ (RMGraphs.freshGt _ _ e)
  have k : i+1 ∉ s := fun e => by have : i+1 < i := RMGraphs.freshGt _ _ e; omega
  simp only [s,Finset.mem_union,not_or] at h k
  unfold canonical
  change (boundedAll false i (recordCode l b d) (boundedAll false (i+1) (recordCode l b d) (.imp (RMRecords.agrees l b d (v i) (v (i+1))) (le (recordCode l b d) (recordCode l (v i) (v (i+1))))))).Realize I ρ η ↔ _
  simp only [boundedAll,Formula.Realize,show comparison false = le from rfl,rle,
    FirstOrder.Language.Term.realize_var,rAgrees,rCode,rv,update_self,
    update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i)),keep _ l k.1.1,keep _ b k.1.2,keep _ d k.2,
    keep _ l h.1.1,keep _ b h.1.2,keep _ d h.2,Canon,min_iff]

theorem rNode (u l b d) : (RMTrees.node u l b d).Realize I ρ η ↔
    Node (η u).val (l.realize ρ) (b.realize ρ) (d.realize ρ) := by
  simp only [RMTrees.node,Std.conj,rCanon,Formula.Realize,rCode,Node]

theorem rTree (u) : (tree u).Realize I ρ η ↔ InternalTree (η u).val := by
  simp [tree,Std.ex,Std.conj,Formula.Realize,rCode,rCanon,rNode,rAgrees,InternalTree,
    boundedAll,show comparison false = le from rfl,rle]

theorem rInfinite (u) : (infiniteTree u).Realize I ρ η ↔
    InternalTree (η u).val ∧ InternalInfinite (η u).val := by
  simp [infiniteTree,Std.conj,rTree,Formula.Realize,Std.ex,rNode,InternalInfinite]

theorem rBinary (u) : (binaryTree u).Realize I ρ η ↔
    InternalTree (η u).val ∧ InternalBinary (η u).val := by
  simp [binaryTree,Std.conj,rTree,allNodes,Formula.Realize,rNode,InternalBinary,
    loop _ _ 3 0 _ (by decide),Std.disj,Std.read]

theorem rGraph (u) : (totalGraph u).Realize I ρ η ↔ TotalGraph (η u).val := by
  simp [totalGraph,functionOn,Formula.Realize,Std.ex,Std.conj,TotalGraph,
    graphAt,pairMem,rPair]

theorem rPath (u w) : (RMTrees.path u w).Realize I ρ η ↔
    InternalPath (η u).val (η w).val := by
  simp only [RMTrees.path,Std.conj,rGraph,Formula.Realize,Std.ex,rNode,
    loop _ _ 3 0 _ (by decide),allLE _ _ 4 (v 1) _ (by simp [v,FirstOrder.Language.Term.varFinset]),
    Std.read,graphAt,pairMem,rPair,InternalPath]
  have h (b d i : ℕ) (G : Set ℕ) : (∀ j ≤ b, j = atN b d i → pairN i j ∈ G) ↔ pairN i (atN b d i) ∈ G :=
    ⟨fun e => e _ (Nat.mod_le ..) rfl,fun e _ _ t => t.symm ▸ e⟩
  simp [h]
end Semantics

section Words
variable {l b d B D : ℕ} {s : BitWord} {T : BitTree} {A G : Set ℕ}

def Fits (s : BitWord) (l b d : ℕ) := dataN l b d = digits s

theorem Fits.len (h : Fits s l b d) : l = s.length := by
  simpa [digits,dataN] using congrArg List.length h

theorem Fits.get (h : Fits s l b d) (i : ℕ) (hi : i < l) :
    atN b d i = (s[i]'(h.len ▸ hi)).toNat := by
  have e := congrArg (fun L : List ℕ => L[i]?) h
  have t : i < s.length := h.len ▸ hi
  simpa [dataN,digits,List.getElem?_eq_getElem,hi,t] using e

theorem Fits.take (h : Fits s l b d) (k : ℕ) (hk : k ≤ l) :
    Fits (s.take k) k b d := by
  unfold Fits
  apply List.ext_getElem
  · simp [dataN,digits,← h.len,hk]
  · intro i hi _
    simp [digits,dataN]
    exact h.get i (lt_of_lt_of_le (by simpa [dataN] using hi : i < k) hk)

theorem Fits.eqLabel (h : Fits s l b d) (e : Canon l b d) : rc l b d = label s :=
  Eq.trans e (congrArg least h)

theorem label_spec (s : BitWord) : ∃ b d, Canon s.length b d ∧ Fits s s.length b d := by
  obtain ⟨b,d,e,_⟩ := (repr_iff s _).mpr (leastEnc (digits s))
  change least (digits s) = rc s.length b d at e
  have f : Fits s s.length b d := (enc_rc (digits s) s.length b d).mp (e ▸ leastEnc (digits s))
  exact ⟨b,d,e.symm.trans (congrArg least (Eq.symm f)),f⟩

theorem label_fits (e : label s = rc l b d) : Fits s l b d :=
  (enc_rc ..).mp (e ▸ (show Enc (digits s) (label s) from leastEnc _))

theorem nodeOfWord (hs : s ∈ T.val) :
    ∃ b d, Node (records T) s.length b d ∧ Fits s s.length b d := by
  obtain ⟨b,d,e,f⟩ := label_spec s
  rw [records_eq]
  exact ⟨b,d,⟨e,s,hs,(f.eqLabel e).symm⟩,f⟩

theorem wordOfNode (h : Node (records T) l b d) : ∃ s ∈ T.val, Fits s l b d := by
  rw [Node,records_eq] at h
  obtain ⟨s,hs,e⟩ := h.2
  exact ⟨s,hs,label_fits e⟩

theorem binaryWord (h : InternalBinary A) (e : Node A l b d) : ∃ s, Fits s l b d := by
  let s := (List.range l).map (fun i => decide (atN b d i = 1))
  refine ⟨s,?_⟩
  unfold Fits
  apply List.ext_getElem
  · simp [dataN,digits,s]
  · intro i hi _
    rcases h l b d e i (by simpa [dataN] using hi) with t|t <;> simp [s,dataN,digits,← t]

theorem internalOfTree (T : BitTree) (hi : IsInfinite T) :
    InternalTree (records T) ∧ InternalInfinite (records T) ∧ InternalBinary (records T) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rw [records_eq] at hn
    obtain ⟨s,hs,rfl⟩ := hn
    obtain ⟨b,d,e,f⟩ := label_spec s
    refine ⟨s.length,b,d,(f.eqLabel e).symm,e,fun k hk => ?_⟩
    obtain ⟨B,D,g,j⟩ := nodeOfWord (T:=T) (T.property (List.take_prefix k s) hs)
    rw [List.length_take,min_eq_left hk] at g j
    exact ⟨B,D,g,(same_data ..).mpr (Eq.trans (f.take k hk) (Eq.symm j))⟩
  · intro l
    obtain ⟨s,hs,he⟩ := (levelTest_true T l).mp ((infinite_iff_levels T).mp hi l)
    obtain ⟨b,d,e,_⟩ := nodeOfWord (T:=T) hs
    exact ⟨b,d,he ▸ e⟩
  · intro l b d e i hi
    obtain ⟨s,_,f⟩ := wordOfNode e
    rw [f.get i hi]
    cases s[i]'(f.len ▸ hi) <;> simp

theorem treeOfInternal (ht : InternalTree A) (hi : InternalInfinite A) (hb : InternalBinary A) :
    ∃ T : BitTree, IsInfinite T ∧ A = records T := by
  let S := {s : BitWord | label s ∈ A}
  have tr : IsTree S := by
    intro s t p ht'
    obtain ⟨b,d,e,f⟩ := label_spec t
    have hm : rc t.length b d ∈ A := (f.eqLabel e).symm ▸ (show label t ∈ A from ht')
    obtain ⟨j,B,D,hj,_,hpre⟩ := ht _ hm
    obtain ⟨rfl,hBD⟩ := pair_inj hj
    obtain ⟨rfl,rfl⟩ := pair_inj hBD
    obtain ⟨u,v,hv,hg⟩ := hpre s.length p.length_le
    have fk := f.take s.length p.length_le
    rw [← List.prefix_iff_eq_take.mp p] at fk
    have ff : Fits s s.length u v := ((same_data ..).mp hg).symm.trans fk
    change label s ∈ A
    exact (ff.eqLabel hv.1) ▸ hv.2
  let T : BitTree := ⟨S,tr⟩
  refine ⟨T,?_,?_⟩
  · intro l
    obtain ⟨b,d,e⟩ := hi l
    obtain ⟨s,f⟩ := binaryWord hb e
    exact ⟨s,show label s ∈ A from (f.eqLabel e.1) ▸ e.2,f.len.le⟩
  · rw [records_eq]
    ext n
    constructor
    · intro hn
      obtain ⟨l,b,d,rfl,e,_⟩ := ht n hn
      obtain ⟨s,f⟩ := binaryWord hb (show Node A l b d from ⟨e,hn⟩)
      exact ⟨s,show label s ∈ A from (f.eqLabel e) ▸ hn,(f.eqLabel e).symm⟩
    · rintro ⟨s,hs,rfl⟩
      exact hs

theorem pathOfBits (x : Cantor) (hp : IsPath T x) : InternalPath (records T) (graph x) := by
  constructor
  · intro i
    refine ⟨(x i).toNat,⟨i,rfl⟩,?_⟩
    rintro z ⟨j,h⟩
    obtain ⟨rfl,e⟩ := pair_inj h
    exact e.symm
  · intro l
    obtain ⟨b,d,e,f⟩ := nodeOfWord (T:=T) (s:=SequenceTrees.initial x l) (hp l)
    have hl : (SequenceTrees.initial x l).length = l := by simp [SequenceTrees.initial]
    rw [hl] at e f
    refine ⟨b,d,e,fun i hi => ⟨i,?_⟩⟩
    rw [f.get i hi]
    simp [SequenceTrees.initial]

def stream (G : Set ℕ) := bits {i | pairN i 1 ∈ G}

theorem bitsOfPath (h : InternalPath (records T) G) : IsPath T (stream G) := by
  intro l
  obtain ⟨b,d,e,hg⟩ := h.2 l
  obtain ⟨s,hs,f⟩ := wordOfNode e
  have eqs : SequenceTrees.initial (stream G) l = s := by
    apply List.ext_getElem
    · simpa [SequenceTrees.initial] using f.len
    · intro i hi hj
      have il : i < l := by simpa [SequenceTrees.initial] using hi
      obtain ⟨y,_,hy⟩ := h.1 i
      have hit := hg i il
      rw [f.get i il] at hit
      have he : stream G i = true ↔ pairN i 1 ∈ G := bits_true _ _
      have t : stream G i = s[i] := by
        cases z : s[i] with
        | true => exact he.mpr (by simpa [z] using hit)
        | false =>
          have no : stream G i ≠ true := by
            intro v
            have h1 := hy 1 (he.mp v)
            have h0 := hy 0 (by simpa [z] using hit)
            omega
          exact Bool.eq_false_iff.mpr no
      simpa [SequenceTrees.initial] using t
  rw [eqs]
  exact hs

theorem streamProgram : ∃ d : ℕ, ∀ G : Set ℕ, computes d G (Oracle.characteristic (asSet (stream G))) := by
  obtain ⟨d,hd⟩ := ((Generated.pr _ (pair_pr.comp Primrec.id (.const 1))).bind .ask).uniform
  refine ⟨d,fun G i => ?_⟩
  rw [hd,stream,asSet_bits]
  by_cases h : pairN i 1 ∈ G <;> simp [Oracle.characteristic,bit,h]
end Words

theorem treeIff (ρ : ℕ → ℕ) (η : ℕ → I) :
    ((infiniteTree 0).Realize I ρ η ∧ (binaryTree 0).Realize I ρ η ↔
      ∃ T : BitTree, IsInfinite T ∧ (η 0).val = records T) := by
  rw [rInfinite,rBinary]
  constructor
  · exact fun ⟨⟨t,i⟩,_,b⟩ => treeOfInternal t i b
  · rintro ⟨T,h,e⟩
    rw [e]
    obtain ⟨t,i,b⟩ := internalOfTree T h
    exact ⟨⟨t,i⟩,t,b⟩

theorem conversions : Expected.conversions := by
  obtain ⟨a,b,hab⟩ := treePrograms
  obtain ⟨c,hc⟩ := graphProgram
  obtain ⟨d,hd⟩ := streamProgram
  refine ⟨a,b,c,d,hab,hc,fun I _ ρ η => ⟨treeIff ρ η,fun T e => ?_⟩⟩
  simp only [rPath,e]
  exact ⟨fun x hx eqg => eqg.symm ▸ pathOfBits x hx,fun h => ⟨_,bitsOfPath h,hd _⟩⟩

theorem weakIff : Valid I weakKonig.val ↔
    ∀ T : BitTree, IsInfinite T → records T ∈ I → ∃ G ∈ I, InternalPath (records T) G := by
  rw [weakKonig,RMLogic.Semantics.validClose]
  have exS (ρ : ℕ → ℕ) (η : ℕ → I) :
      (Formula.exSet 1 (RMTrees.path 0 1)).Realize I ρ η ↔
        ∃ G ∈ I, InternalPath (η 0).val G := by
    simp [Formula.exSet,Formula.Realize,rPath]
  simp only [Valid,Formula.Realize,Std.conj,treeIff,exS]
  constructor
  · intro h T hi ht
    exact h (fun _ => 0) (fun _ => ⟨records T,ht⟩) ⟨T,hi,rfl⟩
  · rintro h ρ η ⟨T,hi,e⟩
    rw [e]
    exact h T hi (e ▸ (η 0).property)

theorem konig : Expected.konig := by
  intro I _ h
  obtain ⟨a,b,hab⟩ := treePrograms
  obtain ⟨c,hc⟩ := graphProgram
  obtain ⟨d,hd⟩ := streamProgram
  constructor
  · intro hm T ht hi
    have hr := h.2.1 _ ht _ ⟨a,(hab T).1⟩
    obtain ⟨G,hG,hp⟩ := weakIff.mp (hm weakKonig (Or.inr rfl)) T hi hr
    exact ⟨stream G,h.2.1 _ hG _ ⟨d,hd _⟩,bitsOfPath hp⟩
  · intro hp s hs
    rcases hs with e|e
    · exact idealModel h s e
    · have eqw : s = weakKonig := e
      rw [eqw,weakIff]
      intro T hi ht
      obtain ⟨x,hx,hpath⟩ := hp T (h.2.1 _ ht _ ⟨b,(hab T).2⟩) hi
      exact ⟨graph x,h.2.1 _ hx _ ⟨c,hc _⟩,pathOfBits x hpath⟩

end
end PC2D1.FND05.OmegaIdeal
