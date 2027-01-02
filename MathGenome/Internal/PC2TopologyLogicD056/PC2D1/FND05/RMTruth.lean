import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruth
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruthBinder
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruthPass
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTruthRename
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMDecisions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTruthBinder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTruthPass
namespace PC2D1.FND05.RMTruth
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMSyntax Bridge Function
open RMModelData (equalityCode variableCode)
open RMDecisions (sameName)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {w : World}
local notation "N" => World.Num w
local notation "P" => pairN w

def affirms (w : World) (U : Nat) (a : w.Num) := memberN w U (pairN w 0 a)
def related (w : World) (U : Nat) (i j : w.Num) :=
  affirms w U (equalN w (varN w i) (varN w j))
def first (p : N → Prop) (x : N) := p x ∧ ∀ i, i < x → ¬ p i

theorem first_unique {p : N → Prop} {x y : N} (a : first p x) (b : first p y) : x = y :=
  le_antisymm (le_of_not_gt fun h => a.2 y h b.1) (le_of_not_gt fun h => b.2 x h a.1)

/-- Induct on the bounded assertion that no earlier name succeeds. -/
theorem first_mem (U : Nat) (t : Tm) (r : Env w) (p : N → Prop)
    (e : ∀ n i, E w (update (update r 0 n) 1 i) t =
      pairN w 0 (equalN w (r 2) (varN w i)))
    (hp : ∀ i, p i ↔ affirms w U (equalN w (r 2) (varN w i)))
    (h : ∃ x, p x) : ∃ x, first p x := by
  obtain ⟨x,hx⟩ := h
  by_contra bad
  have all : ∀ n : N, ∀ i, i < n → ¬ p i := by
    refine inductionS w r 0 (boundedAll true 1 (v 0) (.neg (.mem t U)))
      (sd (dl (by decide) (.neg (.mem ..)))) (fun n => ∀ i, i < n → ¬ p i) ?_ ?_ ?_
    · intro n
      rw [sLoop _ _ _ _ _ (by decide),update_self]
      refine forall_congr' fun i => imp_congr_right fun _ => ?_
      rw [sNeg,sMember,e,hp]
      rfl
    · exact fun i h => ((w.nn i).not_gt h).elim
    · intro n ih i hi
      rcases RMGraphs.below w hi with g | rfl
      · exact ih i g
      exact fun a => bad ⟨_,a,ih⟩
  exact all (x+1) x ((w.discrete ..).mp le_rfl) hx

theorem first_output (U : Nat) (t : N)
    (h : ∃ i, affirms w U (equalN w t (varN w i))) :
    ∃ i, first (fun j => affirms w U (equalN w t (varN w j))) i := by
  refine first_mem U (pair Arithmetic.zero (equalityCode (v 2) (variableCode (v 1))))
    (fun _ => t) _ ?_ (fun _ => Iff.rfl) h
  intro n i
  simp [equalityCode,variableCode,ep,equalN,varN,Arithmetic.numeral,tag]

variable {r : Env w} {n U : Nat} {a b : Tm} {x y : World.Num w}

theorem relatedV (i : Value w r n a x) (j : Value w r n b y) :
    View w r n (sameName U a b) (related w U x y) :=
  memV (Value.zero.pair ((Value.zero.pair i).equal (Value.zero.pair j)))

theorem leastV (i : Value w r n a x) (j : Value w r n b y) :
    View w r n (leastName U a b) (first (related w U x) y) :=
  andV (relatedV i j) (allV fun z => impV (ltV .var (j.up z))
    (negV (relatedV (i.up z) .var)))

def domainTest (U : Nat) := leastName U (v 0) (v 0) 1

theorem domainBounded (U : Nat) : Delta0 (domainTest U) :=
  dc (.mem ..) (dl (i := 1) (j := 0) (by decide) (.neg (.mem ..)))

theorem boundedSet {a : Formula} (da : Delta0 a) (D : Nat) (freshD : D ∉ a.fs) :
    Derives RCA0 (.exSet D (.all 0 (.iff (.mem (v 0) D) a))) := by
  have ax : deltaInstance 0 D a a.neg ∈ RCA0 :=
    Or.inr ⟨0,D,a,a.neg,sd da,sd (.neg da),freshD,freshD,rfl⟩
  apply mp (RMLogic.specializeClosure ⟨.premise _ ax⟩)
  apply prove
  intro W s
  simp only [sAll,sIff,sNeg,not_not,iff_self,implies_true]

def domainGraph (U D : Nat) := Formula.all 0 (.iff (.mem (v 0) D) (domainTest U))

theorem domainExists (U D : Nat) (h : D ≠ U) :
    Derives RCA0 (.exSet D (domainGraph U D)) := by
  apply boundedSet (domainBounded U)
  simp [domainTest,leastName,sameName,RMDecisions.named,RMModelData.both,
    RMModelData.every,RMModelData.entails,RMModelData.below,RMModelData.no,RMModelData.has,
    Formula.conj,Formula.fs,show ∀ s t, (TwoSort.lt s t).fs = ∅ from fun _ _ => rfl,h]

theorem domainGraphView {D : Nat} :
    S w r (domainGraph U D) ↔
      ∀ i, memberN w D i ↔ first (related w U i) i := by
  rw [domainGraph,sAll]
  refine forall_congr' fun i => ?_
  rw [sIff,sMember,ev,update_self]
  exact iff_congr Iff.rfl (leastV (n := 1) (r := update r 0 i)
    (Value.var (n := 0)) (Value.var (n := 0)))

theorem domainCorrect (L U D : Nat) : Derives RCA0
    (.imp (domainGraph U D) (.imp (RMDecisions.equality L U 0) (quotientDomain U D 0))) := by
  apply prove
  intro W s
  rw [sImp,domainGraphView,sImp]
  intro dom eqs
  have laws : ∀ i j k, related W U i i ∧ (related W U i j → related W U j i) ∧
      (related W U i j ∧ related W U j k → related W U i k) := by
    have e := ((sAnd ..).mp eqs).1
    simp only [RMModelData.every,RMModelData.both,RMModelData.entails,sameName,
      RMDecisions.named,RMModelData.has,equalityCode,variableCode,sAll,sAnd,sImp,sMember,
      ep,varE,ez,update_self,update_of_ne (by decide : (0:Nat) ≠ 1),
      update_of_ne (by decide : (0:Nat) ≠ 2),update_of_ne (by decide : (1:Nat) ≠ 2),
      Arithmetic.numeral,es] at e
    exact e
  apply discharge (andV (allV fun _ => iffV (memV .var) (leastV .var .var))
    (allV fun _ => exV fun j => andV (memV .var) (leastV (Value.var.up j) .var)))
  refine ⟨dom,fun i => ?_⟩
  obtain ⟨j,hj⟩ := first_output U (varN W i) ⟨i,(laws i i i).1⟩
  exact ⟨j,(dom j).mpr ⟨(laws j j j).1,fun k hk h =>
    hj.2 k hk ((laws i j k).2.2 ⟨hj.1,h⟩)⟩,hj⟩

theorem quotientExists (L U D : Nat) (h : D ≠ U) : Derives RCA0
    (.exSet D (.imp (RMDecisions.equality L U 0) (quotientDomain U D 0))) :=
  mp (Parsing.liftSetExists D (domainCorrect L U D)) (domainExists U D h)

open RMSyntax.Transport
def decides (w : World) (U : Nat) (k a b d : w.Num) :=
  memberN w U (pairN w 1 (pairN w k (pairN w a (pairN w b d))))

theorem namedV (i : Value w r n a x) :
    View w r n (RMDecisions.named U a) (affirms w U x) :=
  memV (Value.zero.pair i)

theorem decisionV {c d z t} (i : Value w r n a x) (j : Value w r n b y)
    (g : Value w r n c z) (h : Value w r n d t) :
    View w r n (RMDecisions.decision U a b c d) (decides w U x y z t) :=
  memV (Value.one.pair (i.pair (j.pair (g.pair h))))

def Agrees (w : World) (L T G U : Nat) :=
  ∀ s p, memberN w G (pairN w s p) →
    (∀ a, FormN w L s a → (affirms w U a ↔ forces w T s p a)) ∧
    ∀ k a b d, ValidN (w := w) L k s b d a →
      (∃ c, SubN (w := w) L k s b d a c) ∧
      ∀ c, SubN (w := w) L k s b d a c →
        FormN w L s c ∧ (decides w U k a b d ↔ affirms w U c)

theorem agreementV {L T G} :
    View w r n (RMDecisions.agreement L T G U) (Agrees w L T G U) := by
  unfold RMDecisions.agreement Agrees
  apply allV
  intro s
  apply allV
  intro p
  apply impV (memV ((Value.var.up p).pair .var))
  apply andV
  · exact allV fun a => impV (formV ((Value.var.up p).up a) .var)
      (iffV (namedV .var) (impliesV ((Value.var.up p).up a) (Value.var.up a) .var))
  apply allV
  intro k
  apply allV
  intro a
  apply allV
  intro b
  apply allV
  intro d
  have i := ((((Value.var (w := w) (r := r) (n := n) (x := s)).up p).up k).up a).up b
  apply impV (validView (((Value.var.up a).up b).up d) (i.up d)
    (Value.var.up d) .var ((Value.var.up b).up d))
  apply andV
  · exact exV fun c => subView ((((Value.var.up a).up b).up d).up c) ((i.up d).up c)
      ((Value.var.up d).up c) (Value.var.up c) (((Value.var.up b).up d).up c) .var
  apply allV
  intro c
  exact impV (subView ((((Value.var.up a).up b).up d).up c) ((i.up d).up c)
    ((Value.var.up d).up c) (Value.var.up c) (((Value.var.up b).up d).up c) .var)
    (andV (formV ((i.up d).up c) .var) (iffV (decisionV ((((Value.var.up a).up b).up d).up c)
      (((Value.var.up b).up d).up c) ((Value.var.up d).up c) (Value.var.up c)) (namedV .var)))

theorem Agrees.proof {L T G} (h : Agrees w L T G U) (t : TheoryN w L T)
    {s p a : N} (m : memberN w G (P s p)) (hp : FormN w L s p)
    (ha : FormN w L s a) (d : Provable w L T a) : affirms w U a :=
  ((h s p m).1 a ha).mpr ((t.generalization.imp hp ha).mpr (Provable.under hp.openFormula d))

theorem Agrees.sentence {L T G} (h : Agrees w L T G U) (t : TheoryN w L T)
    {p a : N} (m : memberN w G (P 0 p)) (hp : FormN w L 0 p)
    (ha : memberN w T a) (b d : N) : decides w U 0 a b d := by
  have fa := (t a).1 ha
  obtain ⟨⟨c,hc⟩,f⟩ := (h 0 p m).2 0 a b d ⟨fa,fun i e => ((w.nn i).not_gt e).elim⟩
  apply (f c hc).2.mpr
  obtain ⟨u,⟨_,_,e,g,_⟩,⟨_,_,i,j,_⟩⟩ := hc
  rw [j,i.symm,g,e.symm]
  exact h.proof t m hp fa ((t.sentences fa).mp ha)

variable (w) in
def tupleStep (D : Nat) : Rule w := fun p q =>
  q = P 0 0 ∨ ∃ n x t, memberN w D x ∧ p (P n t) ∧ q = P (n+1) (P x t)

def TupleN (w : World) (D : Nat) (k xs : w.Num) :=
  Recorded w (tupleStep w D) (pairN w k xs)

theorem tuplePersistent {D} : Persistent w (tupleStep w D) := by
  rintro p q h z (e|⟨i,j,t,a,b,c⟩)
  · exact .inl e
  exact .inr ⟨i,j,t,a,h _ b,c⟩

theorem tupleV {D} (i : Value w r n a x) (j : Value w r n b y) :
    View w r n (RMModelData.tupleP D a b) (TupleN w D x y) := by
  unfold RMModelData.tupleP TupleN
  apply traceV _ (i.pair j)
  intro s m _ p Q h t z g
  apply orV (eqV g (.pair .zero .zero))
  apply exV
  intro k
  apply exV
  intro u
  apply exV
  intro l
  exact andV (memV (Value.var.up l))
    (andV (h (((Extends.up k).trans (.up u)).trans (.up l))
      (((Value.var.up u).up l).pair .var))
      (eqV (((g.up k).up u).up l) (((Value.var.up u).up l).succ.pair
        ((Value.var.up l).pair .var))))

theorem emptyTuple (D : Nat) : TupleN w D 0 0 :=
  Recorded.zero tuplePersistent fun _ => .inl rfl

theorem stageForm {L T I G} (c : S w r (RMPrincipal.commitments L T I G n))
    (k : N) : ∃ p, memberN w G (P k p) ∧ FormN w L k p := by
  have h := (sAll ..).mp ((sAnd ..).mp c).2 k
  obtain ⟨p,g⟩ := (sEx ..).mp h
  obtain ⟨m,h⟩ := (sAnd ..).mp g
  have iso := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp h).2).2).1
  have f := ((sAnd ..).mp ((sAnd ..).mp iso).1).1
  exact ⟨p,(memV (T := G) ((Value.var.up p).pair .var)).mp m,
    (formV (L := L) (Value.var.up p) .var).mp f⟩

theorem stageAgreement {L T G} (c : S w r (RMDecisions.table L T G U n)) :
    Agrees w L T G U :=
  (agreementV (r := r) (n := n)).mp ((sAnd ..).mp c).1

theorem restrictedEmpty {L D B} (c : S w r (restriction L U D B n))
    {z : N} (f : FormN w L 0 z) (g : ∀ b d, decides w U 0 z b d) :
    memberN w B (P z 0) := by
  have h := (sAll ..).mp ((sAll ..).mp c 0) 0
  have t := (tupleV (D := D) (r := update (update r n 0) (n+1) 0)
    (n := n+2) (Value.var.up 0) .var).mpr (emptyTuple D)
  obtain ⟨left,right⟩ := (sAnd ..).mp ((sImp ..).mp h t)
  obtain ⟨b,hb⟩ := (sEx ..).mp left
  obtain ⟨d,hd⟩ := (sEx ..).mp hb
  have test := (sAll ..).mp ((sImp ..).mp ((sAll ..).mp ((sAll ..).mp right b) d) hd) z
  let s := update (update (update (update (update r n 0) (n+1) 0) (n+2) b) (n+3) d) (n+4) z
  have e : View w s (n+5) _ (FormN w L 0 z →
      (memberN w B (P z 0) ↔ decides w U 0 z b d)) :=
    impV (formV ((((Value.var.up 0).up b).up d).up z) .var)
      (iffV (memV (Value.var.pair (((Value.var.up b).up d).up z)))
        (decisionV ((((Value.var.up 0).up b).up d).up z) .var
          ((Value.var.up d).up z) (Value.var.up z)))
  exact (e.mp test f).mpr (g b d)

theorem modelOfFull (L T I G U D F R B : Nat) : Derives RCA0
    (.imp (RMModelData.theoryP L T 0) (.imp (RMPrincipal.commitments L T I G 0)
      (.imp (RMDecisions.table L T G U 0) (.imp (restriction L U D B 0)
        (.imp (RMModelData.fullP L D F R B 0) (RMModelData.modelP L T D F R B 0)))))) := by
  apply prove
  intro W s
  simp only [sImp]
  intro th c tab rest full
  have t := ((theoryV (r := s) (n := 0) (L := L) (T := T)).mp th).2
  obtain ⟨p,m,hp⟩ := stageForm c 0
  have agree := stageAgreement tab
  apply (sAnd ..).mpr
  refine ⟨full,?_⟩
  apply discharge (allV fun _ => impV (memV .var)
    (andV (formV .zero .var) (memV (Value.var.pair .zero))))
  intro z hz
  have f := (t z).1 hz
  exact ⟨f,restrictedEmpty rest f (agree.sentence t m hp hz)⟩

def DomainN (w : World) (U D : Nat) :=
  (∀ i, memberN w D i ↔ first (related w U i) i) ∧
  ∀ i, ∃ j, memberN w D j ∧ first (related w U i) j

theorem domainV {D} : View w r n (quotientDomain U D) (DomainN w U D) :=
  andV (allV fun _ => iffV (memV .var) (leastV .var .var))
    (allV fun _ => exV fun j => andV (memV .var) (leastV (Value.var.up j) .var))

theorem DomainN.canonical {D} (h : DomainN w U D) (i : N) :
    ∃ j, memberN w D j ∧ ∀ k, first (related w U i) k ↔ k = j := by
  obtain ⟨j,hj,g⟩ := h.2 i
  exact ⟨j,hj,fun _ => ⟨fun e => first_unique e g,fun e => e.symm ▸ g⟩⟩

theorem operationTotal {L D F R} (dom : DomainN w U D)
    (interp : S w r (interpretation L U D F R n))
    {f k xs : N} (letter : letterN w L 0 f k) (tup : TupleN w D k xs) :
    ∃ j, memberN w D j ∧ memberN w F (P (P f xs) j) ∧
      ∀ z, memberN w F (P (P f xs) z) → z = j := by
  have h := (sAll ..).mp ((sAll ..).mp ((sAll ..).mp interp f) k) xs
  have t := (tupleV (D := D) (r := update (update (update r n f) (n+1) k) (n+2) xs)
    (n := n+3) (Value.var.up xs) .var).mpr tup
  obtain ⟨ex,q⟩ := (sAnd ..).mp ((sImp ..).mp h t)
  obtain ⟨ts,vts⟩ := (sEx ..).mp ex
  have op := ((sAnd ..).mp ((sImp ..).mp ((sAll ..).mp q ts) vts)).1
  let s := update (update (update (update r n f) (n+1) k) (n+2) xs) (n+3) ts
  have l := (letterV (L := L) (r := s) (n := n+4) .zero
    (((Value.var.up k).up xs).up ts) ((Value.var.up xs).up ts)).mpr letter
  obtain ⟨i,hout⟩ := (sEx ..).mp ((sImp ..).mp op l)
  have graph := ((sAnd ..).mp ((sAnd ..).mp hout).2).2
  have g : ∀ j, memberN w F (P (P f xs) j) ↔ first (related w U i) j := by
    intro j
    exact (iffV (r := update (update s (n+4) i) (n+5) j) (n := n+6)
      (memV (T := F) (((((((Value.var.up k).up xs).up ts).up i).up j).pair
        (((Value.var.up ts).up i).up j)).pair .var))
      (leastV (U := U) (Value.var.up j) .var)).mp ((sAll ..).mp graph j)
  obtain ⟨j,hj,canon⟩ := dom.canonical i
  exact ⟨j,hj,(g j).mpr ((canon j).mpr rfl),fun z Hz => (canon z).mp ((g z).mp Hz)⟩

theorem structureOfInterpretation (L U D F R : Nat) : Derives RCA0
    (.imp (RMModelData.languageP L 0) (.imp (quotientDomain U D 0)
      (.imp (interpretation L U D F R 0) (RMModelData.structureP L D F 0)))) := by
  apply prove
  intro W s
  rw [sImp,sImp,sImp]
  intro lang q interp
  have dom := (domainV (r := s) (n := 0) (U := U) (D := D)).mp q
  obtain ⟨j,hj,_⟩ := dom.2 0
  apply (sAnd ..).mpr
  refine ⟨lang,(sAnd ..).mpr ⟨(exV fun _ => memV .var).mpr ⟨j,hj⟩,?_⟩⟩
  apply discharge (allV fun _ => allV fun k => allV fun xs =>
    impV (andV (letterV .zero ((Value.var.up k).up xs) (Value.var.up xs))
      (tupleV (Value.var.up xs) .var))
    (exV fun y => andV (memV .var) (andV
      (memV ((((Value.var.up k).up xs).up y |>.pair (Value.var.up y)).pair .var))
      (allV fun z => impV (memV (((((Value.var.up k).up xs).up y).up z |>.pair
        ((Value.var.up y).up z)).pair .var)) (eqV .var (Value.var.up z))))))
  exact fun _ _ _ g => operationTotal dom interp g.1 g.2

open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation

theorem introduceSet (u : Nat) (a : Formula) :
    Derives RCA0 (.imp a (.exSet u a)) := by
  have inst : Derives RCA0 (.imp (.allSet u a.neg) a.neg) :=
    ⟨.instSet u a.neg u a.neg (by
      have e : update id u u = (id : Nat → Nat) := by
        funext z
        by_cases g : z = u <;> simp [g]
      simp [Formula.instSet,e,unchanged,Formula.Alpha])⟩
  apply prove
  intro W s
  rw [sImp,Formula.exSet,sNeg]
  exact fun ha h => (sNeg ..).mp ((sImp ..).mp (sound W s inst) h) ha

theorem pullPremise {u : Nat} {a b : Formula} (h : u ∉ a.fs)
    (g : Derives RCA0 (.exSet u (.imp a b))) :
    Derives RCA0 (.imp a (.exSet u b)) := by
  apply mp (Transport.eliminateGraph (u := u) (p := .imp a b)
    (by simp [Formula.exSet,Formula.fs,h]) _) g
  apply prove
  intro W s
  rw [sImp,sImp]
  exact fun f => (sImp ..).mpr fun ha => (sImp ..).mp (sound W s (introduceSet u b)) (f ha)

theorem freshEquality {L D : Nat} (h : D ≠ L) (g : D ≠ U) :
    D ∉ (RMDecisions.equality L U 0).fs := by
  have fr (s t i z : Tm) : (RMRecords.read s t i z).fs = ∅ := by
    simp [RMRecords.read,residue,boundedEx,division,Formula.ex,Formula.conj,Formula.fs,
      show ∀ x y, (comparison false x y).fs = ∅ from fun _ _ => rfl,
      show ∀ x y, (TwoSort.le x y).fs = ∅ from fun _ _ => rfl,
      show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]
  simp [RMDecisions.equality,sameName,RMDecisions.named,RMModelData.form,RMModelData.inst,
    RMModelData.checked,RMModelData.trace,RMModelData.syntaxStep,RMModelData.matchVar,
    RMModelData.absent,RMModelData.letter,RMModelData.anyName,RMModelData.has,RMModelData.below,
    RMModelData.eq,RMModelData.no,RMModelData.either,RMModelData.reads,RMModelData.every,
    RMModelData.someNum,RMModelData.entails,RMModelData.both,RMModelData.equiv,Formula.iff,
    Formula.ex,Formula.conj,Formula.disj,Formula.fs,fr,h,g,
    show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]

theorem withDomain (L T G U D : Nat) (h : D ≠ L) (g : D ≠ U) :
    Derives RCA0 (.imp (RMDecisions.table L T G U 0)
      (.conj (RMDecisions.table L T G U 0) (.exSet D (quotientDomain U D 0)))) := by
  have q := pullPremise (freshEquality h g) (quotientExists L U D g)
  apply prove
  intro W s
  rw [sImp,sAnd]
  intro t
  exact ⟨t,(sImp ..).mp (sound W s q)
    ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp t).2).2).1⟩

theorem extendRight {a b : Formula} (p : Formula) (h : Derives RCA0 (.imp a b)) :
    Derives RCA0 (.imp (.conj p a) (.conj p b)) := by
  apply prove
  intro W s
  rw [sImp,sAnd,sAnd]
  exact fun e => ⟨e.1,(sImp ..).mp (sound W s h) e.2⟩

theorem domain_conditional (dec : RMDecisions.Expected.decisions) (L T I : Nat) :
    let G := max L (max T I) + 1
    let U := G + 1
    Derives RCA0 (.imp ((RMModelData.both (RMModelData.theoryP L T)
      (RMModelData.coveringP L T I)) 0)
      (.exSet G (.conj (RMPrincipal.commitments L T I G 0)
        (.exSet U (.conj (RMDecisions.table L T G U 0)
          (.exSet (U+1) (quotientDomain U (U+1) 0))))))) := by
  intro G U
  exact composeD (Parsing.liftSetExists G (extendRight _ (Parsing.liftSetExists U
    (withDomain L T G U (U+1) (by unfold U G; omega) (Nat.succ_ne_self _))))) (dec L T I)

open Bridge.Positive
section Outputs
variable {L : Nat} {K A B C X Y : World.Num w}

def SubTree (w : World) (L : Nat) (x t : w.Num) :=
  Recorded w (SyntaxN w L unrestricted (some (x,t)))

/- On a term or list in an empty stack, the fresh name K is inert,
and the same tree can be checked for capture as an inserted term. -/
variable (w) in
def CopyLine (L : Nat) (K t q : N) :=
  ∃ m s a b k, q = nodeN w m s a b k ∧
    (s ≠ 0 ∨ m = 0 ∨ m = tag w 3 ∨ m = tag w 4 ∨
      (SubTree w L K t q ∧ SubTree w L K t (nodeN w (m+1+1) 0 a b k)))

theorem copyPositive (L : Nat) (K t : N) : Unary w (CopyLine w L K t) := by
  let r : Env w := fun i => if i = 0 then K else t
  have a := param r (by decide : 0 < 2)
  have b := param r (by decide : 1 < 2)
  refine ⟨r,2,?_⟩
  unfold CopyLine
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (Term.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.or (Def.ne Term.last.up.up.up .zero)
  apply Def.or (Def.eq Term.last.up.up.up.up .zero)
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
  exact Def.and (Def.syntaxTrace true true .zero a.up.up.up.up.up b.up.up.up.up.up
    Term.last.up.up.up.up.up)
    (Def.syntaxTrace true true .zero a.up.up.up.up.up b.up.up.up.up.up
      (Term.node Term.last.up.up.up.up.succ.succ .zero Term.last.up.up Term.last.up .last))

theorem CopyLine.get {m k : N} (h : CopyLine w L K X (nodeN w m 0 A B k))
    {j : Nat} (e : m = tag w j) (lo : 0 < j) (hi : j < 3) :
    SubTree w L K X (nodeN w m 0 A B k) ∧
      SubTree w L K X (nodeN w (m+1+1) 0 A B k) := by
  obtain ⟨_,_,_,_,_,f,g⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Witness.nodeInj f
  rcases g with u|u|u|u|u
  · exact (u rfl).elim
  · have := tagInj (n := 0) (e.symm.trans u)
    omega
  · have := tagInj (e.symm.trans u)
    omega
  · have := tagInj (e.symm.trans u)
    omega
  exact u

theorem copyTerm (h : CheckN w L (fun x => x < K) 1 A) (t : N) :
    SubTree w L K t (nodeN w 1 0 A A 0) ∧
    SubTree w L K t (nodeN w (tag w 3) 0 A A 0) := by
  have g : tag w 3 = 1+1+1 := by simp [tag]
  rw [g]
  apply CopyLine.get (j := 1) _ tagOne.symm (by decide) (by decide)
  refine onTrace (copyPositive L K t) h ?_
  rintro p q ⟨m,s,a,b,k,rfl,H⟩ ih
  refine ⟨m,s,a,b,k,rfl,?_⟩
  by_cases hs : s = 0
  case neg => exact .inl hs
  subst s
  right
  rcases H with ⟨rfl,_⟩|⟨hm,H⟩|⟨hm,H⟩
  · exact .inl rfl
  · rcases hm with rfl|e
    case inr => exact .inr (.inl e)
    right; right; right
    rw [← g]
    rcases H with ⟨x,rfl,u⟩|⟨f,n,u,v,l,rfl,rfl,d⟩
    · rcases u with ⟨e,_⟩|⟨_,⟨y,_,mm⟩|⟨lt,rfl,mm⟩⟩
      · exact ((by decide : (1:Nat) ≠ 3) (tagInj (tagOne.trans e))).elim
      · rcases Recorded.casesLast (matchPersistent _ _ _) mm with e|⟨i,j,r,e,_⟩
        · exact (e rfl).elim
        exact ((lt_of_le_of_lt (w.nn r) (tailSmall _ _)).ne e).elim
      exact ⟨Recorded.zero syntaxPersistent fun _ =>
        ⟨1,0,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,
          .inr ⟨rfl,.inr ⟨lt.ne,rfl,mm⟩⟩⟩⟩⟩)⟩,
        Recorded.zero syntaxPersistent fun _ =>
        ⟨_,0,_,_,k,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨x,rfl,.inl ⟨rfl,rfl,freeAbsent true mm⟩⟩⟩)⟩⟩
    obtain ⟨o,z⟩ := (ih _ d).get (j := 2) tagTwo.symm (by decide) (by decide)
    rw [← g] at z
    exact ⟨Recorded.one syntaxPersistent o fun _ e =>
      ⟨1,0,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨f,n,u,v,l,rfl,rfl,e⟩⟩)⟩,
      Recorded.one syntaxPersistent z fun _ e =>
      ⟨_,0,_,_,k,rfl,.inr (.inl ⟨.inr rfl,.inr ⟨f,n,u,v,l,rfl,rfl,e⟩⟩)⟩⟩
  rcases hm with rfl|e
  case inr => exact .inr (.inr (.inl e))
  right; right; right
  rcases H with ⟨rfl,rfl,rfl⟩|⟨n,i,j,u,v,m,e,rfl,rfl,rfl,d,l⟩
  · exact ⟨Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩,
      Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inr rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩⟩
  have em : m = tag w 1 := add_right_cancel e.symm
  subst m
  obtain ⟨o,z⟩ := (ih _ d).get (j := 1) rfl (by decide) (by decide)
  obtain ⟨o',z'⟩ := (ih _ l).get (j := 2) rfl (by decide) (by decide)
  exact ⟨Recorded.two syntaxPersistent o o' fun _ a b =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨n,i,j,u,v,tag w 1,rfl,rfl,rfl,rfl,a,b⟩⟩)⟩,
    Recorded.two syntaxPersistent z z' fun _ a b =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inr rfl,.inr ⟨n,i,j,u,v,tag w 3,rfl,rfl,rfl,rfl,a,b⟩⟩)⟩⟩

theorem termEqForm {O : N → Prop} (a : CheckN w L O 1 A) (b : CheckN w L O 1 B) :
    CheckN w L O 0 (equalN w A B) :=
  Recorded.two syntaxPersistent a b fun _ i j =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨A,B,A,B,rfl,rfl,i,j⟩)⟩⟩

theorem nameTerm (L : Nat) (e : X < K) :
    CheckN w L (fun i => i < K) 1 (varN w X) :=
  Recorded.zero syntaxPersistent fun _ =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨X,rfl,.inr ⟨rfl,.inr
      ⟨e,rfl,Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl⟩⟩⟩⟩)⟩

theorem graphInstance (h : CheckN w L (fun x => x < K) 1 A)
    (g : SubTree w L K B (nodeN w (tag w 3) 0 B B 0)) :
    InstN w L K B (equalN w A (varN w K)) (equalN w A B) := by
  have v : SubTree w L K B (nodeN w 1 0 (varN w K) B 0) :=
    Recorded.one syntaxPersistent g fun _ e =>
      ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨K,rfl,.inr ⟨rfl,.inr ⟨rfl,
        .inl ⟨rfl,Recorded.zero (stackPersistent _ _) (fun _ => .inl rfl),rfl,e⟩⟩⟩⟩⟩)⟩
  exact Recorded.two syntaxPersistent (copyTerm h B).1 v fun _ i j =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨A,varN w K,A,B,rfl,rfl,i,j⟩)⟩⟩

theorem boundedTerm (h : CheckN w L unrestricted 1 A) :
    ∃ k, CheckN w L (fun i => i < k) 1 A := by
  obtain ⟨k,f⟩ := Subst.checkedBound (termEqForm h h)
  have e : FormN w L k (equalN w A A) := CheckN.mono f fun _ g => g.2
  exact ⟨k,(Witness.equalInv e).1⟩

theorem instanceBound (h : InstN w L X (varN w Y) A B) :
    ∃ k, FormN w L k B := by
  obtain ⟨n,e⟩ := inputForm h
  let k := max n (Y+1)
  have a : CheckN w L (Subst.slots n 0 0 0 0) 0 A := CheckN.mono e fun _ g => .inl g
  have b : CheckN w L (Subst.slots k 0 0 0 0) 0 B := by
    refine Subst.instFree a h ?_ (.inl ((w.discrete ..).mp (le_max_right _ _)))
    rintro i (g|g|g) _
    · exact .inl (g.trans_le (le_max_left ..))
    · exact (g.1.not_gt g.2).elim
    exact (g.1.not_gt g.2).elim
  refine ⟨k,CheckN.mono b ?_⟩
  rintro i (g|g|g)
  · exact g
  · exact (g.1.not_gt g.2).elim
  exact (g.1.not_gt g.2).elim

def ReplaceN (w : World) (L U : Nat) :=
  ∀ n x a t u c e, FormN w L n (equalN w t u) ∧ FormN w L n c ∧ FormN w L n e ∧
    InstN w L x t a c ∧ InstN w L x u a e ∧ affirms w U (equalN w t u) →
      (affirms w U c ↔ affirms w U e)

theorem replacementN (h : S w r (RMDecisions.equality L U n)) : ReplaceN w L U := by
  have e := ((sAnd ..).mp h).2
  intro k i a t u c d
  have g := (sAll ..).mp ((sAll ..).mp ((sAll ..).mp ((sAll ..).mp
    ((sAll ..).mp ((sAll ..).mp ((sAll ..).mp e k) i) a) t) u) c) d
  let s := update (update (update (update (update (update (update r n k)
    (n+1) i) (n+2) a) (n+3) t) (n+4) u) (n+5) c) (n+6) d
  have K' : Value w s (n+7) (v n) k := (((((Value.var.up i).up a).up t).up u).up c).up d
  have I' : Value w s (n+7) (v (n+1)) i := ((((Value.var.up a).up t).up u).up c).up d
  have A' : Value w s (n+7) (v (n+2)) a := (((Value.var.up t).up u).up c).up d
  have T' : Value w s (n+7) (v (n+3)) t := ((Value.var.up u).up c).up d
  have U' : Value w s (n+7) (v (n+4)) u := (Value.var.up c).up d
  have C' : Value w s (n+7) (v (n+5)) c := Value.var.up d
  exact (impV (andV (formV (L := L) K' (T'.equal U')) (andV (formV (L := L) K' C')
    (andV (formV (L := L) K' .var) (andV (instV (L := L) I' T' A' C')
    (andV (instV (L := L) I' U' A' .var) (namedV (U := U) (T'.equal U')))))))
    (iffV (namedV (U := U) C') (namedV (U := U) .var))).mp g

def existentialN (w : World) (x a : w.Num) := negN w (allN w x (negN w a))

theorem instanceWitness (h : S w r (RMDecisions.instances L U n))
    (e : FormN w L K (existentialN w X A)) (a : affirms w U (existentialN w X A)) :
    ∃ i c, InstN w L X (varN w i) A c ∧ affirms w U c := by
  have g := (sAll ..).mp ((sAll ..).mp ((sAll ..).mp h K) X) A
  let s := update (update (update r n K) (n+1) X) (n+2) A
  have v : Value w s (n+3) (RMModelData.exCode (v (n+1)) (v (n+2))) (existentialN w X A) :=
    ((Value.var.up A).all Value.var.neg).neg
  have f := (formV (L := L) ((Value.var.up X).up A) v).mpr e
  have t := (sIff ..).mp ((sAnd ..).mp ((sImp ..).mp g f)).1
  obtain ⟨i,j⟩ := (sEx ..).mp (t.mp ((namedV (U := U) v).mpr a))
  obtain ⟨c,p⟩ := (sEx ..).mp j
  exact ⟨i,c,(andV (r := update (update s (n+3) i) (n+4) c) (n := n+5)
    (instV (L := L) (((Value.var.up A).up i).up c)
      (Value.var.up c).variableCode ((Value.var.up i).up c) .var)
    (namedV (U := U) .var)).mp p⟩

theorem ReplaceN.uniqueInstance (e : ReplaceN w L U) (refl : related w U Y Y)
    (f : InstN w L X (varN w Y) A B) (g : InstN w L X (varN w Y) A C) :
    affirms w U B ↔ affirms w U C := by
  obtain ⟨k,h⟩ := instanceBound f
  obtain ⟨l,j⟩ := instanceBound g
  let m := max k (max l (Y+1))
  have v := nameTerm L ((w.discrete Y m).mp ((le_max_right ..).trans (le_max_right ..)))
  exact e m X A _ _ B C ⟨termEqForm v v,h.weaken (le_max_left ..),
    j.weaken ((le_max_left ..).trans (le_max_right ..)),f,g,refl⟩

theorem nameRefl (h : S w r (RMDecisions.equality L U n)) (i : N) : related w U i i := by
  have t := (sAll ..).mp ((sAll ..).mp ((sAll ..).mp ((sAnd ..).mp h).1 i) i) i
  exact (relatedV (r := update (update (update r n i) (n+1) i) (n+2) i)
    (n := n+3) (U := U) ((Value.var.up i).up i) ((Value.var.up i).up i)).mp
    ((sAnd ..).mp t).1

/-- Use the term itself as the logical witness and then replace the
scheduled instance by the literal graph equation at the output name. -/
theorem outputExists {T I G} (th : TheoryN w L T)
    (c : S w r (RMPrincipal.commitments L T I G n))
    (tab : S w r (RMDecisions.table L T G U n))
    (t : CheckN w L unrestricted 1 A) :
    ∃ i, affirms w U (equalN w A (varN w i)) := by
  obtain ⟨k,h⟩ := boundedTerm t
  have eqs := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp tab).2).2).1
  have insts := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp tab).2).2).2).1
  have v := nameTerm L ((w.discrete k (k+1)).mp le_rfl)
  have f : FormN w L (k+1) (equalN w A (varN w k)) :=
    termEqForm (Witness.equalInv ((show FormN w L k (equalN w A A) from termEqForm h h).weaken
      ((w.discrete k (k+1)).mp le_rfl).le)).1 v
  have ex : FormN w L k (existentialN w k (equalN w A (varN w k))) :=
    CheckN.neg (FormN.bind (CheckN.neg f))
  have aa := termEqForm t t
  have proof : Provable w L T (existentialN w k (equalN w A (varN w k))) :=
    Provable.mp (Provable.existsIntro t (graphInstance h (copyTerm h A).2) aa ex.openFormula)
      (Provable.refl aa) ex.openFormula
  obtain ⟨p,m,hp⟩ := stageForm c k
  obtain ⟨i,z,hz,yes⟩ := instanceWitness insts ex ((stageAgreement tab).proof th m hp ex proof)
  have safe : SubTree w L k (varN w i) (nodeN w (tag w 3) 0 (varN w i) (varN w i) 0) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨i,rfl,.inl ⟨rfl,rfl,
        Recorded.zero (stackPersistent _ _) fun _ => .inl rfl⟩⟩⟩)⟩
  exact ⟨i,((replacementN eqs).uniqueInstance (nameRefl eqs i) hz (graphInstance h safe)).mp yes⟩

theorem leastOutput {T I G} (th : TheoryN w L T)
    (c : S w r (RMPrincipal.commitments L T I G n))
    (tab : S w r (RMDecisions.table L T G U n))
    (t : CheckN w L unrestricted 1 A) :
    ∃! i, first (fun j => affirms w U (equalN w A (varN w j))) i := by
  obtain ⟨i,g⟩ := first_output U A (outputExists th c tab t)
  exact ⟨i,g,fun _ f => first_unique f g⟩
end Outputs

section Lists
variable (w) in
def varStep : Rule w := fun p q =>
  q = P 0 0 ∨ ∃ x t u, p (P t u) ∧ q = P (P x t) (P (varN w x) u)

def Vars (w : World) (xs ts : w.Num) := Recorded w (varStep w) (pairN w xs ts)

theorem varPersistent : Persistent w (varStep w) := by
  rintro p q h z (e|⟨x,t,u,a,b⟩)
  · exact .inl e
  exact .inr ⟨x,t,u,h _ a,b⟩

theorem varsV (i : Value w r n a x) (j : Value w r n b y) :
    View w r n (variableList a b) (Vars w x y) := by
  unfold variableList Vars
  apply traceV _ (i.pair j)
  intro s m _ p Q h t z g
  apply orV (eqV g (.pair .zero .zero))
  apply exV
  intro v
  apply exV
  intro u
  apply exV
  intro l
  exact andV (h (((Extends.up v).trans (.up u)).trans (.up l)) ((Value.var.up l).pair .var))
    (eqV (((g.up v).up u).up l) ((((Value.var.up u).up l).pair (Value.var.up l)).pair
      (((Value.var.up u).up l).variableCode.pair .var)))

theorem varsDef {ι : Type} {Γ : Context w ι} {f g : ι → World.Num w}
    (i : Term Γ f) (j : Term Γ g) : Def Γ (fun z => Vars w (f z) (g z)) := by
  unfold Vars
  apply Def.recorded (i.pair j)
  unfold varStep
  apply Def.or (Def.eq .last (.pair .zero .zero))
  iterate 3 apply Def.ex
  exact Def.and (Def.before Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up
    Term.last.up.up.up.up (Term.last.up.pair .last))
    (Def.eq Term.last.up.up.up ((Term.last.up.up.pair Term.last.up).pair
      ((Term.zero.pair Term.last.up.up).pair .last)))

def VarTerms (w : World) (L : Nat) (k ts : w.Num) :=
  Recorded w (SyntaxN w L unrestricted none) (nodeN w (tag w 2) 0 ts ts k)

theorem tupleVariables {D : Nat} {k xs : N} (L : Nat) (t : TupleN w D k xs) :
    ∃ ts, Vars w xs ts ∧ VarTerms w L k ts := by
  let Q := fun z => ∃ k xs ts, z = P k xs ∧ Vars w xs ts ∧ VarTerms w L k ts
  have pos : Unary w Q := by
    refine ⟨fun _ => 0,0,?_⟩
    unfold Q
    iterate 3 apply Def.ex
    exact Def.and (Def.eq Term.last.up.up.up (Term.last.up.up.pair Term.last.up))
      (Def.and (varsDef Term.last.up .last) (Def.syntaxTrace true false .zero .zero .zero
        ((Term.tag 2).node .zero .last .last Term.last.up.up)))
  have g : Q (P k xs) := by
    refine onTrace pos t ?_
    rintro p q (rfl|⟨i,j,u,_,prev,rfl⟩) ih
    · exact ⟨0,0,0,rfl,Recorded.zero varPersistent fun _ => .inl rfl,
        Recorded.zero syntaxPersistent fun _ =>
          ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩⟩
    obtain ⟨_,_,ts,e,h,f⟩ := ih _ prev
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact ⟨_,_,P (varN w j) ts,rfl,Recorded.one varPersistent h fun _ a =>
      .inr ⟨j,u,ts,a,rfl⟩,Recorded.two syntaxPersistent (variableTerm L j) f fun _ a b =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr
        ⟨i,_,_,_,_,1,tagTwo,rfl,rfl,rfl,a,b⟩⟩)⟩⟩
  obtain ⟨_,_,ts,e,h⟩ := g
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact ⟨ts,h⟩

theorem pairNonzero (i j : N) : P i j ≠ 0 := (lt_of_le_of_lt (w.nn j) (tailSmall i j)).ne'

local notation "R" => RMGraphs.entry w

theorem varsUnique {xs ts us : N} (f : Vars w xs ts) (g : Vars w xs us) : ts = us := by
  obtain ⟨c,d,l,e,H⟩ := g
  let Q := fun z => ∃ x y, z = P x y ∧ ∀ j, j < l+1 →
    ∃ a b, P a b = R c d j ∧ (x ≠ a ∨ y = b)
  have pos : Unary w Q := by
    let r : Env w := fun n => match n with | 0 => c | 1 => d | _ => l
    have s (n) (h : n < 3) := param r h
    refine ⟨r,3,?_⟩
    unfold Q
    iterate 2 apply Def.ex
    apply Def.and (Def.eq Term.last.up.up (Term.last.up.pair .last))
    apply Def.loop (s 2 (by decide)).up.up.succ
    iterate 2 apply Def.ex
    exact Def.and (Def.read (s 0 (by decide)).up.up.up.up.up (s 1 (by decide)).up.up.up.up.up
      Term.last.up.up (Term.last.up.pair .last))
      (Def.or (Def.ne Term.last.up.up.up.up Term.last.up) (Def.eq Term.last.up.up.up .last))
  have claim : Q (P xs ts) := by
    refine onTrace pos f ?_
    rintro p q (rfl|⟨x,t,u,h,rfl⟩) ih
    · refine ⟨_,_,rfl,fun j hj => ?_⟩
      rcases H j hj with a|⟨x,t,u,_,a⟩
      · exact ⟨_,_,a.symm,.inr rfl⟩
      exact ⟨_,_,a.symm,.inl (pairNonzero x t).symm⟩
    refine ⟨_,_,rfl,fun j hj => ?_⟩
    rcases H j hj with a|⟨v,b,y,⟨i,hi,g'⟩,a⟩
    · exact ⟨_,_,a.symm,.inl (pairNonzero x t)⟩
    refine ⟨_,_,a.symm,or_iff_not_imp_left.mpr fun nn => ?_⟩
    obtain ⟨rfl,rfl⟩ := pInj w (not_not.mp nn)
    obtain ⟨_,_,eq,prev⟩ := ih _ h
    obtain ⟨rfl,rfl⟩ := pInj w eq
    obtain ⟨_,_,eq',r⟩ := prev i (hi.trans hj)
    obtain ⟨rfl,rfl⟩ := pInj w (g'.trans eq'.symm)
    exact congrArg _ (r.resolve_left (not_not.mpr rfl))
  obtain ⟨_,_,a,q⟩ := claim
  obtain ⟨rfl,rfl⟩ := pInj w a
  obtain ⟨_,_,b,g⟩ := q l ((w.discrete ..).mp le_rfl)
  obtain ⟨rfl,rfl⟩ := pInj w (e.trans b.symm)
  exact g.resolve_left (not_not.mpr rfl)

theorem appChecked {L D : Nat} {f k xs ts : N}
    (l : letterN w L 0 f k) (t : TupleN w D k xs) (g : Vars w xs ts) :
    CheckN w L unrestricted 1 (appN w f ts) := by
  obtain ⟨u,h,p⟩ := tupleVariables L t
  obtain rfl := varsUnique g h
  unfold VarTerms at p
  rw [tagTwo] at p
  exact Recorded.one syntaxPersistent p fun _ e =>
    ⟨1,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨f,k,ts,ts,l,rfl,rfl,e⟩⟩)⟩

open RMModelData (every someNum entails both letter has no)
def searchP (L U D : Nat) :=
  every fun f => every fun k => every fun xs => entails (RMModelData.tupleP D k xs)
    (both (someNum fun ts => variableList xs ts)
      (every fun ts => entails (both (variableList xs ts) (letter L Arithmetic.zero f k))
        (someNum fun i => both (output U f ts i)
          (every fun j => entails (RMModelData.below j i) (no (output U f ts j))))))

theorem outV {c z} (f : Value w r n a x) (t : Value w r n b y) (i : Value w r n c z) :
    View w r n (output U a b c) (affirms w U (equalN w (appN w x y) (varN w z))) :=
  namedV ((f.app t).equal i.variableCode)

theorem operationSearch (L T I G U D : Nat) : Derives RCA0
    (.imp (RMModelData.theoryP L T 0) (.imp (RMPrincipal.commitments L T I G 0)
      (.imp (RMDecisions.table L T G U 0) (searchP L U D 0)))) := by
  apply prove
  intro W s
  rw [sImp,sImp,sImp]
  intro th c tab
  have t := ((theoryV (r := s) (n := 0) (L := L) (T := T)).mp th).2
  apply discharge (allV fun _ => allV fun k => allV fun xs =>
    impV (tupleV (Value.var.up xs) .var)
    (andV (exV fun ts => varsV (Value.var.up ts) .var)
      (allV fun ts => impV (andV (varsV (Value.var.up ts) .var)
        (letterV .zero (((Value.var.up k).up xs).up ts) ((Value.var.up xs).up ts)))
        (exV fun i => andV (outV ((((Value.var.up k).up xs).up ts).up i) (Value.var.up i) .var)
          (allV fun j => impV (ltV .var (Value.var.up j))
            (negV (outV (((((Value.var.up k).up xs).up ts).up i).up j)
              ((Value.var.up i).up j) .var)))))))
  intro f k xs tup
  obtain ⟨ts,h,_⟩ := tupleVariables L tup
  refine ⟨⟨ts,h⟩,?_⟩
  rintro u ⟨g,l⟩
  exact (leastOutput t c tab (appChecked l tup g)).exists
end Lists

section Boolean
local notation "R" => RMGraphs.entry w
variable {k l b d a₁ a₂ c₁ c₂ : World.Num w} {L T I G : Nat}

def connective (w : World) (imp : Bool) (x y : w.Num) :=
  if imp then impN w x y else negN w x

theorem zipRecords (imp : Bool) (x y u v n : N) :
    ∃ r s, ∀ i, i < n → R r s i = connective w imp (R x y i) (R u v i) := by
  have pos : Unary w (fun n => ∃ r s, ∀ i, i < n →
      R r s i = connective w imp (R x y i) (R u v i)) := by
    let ρ : Env w := fun i => match i with | 0 => x | 1 => y | 2 => u | _ => v
    have p (i) (h : i < 4) := param ρ h
    refine ⟨ρ,4,?_⟩
    iterate 2 apply Def.ex
    apply Def.loop Term.last.up.up
    simp_rw [eq_comm (a := R _ _ _)]
    apply Def.readAt (F := fun i z => connective w imp z (R u v i.2) = R i.1.1.2 i.1.2 i.2) (p 0 (by decide)).up.up.up (p 1 (by decide)).up.up.up Term.last
    apply Def.readAt (F := fun i z => connective w imp i.2 z = R i.1.1.1.2 i.1.1.2 i.1.2) (p 2 (by decide)).up.up.up.up (p 3 (by decide)).up.up.up.up Term.last.up
    cases imp
    · exact Def.read Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up.neg
    exact Def.read Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up (Term.last.up.imp .last)
  refine Positive.induction pos ⟨0,0,fun i h => ((w.nn i).not_gt h).elim⟩ ?_ n
  rintro m ⟨r,s,h⟩
  obtain ⟨r',s',f,g⟩ := push w r s m (connective w imp (R x y m) (R u v m))
  refine ⟨r',s',fun i hi => ?_⟩
  rcases RMGraphs.below w hi with t|rfl
  · exact (f i t).trans (h i t)
  exact g

theorem connectInst (imp : Bool) {x t : N} (h : InstN w L x t a₁ c₁)
    (g : InstN w L x t a₂ c₂) :
    InstN w L x t (connective w imp a₁ a₂) (connective w imp c₁ c₂) := by
  cases imp
  · exact h.neg
  exact combineInst true h g

theorem connectPass (imp : Bool) {e : Bool} (h : PassN (w := w) L e k l b d a₁ c₁)
    (g : PassN (w := w) L e k l b d a₂ c₂) :
    PassN (w := w) L e k l b d (connective w imp a₁ a₂) (connective w imp c₁ c₂) := by
  obtain ⟨x,y,rfl,rfl,p⟩ := h
  obtain ⟨u,v,rfl,rfl,q⟩ := g
  obtain ⟨r,s,f⟩ := zipRecords imp x y u v (k+1)
  refine ⟨r,s,(f 0 (RMTables.ltNext.mpr (w.nn k))).symm,
    (f k (RMTables.ltNext.mpr le_rfl)).symm,fun i hi => ?_⟩
  obtain ⟨_,_,_,rfl,rfl,rfl,m⟩ := p i hi
  obtain ⟨_,_,_,rfl,rfl,rfl,n⟩ := q i hi
  refine ⟨_,_,_,(f i (RMTables.ltNext.mpr hi.le)).symm,
    (f (i+1) (RMTables.ltNext.mpr ((w.discrete ..).mpr hi))).symm,rfl,?_⟩
  cases e <;> exact connectInst imp m n

theorem connectSub (imp : Bool) (h : SubN (w := w) L k l b d a₁ c₁)
    (g : SubN (w := w) L k l b d a₂ c₂) :
    SubN (w := w) L k l b d (connective w imp a₁ a₂) (connective w imp c₁ c₂) := by
  obtain ⟨_,i,j⟩ := h
  obtain ⟨_,m,n⟩ := g
  exact ⟨_,connectPass imp i m,connectPass imp j n⟩

theorem booleanN (h : S w r (RMDecisions.boolean L U n)) (f : FormN w L k a₁)
    (g : FormN w L k a₂) :
    (affirms w U (negN w a₁) ↔ ¬ affirms w U a₁) ∧
    (affirms w U (impN w a₁ a₂) ↔ (affirms w U a₁ → affirms w U a₂)) := by
  have v : View w r n (RMDecisions.boolean L U)
      (∀ i a, FormN w L i a →
        (affirms w U (negN w a) ↔ ¬ affirms w U a) ∧
        ∀ c, FormN w L i c → (affirms w U (impN w a c) ↔ (affirms w U a → affirms w U c))) :=
    allV fun _ => allV fun a => impV (formV (Value.var.up a) .var)
      (andV (iffV (namedV Value.var.neg) (negV (namedV .var)))
        (allV fun c => impV (formV ((Value.var.up a).up c) .var)
          (iffV (namedV ((Value.var.up c).imp .var))
            (impV (namedV (Value.var.up c)) (namedV .var)))))
  have m := v.mp h k a₁ f
  exact ⟨m.1,m.2 _ g⟩

theorem decisionsBoolean (c : S w r (RMPrincipal.commitments L T I G n))
    (tab : S w r (RMDecisions.table L T G U n))
    (f : FormN w L k a₁) (g : FormN w L k a₂) (b d : N) :
    (decides w U k (negN w a₁) b d ↔ ¬ decides w U k a₁ b d) ∧
    (decides w U k (impN w a₁ a₂) b d ↔ (decides w U k a₁ b d → decides w U k a₂ b d)) := by
  obtain ⟨p,m,_⟩ := stageForm c (b+1)
  have h := ((stageAgreement tab) (b+1) p m).2
  have bound (i : N) (_ : i < k) : R b d i < b+1 := RMTables.ltNext.mpr (remEntry ..).le
  obtain ⟨⟨a,sa⟩,ha⟩ := h k a₁ b d ⟨f,bound⟩
  obtain ⟨⟨z,sz⟩,hz⟩ := h k a₂ b d ⟨g,bound⟩
  have v := booleanN ((sAnd ..).mp ((sAnd ..).mp tab).2).1 (ha a sa).1 (hz z sz).1
  have neg := ((h k _ b d ⟨CheckN.neg f,bound⟩).2 _ (connectSub false sa sa)).2
  have imp := ((h k _ b d ⟨CheckN.imp f g,bound⟩).2 _ (connectSub true sa sz)).2
  rw [(ha a sa).2,(hz z sz).2]
  exact ⟨neg.trans v.1,imp.trans v.2⟩
end Boolean

namespace Decode
open Parsing.Uniform
local notation "R" => RMGraphs.entry w

/- The decoder is total on raw numbers. Non-pairs have empty output. -/
variable (w) in
def Line (i b d : N) :=
  (R b d i = 0 ∧ ∀ x ≤ i, ∀ t ≤ i, i ≠ P x t) ∨
  ∃ x ≤ i, ∃ t ≤ i, i = P x t ∧ ∃ u ≤ b, u = R b d t ∧ P (varN w x) u = R b d i

variable (w) in
def Table (n b d : N) := ∀ i < n, Line w i b d

variable {c : Ctx} {f g h : Fn c}
theorem lineBd (i : Arg c f) (b : Arg c g) (d : Arg c h) :
    Bd c (fun W z => Line W (f W z) (g W z) (h W z)) := by
  unfold Line
  apply Bd.or
  · apply Bd.and
    · simp_rw [eq_comm (b := (0 : World.Num _))]
      exact Bd.read b.val d.val i.val .zero
    apply Bd.all i
    apply Bd.all i.up
    exact Bd.neg (.eq i.up.up.val (.pair Arg.last.up.val Arg.last.val))
  apply Bd.ex i
  apply Bd.ex i.up
  apply Bd.and (Bd.eq i.up.up.val (.pair Arg.last.up.val Arg.last.val))
  apply Bd.ex b.up.up
  exact Bd.and (.read b.up.up.up.val d.up.up.up.val Arg.last.up.val Arg.last.val)
    (.read b.up.up.up.val d.up.up.up.val i.up.up.up.val
      (.pair (.pair .zero Arg.last.up.up.val) Arg.last.val))

theorem tableBd (i : Arg c f) (b : Arg c g) (d : Arg c h) :
    Bd c (fun W z => Table W (f W z) (g W z) (h W z)) :=
  Bd.strict i (lineBd .last b.up d.up)

def inputs (U : Nat) : Ctx := ⟨U,1,fun W => W.Num,fun _ x _ => x⟩
theorem input (U : Nat) : Arg (inputs U) (fun _ i => i) := ⟨0,Nat.zero_lt_succ _,fun _ _ => rfl⟩

theorem inductionOne {Q : ∀ W : World, W.Num → Prop} (h : Sig (inputs 0) Q)
    (a : Q w 0) (b : ∀ i, Q w i → Q w (i+1)) (n : N) : Q w n := by
  obtain ⟨p,d,_,e⟩ := h
  apply inductionS w (fun _ => 0) 0 p d (Q w) _ a b n
  intro i
  apply e w i
  intro j hj
  change j < 1 at hj
  obtain rfl : j = 0 := by omega
  exact update_self ..

theorem next {n b d : N} (h : Table w n b d) : ∃ c e, Table w (n+1) c e := by
  have step : ∃ y, (y = 0 ∧ ∀ x ≤ n, ∀ t ≤ n, n ≠ P x t) ∨
      ∃ x t, n = P x t ∧ y = P (varN w x) (R b d t) := by
    by_cases h' : ∃ x t, n = P x t
    · obtain ⟨x,t,f⟩ := h'
      exact ⟨_,.inr ⟨x,t,f,rfl⟩⟩
    exact ⟨0,.inl ⟨rfl,fun x _ t _ a => h' ⟨x,t,a⟩⟩⟩
  obtain ⟨y,p⟩ := step
  obtain ⟨c,e,m,g⟩ := push w b d n y
  refine ⟨c,e,fun i hi => ?_⟩
  rcases RMGraphs.below w hi with lt | rfl
  · rcases h i lt with ⟨a,f⟩|⟨x,hx,t,ht,l,_,_,rfl,j⟩
    · exact .inl ⟨(m i lt).trans a,f⟩
    exact .inr ⟨x,hx,t,ht,l,_,(remEntry w c e t).le,rfl,by
      rw [m t (ht.trans_lt lt),m i lt,j]⟩
  rcases p with ⟨rfl,f⟩|⟨x,t,rfl,rfl⟩
  · exact .inl ⟨g,f⟩
  exact .inr ⟨x,(pBound ..).1,t,(pBound ..).2,rfl,_,(remEntry w c e t).le,rfl,by
    rw [m t (tailSmall ..),g]⟩

theorem total (n : N) : ∃ b d, Table w n b d := by
  have h : Sig (inputs 0) (fun W i => ∃ b d, Table W i b d) := by
    apply Sig.ex
    apply Sig.ex
    exact (tableBd (input 0).up.up Arg.last.up .last).sig
  exact inductionOne h ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩
    (fun _ ⟨_,_,p⟩ => next p) n

variable {m n b d u v : World.Num w}

theorem Table.zero (a : Table w (n+1) b d) : R b d 0 = 0 := by
  rcases a 0 (RMTables.ltNext.mpr (w.nn _)) with h|⟨x,_,t,_,e,_⟩
  · exact h.1
  exact (pairNonzero x t e.symm).elim

theorem Table.pair (a : Table w n b d) {x y : N} (h : P x y < n) :
    R b d (P x y) = P (varN w x) (R b d y) := by
  rcases a _ h with l|⟨x',_,t,_,e,_,_,rfl,j⟩
  · exact (l.2 x (pBound ..).1 y (pBound ..).2 rfl).elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact j.symm

theorem Table.unique (a : Table w n b d) (g : Table w n u v) :
    ∀ i < n, R b d i = R u v i := by
  let Q := fun k => ∀ i, i < k → n ≤ i ∨ ∃ z, z = R b d i ∧ z = R u v i
  have pos : Unary w Q := by
    let ρ : Env w := fun j => match j with
      | 0 => n | 1 => b | 2 => d | 3 => u | _ => v
    have p (j) (h : j < 5) := param ρ h
    refine ⟨ρ,5,?_⟩
    unfold Q
    apply Def.loop Term.last
    apply Def.or (Def.le (p 0 (by decide)).up .last)
    apply Def.ex
    exact Def.and (Def.read (p 1 (by decide)).up.up (p 2 (by decide)).up.up Term.last.up .last)
      (Def.read (p 3 (by decide)).up.up (p 4 (by decide)).up.up Term.last.up .last)
  have step (k : N) (h : Q k) : Q (k+1) := by
    intro i hi
    rcases RMGraphs.below w hi with t|rfl
    · exact h _ t
    by_cases lt : i < n
    case neg => exact .inl (le_of_not_gt lt)
    refine .inr ⟨_,rfl,?_⟩
    rcases a i lt with ⟨e,p⟩|⟨x,_,t,_,rfl,_⟩
    · rcases g i lt with ⟨f,_⟩|⟨x,hx,t,ht,f,_⟩
      · exact e.trans f.symm
      exact (p x hx t ht f).elim
    obtain ⟨z,f,j⟩ := (h t (tailSmall ..)).resolve_left ((tailSmall ..).trans lt).not_ge
    rw [a.pair lt,g.pair lt,← f,j]
  have h := Positive.induction pos (fun i hi => ((w.nn i).not_gt hi).elim) step n
  intro i hi
  obtain ⟨_,f,j⟩ := (h i hi).resolve_left hi.not_ge
  exact f.symm.trans j

theorem Table.correct (a : Table w (n+1) b d) {xs ts : N} (g : Vars w xs ts) (e : xs ≤ n) :
    R b d xs = ts := by
  let Q := fun z => ∃ x y, z = P x y ∧ (n < x ∨ y = R b d x)
  have pos : Unary w Q := by
    let ρ : Env w := fun j => match j with | 0 => n | 1 => b | _ => d
    have p (j) (h : j < 3) := param ρ h
    refine ⟨ρ,3,?_⟩
    unfold Q
    iterate 2 apply Def.ex
    exact Def.and (Def.eq Term.last.up.up (Term.last.up.pair .last))
      (Def.or (Def.lt (p 0 (by decide)).up.up Term.last.up)
        (Def.read (p 1 (by decide)).up.up (p 2 (by decide)).up.up Term.last.up .last))
  have claim : Q (P xs ts) := by
    refine onTrace pos g ?_
    rintro p q (rfl|⟨x,t,y,f,rfl⟩) ih
    · exact ⟨_,_,rfl,.inr a.zero.symm⟩
    refine ⟨_,_,rfl,or_iff_not_imp_left.mpr fun hn => ?_⟩
    have l := le_of_not_gt hn
    obtain ⟨_,_,eq,h⟩ := ih _ f
    obtain ⟨rfl,rfl⟩ := pInj w eq
    rw [a.pair (RMTables.ltNext.mpr l),h.resolve_left ((pBound ..).2.trans l).not_gt]
  obtain ⟨_,_,eq,h⟩ := claim
  obtain ⟨rfl,rfl⟩ := pInj w eq
  exact (h.resolve_left e.not_gt).symm

variable (w) in
def test (op : Bool) (U D : Nat) (n b d : N) :=
  ∃ x < n, ∃ y < n, n = P x y ∧
    if op then
      ∃ f < x, ∃ xs < x, x = P f xs ∧ memberN w D y ∧
        ∃ ts ≤ b, ts = R b d xs ∧ affirms w U (equalN w (appN w f ts) (varN w y))
    else
      ∃ ts ≤ b, ts = R b d y ∧ affirms w U (atomN w x ts)

theorem testBd (op : Bool) {U D : Nat} (hu : c.U ≠ U) (hd : c.U ≠ D)
    (i : Arg c f) (b : Arg c g) (d : Arg c h) :
    Bd c (fun W z => test W op U D (f W z) (g W z) (h W z)) := by
  unfold test
  apply Bd.someLt i
  apply Bd.someLt i.up
  apply Bd.and (Bd.eq i.up.up.val (.pair Arg.last.up.val Arg.last.val))
  cases op
  · apply Bd.ex b.up.up
    exact Bd.and (.read b.up.up.up.val d.up.up.up.val Arg.last.up.val Arg.last.val)
      (.mem (.pair .zero (.pair (.tag 2) (.pair Arg.last.up.up.val Arg.last.val))) hu)
  apply Bd.someLt Arg.last.up
  apply Bd.someLt Arg.last.up.up
  apply Bd.and (Bd.eq Arg.last.up.up.up.val (.pair Arg.last.up.val Arg.last.val))
  apply Bd.and (Bd.mem (c := c.push.push.push.push) Arg.last.up.up.val hd)
  apply Bd.ex b.up.up.up.up
  exact Bd.and (.read b.up.up.up.up.up.val d.up.up.up.up.up.val Arg.last.up.val Arg.last.val)
    (.mem (.pair .zero (.pair (.tag 3) (.pair
      (.pair .one (.pair Arg.last.up.up.val Arg.last.val))
      (.pair .zero Arg.last.up.up.up.val)))) hu)

theorem testTransfer {op U D} (a : Table w n b d) (g : Table w n u v)
    (t : test w op U D n b d) : test w op U D n u v := by
  obtain ⟨x,hx,y,hy,e,h⟩ := t
  refine ⟨x,hx,y,hy,e,?_⟩
  cases op
  · obtain ⟨_,_,rfl,p⟩ := h
    exact ⟨_,(remEntry ..).le,rfl,a.unique g _ hy ▸ p⟩
  obtain ⟨f,l,xs,r,i,j,_,_,rfl,p⟩ := h
  exact ⟨f,l,xs,r,i,j,_,(remEntry ..).le,rfl,a.unique g _ (r.trans hx) ▸ p⟩

variable (w) in
def query (op yes : Bool) (U D : Nat) (n : N) :=
  ∃ b d, Table w n b d ∧ if yes then test w op U D n b d else ¬ test w op U D n b d

theorem querySig (op yes : Bool) {U D J : Nat} (hu : J ≠ U) (hd : J ≠ D) :
    Sig (inputs J) (fun W z => query W op yes U D z) := by
  unfold query
  apply Sig.ex
  apply Sig.ex
  apply Bd.sig
  apply Bd.and (tableBd (input J).up.up Arg.last.up .last)
  have p := testBd op (U := U) (D := D) (c := (inputs J).push.push) hu hd
    (input J).up.up Arg.last.up .last
  cases yes
  · exact Bd.neg p
  exact p

theorem queryIff (op : Bool) (U D : Nat) (n : N) :
    query w op true U D n ↔ ¬query w op false U D n := by
  constructor
  · rintro ⟨_,_,a,t⟩ ⟨_,_,g,p⟩
    exact p (testTransfer a g t)
  intro bad
  obtain ⟨b,d,h⟩ := total n
  exact ⟨b,d,h,Classical.byContradiction fun p => bad ⟨b,d,h,p⟩⟩

theorem queryRel (U D : Nat) {xs ts : N} (g : Vars w xs ts) (f : N) :
    query w false true U D (P f xs) ↔ affirms w U (atomN w f ts) := by
  constructor
  · rintro ⟨b,d,h,x,_,y,_,e,_,_,rfl,p⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    unfold pairN at h
    rwa [h.correct g (RMTables.ltNext.mp (tailSmall ..))] at p
  intro a
  obtain ⟨b,d,h⟩ := total (P f xs)
  refine ⟨b,d,h,f,Parsing.firstSmall ..,xs,tailSmall ..,rfl,_,(remEntry ..).le,rfl,?_⟩
  unfold pairN at h
  rwa [h.correct g (RMTables.ltNext.mp (tailSmall ..))]

theorem queryFun (U D : Nat) {xs ts : N} (g : Vars w xs ts) (f y : N) :
    query w true true U D (P (P f xs) y) ↔
      memberN w D y ∧ affirms w U (equalN w (appN w f ts) (varN w y)) := by
  have lt := (tailSmall f xs).trans (Parsing.firstSmall (P f xs) y)
  constructor
  · rintro ⟨b,d,h,x,_,j,_,e,q,_,t,_,a,m,_,_,rfl,p⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    obtain ⟨rfl,rfl⟩ := pInj w a
    unfold pairN at h
    rw [h.correct g (RMTables.ltNext.mp lt)] at p
    exact ⟨m,p⟩
  rintro ⟨m,a⟩
  obtain ⟨b,d,h⟩ := total (P (P f xs) y)
  refine ⟨b,d,h,_,Parsing.firstSmall ..,_,tailSmall ..,rfl,_,Parsing.firstSmall ..,_,
    tailSmall ..,rfl,m,_,(remEntry ..).le,rfl,?_⟩
  unfold pairN at h
  rwa [h.correct g (RMTables.ltNext.mp lt)]

/-- Turn complementary uniform searches into a set with any verified
object-language specification. -/
theorem realizeSet {J : Nat} {A B : ∀ W : World, W.Num → Prop} {out : Formula}
    (a : Sig (inputs J) A) (b : Sig (inputs J) B)
    (comp : ∀ W x, A W x ↔ ¬ B W x)
    (use : ∀ W r, (∀ x, memberN W J x ↔ A W x) → S W r out) :
    Derives RCA0 (.exSet J out) := by
  obtain ⟨p,dp,fp,sp⟩ := a
  obtain ⟨q,dq,fq,sq⟩ := b
  have hp (W : World) (r : Env W) : S W r p ↔ A W (r 0) := by
    apply sp
    intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    rfl
  have hq (W : World) (r : Env W) : S W r q ↔ B W (r 0) := by
    apply sq
    intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    rfl
  have dec : Derives RCA0 (.all 0 (.iff p q.neg)) := by
    apply prove
    intro W s
    rw [sAll]
    intro i
    rw [sIff,sNeg,hp,hq]
    exact comp W _
  have ax : deltaInstance 0 J p q ∈ RCA0 := Or.inr ⟨0,J,p,q,dp,dq,fp,fq,rfl⟩
  refine mp (Parsing.liftSetExists J ?_) (mp (RMLogic.specializeClosure ⟨.premise _ ax⟩) dec)
  apply prove
  intro W s
  rw [sImp,sAll]
  intro h
  apply use
  intro x
  have e := (sIff ..).mp (h x)
  rwa [sMember,varE,hp,update_self] at e
end Decode

section Graphs
open RMModelData (every both entails equiv has)
def relations (U J : Nat) :=
  every fun f => every fun xs => every fun ts => entails (variableList xs ts)
    (equiv (has J (pair f xs)) (RMDecisions.named U (RMModelData.atomCode f ts)))

def functions (U D J : Nat) :=
  every fun f => every fun xs => every fun ts => entails (variableList xs ts)
    (every fun j => equiv (has J (pair (pair f xs) j)) (both (has D j) (output U f ts j)))

theorem relationSet {J : Nat} (hu : J ≠ U) :
    Derives RCA0 (.exSet J (relations U J 0)) := by
  apply Decode.realizeSet (Decode.querySig false true hu hu)
    (Decode.querySig false false hu hu) (fun _ _ => Decode.queryIff ..)
  intro W s h
  apply discharge (allV fun _ => allV fun xs => allV fun ts => impV (varsV (Value.var.up ts) .var)
    (iffV (memV (((Value.var.up xs).up ts).pair (Value.var.up ts)))
      (namedV (((Value.var.up xs).up ts).atom .var))))
  exact fun f _ _ g => (h _).trans (Decode.queryRel U U g f)

theorem functionSet {J D : Nat} (hu : J ≠ U) (hd : J ≠ D) :
    Derives RCA0 (.exSet J (functions U D J 0)) := by
  apply Decode.realizeSet (Decode.querySig true true hu hd)
    (Decode.querySig true false hu hd) (fun _ _ => Decode.queryIff ..)
  intro W s h
  apply discharge (allV fun _ => allV fun xs => allV fun ts => impV (varsV (Value.var.up ts) .var)
    (allV fun j => iffV
      (memV (((((Value.var.up xs).up ts).up j).pair ((Value.var.up ts).up j)).pair .var))
      (andV (memV .var) (outV (((Value.var.up xs).up ts).up j) (Value.var.up j) .var))))
  exact fun f _ _ g j => (h _).trans (Decode.queryFun U D g f j)

variable {K A B X Y : World.Num w} {L : Nat}

theorem leftInstance (h : CheckN w L (fun i => i < K) 1 A)
    (e : Y < K) : InstN w L K A (equalN w (varN w K) (varN w Y)) (equalN w A (varN w Y)) := by
  have ins : SubTree w L K A (nodeN w 1 0 (varN w K) A 0) :=
    Recorded.one syntaxPersistent (copyTerm h A).2 fun _ p =>
      ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨K,rfl,.inr ⟨rfl,.inr
        ⟨rfl,.inl ⟨rfl,Recorded.zero (stackPersistent _ _) (fun _ => .inl rfl),rfl,p⟩⟩⟩⟩⟩)⟩
  exact Recorded.two syntaxPersistent ins (copyTerm (nameTerm L e) A).1 fun _ p q =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,p,q⟩)⟩⟩

theorem termLarger (h : CheckN w L (fun i => i < K) 1 A) (e : K ≤ B) :
    CheckN w L (fun i => i < B) 1 A :=
  (Witness.equalInv ((show FormN w L K (equalN w A A) from termEqForm h h).weaken e)).1

theorem outputsRelated (rep : ReplaceN w L U) (t : CheckN w L unrestricted 1 A)
    (a : affirms w U (equalN w A (varN w X))) (j : N) :
    affirms w U (equalN w A (varN w j)) ↔ related w U X j := by
  obtain ⟨k,g⟩ := boundedTerm t
  let m := max k (max (X+1) (j+1))
  have i : X < m := (w.discrete ..).mp ((le_max_left ..).trans (le_max_right ..))
  have l : j < m := (w.discrete ..).mp ((le_max_right ..).trans (le_max_right ..))
  have f := termLarger g (show k ≤ m from le_max_left ..)
  have u := nameTerm L i
  have v := nameTerm L l
  exact rep m m _ _ _ _ _ ⟨termEqForm f u,termEqForm f v,termEqForm u v,
    leftInstance f l,leftInstance u l,a⟩

theorem sameClass (eqs : S w r (RMDecisions.equality L U n)) (i j k : N) :
    related w U i j → (related w U i k ↔ related w U j k) := by
  have law (x y z : N) : (related w U x y → related w U y x) ∧
      (related w U x y ∧ related w U y z → related w U x z) := by
    have t := (sAll ..).mp ((sAll ..).mp ((sAll ..).mp ((sAnd ..).mp eqs).1 x) y) z
    let s := update (update (update r n x) (n+1) y) (n+2) z
    have a : Value w s (n+3) (v n) x := (Value.var.up y).up z
    have b : Value w s (n+3) (v (n+1)) y := Value.var.up z
    exact (andV (impV (relatedV (U := U) a b) (relatedV (U := U) b a))
      (impV (andV (relatedV (U := U) a b) (relatedV (U := U) b .var))
        (relatedV (U := U) a .var))).mp ((sAnd ..).mp t).2
  exact fun h => ⟨fun g => (law j i k).2 ⟨(law i j k).1 h,g⟩,
    fun g => (law i j k).2 ⟨h,g⟩⟩

theorem reducedGraph {D : Nat} (dom : DomainN w U D)
    (e : S w r (RMDecisions.equality L U n))
    (t : CheckN w L unrestricted 1 A) (a : affirms w U (equalN w A (varN w X))) (j : N) :
    memberN w D j ∧ affirms w U (equalN w A (varN w j)) ↔ first (related w U X) j := by
  rw [outputsRelated (replacementN e) t a,dom.1]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨g,fun k l p => h.2 k l ((sameClass e X j k g).mp p)⟩
  intro h
  exact ⟨⟨nameRefl e j,fun k l p => h.2 k l ((sameClass e X j k h.1).mpr p)⟩,h.1⟩

theorem interpretGraphs (L T I G U D F J : Nat) : Derives RCA0
    (.imp (RMModelData.theoryP L T 0) (.imp (RMPrincipal.commitments L T I G 0)
      (.imp (RMDecisions.table L T G U 0) (.imp (quotientDomain U D 0)
        (.imp (functions U D F 0) (.imp (relations U J 0) (interpretation L U D F J 0))))))) := by
  apply prove
  intro W s
  rw [sImp,sImp,sImp,sImp,sImp,sImp]
  intro th c tab q funs rels
  have t := ((theoryV (r := s) (n := 0) (L := L) (T := T)).mp th).2
  have dom := (domainV (r := s) (n := 0) (U := U) (D := D)).mp q
  have e := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp tab).2).2).1
  have fv : View W s 0 (functions U D F) (∀ f xs ts, Vars W xs ts → ∀ j,
      memberN W F (pairN W (pairN W f xs) j) ↔ memberN W D j ∧
      affirms W U (equalN W (appN W f ts) (varN W j))) :=
    allV fun _ => allV fun xs => allV fun ts => impV (varsV (Value.var.up ts) .var)
      (allV fun j => iffV
        (memV (((((Value.var.up xs).up ts).up j).pair ((Value.var.up ts).up j)).pair .var))
        (andV (memV .var) (outV (((Value.var.up xs).up ts).up j) (Value.var.up j) .var)))
  have rv : View W s 0 (relations U J) (∀ f xs ts, Vars W xs ts →
      (memberN W J (pairN W f xs) ↔ affirms W U (atomN W f ts))) :=
    allV fun _ => allV fun xs => allV fun ts => impV (varsV (Value.var.up ts) .var)
      (iffV (memV (((Value.var.up xs).up ts).pair (Value.var.up ts)))
        (namedV (((Value.var.up xs).up ts).atom .var)))
  apply discharge (allV fun _ => allV fun k => allV fun xs =>
    impV (tupleV (Value.var.up xs) .var)
    (andV (exV fun ts => varsV (Value.var.up ts) .var)
      (allV fun ts => impV (varsV (Value.var.up ts) .var)
        (andV (impV (letterV .zero (((Value.var.up k).up xs).up ts) ((Value.var.up xs).up ts))
          (exV fun i => andV (outV ((((Value.var.up k).up xs).up ts).up i) (Value.var.up i) .var)
            (andV (allV fun j => impV (ltV .var (Value.var.up j))
              (negV (outV (((((Value.var.up k).up xs).up ts).up i).up j)
                ((Value.var.up i).up j) .var)))
              (allV fun j => iffV (memV (((((((Value.var.up k).up xs).up ts).up i).up j).pair
                (((Value.var.up ts).up i).up j)).pair .var)) (leastV (Value.var.up j) .var)))))
          (impV (letterV .one (((Value.var.up k).up xs).up ts) ((Value.var.up xs).up ts))
            (iffV (memV ((((Value.var.up k).up xs).up ts).pair (Value.var.up ts)))
              (namedV ((((Value.var.up k).up xs).up ts).atom .var))))))))
  intro f k xs tup
  obtain ⟨ts,h,_⟩ := tupleVariables L tup
  refine ⟨⟨ts,h⟩,fun u g => ⟨fun l => ?_,fun _ => rv.mp rels _ _ _ g⟩⟩
  have checked := appChecked l tup g
  obtain ⟨i,a,_⟩ := leastOutput t c tab checked
  exact ⟨i,a.1,a.2,fun j => (fv.mp funs _ _ _ g j).trans (reducedGraph dom e checked a.1 j)⟩
end Graphs

namespace Assign
open Parsing.Uniform
local notation "R" => RMGraphs.entry w
variable (w) in
def Walk (xs k b d u v : N) :=
  xs = R u v 0 ∧ ∀ i < k, P (R b d i) (R u v (i+1)) = R u v i
variable (w) in
def Stop (k u v : N) := ∀ x ≤ u, ∀ y ≤ u, P x y ≠ R u v k
variable (w) in
def Finished (xs k b d u v : N) := Walk w xs k b d u v ∧ Stop w k u v

variable {c : Ctx} {f g h j l m : Fn c}
theorem walkBd (x : Arg c f) (k : Arg c g) (b : Arg c h) (d : Arg c j)
    (u : Arg c l) (v : Arg c m) :
    Bd c (fun W i => Walk W (f W i) (g W i) (h W i) (j W i) (l W i) (m W i)) := by
  unfold Walk
  apply Bd.and (Bd.read u.val v.val .zero x.val)
  apply Bd.strict k
  have t : Bd c.push (fun W i => ∃ z ≤ h W i.1, ∃ y ≤ l W i.1,
      z = entry W (h W i.1) (j W i.1) i.2 ∧ y = entry W (l W i.1) (m W i.1) (i.2+1) ∧
      pairN W z y = entry W (l W i.1) (m W i.1) i.2) := by
    apply Bd.ex b.up
    apply Bd.ex u.up.up
    exact Bd.and (.read b.up.up.up.val d.up.up.up.val Arg.last.up.up.val Arg.last.up.val)
      (.and (.read u.up.up.up.val v.up.up.up.val Arg.last.up.up.val.succ Arg.last.val)
        (.read u.up.up.up.val v.up.up.up.val Arg.last.up.up.val (.pair Arg.last.up.val Arg.last.val)))
  simpa [and_assoc,(remEntry ..).le] using t

theorem stopBd (k : Arg c f) (u : Arg c g) (v : Arg c h) :
    Bd c (fun W i => Stop W (f W i) (g W i) (h W i)) := by
  unfold Stop
  apply Bd.all u
  apply Bd.all u.up
  exact Bd.neg (.read u.up.up.val v.up.up.val k.up.up.val (.pair Arg.last.up.val Arg.last.val))

variable (w) in
def Progress (xs n : N) :=
  ∃ k b d u v, Walk w xs k b d u v ∧
    (Stop w k u v ∨ (k = n ∧ ∃ y ≤ u, y = R u v k ∧ y+k ≤ xs))

theorem progressPos (xs : N) : Unary w (Progress w xs) := by
  have a : Sig (start 0 1).push (fun W i => Progress W (i.1 0) i.2) := by
    have x := (slotArg (U := 0) (by decide : 0 < 1)).up.up.up.up.up.up
    unfold Progress
    iterate 5 apply Sig.ex
    apply Bd.sig
    apply Bd.and (walkBd x Arg.last.up.up.up.up Arg.last.up.up.up Arg.last.up.up Arg.last.up .last)
    apply Bd.or (stopBd Arg.last.up.up.up.up Arg.last.up .last)
    apply Bd.and (Bd.eq Arg.last.up.up.up.up.val Arg.last.up.up.up.up.up.val)
    apply Bd.ex Arg.last.up
    exact Bd.and (.read Arg.last.up.up.val Arg.last.up.val Arg.last.up.up.up.up.up.val Arg.last.val)
      (.le (Arg.last.val.add Arg.last.up.up.up.up.up.val) x.up.val)
  obtain ⟨p,h,_,s⟩ := a
  exact ⟨fun _ => xs,1,p,RMGraphs.sigma p h,fun i => s w (fun _ => xs,i.2)⟩

variable {xs k b d u v : World.Num w}

theorem Walk.append (e : Walk w xs k b d u v) {x t : N} (a : P x t = R u v k) :
    ∃ B D C E, Walk w xs (k+1) B D C E ∧ R C E (k+1) = t := by
  obtain ⟨B,D,h,j⟩ := push w b d k x
  obtain ⟨C,E,g,l⟩ := push w u v (k+1) t
  refine ⟨B,D,C,E,⟨?_,?_⟩,l⟩
  · rw [g _ (RMTables.ltNext.mpr (w.nn k)),e.1]
  intro i hi
  rw [g i hi]
  rcases RMGraphs.below w hi with lt|rfl
  · rw [h i lt,g _ (RMTables.ltNext.mpr ((w.discrete ..).mpr lt)),e.2 i lt]
  rwa [j,l]

theorem stopOfZero (a : R u v k = 0) : Stop w k u v :=
  fun x _ y _ g => pairNonzero x y (g.trans a)

theorem finish (xs : N) : ∃ k b d u v, Finished w xs k b d u v := by
  have base : Progress w xs 0 := by
    obtain ⟨a,c,_,h⟩ := push w 0 0 0 xs
    exact ⟨0,0,0,a,c,⟨h.symm,fun i hi => ((w.nn i).not_gt hi).elim⟩,
      .inr ⟨rfl,_,(remEntry ..).le,rfl,by rw [h,add_zero]⟩⟩
  have step (n : N) (g : Progress w xs n) : Progress w xs (n+1) := by
    obtain ⟨k,b,d,u,v,e,z|⟨rfl,y,_,rfl,h⟩⟩ := g
    · exact ⟨_,_,_,_,_,e,.inl z⟩
    by_cases f : Stop w k u v
    · exact ⟨_,_,_,_,_,e,.inl f⟩
    unfold Stop at f
    push Not at f
    obtain ⟨x,_,t,_,a⟩ := f
    obtain ⟨B,D,C,E,p,l⟩ := e.append a
    have m : t+1 ≤ R u v k := (w.discrete ..).mpr (a ▸ tailSmall x t)
    refine ⟨_,_,_,_,_,p,.inr ⟨rfl,_,(remEntry ..).le,rfl,?_⟩⟩
    rw [l,← add_assoc,add_right_comm]
    exact (add_le_add m le_rfl).trans h
  obtain ⟨k,b,d,u,v,e,z|⟨rfl,y,_,rfl,h⟩⟩ := Positive.induction (progressPos xs) base step xs
  · exact ⟨_,_,_,_,_,e,z⟩
  have t := le_antisymm (le_of_add_le_add_right (h.trans_eq (zero_add _).symm)) (w.nn _)
  exact ⟨_,_,_,_,_,e,stopOfZero t⟩

variable (w) in
def trial (xs q : N) :=
  ∃ k ≤ q, ∃ b ≤ q, ∃ d ≤ q, ∃ u ≤ q, ∃ v ≤ q,
    q = P k (P b (P d (P u v))) ∧ Finished w xs k b d u v

theorem trialBd (x : Arg c f) (q : Arg c g) :
    Bd c (fun W i => trial W (f W i) (g W i)) := by
  unfold trial Finished
  apply Bd.ex q
  apply Bd.ex q.up
  apply Bd.ex q.up.up
  apply Bd.ex q.up.up.up
  apply Bd.ex q.up.up.up.up
  exact Bd.and (.eq q.up.up.up.up.up.val (.pair Arg.last.up.up.up.up.val
    (.pair Arg.last.up.up.up.val (.pair Arg.last.up.up.val (.pair Arg.last.up.val Arg.last.val)))))
    (.and (walkBd x.up.up.up.up.up Arg.last.up.up.up.up Arg.last.up.up.up Arg.last.up.up
      Arg.last.up .last) (stopBd Arg.last.up.up.up.up Arg.last.up .last))

theorem best (xs : N) : ∃ q, first (trial w xs) q := by
  obtain ⟨k,b,d,u,v,e⟩ := finish xs
  let q := P k (P b (P d (P u v)))
  have t : trial w xs q :=
    ⟨k,(pBound ..).1,b,(pBound ..).1.trans (pBound ..).2,
      d,((pBound ..).1.trans (pBound ..).2).trans (pBound ..).2,
      u,(((pBound ..).1.trans (pBound ..).2).trans (pBound ..).2).trans (pBound ..).2,
      v,(((pBound ..).2.trans (pBound ..).2).trans (pBound ..).2).trans (pBound ..).2,rfl,e⟩
  by_contra bad
  have pos : Unary w (fun n => ∀ i < n, ¬ trial w xs i) :=
    unary (n := 1) (U := 0) (p := fun W i => ∀ j < i.2, ¬ trial W (i.1 0) j) (Bd.strict Arg.last (Bd.neg (trialBd
      (slotArg (U := 0) (by decide : 0 < 1)).up.up .last))) (fun _ => xs)
  have step (n : N) (ih : ∀ i < n, ¬ trial w xs i) : ∀ i < n+1, ¬ trial w xs i := by
    intro i hi
    rcases RMGraphs.below w hi with g|rfl
    · exact ih i g
    exact fun a => bad ⟨_,a,ih⟩
  exact Positive.induction pos (fun i hi => ((w.nn i).not_gt hi).elim)
    step (q+1) q (RMTables.ltNext.mpr le_rfl) t

variable (w) in
def value (U : Nat) (a q : N) :=
  ∃ k ≤ q, ∃ b ≤ q, ∃ d ≤ q, ∃ z ≤ q,
    q = P k (P b (P d z)) ∧ decides w U k a b d

theorem valueBd (hu : c.U ≠ U) (x : Arg c f) (q : Arg c g) :
    Bd c (fun W i => value W U (f W i) (g W i)) := by
  unfold value
  apply Bd.ex q
  apply Bd.ex q.up
  apply Bd.ex q.up.up
  apply Bd.ex q.up.up.up
  exact Bd.and (.eq q.up.up.up.up.val (.pair Arg.last.up.up.up.val
    (.pair Arg.last.up.up.val (.pair Arg.last.up.val Arg.last.val))))
    (.mem (.pair .one (.pair Arg.last.up.up.up.val (.pair x.up.up.up.up.val
      (.pair Arg.last.up.up.val Arg.last.up.val)))) hu)

variable (w) in
def test (U : Nat) (yes : Bool) (x : N) :=
  ∃ q, (if yes then False else ∀ a ≤ x, ∀ xs ≤ x, x ≠ P a xs) ∨
    ∃ a ≤ x, ∃ xs ≤ x, x = P a xs ∧ first (trial w xs) q ∧
      (if yes then value w U a q else ¬ value w U a q)

theorem testSig {J : Nat} (hu : J ≠ U) (yes : Bool) :
    Sig (Decode.inputs J) (fun W i => test W U yes i) := by
  have x := (Decode.input J).up
  unfold test
  apply Sig.ex
  apply Bd.sig
  apply Bd.or
  · cases yes
    · apply Bd.all x
      apply Bd.all x.up
      exact Bd.neg (.eq x.up.up.val (.pair Arg.last.up.val Arg.last.val))
    have e : (fun (W : World) (i : (Decode.inputs J).push.I W) => False) =
        (fun W i => ¬ i.1 = i.1) := by funext W i; simp
    change Bd _ (fun W i => False)
    rw [e]
    exact Bd.neg (Bd.eq x.val x.val)
  apply Bd.ex x
  apply Bd.ex x.up
  apply Bd.and (Bd.eq x.up.up.val (.pair Arg.last.up.val Arg.last.val))
  apply Bd.and (Bd.and (trialBd Arg.last Arg.last.up.up)
    (Bd.strict Arg.last.up.up (Bd.neg (trialBd Arg.last.up .last))))
  have p := valueBd (c := (Decode.inputs J).push.push.push) (U := U) hu Arg.last.up Arg.last.up.up
  cases yes
  · exact Bd.neg p
  exact p

theorem atPair {q a : N} (h : first (trial w xs) q) (yes : Bool) :
    test w U yes (P a xs) ↔ if yes then value w U a q else ¬value w U a q := by
  constructor
  · rintro ⟨p,f|⟨_,_,_,_,e,g,t⟩⟩
    · cases yes
      · exact (f a (pBound ..).1 xs (pBound ..).2 rfl).elim
      exact f.elim
    obtain ⟨rfl,rfl⟩ := pInj w e
    obtain rfl := first_unique h g
    exact t
  exact fun g => ⟨q,.inr ⟨a,(pBound ..).1,xs,(pBound ..).2,rfl,h,g⟩⟩

theorem complement (U : Nat) (x : N) : test w U true x ↔ ¬test w U false x := by
  by_cases h : ∃ a xs, x = P a xs
  · obtain ⟨a,xs,rfl⟩ := h
    obtain ⟨q,g⟩ := best xs
    simp [atPair g]
  have no : test w U false x := ⟨0,.inl fun a _ xs _ e => h ⟨a,xs,e⟩⟩
  refine ⟨?_,fun f => (f no).elim⟩
  rintro ⟨_,e|⟨a,_,xs,_,e,_⟩⟩
  · exact e.elim
  exact (h ⟨a,xs,e⟩).elim

variable (w) in
def accessStep (x : N) : Rule w := fun p q =>
  (∃ r, q = P 0 (P x r)) ∨ ∃ n y r, p (P n r) ∧ q = P (n+1) (P y r)
def Access (w : World) (xs i x : w.Num) := Recorded w (accessStep w x) (pairN w i xs)

theorem accessPersistent {z : N} : Persistent w (accessStep w z) := by
  rintro p q h t (a|⟨n,y,l,e,f⟩)
  · exact .inl a
  exact .inr ⟨n,y,l,h _ e,f⟩

theorem accessV {t z} {b : Tm} (i : Value w r n a x) (j : Value w r n b y)
    (l : Value w r n t z) :
    View w r n (RMModelData.entry a b t) (Access w x y z) := by
  unfold RMModelData.entry Access
  apply traceV _ (j.pair i)
  intro s m e p Q h u g f
  refine orV (exV fun b => eqV (f.up b) (.pair .zero (((l.lift e).up b).pair .var))) ?_
  apply exV
  intro a
  apply exV
  intro b
  apply exV
  intro c
  exact andV (h (((Extends.up a).trans (.up b)).trans (.up c)) (((Value.var.up b).up c).pair .var))
    (eqV (((f.up a).up b).up c) (((Value.var.up b).up c).succ.pair ((Value.var.up c).pair .var)))

theorem accessDef {ι : Type} {Γ : Context w ι} {f g h : ι → World.Num w}
    (xs : Term Γ f) (i : Term Γ g) (x : Term Γ h) :
    Def Γ (fun z => Access w (f z) (g z) (h z)) := by
  unfold Access
  apply Def.recorded (i.pair xs)
  unfold accessStep
  apply Def.or
  · apply Def.ex
    exact Def.eq Term.last.up (.pair .zero (.pair x.up.up.up.up.up.up .last))
  iterate 3 apply Def.ex
  exact Def.and (Def.before Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up
    Term.last.up.up.up.up (Term.last.up.up.pair .last))
    (Def.eq Term.last.up.up.up (Term.last.up.up.succ.pair (Term.last.up.pair .last)))

theorem entries {D : Nat} (t : TupleN w D k xs) :
    ∀ i < k, ∃ x, Access w xs i x ∧ memberN w D x := by
  let Q := fun z => ∃ k xs, z = P k xs ∧ ∀ i < k, ∃ x, Access w xs i x ∧ memberN w D x
  have pos : Unary w Q := by
    refine ⟨fun _ => 0,0,?_⟩
    unfold Q
    iterate 2 apply Def.ex
    apply Def.and (Def.eq Term.last.up.up (Term.last.up.pair .last))
    apply Def.loop Term.last.up
    apply Def.ex
    exact Def.and (accessDef Term.last.up.up Term.last.up .last) (Def.mem .last)
  have g : Q (P k xs) := by
    refine onTrace pos t ?_
    rintro p q (rfl|⟨m,z,r,f,l,rfl⟩) ih
    · exact ⟨_,_,rfl,fun i hi => ((w.nn i).not_gt hi).elim⟩
    obtain ⟨_,_,e,h⟩ := ih _ l
    obtain ⟨rfl,rfl⟩ := pInj w e
    refine ⟨_,_,rfl,fun i hi => ?_⟩
    rcases D03.splitN w i with rfl|⟨j,rfl⟩
    · exact ⟨z,Recorded.zero accessPersistent (fun _ => .inl ⟨r,rfl⟩),f⟩
    obtain ⟨y,u,v⟩ := h j ((add_lt_add_iff_right _).mp hi)
    exact ⟨y,Recorded.one accessPersistent u (fun _ d => .inr ⟨j,z,r,d,rfl⟩),v⟩
  obtain ⟨_,_,e,h⟩ := g
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact h

theorem Finished.length {D : Nat} {m : N} (h : Finished w xs k b d u v)
    (t : TupleN w D m xs) : m = k := by
  let Q := fun z => ∃ n ys, z = P n ys ∧ ∀ i < k+1,
    ∃ y, y = R u v i ∧ (ys ≠ y ∨ i+n=k)
  have pos : Unary w Q := by
    let ρ : Env w := fun j => match j with | 0 => k | 1 => u | _ => v
    have p (j) (h : j < 3) := param ρ h
    refine ⟨ρ,3,?_⟩
    unfold Q
    iterate 2 apply Def.ex
    apply Def.and (Def.eq Term.last.up.up (Term.last.up.pair .last))
    apply Def.loop (p 0 (by decide)).up.up.succ
    apply Def.ex
    exact Def.and (Def.read (p 1 (by decide)).up.up.up.up (p 2 (by decide)).up.up.up.up Term.last.up .last)
      (Def.or (Def.ne Term.last.up.up .last)
        (Def.eq (Term.last.up.add Term.last.up.up.up) (p 0 (by decide)).up.up.up.up))
  have g : Q (P m xs) := by
    refine onTrace pos t ?_
    rintro p q (rfl|⟨n,x,r,_,l,rfl⟩) ih
    · refine ⟨_,_,rfl,fun i hi => ⟨_,rfl,or_iff_not_imp_left.mpr fun a => ?_⟩⟩
      rcases RMGraphs.below w hi with lt|rfl
      · exact (pairNonzero _ _ ((h.1.2 i lt).trans (not_not.mp a).symm)).elim
      exact add_zero _
    refine ⟨_,_,rfl,fun i hi => ⟨_,rfl,or_iff_not_imp_left.mpr fun a => ?_⟩⟩
    have e := not_not.mp a
    rcases RMGraphs.below w hi with lt|rfl
    · have f := (pInj w (e.trans (h.1.2 i lt).symm)).2
      obtain ⟨_,_,g,p⟩ := ih _ l
      obtain ⟨rfl,rfl⟩ := pInj w g
      obtain ⟨_,rfl,o⟩ := p (i+1) (add_lt_add_left lt _)
      rw [← add_assoc,add_right_comm]
      exact o.resolve_left (not_not.mpr f)
    have le := e.le.trans (remEntry ..).le
    exact (h.2 x ((pBound ..).1.trans le) r ((pBound ..).2.trans le) e).elim
  obtain ⟨_,_,e,p⟩ := g
  obtain ⟨rfl,rfl⟩ := pInj w e
  obtain ⟨_,rfl,j⟩ := p 0 (RMTables.ltNext.mpr (w.nn k))
  simpa using j.resolve_left (not_not.mpr h.1.1)

theorem Walk.access {j z : N} (h : Walk w xs k b d u v)
    (a : Access w xs j z) (lt : j < k) : z = R b d j := by
  let Q := fun q => ∃ n ys, q = P n ys ∧ ∀ i < k,
    ∃ y, y = R u v i ∧ (ys ≠ y ∨ k ≤ i+n ∨ z = R b d (i+n))
  have pos : Unary w Q := by
    let ρ : Env w := fun l => match l with
      | 0 => k | 1 => u | 2 => v | 3 => b | 4 => d | _ => z
    have p (j) (h : j < 6) := (param ρ h).up.up.up.up
    refine ⟨ρ,6,?_⟩
    unfold Q
    iterate 2 apply Def.ex
    apply Def.and (Def.eq Term.last.up.up (Term.last.up.pair .last))
    apply Def.loop (param ρ (by decide : 0 < 6)).up.up
    apply Def.ex
    exact Def.and (Def.read (p 1 (by decide)) (p 2 (by decide)) Term.last.up .last)
      (Def.or (Def.ne Term.last.up.up .last) (Def.or
        (Def.le (p 0 (by decide)) (Term.last.up.add Term.last.up.up.up))
        (Def.read (p 3 (by decide)) (p 4 (by decide)) (Term.last.up.add Term.last.up.up.up)
          (p 5 (by decide)))))
  have g : Q (P j xs) := by
    refine onTrace pos a ?_
    rintro p q (⟨r,rfl⟩|⟨n,x,r,l,rfl⟩) ih
    · refine ⟨_,_,rfl,fun i hi => ⟨_,rfl,or_iff_not_imp_left.mpr fun e => ?_⟩⟩
      right
      rw [add_zero]
      exact (pInj w ((not_not.mp e).trans (h.2 i hi).symm)).1
    refine ⟨_,_,rfl,fun i hi => ⟨_,rfl,or_iff_not_imp_left.mpr fun a => ?_⟩⟩
    have f := (pInj w ((not_not.mp a).trans (h.2 i hi).symm)).2
    rw [← add_assoc,add_right_comm]
    by_cases e : k ≤ i+1+n
    · exact .inl e
    have m := lt_of_not_ge e
    obtain ⟨_,_,g,p⟩ := ih _ l
    obtain ⟨rfl,rfl⟩ := pInj w g
    obtain ⟨_,rfl,o⟩ := p (i+1) ((le_add_of_nonneg_right (w.nn n)).trans_lt m)
    exact o.resolve_left (not_not.mpr f)
  obtain ⟨_,_,e,p⟩ := g
  obtain ⟨rfl,rfl⟩ := pInj w e
  obtain ⟨_,rfl,t⟩ := p 0 ((w.nn j).trans_lt lt)
  rw [zero_add] at t
  exact (t.resolve_left (not_not.mpr h.1)).resolve_left lt.not_ge

def Represents (w : World) (k xs b d : w.Num) :=
  ∀ i < k, ∃ x, Access w xs i x ∧ x = entry w b d i

theorem representsV {a b c d : Tm} {i j x y : N} (k : Value w r n a i)
    (l : Value w r n b j) (g : Value w r n c x) (h : Value w r n d y) :
    View w r n (represents a b c d) (Represents w i j x y) :=
  allV fun z => impV (ltV .var (k.up z)) (exV fun t =>
    andV (accessV ((l.up z).up t) (Value.var.up t) .var)
      (readV ((g.up z).up t) ((h.up z).up t) (Value.var.up t) .var))

theorem Walk.represents {D : Nat} (h : Walk w xs k b d u v) (t : TupleN w D k xs) :
    Represents w k xs b d := by
  intro i hi
  obtain ⟨x,g,_⟩ := entries t i hi
  exact ⟨x,g,h.access g hi⟩

theorem passCongr {L : Nat} {a c l : N} {e : Bool}
    (eq : ∀ i < k, R b d i = R u v i) (p : PassN (w := w) L e k l b d a c) :
    PassN (w := w) L e k l u v a c := by
  obtain ⟨r,s,h,g,f⟩ := p
  refine ⟨r,s,h,g,fun i hi => ?_⟩
  obtain ⟨x,y,z,m,j,l,t⟩ := f i hi
  exact ⟨x,y,z,m,j,l.trans (eq i hi),t⟩

theorem decisionsCongr {L T I G : Nat} {a : N}
    (c : S w r (RMPrincipal.commitments L T I G n))
    (tab : S w r (RMDecisions.table L T G U n))
    (f : FormN w L k a) (eq : ∀ i < k, R b d i = R u v i) :
    decides w U k a b d ↔ decides w U k a u v := by
  obtain ⟨p,m,_⟩ := stageForm c (b+1)
  have h := ((stageAgreement tab) (b+1) p m).2
  have bound (i : N) (_ : i < k) : R b d i < b+1 := RMTables.ltNext.mpr (remEntry ..).le
  obtain ⟨⟨z,g⟩,t⟩ := h k a b d ⟨f,bound⟩
  have yes := (t z g).2
  obtain ⟨x,q,o⟩ := g
  have y := h k a u v ⟨f,fun i hi => (eq i hi) ▸ bound i hi⟩
  exact yes.trans (y.2 z ⟨x,passCongr eq q,passCongr eq o⟩).2.symm

open RMModelData (every someNum both entails equiv holds below)
def recordSet (U D J : Nat) :=
  every fun k => every fun xs => entails (RMModelData.tupleP D k xs)
    (someNum fun b => someNum fun d => both (represents k xs b d)
      (both (every fun i => every fun z => entails (both (below i k) (RMModelData.entry xs i z))
        (RMModelData.reads b d i z))
        (every fun a => equiv (holds J a xs) (RMDecisions.decision U k a b d))))

variable (w) in
def Stored (U D J : Nat) :=
  ∀ k xs, TupleN w D k xs → ∃ b d, Represents w k xs b d ∧
    (∀ i z, i < k ∧ Access w xs i z → z = R b d i) ∧
    ∀ a, memberN w J (P a xs) ↔ decides w U k a b d

theorem storedV {D J : Nat} : View w r n (recordSet U D J) (Stored w U D J) := by
  unfold recordSet Stored
  apply allV
  intro k
  apply allV
  intro xs
  apply impV (tupleV (Value.var.up xs) .var)
  apply exV
  intro b
  apply exV
  intro d
  apply andV (representsV (((Value.var.up xs).up b).up d) ((Value.var.up b).up d)
    (Value.var.up d) .var)
  exact andV (allV fun i => allV fun z => impV
    (andV (ltV (Value.var.up z) (((((Value.var.up xs).up b).up d).up i).up z))
      (accessV ((((Value.var.up b).up d).up i).up z) (Value.var.up z) .var))
    (readV (((Value.var.up d).up i).up z) ((Value.var.up i).up z) (Value.var.up z) .var))
    (allV fun a => iffV (memV (Value.var.pair (((Value.var.up b).up d).up a)))
      (decisionV ((((Value.var.up xs).up b).up d).up a) .var
        ((Value.var.up d).up a) (Value.var.up a)))

theorem makeStored {D J : Nat} (g : ∀ x, memberN w J x ↔ test w U true x) :
    Stored w U D J := by
  intro k xs t
  obtain ⟨q,h⟩ := best xs
  obtain ⟨l,hl,b,hb,d,hd,u,_,v,_,e,p⟩ := h.1
  obtain rfl := p.length t
  refine ⟨b,d,p.1.represents t,fun _ _ a => p.1.access a.2 a.1,fun a => ?_⟩
  rw [g,atPair h]
  change value w U a q ↔ _
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,f,j⟩
    obtain ⟨rfl,j'⟩ := pInj w (e.symm.trans f)
    obtain ⟨rfl,m⟩ := pInj w j'
    obtain ⟨rfl,_⟩ := pInj w m
    exact j
  exact fun j => ⟨_,hl,_,hb,_,hd,_,((pBound ..).2.trans ((pBound ..).2.trans
    (pBound ..).2)).trans_eq e.symm,e,j⟩

theorem satisfactionSet {J : Nat} (hu : J ≠ U) (D : Nat) :
    Derives RCA0 (.exSet J (recordSet U D J 0)) := by
  apply Decode.realizeSet (testSig hu true) (testSig hu false) (fun _ _ => complement ..)
  intro W s h
  exact (storedV (r := s) (n := 0) (U := U) (D := D) (J := J)).mpr (makeStored h)

variable (w) in
def Restricted (L U D J : Nat) :=
  ∀ k xs, TupleN w D k xs → (∃ b d, Represents w k xs b d) ∧
    ∀ b d, Represents w k xs b d → ∀ a, FormN w L k a →
      (memberN w J (P a xs) ↔ decides w U k a b d)

theorem restrictedV {L D J : Nat} : View w r n (restriction L U D J) (Restricted w L U D J) := by
  unfold restriction Restricted
  apply allV
  intro k
  apply allV
  intro xs
  apply impV (tupleV (Value.var.up xs) .var)
  exact andV (exV fun b => exV fun d => representsV (((Value.var.up xs).up b).up d)
    ((Value.var.up b).up d) (Value.var.up d) .var)
    (allV fun b => allV fun d => impV (representsV (((Value.var.up xs).up b).up d)
      ((Value.var.up b).up d) (Value.var.up d) .var)
      (allV fun a => impV (formV ((((Value.var.up xs).up b).up d).up a) .var)
        (iffV (memV (Value.var.pair (((Value.var.up b).up d).up a)))
          (decisionV ((((Value.var.up xs).up b).up d).up a) .var
            ((Value.var.up d).up a) (Value.var.up a)))))

theorem restrictionOfStored (L T I G U D J : Nat) :
    Derives RCA0 (.imp (RMPrincipal.commitments L T I G 0)
      (.imp (RMDecisions.table L T G U 0)
        (.imp (recordSet U D J 0) (restriction L U D J 0)))) := by
  apply prove
  intro W s
  rw [sImp,sImp,sImp]
  intro c tab e
  have h := (storedV (r := s) (n := 0) (U := U) (D := D) (J := J)).mp e
  apply (restrictedV (r := s) (n := 0) (L := L) (U := U) (D := D) (J := J)).mpr
  intro k xs t
  obtain ⟨b,d,p,g,v⟩ := h k xs t
  refine ⟨⟨b,d,p⟩,fun u v' t' a f => (v a).trans (decisionsCongr c tab f ?_)⟩
  intro i hi
  obtain ⟨z,access,rfl⟩ := t' i hi
  exact (g _ _ ⟨hi,access⟩).symm
end Assign


namespace Evaluation
open Assign Parsing
local notation "R" => RMGraphs.entry w
local notation "Tg" => tag w

variable (w) in
def rule (F : Nat) (xs : N) : Rule w := fun p q =>
  (∃ i z, q = P 0 (P (varN w i) z) ∧ Access w xs i z) ∨
  (∃ f ts vs z, q = P 0 (P (appN w f ts) z) ∧ p (P 1 (P ts vs)) ∧
    memberN w F (P (P f vs) z)) ∨
  q = P 1 (P 0 0) ∨
  ∃ a t y u, q = P 1 (P (P a t) (P y u)) ∧ p (P 0 (P a y)) ∧ p (P 1 (P t u))

variable (w) in
def Eval (F : Nat) (xs m t z : N) := Recorded w (rule w F xs) (P m (P t z))

variable {L F D : Nat} {xs k t z i m l : World.Num w}

theorem persistent : Persistent w (rule w F xs) := by
  rintro p q h _ (g|⟨f,t,v,z,e,r,b⟩|g|⟨a,t,y,u,e,r,s⟩)
  · exact .inl g
  · exact .inr (.inl ⟨f,t,v,z,e,h _ r,b⟩)
  · exact .inr (.inr (.inl g))
  exact .inr (.inr (.inr ⟨a,t,y,u,e,h _ r,h _ s⟩))

theorem evalV {a b c d : Tm} (g : Value w r n a xs) (h : Value w r n b m)
    (j : Value w r n c t) (e : Value w r n d z) :
    View w r n (RMModelData.evalP F a b c d) (Eval w F xs m t z) := by
  unfold RMModelData.evalP Eval
  apply traceV _ (g := h.pair (j.pair e))
  intro s k ext p Q prev a x v
  apply orV
  · exact exV fun i => exV fun z =>
      andV (eqV ((v.up i).up z) (.pair .zero ((Value.var.up z).variableCode.pair .var)))
        (accessV (((g.lift ext).up i).up z) (Value.var.up z) .var)
  apply orV
  · apply exV
    intro f
    apply exV
    intro ts
    apply exV
    intro vs
    apply exV
    intro z
    have t := (((Extends.up (r := s) (n := k) f).trans (.up ts)).trans (.up vs)).trans (.up z)
    exact andV (eqV (v.lift t) (.pair .zero
      (((((Value.var.up ts).up vs).up z).app ((Value.var.up vs).up z)).pair .var)))
      (andV (prev t (.pair .one (((Value.var.up vs).up z).pair (Value.var.up z))))
        (memV (((((Value.var.up ts).up vs).up z).pair (Value.var.up z)).pair .var)))
  apply orV (eqV v (.pair .one (.pair .zero .zero)))
  apply exV
  intro a
  apply exV
  intro b
  apply exV
  intro y
  apply exV
  intro u
  have t := (((Extends.up (r := s) (n := k) a).trans (.up b)).trans (.up y)).trans (.up u)
  exact andV (eqV (v.lift t) (.pair .one
      (((((Value.var.up b).up y).up u).pair ((Value.var.up y).up u)).pair
        ((Value.var.up u).pair .var))))
    (andV (prev t (.pair .zero ((((Value.var.up b).up y).up u).pair (Value.var.up u))))
      (prev t (.pair .one (((Value.var.up y).up u).pair .var))))

variable {ι : Type} {Γ : Context w ι} {f g h j : ι → World.Num w}

theorem evalDef (a : Term Γ f) (b : Term Γ g) (c : Term Γ h) (d : Term Γ j) :
    Def Γ (fun i => Eval w F (f i) (g i) (h i) (j i)) := by
  unfold Eval
  apply Def.recorded (b.pair (c.pair d))
  unfold rule
  apply Def.or
  · iterate 2 apply Def.ex
    exact Def.and (.eq Term.last.up.up (.pair .zero (.pair (.pair .zero Term.last.up) .last)))
      (accessDef a.up.up.up.up.up.up.up Term.last.up .last)
  apply Def.or
  · iterate 4 apply Def.ex
    exact Def.and (.eq Term.last.up.up.up.up
      (.pair .zero (.pair (.pair .one (.pair Term.last.up.up.up Term.last.up.up)) .last)))
      (.and (.before Term.last.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up
        Term.last.up.up.up.up.up (.pair .one (.pair Term.last.up.up Term.last.up)))
        (.mem (.pair (.pair Term.last.up.up.up Term.last.up) .last)))
  apply Def.or (Def.eq .last (.pair .one (.pair .zero .zero)))
  iterate 4 apply Def.ex
  exact Def.and (.eq Term.last.up.up.up.up
    (.pair .one (.pair (.pair Term.last.up.up.up Term.last.up.up) (.pair Term.last.up .last))))
    (.and (.before Term.last.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up
      Term.last.up.up.up.up.up (.pair .zero (.pair Term.last.up.up.up Term.last.up)))
      (.before Term.last.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up
        Term.last.up.up.up.up.up (.pair .one (.pair Term.last.up.up .last))))

theorem tupleDef (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun i => TupleN w D (f i) (g i)) := by
  unfold TupleN
  apply Def.recorded (a.pair b)
  unfold tupleStep
  apply Def.or (Def.eq .last (.pair .zero .zero))
  iterate 3 apply Def.ex
  exact Def.and (.mem Term.last.up)
    (.and (.before Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up
      Term.last.up.up.up.up (.pair Term.last.up.up .last))
      (.eq Term.last.up.up.up (Term.last.up.up.succ.pair (Term.last.up.pair .last))))

variable (w) in
def Line (Q : N → N → N → Prop) (q : N) :=
  ∃ m s a b k, q = nodeN w m s a b k ∧
    (s ≠ 0 ∨ a ≠ b ∨ m = 0 ∨ m = Tg 3 ∨ m = Tg 4 ∨ Q m a k)

variable {Q : World.Num w → World.Num w → World.Num w → Prop}

theorem linePos {s : Env w} {n : Nat}
    (p : Def (fixed s n).push.push.push.push.push.push
      (fun i => Q i.1.1.1.1.2 i.1.1.2 i.2)) : Unary w (Line w Q) := by
  refine ⟨s,n,?_⟩
  unfold Line
  iterate 5 apply Def.ex
  exact Def.and (Def.eq Term.last.up.up.up.up.up
    (Term.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
    (Def.or (Def.ne Term.last.up.up.up .zero) (.or (.ne Term.last.up.up Term.last.up)
      (.or (.eq Term.last.up.up.up.up .zero) (.or (.eq Term.last.up.up.up.up (.tag 3))
        (.or (.eq Term.last.up.up.up.up (.tag 4)) p)))))

theorem Line.get (h : Line w Q (nodeN w m 0 t t l)) (e : m = 1 ∨ m = Tg 2) : Q m t l := by
  obtain ⟨_,_,_,_,_,f,g⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Witness.nodeInj f
  have a : ∃ j, 0 < j ∧ j ≤ 2 ∧ m = Tg j := by
    rcases e with rfl|rfl
    · exact ⟨1,by decide,by decide,tagOne.symm⟩
    exact ⟨2,by decide,le_rfl,rfl⟩
  obtain ⟨j,lo,hi,rfl⟩ := a
  rcases g with h|h|h|h|h|h
  · exact (h rfl).elim
  · exact (h rfl).elim
  · have := tagInj (n := 0) h
    omega
  · have := tagInj h
    omega
  · have := tagInj h
    omega
  exact h

theorem syntaxInduction (pos : Unary w (Line w Q))
    (var : ∀ i l, i < k → Q 1 (varN w i) l)
    (app : ∀ f a n l, letterN w L 0 f n → Q (Tg 2) a n → Q 1 (appN w f a) l)
    (nil : Q (Tg 2) 0 0)
    (cons : ∀ a b n, Q 1 a 0 → Q (Tg 2) b n → Q (Tg 2) (P a b) (n+1))
    (e : m = 1 ∨ m = Tg 2) (src : syn w L k m 0 t l) : Q m t l := by
  refine Line.get (onTrace pos src ?_) e
  rintro p q ⟨m,s,a,b,j,rfl,H⟩ ih
  refine ⟨m,s,a,b,j,rfl,?_⟩
  by_cases h : s = 0
  case neg => exact .inl h
  subst s
  right
  by_cases h : a = b
  case neg => exact .inl h
  subst b
  right
  rcases H with ⟨rfl,_⟩|⟨hm,H⟩|⟨hm,H⟩
  · exact .inl rfl
  · rcases hm with rfl|f
    case inr => exact .inr (.inl f)
    right; right; right
    rcases H with ⟨x,rfl,g⟩|⟨f,n,u,v,l,rfl,g,d⟩
    · rcases g with ⟨f,_⟩|⟨_,⟨y,_,r⟩|⟨lt,_⟩⟩
      · exact ((by decide : (1:Nat) ≠ 3) (tagInj (tagOne.trans f))).elim
      · rcases Recorded.casesLast (matchPersistent _ _ _) r with e|⟨i,y,t,e,_⟩
        · exact (e rfl).elim
        exact (pairNonzero _ _ e.symm).elim
      exact var _ _ lt
    obtain rfl := (pInj w (pInj w g).2).2
    rw [← tagTwo] at d
    exact app _ _ _ _ l ((ih _ d).get (.inr rfl))
  rcases hm with rfl|f
  case inr => exact .inr (.inr (.inl f))
  right; right; right
  rcases H with ⟨rfl,rfl,_⟩|⟨n,i,j,u,v,r,f,rfl,rfl,g,d,l⟩
  · exact nil
  obtain ⟨rfl,rfl⟩ := pInj w g
  obtain rfl : r = 1 := add_right_cancel (f.symm.trans tagTwo)
  exact cons _ _ _ ((ih _ d).get (.inl rfl)) ((ih _ l).get (.inr rfl))

variable (w) in
def ValueAt (D F : Nat) (xs m t n : N) :=
  (m = 1 ∧ ∃ z, memberN w D z ∧ Eval w F xs 0 t z) ∨
  (m = Tg 2 ∧ ∃ vs, TupleN w D n vs ∧ Eval w F xs 1 t vs)

theorem valuePos (D F : Nat) (xs : N) : Unary w (Line w (ValueAt w D F xs)) := by
  let s : Env w := fun _ => xs
  have x := (param s (by decide : 0 < 1)).up.up.up.up.up.up
  apply linePos (s := s) (n := 1)
  unfold ValueAt
  apply Def.or
  · apply Def.and (Def.eq Term.last.up.up.up.up .one)
    apply Def.ex
    exact Def.and (Def.mem .last) (evalDef x .zero Term.last.up.up.up .last)
  apply Def.and (Def.eq Term.last.up.up.up.up (.tag 2))
  apply Def.ex
  exact Def.and (tupleDef Term.last.up .last) (evalDef x .one Term.last.up.up.up .last)

theorem valueTotal {J : Nat} (dom : DomainN w U D)
    (interp : S w r (interpretation L U D F J n)) (tuple : TupleN w D k xs)
    (mode : m = 1 ∨ m = Tg 2) (src : syn w L k m 0 t l) : ValueAt w D F xs m t l := by
  have d : (1:N) ≠ Tg 2 := fun e => absurd (tagInj (tagOne.trans e)) (by decide)
  refine syntaxInduction (valuePos ..) ?_ ?_ ?_ ?_ mode src
  · intro i _ h
    obtain ⟨y,a,v⟩ := entries tuple i h
    exact .inl ⟨rfl,y,v,Recorded.zero persistent fun _ => .inl ⟨i,y,rfl,a⟩⟩
  · intro f a n _ letter h
    obtain ⟨_,vs,g,e⟩ := h.resolve_left (fun p => d p.1.symm)
    obtain ⟨z,fz,v,_⟩ := operationTotal dom interp letter g
    exact .inl ⟨rfl,z,fz,Recorded.one persistent e fun _ p => .inr (.inl ⟨f,a,vs,z,rfl,p,v⟩)⟩
  · exact .inr ⟨rfl,0,emptyTuple D,Recorded.zero persistent fun _ => .inr (.inr (.inl rfl))⟩
  intro a b n h g
  obtain ⟨_,x,hx,e⟩ := h.resolve_right (fun p => d p.1)
  obtain ⟨_,v,hv,f⟩ := g.resolve_left (fun p => d p.1.symm)
  exact .inr ⟨rfl,P x v,Recorded.one tuplePersistent hv (fun _ p => .inr ⟨n,x,v,hx,p,rfl⟩),
    Recorded.two persistent e f (fun _ p q => .inr (.inr (.inr ⟨a,b,x,v,rfl,p,q⟩)))⟩

variable (w) in
def Agreement (b d l m t z : N) :=
  ∀ i < l, ∀ y < b+1, ∃ q, q = R b d i ∧ (P m (P t y) ≠ q ∨ y = z)

variable (w) in
def CheckedValue (D F : Nat) (xs b d l m t k : N) :=
  (m = 1 ∧ ∃ z, memberN w D z ∧ Eval w F xs 0 t z ∧ Agreement w b d l 0 t z) ∨
  (m = Tg 2 ∧ ∃ vs, TupleN w D k vs ∧ Eval w F xs 1 t vs ∧ Agreement w b d l 1 t vs)

theorem agreementDef {a b : ι → World.Num w}
    (p : Term Γ f) (q : Term Γ g) (l : Term Γ h) (m : Term Γ j) (t : Term Γ a) (z : Term Γ b) :
    Def Γ (fun i => Agreement w (f i) (g i) (h i) (j i) (a i) (b i)) := by
  unfold Agreement
  apply Def.loop l
  apply Def.loop p.up.succ
  apply Def.ex
  exact Def.and (Def.read p.up.up.up q.up.up.up Term.last.up.up .last)
    (.or (.ne (.pair m.up.up.up (.pair t.up.up.up Term.last.up)) .last)
      (.eq Term.last.up z.up.up.up))

theorem checkedPos (D F : Nat) (xs b d l : N) :
    Unary w (Line w (CheckedValue w D F xs b d l)) := by
  let s : Env w := fun j => match j with | 0 => xs | 1 => b | 2 => d | _ => l
  have p (j) (h : j < 4) := (param s h).up.up.up.up.up.up
  apply linePos (s := s) (n := 4)
  unfold CheckedValue
  apply Def.or
  · apply Def.and (Def.eq Term.last.up.up.up.up .one)
    apply Def.ex
    exact Def.and (Def.mem .last) (.and (evalDef (p 0 (by decide)) .zero Term.last.up.up.up .last)
      (agreementDef (p 1 (by decide)) (p 2 (by decide)) (p 3 (by decide))
        .zero Term.last.up.up.up .last))
  apply Def.and (Def.eq Term.last.up.up.up.up (.tag 2))
  apply Def.ex
  exact Def.and (tupleDef Term.last.up .last) (.and
    (evalDef (p 0 (by decide)) .one Term.last.up.up.up .last)
    (agreementDef (p 1 (by decide)) (p 2 (by decide)) (p 3 (by decide))
      .one Term.last.up.up.up .last))

variable {b d : World.Num w}
theorem Agreement.read (g : Agreement w b d l m t z)
    {y : N} (h : Before w b d l (P m (P t y))) : y = z := by
  obtain ⟨j,lt,e⟩ := h
  have hb := ((pBound w t y).2.trans (pBound w m _).2).trans (e.le.trans (remEntry ..).le)
  obtain ⟨_,rfl,f⟩ := g j lt y (RMTables.ltNext.mpr hb)
  exact f.resolve_left (not_not.mpr e)

theorem agreeOfStep (h : Record w (rule w F xs) b d l)
    (s : ∀ y, rule w F xs (Before w b d l) (P m (P t y)) → y = z) :
    Agreement w b d l m t z := by
  intro i hi y _
  refine ⟨_,rfl,or_iff_not_imp_left.mpr fun g => s y ?_⟩
  rw [not_not.mp g]
  exact persistent (fun _ ⟨j,lt,e⟩ => ⟨j,lt.trans hi,e⟩) _ (h i hi)

theorem zeroStep {p : N → Prop} {y : N} (h : rule w F xs p (P 0 (P t y))) :
    (∃ i, t = varN w i ∧ Access w xs i y) ∨
    ∃ f ts vs, t = appN w f ts ∧ p (P 1 (P ts vs)) ∧ memberN w F (P (P f vs) y) := by
  rcases h with ⟨i,z,e,g⟩|⟨f,ts,vs,z,e,g,l⟩|e|⟨_,_,_,_,e,_⟩
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact .inl ⟨i,rfl,g⟩
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact .inr ⟨f,ts,vs,rfl,g,l⟩
  · exact (zero_ne_one (pInj w e).1).elim
  exact (zero_ne_one (pInj w e).1).elim

theorem oneStep {p : N → Prop} {y : N} (h : rule w F xs p (P 1 (P t y))) :
    (t = 0 ∧ y = 0) ∨ ∃ a u z v, t = P a u ∧ y = P z v ∧
      p (P 0 (P a z)) ∧ p (P 1 (P u v)) := by
  rcases h with ⟨_,_,e,_⟩|⟨_,_,_,_,e,_⟩|e|⟨a,u,z,v,e,g,l⟩
  · exact (one_ne_zero (pInj w e).1).elim
  · exact (one_ne_zero (pInj w e).1).elim
  · exact .inl (pInj w (pInj w e).2)
  exact .inr ⟨a,u,z,v,(pInj w (pInj w e).2).1,(pInj w (pInj w e).2).2,g,l⟩

theorem checkedValue {J : Nat} {a : N} (dom : DomainN w U D)
    (interp : S w r (interpretation L U D F J n)) (tuple : TupleN w D k xs)
    (mode : m = 1 ∨ m = Tg 2) (src : syn w L k m 0 t a)
    (rec : Record w (rule w F xs) b d l) : CheckedValue w D F xs b d l m t a := by
  have ne : (1:N) ≠ Tg 2 := fun e => absurd (tagInj (tagOne.trans e)) (by decide)
  refine syntaxInduction (checkedPos ..) ?_ ?_ ?_ ?_ mode src
  · intro i _ h
    obtain ⟨y,a,v⟩ := entries tuple i h
    refine .inl ⟨rfl,y,v,Recorded.zero persistent (fun _ => .inl ⟨i,y,rfl,a⟩),
      agreeOfStep rec ?_⟩
    intro z step
    rcases zeroStep step with ⟨j,e,g⟩|⟨_,_,_,e,_⟩
    · obtain rfl := (pInj w e).2
      obtain ⟨_,_,_,_,_,f⟩ := finish xs
      obtain rfl := f.length tuple
      exact (f.1.access g h).trans (f.1.access a h).symm
    exact (zero_ne_one (pInj w e).1).elim
  · intro f a n _ letter h
    obtain ⟨_,vs,g,e,ag⟩ := h.resolve_left (fun p => ne p.1.symm)
    obtain ⟨z,fz,v,un⟩ := operationTotal dom interp letter g
    refine .inl ⟨rfl,z,fz,Recorded.one persistent e
      (fun _ p => .inr (.inl ⟨f,a,vs,z,rfl,p,v⟩)),agreeOfStep rec ?_⟩
    intro y step
    rcases zeroStep step with ⟨_,eq,_⟩|⟨_,_,vs',eq,p,q⟩
    · exact (one_ne_zero (pInj w eq).1).elim
    obtain ⟨rfl,rfl⟩ := pInj w (pInj w eq).2
    obtain rfl := ag.read p
    exact un _ q
  · refine .inr ⟨rfl,0,emptyTuple D,Recorded.zero persistent
      (fun _ => .inr (.inr (.inl rfl))),agreeOfStep rec ?_⟩
    intro y step
    rcases oneStep step with g|⟨_,_,_,_,e,_⟩
    · exact g.2
    exact (pairNonzero _ _ e.symm).elim
  intro a u n h g
  obtain ⟨_,x,hx,e,ea⟩ := h.resolve_right (fun p => ne p.1)
  obtain ⟨_,v,hv,f,fa⟩ := g.resolve_left (fun p => ne p.1.symm)
  refine .inr ⟨rfl,P x v,Recorded.one tuplePersistent hv (fun _ p => .inr ⟨n,x,v,hx,p,rfl⟩),
    Recorded.two persistent e f (fun _ p q => .inr (.inr (.inr ⟨a,u,x,v,rfl,p,q⟩))),
    agreeOfStep rec ?_⟩
  intro y step
  rcases oneStep step with ⟨g,_⟩|⟨_,_,_,_,g,rfl,j,k⟩
  · exact (pairNonzero _ _ g).elim
  obtain ⟨rfl,rfl⟩ := pInj w g
  rw [ea.read j,fa.read k]

theorem commonRecord {a c : N} (e : Recorded w (rule w F xs) a) (f : Recorded w (rule w F xs) c) :
    ∃ b d l, Record w (rule w F xs) b d l ∧ Before w b d l a ∧ Before w b d l c := by
  obtain ⟨b,d,i,rfl,h⟩ := e
  obtain ⟨u,v,j,rfl,g⟩ := f
  obtain ⟨x,y,t,l,r⟩ := h.concat persistent g
  have hi := (w.discrete i (i+1)).mp le_rfl
  have hj := (w.discrete j (j+1)).mp le_rfl
  exact ⟨x,y,_,t,⟨i,hi.trans_le (le_add_of_nonneg_right (w.nn _)),(l i hi).symm⟩,
    ⟨i+1+j,add_lt_add_right hj _,(r j hj).symm⟩⟩

theorem evalUnique {J : Nat} {y : N} (dom : DomainN w U D)
    (interp : S w r (interpretation L U D F J n)) (tuple : TupleN w D k xs)
    (src : CheckN w L (fun i => i < k) 1 t)
    (e : Eval w F xs 0 t y) (f : Eval w F xs 0 t z) : y = z := by
  obtain ⟨_,_,_,a,g,h⟩ := commonRecord e f
  rcases checkedValue dom interp tuple (.inl rfl) src a with ⟨_,_,_,_,j⟩|⟨ne,_⟩
  · exact (j.read g).trans (j.read h).symm
  exact absurd (tagInj (tagOne.trans ne)) (by decide)

theorem listUnique {J : Nat} {y : N} (dom : DomainN w U D)
    (interp : S w r (interpretation L U D F J n)) (tuple : TupleN w D k xs)
    (src : syn w L k (Tg 2) 0 t l)
    (e : Eval w F xs 1 t y) (f : Eval w F xs 1 t z) : y = z := by
  obtain ⟨_,_,_,a,g,h⟩ := commonRecord e f
  rcases checkedValue dom interp tuple (.inr rfl) src a with ⟨ne,_⟩|⟨_,_,_,_,j⟩
  · exact absurd (tagInj (tagOne.trans ne.symm)) (by decide)
  exact (j.read g).trans (j.read h).symm
end Evaluation

namespace Substitute
open Evaluation Parsing Assign
local notation "R" => RMGraphs.entry w
local notation "Tg" => tag w
variable {L : Nat} {k l b d a t m z y x u v j : World.Num w}

variable (w) in
def Run (n a t : N) (step : N → N → N → Prop) :=
  ∃ r s, a = R r s 0 ∧ t = R r s n ∧ ∀ i < n, step i (R r s i) (R r s (i+1))

theorem Run.extend {e : N → N → N → Prop} (h : Run w k a t e) (g : e k t z) :
    Run w (k+1) a z e := by
  obtain ⟨r,s,p,rfl,h⟩ := h
  obtain ⟨B,D,f,j⟩ := push w r s (k+1) z
  refine ⟨B,D,p.trans (f 0 (RMTables.ltNext.mpr (w.nn k))).symm,j.symm,fun i hi => ?_⟩
  rw [f i hi]
  rcases RMGraphs.below w hi with lt|rfl
  · rw [f _ (add_lt_add_left lt _)]
    exact h i lt
  rwa [j]

theorem Run.start (a : N) (e : N → N → N → Prop) : Run w 0 a a e := by
  obtain ⟨r,s,_,h⟩ := push w 0 0 0 a
  exact ⟨r,s,h.symm,h.symm,fun i hi => ((w.nn i).not_gt hi).elim⟩

variable {ι : Type} {Γ : Context w ι} {f g h : ι → World.Num w}

theorem runDef {E : ι → N → N → N → Prop} (i : Term Γ f) (a : Term Γ g) (t : Term Γ h)
    (step : Def Γ.push.push.push.push.push
      (fun z => E z.1.1.1.1.1 z.1.1.2 z.1.2 z.2)) :
    Def Γ (fun z => Run w (f z) (g z) (h z) (E z)) := by
  unfold Run
  iterate 2 apply Def.ex
  apply Def.and (Def.read Term.last.up .last .zero a.up.up)
  apply Def.and (Def.read Term.last.up .last i.up.up t.up.up)
  apply Def.loop i.up.up
  apply Def.readAt (F := fun z a => E z.1.1.1 z.2 a (R z.1.1.2 z.1.2 (z.2+1)))
    Term.last.up.up Term.last.up .last
  exact Def.readAt (F := fun z t => E z.1.1.1.1 z.1.2 z.2 t)
    Term.last.up.up.up Term.last.up.up Term.last.up.succ step

theorem Run.combine {e p q : N → N → N → Prop} (s : Run w k a t e) (r : Run w k u v p)
    (op : N → N → N)
    (pos : ∀ b d c f : N, Unary w (fun n => ∃ x y, ∀ i < n,
      R x y i = op (R b d i) (R c f i)))
    (step : ∀ i x y z u, e i x y → p i z u → q i (op x z) (op y u)) :
    Run w k (op a u) (op t v) q := by
  obtain ⟨b,d,rfl,rfl,h⟩ := s
  obtain ⟨c,f,rfl,rfl,g⟩ := r
  have total : ∃ x y, ∀ i < k+1, R x y i = op (R b d i) (R c f i) := by
    refine Positive.induction (pos b d c f) ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩ ?_ _
    rintro n ⟨x,y,h⟩
    obtain ⟨m,l,t,z⟩ := push w x y n (op (R b d n) (R c f n))
    refine ⟨m,l,fun i hi => ?_⟩
    rcases RMGraphs.below w hi with lt|rfl
    · exact (t i lt).trans (h i lt)
    exact z
  obtain ⟨x,y,H⟩ := total
  refine ⟨x,y,(H 0 (RMTables.ltNext.mpr (w.nn k))).symm,
    (H k (RMTables.ltNext.mpr le_rfl)).symm,fun i hi => ?_⟩
  rw [H _ (RMTables.ltNext.mpr hi.le),H _ (add_lt_add_left hi _)]
  exact step _ _ _ _ _ (h i hi) (g i hi)

inductive Shape
  | cons | app | atom | equal

def combine (w : World) (op : Shape) (a b : w.Num) :=
  match op with
  | .cons => pairN w a b
  | .app => appN w a b
  | .atom => atomN w a b
  | .equal => equalN w a b

theorem combinePos (op : Shape) (b d u v : N) : Unary w (fun n => ∃ x y, ∀ i < n,
    R x y i = combine w op (R b d i) (R u v i)) := by
  let ρ : Env w := fun i => match i with | 0 => b | 1 => d | 2 => u | _ => v
  have p (i) (h : i < 4) := param ρ h
  refine ⟨ρ,4,?_⟩
  iterate 2 apply Def.ex
  apply Def.loop Term.last.up.up
  simp_rw [eq_comm (a := R _ _ _)]
  apply Def.readAt (F := fun i z => combine w op z (R u v i.2) = R i.1.1.2 i.1.2 i.2)
    (p 0 (by decide)).up.up.up (p 1 (by decide)).up.up.up Term.last
  apply Def.readAt (F := fun i z => combine w op i.2 z = R i.1.1.1.2 i.1.1.2 i.1.2)
    (p 2 (by decide)).up.up.up.up (p 3 (by decide)).up.up.up.up Term.last.up
  cases op
  · exact Def.read Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up (Term.last.up.pair .last)
  · exact Def.read Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up
      (.pair .one (Term.last.up.pair .last))
  · exact Def.read Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up
      (.pair (.tag 2) (Term.last.up.pair .last))
  exact Def.read Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up
    (.pair (.tag 3) (Term.last.up.pair .last))

theorem constant (k a : N) : Run w k a a (fun _ x y => x = a ∧ y = a) := by
  have pos : Unary w (fun n => ∃ b d, ∀ i < n, a = R b d i) := by
    let ρ : Env w := fun _ => a
    refine ⟨ρ,1,?_⟩
    iterate 2 apply Def.ex
    apply Def.loop Term.last.up.up
    exact Def.read Term.last.up.up Term.last.up .last (param ρ (by decide : 0 < 1)).up.up.up
  have h : ∃ b d, ∀ i < k+1, a = R b d i := by
    refine Positive.induction pos ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩ ?_ _
    rintro n ⟨x,y,h⟩
    obtain ⟨r,s,f,g⟩ := push w x y n a
    refine ⟨r,s,fun i hi => ?_⟩
    rcases RMGraphs.below w hi with l|rfl
    · exact (h _ l).trans (f _ l).symm
    exact g.symm
  obtain ⟨b,d,p⟩ := h
  exact ⟨b,d,p _ (RMTables.ltNext.mpr (w.nn _)),p _ (RMTables.ltNext.mpr le_rfl),
    fun i hi => ⟨(p i (RMTables.ltNext.mpr hi.le)).symm,(p _ (add_lt_add_left hi _)).symm⟩⟩

variable (w) in
def piece (L : Nat) (m j x y a t : N) :=
  SubTree w L x (varN w y) (nodeN w m 0 a t j)

variable (w) in
def action (L : Nat) (e : Bool) (m j k l b d i a t : N) :=
  if e then piece w L m j (k+l+i) (R b d i) a t else piece w L m j i (k+l+i) a t

variable (w) in
def Moves (L : Nat) (m j k l b d a t : N) :=
  ∃ z, Run w k a z (action w L false m j k l b d) ∧ Run w k z t (action w L true m j k l b d)

theorem Moves.sub (g : Moves w L 0 0 k l b d a t) : SubN (w := w) L k l b d a t := by
  obtain ⟨z,⟨u,v,p,q,f⟩,⟨x,y,r,s,h⟩⟩ := g
  exact ⟨z,⟨u,v,p,q,fun i hi => ⟨_,_,_,rfl,rfl,rfl,f i hi⟩⟩,
    x,y,r,s,fun i hi => ⟨_,_,_,rfl,rfl,rfl,h i hi⟩⟩

theorem Moves.binary {m' j' m'' j'' : N} (op : Shape)
    (step : ∀ x y a t u v, piece w L m j x y a t → piece w L m' j' x y u v →
      piece w L m'' j'' x y (combine w op a u) (combine w op t v))
    (p : Moves w L m j k l b d a t) (q : Moves w L m' j' k l b d u v) :
    Moves w L m'' j'' k l b d (combine w op a u) (combine w op t v) := by
  obtain ⟨_,p,r⟩ := p
  obtain ⟨_,q,s⟩ := q
  exact ⟨_,p.combine q _ (combinePos op) (fun _ _ _ _ _ f g => step _ _ _ _ _ _ f g),
    r.combine s _ (combinePos op) (fun _ _ _ _ _ f g => step _ _ _ _ _ _ f g)⟩

theorem Moves.unary {m' j' : N} (op : Shape) (f : N)
    (step : ∀ x y a t, piece w L m j x y a t →
      piece w L m' j' x y (combine w op f a) (combine w op f t))
    (p : Moves w L m j k l b d a t) :
    Moves w L m' j' k l b d (combine w op f a) (combine w op f t) := by
  obtain ⟨_,p,q⟩ := p
  refine ⟨_,(constant k f).combine p _ (combinePos op) ?_,
    (constant k f).combine q _ (combinePos op) ?_⟩ <;>
    rintro _ _ _ _ _ ⟨rfl,rfl⟩ g <;> exact step _ _ _ _ g

theorem Moves.equal (p : Moves w L 1 0 k l b d a t) (q : Moves w L 1 0 k l b d u v) :
    SubN (w := w) L k l b d (equalN w a u) (equalN w t v) := by
  apply Moves.sub
  refine Moves.binary .equal ?_ p q
  intro x y a t u v f g
  exact Recorded.two syntaxPersistent f g fun _ i j =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨a,u,t,v,rfl,rfl,i,j⟩)⟩⟩

theorem Moves.cons (p : Moves w L 1 0 k l b d a t) (q : Moves w L (Tg 2) j k l b d u v) :
    Moves w L (Tg 2) (j+1) k l b d (P a u) (P t v) := by
  refine Moves.binary .cons ?_ p q
  intro x y a t u v f g
  exact Recorded.two syntaxPersistent f g fun _ i h =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨j,a,t,u,v,1,tagTwo,rfl,rfl,rfl,i,h⟩⟩)⟩

theorem Moves.app {f : N} (g : letterN w L 0 f j)
    (p : Moves w L (Tg 2) j k l b d a t) :
    Moves w L 1 0 k l b d (appN w f a) (appN w f t) := by
  refine Moves.unary .app f ?_ p
  intro x y a t h
  unfold piece at h
  rw [tagTwo] at h
  exact Recorded.one syntaxPersistent h fun _ e =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨f,j,a,t,g,rfl,rfl,e⟩⟩)⟩

theorem Moves.atom {f : N} (g : letterN w L 1 f j)
    (p : Moves w L (Tg 2) j k l b d a t) :
    SubN (w := w) L k l b d (atomN w f a) (atomN w f t) := by
  apply Moves.sub
  refine Moves.unary .atom f ?_ p
  intro x y a t h
  exact Recorded.one syntaxPersistent h fun _ e =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inl ⟨f,j,a,t,g,rfl,rfl,e⟩⟩⟩

theorem pieceNil (x y : N) : piece w L (Tg 2) 0 x y 0 0 :=
  Recorded.zero syntaxPersistent fun _ =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩

theorem Moves.nil : Moves w L (Tg 2) 0 k l b d 0 0 := by
  obtain ⟨r,s,g,h,f⟩ := constant k (0:N)
  refine ⟨0,⟨r,s,g,h,?_⟩,⟨r,s,g,h,?_⟩⟩ <;> intro i hi <;>
    rw [(f i hi).1,(f i hi).2] <;> exact pieceNil _ _

theorem pieceVar (L : Nat) (x y : N) :
    piece w L 1 0 x y (varN w x) (varN w y) := by
  have safe : SubTree w L x (varN w y) (nodeN w (Tg 3) 0 (varN w y) (varN w y) 0) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨y,rfl,.inl ⟨rfl,rfl,
        Recorded.zero (stackPersistent _ _) fun _ => .inl rfl⟩⟩⟩)⟩
  exact Recorded.one syntaxPersistent safe fun _ p =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inr
      ⟨rfl,.inl ⟨rfl,Recorded.zero (stackPersistent _ _) (fun _ => .inl rfl),rfl,p⟩⟩⟩⟩⟩)⟩

theorem pieceOther (L : Nat) (y : N) (e : z ≠ x) :
    piece w L 1 0 x y (varN w z) (varN w z) :=
  Recorded.zero syntaxPersistent fun _ =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨z,rfl,.inr ⟨rfl,
      .inr ⟨rfl,.inr ⟨e,rfl,Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl⟩⟩⟩⟩⟩)⟩

theorem runSwitch (e : N → N → N → Prop) (lt : j < k)
    (before : ∀ i, i < j → e i a a) (atJ : e j a t)
    (after : ∀ i, j < i → i < k → e i t t) : Run w k a t e := by
  have pos : Unary w (fun n => ∃ b d, ∀ i < n, (i ≤ j ∧ a = R b d i) ∨ (j < i ∧ t = R b d i)) := by
    let s : Env w := fun i => match i with | 0 => j | 1 => a | _ => t
    have p (i) (h : i < 3) := (param s h).up.up.up
    refine ⟨s,3,?_⟩
    iterate 2 apply Def.ex
    apply Def.loop Term.last.up.up
    exact Def.or (Def.and (.le .last (p 0 (by decide)))
      (.read Term.last.up.up Term.last.up .last (p 1 (by decide))))
      (.and (.lt (p 0 (by decide)) .last)
        (.read Term.last.up.up Term.last.up .last (p 2 (by decide))))
  have h : ∃ b d, ∀ i < k+1, (i ≤ j ∧ a = R b d i) ∨ (j < i ∧ t = R b d i) := by
    refine Positive.induction pos ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩ ?_ _
    rintro n ⟨b,d,g⟩
    obtain ⟨u,v,q,p⟩ := push w b d n (if n ≤ j then a else t)
    refine ⟨u,v,fun i hi => ?_⟩
    rcases RMGraphs.below w hi with l|rfl
    · rw [q i l]; exact g i l
    rw [p]
    split
    · exact .inl ⟨by assumption,rfl⟩
    exact .inr ⟨lt_of_not_ge (by assumption),rfl⟩
  obtain ⟨b,d,f⟩ := h
  have left (i) (g : i ≤ j) := ((f i (RMTables.ltNext.mpr (g.trans lt.le))).resolve_right
    (fun h => g.not_gt h.1)).2
  have right (i) (g : j < i) (p : i ≤ k) := ((f i (RMTables.ltNext.mpr p)).resolve_left
    (fun h => g.not_ge h.1)).2
  refine ⟨b,d,left _ (w.nn _),right _ lt le_rfl,fun i hi => ?_⟩
  have p := (w.discrete ..).mpr hi
  rcases lt_trichotomy i j with g|rfl|g
  · rw [← left i g.le,← left _ ((w.discrete ..).mpr g)]
    exact before i g
  · rw [← left i le_rfl,← right _ ((w.discrete ..).mp le_rfl) p]
    exact atJ
  rw [← right i g hi.le,← right _ (g.trans ((w.discrete ..).mp le_rfl)) p]
  exact after _ g hi

theorem Moves.variable (hj : j < k) (bound : R b d j < l) :
    Moves w L 1 0 k l b d (varN w j) (varN w (R b d j)) := by
  refine ⟨varN w (k+l+j),runSwitch _ hj ?_ (pieceVar ..) ?_,
    runSwitch _ hj ?_ (pieceVar ..) ?_⟩
  · exact fun _ h => pieceOther _ _ h.ne'
  · exact fun _ _ h => pieceOther _ _
      (h.trans_le ((le_add_of_nonneg_right (w.nn l)).trans (le_add_of_nonneg_right (w.nn j)))).ne'
  · exact fun i h => pieceOther _ _ (add_lt_add_right h (k+l)).ne'
  exact fun i _ _ => pieceOther _ _
    (bound.trans_le ((le_add_of_nonneg_left (w.nn k)).trans (le_add_of_nonneg_right (w.nn i)))).ne

theorem movesDef {i o p q : ι → World.Num w} (m : Term Γ f) (j : Term Γ g)
    (k : Term Γ h) (l : Term Γ i) (b : Term Γ o) (d : Term Γ p) (a : Term Γ q)
    {s : ι → World.Num w} (t : Term Γ s) :
    Def Γ (fun z => Moves w L (f z) (g z) (h z) (i z) (o z) (p z) (q z) (s z)) := by
  unfold Moves
  apply Def.ex
  apply Def.and
  · apply runDef k.up a.up .last
    exact Def.syntaxTrace true true .zero Term.last.up.up
      (.pair .zero (((k.add l).up.up.up.up.up.up).add Term.last.up.up))
      (m.up.up.up.up.up.up.node .zero Term.last.up .last j.up.up.up.up.up.up)
  apply runDef k.up .last t.up
  have res : Def Γ.push.push.push.push.push.push (fun z =>
      ∃ y, y = R (o z.1.1.1.1.1.1) (p z.1.1.1.1.1.1) z.1.1.2 ∧
        piece w L (f z.1.1.1.1.1.1) (g z.1.1.1.1.1.1)
          (h z.1.1.1.1.1.1 + i z.1.1.1.1.1.1 + z.1.1.2) y z.1.2 z.2) := by
    apply Def.ex
    exact Def.and (.read b.up.up.up.up.up.up.up d.up.up.up.up.up.up.up Term.last.up.up.up .last)
      (.syntaxTrace true true .zero ((k.add l).up.up.up.up.up.up.up.add Term.last.up.up.up)
        (.pair .zero .last)
        (m.up.up.up.up.up.up.up.node .zero Term.last.up.up Term.last.up j.up.up.up.up.up.up.up))
  exact res.congr (by simp [action])

variable {K : World.Num w}
abbrev TermAt (w : World) (L : Nat) (K a : w.Num) :=
  CheckN w L (fun x => x < K) 1 a
abbrev ListAt (w : World) (L : Nat) (K j a : w.Num) :=
  syn w L K (tag w 2) 0 a j

theorem consAt (p : TermAt w L K a) (q : ListAt w L K j t) : ListAt w L K (j+1) (P a t) :=
  Recorded.two syntaxPersistent p q fun _ h g =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨j,a,a,t,t,1,tagTwo,rfl,rfl,rfl,h,g⟩⟩)⟩

theorem appAt {f : N} (p : letterN w L 0 f j) (q : ListAt w L K j t) :
    TermAt w L K (appN w f t) := by
  unfold ListAt syn at q
  rw [tagTwo] at q
  exact Recorded.one syntaxPersistent q fun _ e =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨f,j,t,t,p,rfl,rfl,e⟩⟩)⟩

theorem atomAt {f : N} (p : letterN w L 1 f j) (q : ListAt w L K j t) :
    FormN w L K (atomN w f t) :=
  Recorded.one syntaxPersistent q fun _ e =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inl ⟨f,j,t,t,p,rfl,rfl,e⟩⟩⟩

theorem subCons {c : N}
    (p : SubTree w L K z (nodeN w 1 0 a t 0))
    (q : SubTree w L K z (nodeN w (Tg 2) 0 u v j)) (eq : c = P a u) :
    SubTree w L K z (nodeN w (Tg 2) 0 c (P t v) (j+1)) := by
  subst c
  exact Recorded.two syntaxPersistent p q fun _ h g =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨j,a,t,u,v,1,tagTwo,rfl,rfl,rfl,h,g⟩⟩)⟩

theorem listCopy (h : ListAt w L K j a) (z : N) :
    SubTree w L K z (nodeN w (Tg 2) 0 a a j) := by
  let Q := fun m t l => m = (1:N) ∧ TermAt w L K t ∨
    m = Tg 2 ∧ ListAt w L K l t ∧ SubTree w L K z (nodeN w (Tg 2) 0 t t l)
  have pos : Unary w (Line w Q) := by
    let s : Env w := fun i => if i = 0 then K else z
    have p (j) (a : j < 2) := (param s a).up.up.up.up.up
    apply linePos (s := s) (n := 2)
    unfold Q
    exact Def.or (.and (.eq Term.last.up.up.up.up .one)
      (.syntaxTrace false false (p 0 (by decide)) .zero .zero
        (Term.one.node .zero Term.last.up.up Term.last.up.up .zero)))
      (.and (.eq Term.last.up.up.up.up (.tag 2))
        (.and (.syntaxTrace false false (p 0 (by decide)) .zero .zero
          ((Term.tag 2).node .zero Term.last.up.up Term.last.up.up .last))
        (.syntaxTrace true true .zero (p 0 (by decide)) (p 1 (by decide))
          ((Term.tag 2).node .zero Term.last.up.up Term.last.up.up .last))))
  have ne : (1:N) ≠ Tg 2 := fun e => absurd (tagInj (tagOne.trans e)) (by decide)
  have src : Q (Tg 2) a j := by
    refine syntaxInduction (k := K) (L := L) pos (fun _ _ e => .inl ⟨rfl,nameTerm _ e⟩)
      ?_ ?_ ?_ (.inr rfl) h
    · intro f t n l p g
      obtain ⟨_,q⟩ := Or.resolve_left g (fun e => ne e.1.symm)
      exact .inl ⟨rfl,appAt p q.1⟩
    · refine .inr ⟨rfl,?_,?_⟩ <;> exact Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
    intro a t n f g
    obtain ⟨_,p⟩ := Or.resolve_right f (fun e => ne e.1)
    obtain ⟨_,q⟩ := Or.resolve_left g (fun e => ne e.1.symm)
    exact .inr ⟨rfl,consAt p q.1,subCons (copyTerm p z).1 q.2 rfl⟩
  exact (Or.resolve_left src (fun e => ne e.1.symm)).2.2

variable (w) in
def edit (L U : Nat) (K j a t : N) :=
  ListAt w L K j a ∧ ListAt w L K j t ∧
  ∃ p q c, FormN w L K (equalN w p q) ∧ affirms w U (equalN w p q) ∧
    SubTree w L K p (nodeN w (Tg 2) 0 c a j) ∧
    SubTree w L K q (nodeN w (Tg 2) 0 c t j)
variable (w) in
def Edits (L U : Nat) (K j a t : N) :=
  ListAt w L K j a ∧ ListAt w L K j t ∧ ∃ n, Run w n a t (fun _ => edit w L U K j)

theorem listDef (k : Term Γ f) (j : Term Γ g) (x : Term Γ h) :
    Def Γ (fun i => ListAt w L (f i) (g i) (h i)) :=
  Def.syntaxTrace false false k .zero .zero ((Term.tag 2).node .zero x x j)

theorem editsDef {s : ι → World.Num w} (k : Term Γ f) (j : Term Γ g) (x : Term Γ h)
    (y : Term Γ s) : Def Γ (fun i => Edits w L U (f i) (g i) (h i) (s i)) := by
  unfold Edits
  apply Def.and (listDef k j x)
  apply Def.and (listDef k j y)
  apply Def.ex
  apply runDef .last x.up y.up
  unfold edit
  apply Def.and (listDef k.up.up.up.up.up.up j.up.up.up.up.up.up Term.last.up)
  apply Def.and (listDef k.up.up.up.up.up.up j.up.up.up.up.up.up .last)
  iterate 3 apply Def.ex
  exact Def.and (.form k.up.up.up.up.up.up.up.up.up
      (.pair (.tag 3) (.pair Term.last.up.up Term.last.up)))
    (.and (.mem (.pair .zero (.pair (.tag 3) (.pair Term.last.up.up Term.last.up))))
      (.and (.syntaxTrace true true .zero k.up.up.up.up.up.up.up.up.up Term.last.up.up
        ((Term.tag 2).node .zero .last Term.last.up.up.up.up j.up.up.up.up.up.up.up.up.up))
      (.syntaxTrace true true .zero k.up.up.up.up.up.up.up.up.up Term.last.up
        ((Term.tag 2).node .zero .last Term.last.up.up.up j.up.up.up.up.up.up.up.up.up))))

theorem insertTerm (p : TermAt w L K a) :
    SubTree w L K a (nodeN w 1 0 (varN w K) a 0) :=
  Recorded.one syntaxPersistent (copyTerm p a).2 fun _ g =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨K,rfl,.inr ⟨rfl,.inr
      ⟨rfl,.inl ⟨rfl,Recorded.zero (stackPersistent _ _) (fun _ => .inl rfl),rfl,g⟩⟩⟩⟩⟩)⟩

theorem Edits.cons (h : Edits w L U K j u v)
    (p : TermAt w L K a) (q : TermAt w L K t) (e : affirms w U (equalN w a t)) :
    Edits w L U K (j+1) (P a u) (P t v) := by
  obtain ⟨f,g,n,l⟩ := h
  have pre : Run w n (P a u) (P a v) (fun _ => edit w L U K (j+1)) := by
    refine (constant n a).combine l (combine w .cons) (combinePos .cons) ?_
    rintro _ _ _ _ _ ⟨rfl,rfl⟩ ⟨i,j,x,y,c,a',b',r,s⟩
    exact ⟨consAt p i,consAt p j,x,y,_,a',b',subCons (copyTerm p x).1 r rfl,
      subCons (copyTerm p y).1 s rfl⟩
  exact ⟨consAt p f,consAt q g,n+1,pre.extend ⟨consAt p g,consAt q g,a,t,_,termEqForm p q,e,
    subCons (insertTerm p) (listCopy g a) rfl,subCons (insertTerm q) (listCopy g t) rfl⟩⟩

theorem Edits.transfer (h : Edits w L U K j a t) (op : N → N)
    (pos : ∀ r s n : N, Unary w (fun i => n < i ∨ affirms w U (op (R r s i))))
    (neg : ∀ r s n : N, Unary w (fun i => n < i ∨ ¬affirms w U (op (R r s i))))
    (step : ∀ x y, edit w L U K j x y → (affirms w U (op x) ↔ affirms w U (op y))) :
    affirms w U (op a) ↔ affirms w U (op t) := by
  obtain ⟨_,_,l,r,s,rfl,rfl,f⟩ := h
  have move (i) (hi : i < l) := step _ _ (f i hi)
  exact ⟨fun h => interval (pos r s l) h (fun i e => (move i e).mp) l le_rfl,
    fun h => Classical.byContradiction fun g => interval (neg r s l) g
      (fun i e => mt (move i e).mpr) l le_rfl h⟩

theorem memTest (yes : Bool) (a : Term Γ f) :
    Def Γ (fun i => if yes then memberN w U (f i) else ¬memberN w U (f i)) := by
  cases yes
  · obtain ⟨t,h⟩ := a
    exact ⟨.neg (.mem t U),.basic (.neg (.mem ..)),fun i r g =>
      (sNeg ..).trans (not_congr ((sMember ..).trans (by rw [h i r g])))⟩
  exact Def.mem a

def testCode (w : World) (fn : Bool) (f z t : w.Num) :=
  if fn then equalN w (appN w f t) (varN w z) else atomN w f t

theorem testPos (yes fn : Bool) (f z r s n : N) :
    Unary w (fun i => n < i ∨ if yes then affirms w U (testCode w fn f z (R r s i))
        else ¬affirms w U (testCode w fn f z (R r s i))) := by
  let ρ : Env w := fun i => match i with | 0 => f | 1 => z | 2 => r | 3 => s | _ => n
  have p (i) (hi : i < 5) := param ρ hi
  refine ⟨ρ,5,?_⟩
  apply Def.or (Def.lt (p 4 (by decide)) .last)
  apply Def.readAt (F := fun _ t => if yes then affirms w U (testCode w fn f z t)
      else ¬affirms w U (testCode w fn f z t)) (p 2 (by decide)) (p 3 (by decide)) .last
  cases fn
  · exact memTest yes (.pair .zero (.pair (.tag 2) (.pair (p 0 (by decide)).up .last)))
  exact memTest yes (.pair .zero (.pair (.tag 3)
    (.pair (.pair .one (.pair (p 0 (by decide)).up .last)) (.pair .zero (p 1 (by decide)).up))))

theorem instApp {f c : N} (letter : letterN w L 0 f j) (p : x < K)
    (s : SubTree w L K z (nodeN w (Tg 2) 0 c a j))
    :
    InstN w L K z (equalN w (appN w f c) (varN w x)) (equalN w (appN w f a) (varN w x)) := by
  unfold SubTree at s
  rw [tagTwo] at s
  have app : SubTree w L K z (nodeN w 1 0 (appN w f c) (appN w f a) 0) :=
    Recorded.one syntaxPersistent s fun _ g =>
      ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨f,j,c,a,letter,rfl,rfl,g⟩⟩)⟩
  exact Recorded.two syntaxPersistent app (copyTerm (nameTerm L p) z).1 fun _ i j =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,i,j⟩)⟩⟩

theorem Edits.application {f : N} (h : Edits w L U K j a t)
    (rep : ReplaceN w L U) (letter : letterN w L 0 f j) (p : x < K) :
    affirms w U (equalN w (appN w f a) (varN w x)) ↔
      affirms w U (equalN w (appN w f t) (varN w x)) := by
  refine h.transfer (testCode w true f x) (testPos true true f x) (testPos false true f x) ?_
  rintro y z ⟨hy,hz,i,j,c,eq,g,u,v⟩
  exact rep K K _ i j _ _ ⟨eq,termEqForm (appAt letter hy) (nameTerm L p),
    termEqForm (appAt letter hz) (nameTerm L p),instApp letter p u,instApp letter p v,g⟩

theorem Edits.relation {f : N} (h : Edits w L U K j a t)
    (rep : ReplaceN w L U) (letter : letterN w L 1 f j) :
    affirms w U (atomN w f a) ↔ affirms w U (atomN w f t) := by
  refine h.transfer (testCode w false f 0) (testPos true false f 0) (testPos false false f 0) ?_
  rintro y z ⟨hy,hz,i,l,c,eq,g,u,v⟩
  have ins {p a : N} (s : SubTree w L K p (nodeN w (Tg 2) 0 c a j)) :
      InstN w L K p (atomN w f c) (atomN w f a) :=
    Recorded.one syntaxPersistent s fun _ r =>
      ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inl ⟨f,j,c,a,letter,rfl,rfl,r⟩⟩⟩
  exact rep K K _ i l _ _ ⟨eq,atomAt letter hy,atomAt letter hz,ins u,ins v,g⟩

variable (w) in
def Result (L U D : Nat) (k l b d K m t j y : N) :=
  (m = 1 ∧ memberN w D y ∧ y < K ∧ ∃ a,
    Moves w L 1 0 k l b d t a ∧ TermAt w L K a ∧ affirms w U (equalN w a (varN w y))) ∨
  (m = Tg 2 ∧ TupleN w D j y ∧ ∃ a c,
    Moves w L (Tg 2) j k l b d t a ∧ Vars w y c ∧ Edits w L U K j a c)

variable (w) in
def Matches (L U D : Nat) (k l b d K r s n m t j : N) :=
  ∀ i < n, ∀ y < r+1, ∃ q, q = R r s i ∧
    ((m ≠ 1 ∨ q ≠ P 0 (P t y)) ∧ (m ≠ Tg 2 ∨ q ≠ P 1 (P t y)) ∨
      Result w L U D k l b d K m t j y)

variable {D F : Nat}
theorem matchPos (L U D : Nat) (k l b d K r s n : N) :
    Unary w (Line w (Matches w L U D k l b d K r s n)) := by
  let ρ : Env w := fun i => match i with
    | 0 => k | 1 => l | 2 => b | 3 => d | 4 => K | 5 => r | 6 => s | _ => n
  have p (i) (hi : i < 8) := (param ρ hi).up.up.up.up.up
  apply linePos (s := ρ) (n := 8)
  unfold Matches
  apply Def.loop (p 7 (by decide))
  apply Def.loop (p 5 (by decide)).up.succ
  apply Def.ex
  apply Def.and (Def.read (p 5 (by decide)).up.up.up (p 6 (by decide)).up.up.up Term.last.up.up .last)
  apply Def.or
  · exact Def.and
      (.or (.ne Term.last.up.up.up.up.up.up.up .one)
        (.ne .last (.pair .zero (.pair Term.last.up.up.up.up.up Term.last.up))))
      (.or (.ne Term.last.up.up.up.up.up.up.up (.tag 2))
        (.ne .last (.pair .one (.pair Term.last.up.up.up.up.up Term.last.up))))
  have a (i) (hi : i < 8) := (p i hi).up.up.up.up
  unfold Result
  apply Def.or
  · apply Def.and (Def.eq Term.last.up.up.up.up.up.up.up .one)
    apply Def.and (Def.mem Term.last.up)
    apply Def.and (Def.lt Term.last.up (p 4 (by decide)).up.up.up)
    apply Def.ex
    exact Def.and (movesDef .one .zero (a 0 (by decide)) (a 1 (by decide))
      (a 2 (by decide)) (a 3 (by decide)) Term.last.up.up.up.up.up.up .last)
      (.and (.syntaxTrace false false (a 4 (by decide)) .zero .zero
        (Term.one.node .zero .last .last .zero))
        (.mem (.pair .zero (.pair (.tag 3) (.pair .last (.pair .zero Term.last.up.up))))))
  apply Def.and (Def.eq Term.last.up.up.up.up.up.up.up (.tag 2))
  apply Def.and (tupleDef Term.last.up.up.up Term.last.up)
  iterate 2 apply Def.ex
  exact Def.and (movesDef (.tag 2) Term.last.up.up.up.up.up
    (a 0 (by decide)).up (a 1 (by decide)).up (a 2 (by decide)).up (a 3 (by decide)).up
    Term.last.up.up.up.up.up.up.up Term.last.up)
    (.and (varsDef Term.last.up.up.up .last)
      (editsDef (a 4 (by decide)).up Term.last.up.up.up.up.up Term.last.up .last))

variable {B C M : World.Num w}
theorem Matches.use (h : Matches w L U D k l b d K B C M m t j)
    (a : Before w B C M (P x (P t y))) (e : m = 1 ∧ x = 0 ∨ m = Tg 2 ∧ x = 1) :
    Result w L U D k l b d K m t j y := by
  obtain ⟨i,hi,g⟩ := a
  have hb := ((pBound w t y).2.trans (pBound w x _).2).trans (g.le.trans (remEntry ..).le)
  obtain ⟨_,rfl,f⟩ := h i hi y (RMTables.ltNext.mpr hb)
  apply f.resolve_left
  intro p
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p.1.resolve_left (not_not.mpr rfl) g.symm
  exact p.2.resolve_left (not_not.mpr rfl) g.symm

theorem perLine {xs : N} (rec : Record w (rule w F xs) B C M) (le : B < K)
    (step : ∀ y, y < K → (m = 1 ∧ rule w F xs (Before w B C M) (P 0 (P t y)) ∨
        m = Tg 2 ∧ rule w F xs (Before w B C M) (P 1 (P t y))) →
      Result w L U D k l b d K m t j y) :
    Matches w L U D k l b d K B C M m t j := by
  intro i hi y hy
  refine ⟨_,rfl,or_iff_not_imp_left.mpr fun h => step y
    ((RMTables.ltNext.mp hy).trans_lt le) ?_⟩
  have s := persistent (q := Before w B C M)
    (fun _ ⟨a,l,e⟩ => ⟨a,l.trans hi,e⟩) _ (rec i hi)
  push Not at h
  by_cases hm : m = 1
  · have hm' : m ≠ Tg 2 := fun g => absurd (tagInj (tagOne.trans (hm.symm.trans g))) (by decide)
    have e : R B C i = P 0 (P t y) := by tauto
    exact .inl ⟨hm,e ▸ s⟩
  have h' : m = Tg 2 ∧ R B C i = P 1 (P t y) := by tauto
  exact .inr ⟨h'.1,h'.2 ▸ s⟩

def Operations (w : World) (U D F : Nat) :=
  ∀ f xs ts, Vars w xs ts → ∀ j, memberN w F (pairN w (pairN w f xs) j) ↔
    memberN w D j ∧ affirms w U (equalN w (appN w f ts) (varN w j))

theorem operationsV :
    View w r n (functions U D F) (Operations w U D F) :=
  allV fun _ => allV fun xs => allV fun ts => impV (varsV (Value.var.up ts) .var)
    (allV fun j => iffV
      (memV (((((Value.var.up xs).up ts).up j).pair ((Value.var.up ts).up j)).pair .var))
      (andV (memV .var) (outV (((Value.var.up xs).up ts).up j) (Value.var.up j) .var)))

theorem accessOfRep {xs : N} (tuple : TupleN w D k xs) (p : Represents w k xs b d)
    (hi : j < k) (h : Access w xs j x) : x = R b d j ∧ memberN w D x := by
  obtain ⟨_,_,_,_,_,f⟩ := finish xs
  obtain rfl := f.length tuple
  obtain ⟨_,g,rfl⟩ := p j hi
  obtain ⟨y,a,m⟩ := entries tuple j hi
  have e := f.1.access h hi
  exact ⟨e.trans (f.1.access g hi).symm,(e.trans (f.1.access a hi).symm).symm ▸ m⟩

theorem matchAll {xs k' : N} (rec : Record w (rule w F xs) B C M) (le : B < K)
    (eqs : S w r (RMDecisions.equality L U n)) (ops : Operations w U D F)
    (tuple : TupleN w D k xs) (p : Represents w k xs b d)
    (large : k ≤ k') (bound : ∀ i < k', R b d i < l)
    (mode : m = 1 ∨ m = Tg 2) (src : syn w L k m 0 t j) :
    Matches w L U D k' l b d K B C M m t j := by
  have ne : (1:N) ≠ Tg 2 := fun e => absurd (tagInj (tagOne.trans e)) (by decide)
  refine syntaxInduction (matchPos ..) ?_ ?_ ?_ ?_ mode src
  · intro i a hi
    apply perLine rec le
    intro y hy step
    rcases zeroStep (step.resolve_right (fun h => ne h.1)).2 with ⟨x,e,g⟩|⟨_,_,_,e,_⟩
    · obtain rfl := (pInj w e).2
      obtain ⟨rfl,m⟩ := accessOfRep tuple p hi g
      have l := hi.trans_le large
      exact .inl ⟨rfl,m,hy,_,Moves.variable l (bound i l),nameTerm L hy,nameRefl eqs _⟩
    exact (zero_ne_one (pInj w e).1).elim
  · intro f a l i letter ih
    apply perLine rec le
    intro y hy step
    rcases zeroStep (step.resolve_right (fun h => ne h.1)).2 with ⟨x,e,g⟩|⟨_,_,vs,e,g,s⟩
    · exact (one_ne_zero (pInj w e).1).elim
    obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    obtain ⟨_,_,ts,u,h,v,o⟩ := (ih.use g (.inr ⟨rfl,rfl⟩)).resolve_left (fun h => ne h.1.symm)
    obtain ⟨m,f'⟩ := (ops f vs u v y).mp s
    exact .inl ⟨rfl,m,hy,_,h.app letter,appAt letter o.1,
      (o.application (replacementN eqs) letter hy).mpr f'⟩
  · apply perLine rec le
    intro y _ step
    rcases oneStep (step.resolve_left (fun h => ne h.1.symm)).2 with ⟨_,rfl⟩|⟨_,_,_,_,e,_⟩
    · have e : ListAt w L K 0 0 := Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
      exact .inr ⟨rfl,emptyTuple D,0,0,Moves.nil,Recorded.zero varPersistent (fun _ => .inl rfl),
        e,e,0,Run.start ..⟩
    exact (pairNonzero _ _ e.symm).elim
  intro a s j h g
  apply perLine rec le
  intro y _ step
  rcases oneStep (step.resolve_left (fun h => ne h.1.symm)).2 with ⟨e,_⟩|⟨_,_,z,v,e,rfl,p,q⟩
  · exact (pairNonzero _ _ e).elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  obtain ⟨_,m,lt,x,d,t,e⟩ := (h.use p (.inl ⟨rfl,rfl⟩)).resolve_right (fun g => ne g.1)
  obtain ⟨_,f,r,u,l,a,c⟩ := (g.use q (.inr ⟨rfl,rfl⟩)).resolve_left (fun g => ne g.1.symm)
  exact .inr ⟨rfl,Recorded.one tuplePersistent f (fun _ s => .inr ⟨j,z,v,m,s,rfl⟩),
    _,_,d.cons l,Recorded.one varPersistent a (fun _ s => .inr ⟨z,v,u,s,rfl⟩),
    c.cons t (nameTerm L lt) e⟩

variable {xs k' : World.Num w} {T I G J H : Nat}

theorem readTerm (eqs : S w r (RMDecisions.equality L U n)) (ops : Operations w U D F)
    (tuple : TupleN w D k xs) (p : Represents w k xs b d) (large : k ≤ k')
    (src : TermAt w L k t) (g : Eval w F xs 0 t y) :
    memberN w D y ∧ ∃ a, Moves w L 1 0 k' (b+1) b d t a ∧
      CheckN w L unrestricted 1 a ∧ affirms w U (equalN w a (varN w y)) := by
  obtain ⟨B,C,l,e,f⟩ := g
  have h := matchAll f (RMTables.ltNext.mpr le_rfl) eqs ops tuple p large
    (fun i _ => RMTables.ltNext.mpr (remEntry ..).le) (.inl rfl) src
  rcases h.use (y := y) (x := 0) ⟨l,RMTables.ltNext.mpr le_rfl,e⟩ (.inl ⟨rfl,rfl⟩) with
    ⟨_,m,_,a,v,t',yes⟩|⟨ne,_⟩
  · refine ⟨m,a,v,?_,yes⟩
    have cert := (show FormN w L (B+1) (equalN w a a) from termEqForm t' t').openFormula
    obtain ⟨m,s,c,d,k,e,o⟩ := Recorded.casesLast syntaxPersistent cert
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Witness.nodeInj e
    rcases o with ⟨_,i|⟨_,_,_,_,f,h,p,q⟩|i⟩|⟨ne,_⟩|⟨ne,_⟩
    · obtain ⟨_,_,_,_,_,f,_⟩ := i
      exact (Witness.diffTag (i := 3) (j := 2) (by decide) f).elim
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w f).2
      obtain ⟨rfl,rfl⟩ := pInj w (pInj w h).2
      exact p
    · rcases i with ⟨_,_,e,_⟩|⟨_,_,_,_,e,_⟩|⟨_,_,_,_,e,_⟩
      · exact (Witness.diffTag (i := 3) (j := 4) (by decide) e).elim
      · rw [Witness.impPair] at e
        exact (Witness.diffTag (i := 3) (j := 5) (by decide) e).elim
      exact (Witness.diffTag (i := 3) (j := 6) (by decide) e).elim
    · exact (ne.elim zero_ne_one (tag_ne 2).symm).elim
    exact (ne.elim (tag_ne 1).symm (tag_ne 3).symm).elim
  exact absurd (tagInj (tagOne.trans ne)) (by decide)

theorem readList (eqs : S w r (RMDecisions.equality L U n)) (ops : Operations w U D F)
    (tuple : TupleN w D k xs) (p : Represents w k xs b d)
    (src : ListAt w L k j t) (g : Eval w F xs 1 t y) :
    ∃ a c K, Moves w L (Tg 2) j k (b+1) b d t a ∧ Vars w y c ∧ Edits w L U K j a c := by
  obtain ⟨B,C,l,e,f⟩ := g
  have h := matchAll f (RMTables.ltNext.mpr le_rfl) eqs ops tuple p le_rfl
    (fun i _ => RMTables.ltNext.mpr (remEntry ..).le) (.inr rfl) src
  rcases h.use (y := y) (x := 1) ⟨l,RMTables.ltNext.mpr le_rfl,e⟩ (.inr ⟨rfl,rfl⟩) with
    ⟨ne,_⟩|⟨_,_,a,c,g⟩
  · exact absurd (tagInj (tagOne.trans ne.symm)) (by decide)
  exact ⟨a,c,_,g⟩

theorem relatedIff (dom : DomainN w U D) (e : S w r (RMDecisions.equality L U n))
    (g : memberN w D x) (h : memberN w D y) : related w U x y ↔ x = y := by
  constructor
  · intro a
    have p := (dom.1 x).mp g
    have q := (dom.1 y).mp h
    exact first_unique p ⟨a,fun i hi b => q.2 i hi ((sameClass e _ _ i a).mp b)⟩
  rintro rfl
  exact nameRefl e _

theorem onRight (e : ReplaceN w L U) (s : CheckN w L unrestricted 1 a)
    (t' : CheckN w L unrestricted 1 t) (h : affirms w U (equalN w t (varN w y))) :
    affirms w U (equalN w a t) ↔ affirms w U (equalN w a (varN w y)) := by
  obtain ⟨i,p⟩ := boundedTerm s
  obtain ⟨j,q⟩ := boundedTerm t'
  let M := max i (max j (y+1))
  have f : TermAt w L M a := termLarger p (le_max_left ..)
  have g : TermAt w L M t := termLarger q ((le_max_left ..).trans (le_max_right ..))
  have v : TermAt w L M (varN w y) := nameTerm L ((w.discrete ..).mp
    ((le_max_right ..).trans (le_max_right ..)))
  exact e M M _ _ _ _ _ ⟨termEqForm g v,termEqForm f g,termEqForm f v,
    graphInstance f (copyTerm g t).2,graphInstance f (copyTerm v _).2,h⟩

structure Setup (w : World) (r : Env w) (L T I G U D F J H : Nat) : Prop where
  commit : S w r (RMPrincipal.commitments L T I G 0)
  tab : S w r (RMDecisions.table L T G U 0)
  dom : DomainN w U D
  interp : S w r (interpretation L U D F J 0)
  ops : Operations w U D F
  rel : ∀ f xs ts, Vars w xs ts →
    (memberN w J (pairN w f xs) ↔ affirms w U (atomN w f ts))
  rest : Restricted w L U D H

namespace Setup
variable (setup : Setup w r L T I G U D F J H)
include setup

theorem eqs : S w r (RMDecisions.equality L U 0) :=
  ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp setup.tab).2).2).1

theorem viaSub (f : FormN w L k a) (q : SubN (w := w) L k (b+1) b d a t) :
    decides w U k a b d ↔ affirms w U t := by
  obtain ⟨_,m,_⟩ := stageForm setup.commit (b+1)
  exact (((stageAgreement setup.tab) _ _ m).2 k a b d
    ⟨f,fun _ _ => RMTables.ltNext.mpr (remEntry ..).le⟩).2 _ q |>.2

theorem totalTerm (tuple : TupleN w D k xs) (src : TermAt w L k t) :
    ∃ z, memberN w D z ∧ Eval w F xs 0 t z := by
  rcases valueTotal setup.dom setup.interp tuple (.inl rfl) src with ⟨_,p⟩|⟨ne,_⟩
  · exact p
  exact absurd (tagInj (tagOne.trans ne)) (by decide)

theorem graph (tuple : TupleN w D k xs) (src : TermAt w L k t) (p : Represents w k xs b d)
    (mem : memberN w D y) (read : y = R b d k) :
    Eval w F xs 0 t y ↔ decides w U (k+1) (equalN w t (varN w k)) b d := by
  obtain ⟨z,m,g⟩ := setup.totalTerm tuple src
  have lt : k < k+1 := (w.discrete ..).mp le_rfl
  obtain ⟨_,a,q,src',f⟩ := readTerm setup.eqs setup.ops tuple p lt.le src g
  have mov := Moves.variable (L := L) (d := d) lt (RMTables.ltNext.mpr (remEntry w b d k).le)
  rw [← read] at mov
  rw [setup.viaSub (termEqForm (termLarger src lt.le) (nameTerm L lt)) (q.equal mov),
    outputsRelated (replacementN setup.eqs) src' f,relatedIff setup.dom setup.eqs m mem]
  exact ⟨fun e => evalUnique setup.dom setup.interp tuple src g e,fun a => a ▸ g⟩

theorem graphs : S w r (termGraphs L U D F 0) := by
  refine Bridge.discharge (w := w) (r := r) (n := 0) (p := termGraphs L U D F) (Q := ∀ k xs t, TupleN w D k xs ∧ TermAt w L k t →
    (∃ z, memberN w D z ∧ Eval w F xs 0 t z) ∧ ∀ b d, Represents w k xs b d → ∀ y,
      memberN w D y ∧ y = R b d k → (Eval w F xs 0 t y ↔ decides w U (k+1) (equalN w t (varN w k)) b d)) ?_ ?_
  · unfold termGraphs
    apply allV
    intro k
    apply allV
    intro xs
    apply allV
    intro t
    refine impV (andV (tupleV ((Value.var.up xs).up t) (Value.var.up t))
      (checkedV (O := fun i => i < k) ?_ .one .var)) ?_
    · intro s m e i x g
      exact ltV g (((Value.var.up xs).up t).lift e)
    apply andV (exV fun y => andV (memV .var)
      (evalV ((Value.var.up t).up y) .zero (Value.var.up y) .var))
    apply allV
    intro b
    apply allV
    intro d
    have K := ((((Value.var (r := r) (n := 0) (x := k)).up xs).up t).up b).up d
    have X := (((Value.var (r := update r 0 k) (n := 1) (x := xs)).up t).up b).up d
    apply impV (representsV K X (Value.var.up d) .var)
    apply allV
    intro y
    exact impV (andV (memV .var) (readV ((Value.var.up d).up y) (Value.var.up y) (K.up y) .var))
      (iffV (evalV (X.up y) .zero (((Value.var.up b).up d).up y) .var)
        (decisionV (K.up y).succ ((((Value.var.up b).up d).up y).equal (K.up y).variableCode)
          ((Value.var.up d).up y) (Value.var.up y)))
  rintro k xs t ⟨tuple,src⟩
  exact ⟨setup.totalTerm tuple src,fun _ _ p _ g => setup.graph tuple src p g.1 g.2⟩

theorem equality (tuple : TupleN w D k xs) (src : FormN w L k (equalN w a t)) :
    memberN w H (P (equalN w a t) xs) ↔ ∃ z, Eval w F xs 0 a z ∧ Eval w F xs 0 t z := by
  obtain ⟨ha,ht⟩ := Witness.equalInv src
  obtain ⟨x,hx,e⟩ := setup.totalTerm tuple ha
  obtain ⟨y,hy,f⟩ := setup.totalTerm tuple ht
  obtain ⟨⟨b,d,p⟩,g⟩ := setup.rest _ _ tuple
  obtain ⟨_,u,mu,cu,gu⟩ := readTerm setup.eqs setup.ops tuple p le_rfl ha e
  obtain ⟨_,v,mv,cv,gv⟩ := readTerm setup.eqs setup.ops tuple p le_rfl ht f
  rw [g _ _ p _ src,setup.viaSub src (mu.equal mv),onRight (replacementN setup.eqs) cu cv gv,
    outputsRelated (replacementN setup.eqs) cu gu,relatedIff setup.dom setup.eqs hx hy]
  constructor
  · rintro rfl
    exact ⟨_,e,f⟩
  rintro ⟨_,p,q⟩
  exact (evalUnique setup.dom setup.interp tuple ha e p).trans
    (evalUnique setup.dom setup.interp tuple ht q f)

omit setup in
theorem atomParts {f : N} (src : FormN w L k (atomN w f t)) :
    ∃ j, letterN w L 1 f j ∧ ListAt w L k j t := by
  rcases (formEq L k 0 _).mp src with ⟨_,_,_,_,_,_,e,g,h⟩|⟨_,_,_,_,e,_⟩|
    ⟨_,_,e,_⟩|⟨_,_,_,_,e,_⟩|⟨_,_,_,_,e,_⟩
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact ⟨_,g,h⟩
  · exact (Witness.diffTag (i := 2) (j := 3) (by decide) e).elim
  · exact (Witness.diffTag (i := 2) (j := 4) (by decide) e).elim
  · rw [Witness.impPair] at e
    exact (Witness.diffTag (i := 2) (j := 5) (by decide) e).elim
  exact (Witness.diffTag (i := 2) (j := 6) (by decide) e).elim

theorem atom {f : N} (tuple : TupleN w D k xs) (src : FormN w L k (atomN w f t)) :
    memberN w H (P (atomN w f t) xs) ↔ ∃ vs, Eval w F xs 1 t vs ∧ memberN w J (P f vs) := by
  obtain ⟨j,g,mt⟩ := atomParts src
  obtain ⟨⟨b,d,p⟩,h⟩ := setup.rest _ _ tuple
  have total := valueTotal setup.dom setup.interp tuple (.inr rfl) mt
  obtain ⟨_,vs,_,e⟩ := total.resolve_left (fun ne =>
    absurd (tagInj (tagOne.trans ne.1.symm)) (by decide))
  obtain ⟨a,c,K,m,v,l⟩ := readList setup.eqs setup.ops tuple p mt e
  rw [h _ _ p _ src,setup.viaSub src (m.atom g),l.relation (replacementN setup.eqs) g,
    ← setup.rel f vs c v]
  refine ⟨fun m => ⟨vs,e,m⟩,?_⟩
  rintro ⟨u,i,o⟩
  rwa [listUnique setup.dom setup.interp tuple mt i e] at o

theorem negation (tuple : TupleN w D k xs) (src : FormN w L k (negN w a)) :
    memberN w H (P (negN w a) xs) ↔ ¬memberN w H (P a xs) := by
  obtain ⟨⟨b,d,p⟩,h⟩ := setup.rest _ _ tuple
  have f : FormN w L k a := Witness.negInv src
  rw [h _ _ p _ src,h _ _ p _ f]
  exact (decisionsBoolean setup.commit setup.tab f f b d).1

theorem implication (tuple : TupleN w D k xs) (src : FormN w L k (impN w a t)) :
    memberN w H (P (impN w a t) xs) ↔ (memberN w H (P a xs) → memberN w H (P t xs)) := by
  obtain ⟨⟨b,d,p⟩,h⟩ := setup.rest _ _ tuple
  obtain ⟨f,g⟩ := Witness.impInv src
  rw [h _ _ p _ src,h _ _ p _ f,h _ _ p _ g]
  exact (decisionsBoolean setup.commit setup.tab f g b d).2
end Setup
end Substitute
namespace Assembly
open RMModelData (theoryP coveringP)
open RMPrincipal (commitments)
open RMDecisions (table)
open Assign (recordSet)
local notation "D₀" => Derives RCA0

theorem bindSet {p q r : Formula} {u : Nat} (fresh : u ∉ p.fs)
    (step : D₀ (.imp (.conj p q) r)) : D₀ (.imp p (.imp (.exSet u q) (.exSet u r))) := by
  apply flipD
  apply Transport.eliminateGraph (by simp [Formula.exSet,Formula.fs,fresh])
  apply prove
  intro W s
  rw [sImp,sImp]
  intro h g
  exact (sImp ..).mp (sound W s (introduceSet u r))
    ((sImp ..).mp (sound W s step) ((sAnd ..).mpr ⟨g,h⟩))

theorem useSet {p q r : Formula} {u : Nat} (ex : D₀ (.exSet u q))
    (fresh : u ∉ p.fs) (step : D₀ (.imp (.conj p q) r)) : D₀ (.imp p (.exSet u r)) :=
  applyD (bindSet fresh step) (liftD _ ex)

theorem readFS (s t i z : Tm) : (RMRecords.read s t i z).fs = ∅ := by
  simp [RMRecords.read,residue,boundedEx,division,Formula.ex,Formula.conj,Formula.fs,
    show ∀ x y, (comparison false x y).fs = ∅ from fun _ _ => rfl,
    show ∀ x y, (TwoSort.le x y).fs = ∅ from fun _ _ => rfl,
    show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]

set_option maxHeartbeats 4500000
section Support
theorem ltFS (x y : Tm) : (TwoSort.lt x y).fs = ∅ := rfl
attribute [local simp] readFS ltFS Formula.ex Formula.fs Formula.conj Formula.iff
    Formula.disj RMModelData.someNum RMModelData.every RMModelData.both
    RMModelData.either RMModelData.entails RMModelData.equiv RMModelData.no
    RMModelData.eq RMModelData.below RMModelData.has RMModelData.reads
    RMModelData.trace RMModelData.letter RMModelData.languageP RMModelData.matchVar
    RMModelData.absent RMModelData.syntaxStep RMModelData.checked
    RMModelData.anyName RMModelData.form RMModelData.inst RMModelData.taut
    RMModelData.derivesP RMModelData.theoryP RMModelData.closureP RMModelData.belongs
    RMModelData.consistentP RMModelData.impliesP RMModelData.isolatesP RMSyntax.each
    RMSyntax.pass RMSyntax.substP RMSyntax.validInput RMPrincipal.listed
    RMPrincipal.scheduled RMPrincipal.commitments RMDecisions.named RMDecisions.decision
    RMDecisions.sameName RMDecisions.agreement RMDecisions.boolean RMDecisions.equality
    RMDecisions.instances RMDecisions.scheduledWitnesses RMDecisions.table leastName
    quotientDomain variableList output functions
    relations

theorem theoryFresh {L T X : Nat} (hL : X ≠ L) (hT : X ≠ T) :
    X ∉ (theoryP L T 0).fs := by
  simp (config := {maxSteps := 500000}) [hL,hT]

theorem commitsFresh {L T I G X : Nat} (hL : X ≠ L) (hT : X ≠ T) (hI : X ≠ I) (hG : X ≠ G) :
    X ∉ (commitments L T I G 0).fs := by
  simp (config := {maxSteps := 500000}) [hL,hT,hI,hG]

theorem tableFresh {L T G U X : Nat} (hL : X ≠ L) (hT : X ≠ T) (hG : X ≠ G) (hU : X ≠ U) :
    X ∉ (table L T G U 0).fs := by
  simp (config := {maxSteps := 500000}) [hL,hT,hG,hU]

theorem domainFresh {U D X : Nat} (hU : X ≠ U) (hD : X ≠ D) :
    X ∉ (quotientDomain U D 0).fs := by
  simp (config := {maxSteps := 500000}) [hU,hD]

theorem funFresh {U D F X : Nat} (hU : X ≠ U) (hD : X ≠ D) (hF : X ≠ F) :
    X ∉ (functions U D F 0).fs := by
  simp (config := {maxSteps := 500000}) [hU,hD,hF]

theorem relFresh {U J X : Nat} (hU : X ≠ U) (hJ : X ≠ J) :
    X ∉ (relations U J 0).fs := by
  simp (config := {maxSteps := 500000}) [hU,hJ]

end Support

theorem freshBoth {u : Nat} {a b : Formula} (h : u ∉ a.fs) (g : u ∉ b.fs) :
    u ∉ (a.conj b).fs := by simp [Formula.conj,Formula.fs,h,g]

def context (L T I G U : Nat) :=
  Formula.conj (.conj (theoryP L T 0) (commitments L T I G 0)) (table L T G U 0)

def data (L T I G U : Nat) :=
  Formula.conj (.conj (.conj (.conj (context L T I G U)
    (quotientDomain U (U+1) 0)) (functions U (U+1) (U+2) 0))
      (relations U (U+3) 0)) (recordSet U (U+1) (U+4) 0)

theorem build {L T I G U : Nat} {out : Formula} (l : L < U) (t : T < U)
    (i : I < U) (g : G < U) (step : D₀ (.imp (data L T I G U) out)) :
    D₀ (.imp (context L T I G U)
      (.exSet (U+1) (.exSet (U+2) (.exSet (U+3) (.exSet (U+4) out))))) := by
  have f (j : Nat) (h : U < j) : j ∉ (context L T I G U).fs :=
    freshBoth (freshBoth (theoryFresh (l.trans h).ne' (t.trans h).ne')
      (commitsFresh (l.trans h).ne' (t.trans h).ne' (i.trans h).ne' (g.trans h).ne'))
      (tableFresh (l.trans h).ne' (t.trans h).ne' (g.trans h).ne' h.ne')
  have sub : D₀ (.imp (context L T I G U) (.exSet (U+1) (quotientDomain U (U+1) 0))) := by
    apply prove
    intro W s
    rw [sImp]
    intro h
    exact ((sAnd ..).mp ((sImp ..).mp (sound W s
      (withDomain L T G U (U+1) (by omega) (by omega))) ((sAnd ..).mp h).2)).2
  refine applyD (bindSet (f _ (by omega)) ?_) sub
  refine useSet (functionSet (J := U+2) (D := U+1) (U := U) (by omega) (by omega))
    (freshBoth (f _ (by omega)) (domainFresh (by omega) (by omega))) ?_
  refine useSet (relationSet (J := U+3) (U := U) (by omega))
    (freshBoth (freshBoth (f _ (by omega)) (domainFresh (by omega) (by omega)))
      (funFresh (by omega) (by omega) (by omega))) ?_
  exact useSet (Assign.satisfactionSet (J := U+4) (U := U) (by omega) (U+1))
    (freshBoth (freshBoth (freshBoth (f _ (by omega)) (domainFresh (by omega) (by omega)))
      (funFresh (by omega) (by omega) (by omega))) (relFresh (by omega) (by omega))) step

def statement (L T I : Nat) (out : Formula) :=
  let G := max L (max T I) + 1
  let U := G+1
  D₀ (.imp ((RMModelData.both (theoryP L T) (coveringP L T I)) 0)
    (.exSet G (.conj (commitments L T I G 0)
      (.exSet U (.conj (table L T G U 0)
        (.exSet (U+1) (.exSet (U+2) (.exSet (U+3) (.exSet (U+4) out)))))))))

theorem assemble (dec : RMDecisions.Expected.decisions) (L T I : Nat) {out : Formula}
    (step : let G := max L (max T I) + 1
            D₀ (.imp (data L T I G (G+1)) out)) : statement L T I out := by
  let G := max L (max T I) + 1
  let U := G+1
  let p := theoryP L T 0
  let q := commitments L T I G 0
  let a := table L T G U 0
  let z := Formula.exSet (U+1) (.exSet (U+2) (.exSet (U+3) (.exSet (U+4) out)))
  have hp : G ∉ p.fs := theoryFresh (by unfold G; omega) (by unfold G; omega)
  have hq : U ∉ (p.conj q).fs := freshBoth (theoryFresh (by unfold U G; omega)
    (by unfold U G; omega)) (commitsFresh (by unfold U G; omega) (by unfold U G; omega)
      (by unfold U G; omega) (by unfold U; omega))
  have inner : D₀ (.imp (.conj (p.conj q) a) (a.conj z)) := by
    have b := build (L := L) (T := T) (I := I) (G := G) (U := U)
      (by unfold U G; omega) (by unfold U G; omega) (by unfold U G; omega) (by unfold U; omega) step
    apply prove
    intro W s
    rw [sImp]
    exact fun h => (sAnd ..).mpr ⟨((sAnd ..).mp h).2,(sImp ..).mp (sound W s b) h⟩
  have outer : D₀ (.imp (.conj p (.conj q (.exSet U a))) (.conj q (.exSet U (a.conj z)))) := by
    apply prove
    intro W s
    rw [sImp,sAnd,sAnd,sAnd]
    rintro ⟨th,c,t⟩
    have k := (sImp ..).mp (sound W s (bindSet hq inner)) ((sAnd ..).mpr ⟨th,c⟩)
    exact ⟨c,(sImp ..).mp k t⟩
  apply applyD _ (dec L T I)
  exact composeD (bindSet hp outer) (by
    apply prove
    intro W s
    rw [sImp,RMModelData.both,sAnd]
    exact And.left)

open RMModelData (every holds entails both has form tupleP equiv no negCode impCode)
def booleans (L D J : Nat) :=
  every fun k => every fun a => every fun xs => entails (both (form L k a) (tupleP D k xs))
    (both (equiv (holds J (negCode a) xs) (no (holds J a xs)))
      (every fun b => entails (form L k b)
        (equiv (holds J (impCode a b) xs) (entails (holds J a xs) (holds J b xs)))))

theorem booleanTruth {L T I G D J : Nat}
    (c : S w r (commitments L T I G 0)) (tab : S w r (table L T G U 0))
    (rest : S w r (restriction L U D J 0)) : S w r (booleans L D J 0) := by
  have h := (Assign.restrictedV (r := r) (n := 0) (L := L) (U := U) (D := D) (J := J)).mp rest
  apply discharge (allV fun _ => allV fun a => allV fun xs =>
    impV (andV (formV ((Value.var.up a).up xs) (Value.var.up xs))
      (tupleV ((Value.var.up a).up xs) .var))
      (andV (iffV (memV ((Value.var.up xs).neg.pair .var))
        (negV (memV ((Value.var.up xs).pair .var))))
        (allV fun b => impV (formV (((Value.var.up a).up xs).up b) .var)
          (iffV (memV ((((Value.var.up xs).up b).imp .var).pair (Value.var.up b)))
            (impV (memV (((Value.var.up xs).up b).pair (Value.var.up b)))
              (memV (Value.var.pair (Value.var.up b))))))))
  rintro k a xs ⟨f,t⟩
  obtain ⟨⟨b,d,p⟩,u⟩ := h k xs t
  have v := u b d p
  constructor
  · rw [v _ (CheckN.neg f),v _ f]
    exact (decisionsBoolean c tab f f b d).1
  intro z g
  rw [v _ (CheckN.imp f g),v _ f,v _ g]
  exact (decisionsBoolean c tab f g b d).2

def sentences (L T J : Nat) := every fun a => entails (has T a)
  (both (form L Arithmetic.zero a) (holds J a Arithmetic.zero))

theorem sentenceTruth {L T I G D J : Nat} (th : S w r (theoryP L T 0))
    (c : S w r (commitments L T I G 0)) (tab : S w r (table L T G U 0))
    (rest : S w r (restriction L U D J 0)) : S w r (sentences L T J 0) := by
  have t := ((theoryV (r := r) (n := 0) (L := L) (T := T)).mp th).2
  obtain ⟨p,m,hp⟩ := stageForm c 0
  apply discharge (allV fun _ => impV (memV .var)
    (andV (formV .zero .var) (memV (Value.var.pair .zero))))
  intro z hz
  exact ⟨(t z).1 hz,restrictedEmpty rest ((t z).1 hz) ((stageAgreement tab).sentence t m hp hz)⟩

def constructed (L T U D F R J : Nat) :=
  both (quotientDomain U D) (both (interpretation L U D F R) (both (RMModelData.structureP L D F)
    (both (restriction L U D J) (both (booleans L D J) (sentences L T J)))))

theorem construction (L T I G U : Nat) :
    D₀ (.imp (data L T I G U) (constructed L T U (U+1) (U+2) (U+3) (U+4) 0)) := by
  apply prove
  intro W s
  simp only [data,context,sImp,sAnd]
  rintro ⟨⟨⟨⟨⟨⟨th,c⟩,tab⟩,q⟩,f⟩,j⟩,st⟩
  have interp := sound W s (interpretGraphs L T I G U (U+1) (U+2) (U+3))
  have str := sound W s (structureOfInterpretation L U (U+1) (U+2) (U+3))
  have rst := sound W s (Assign.restrictionOfStored L T I G U (U+1) (U+4))
  simp only [sImp] at interp str rst
  have a := interp th c tab q f j
  have b := rst c tab st
  exact (sAnd ..).mpr ⟨q,(sAnd ..).mpr ⟨a,(sAnd ..).mpr
    ⟨str ((sAnd ..).mp th).1 q a,(sAnd ..).mpr ⟨b,(sAnd ..).mpr
      ⟨booleanTruth c tab b,sentenceTruth th c tab b⟩⟩⟩⟩⟩

theorem construction_conditional (dec : RMDecisions.Expected.decisions) (L T I : Nat) :
    let U := max L (max T I) + 2
    statement L T I (constructed L T U (U+1) (U+2) (U+3) (U+4) 0) :=
  assemble dec L T I (construction L T I _ _)

open Evaluation Substitute
open RMModelData (eq atomCode allCode equalityCode evalP updateP)

def remaining (D J : Nat) (k a xs : Tm) :=
  every fun i => every fun u => entails (eq a (allCode i u))
    (equiv (holds J a xs) (every fun x => entails (has D x)
      (every fun ys => entails (updateP D k xs i x ys) (holds J u ys))))

def verifiedClauses (F R J : Nat) (a xs : Tm) :=
  both (every fun i => every fun ts => entails (eq a (atomCode i ts))
      (equiv (holds J a xs) (RMModelData.someNum fun vs =>
        both (evalP F xs one ts vs) (has R (pair i vs)))))
    (both (every fun t => every fun u => entails (eq a (equalityCode t u))
      (equiv (holds J a xs) (RMModelData.someNum fun z =>
        both (evalP F xs Arithmetic.zero t z) (evalP F xs Arithmetic.zero u z))))
    (both (every fun u => entails (eq a (negCode u))
      (equiv (holds J a xs) (no (holds J u xs))))
    (every fun u => every fun t => entails (eq a (impCode u t))
      (equiv (holds J a xs) (entails (holds J u xs) (holds J t xs))))))

def verified (L D F R J : Nat) := every fun k => every fun a => every fun xs =>
  entails (both (form L k a) (tupleP D k xs)) (verifiedClauses F R J a xs)

variable {L T I G D F R J : Nat}

theorem verify (g : Setup w r L T I G U D F R J) : S w r (verified L D F R J 0) := by
  unfold verified
  refine Bridge.discharge (w := w) (r := r) (n := 0) (p := verified L D F R J)
    (Q := ∀ k a xs, FormN w L k a ∧ TupleN w D k xs →
      (∀ i ts, a = atomN w i ts →
        (memberN w J (P a xs) ↔ ∃ vs, Eval w F xs 1 ts vs ∧ memberN w R (P i vs))) ∧
      (∀ t u, a = equalN w t u →
        (memberN w J (P a xs) ↔ ∃ z, Eval w F xs 0 t z ∧ Eval w F xs 0 u z)) ∧
      (∀ u, a = negN w u → (memberN w J (P a xs) ↔ ¬memberN w J (P u xs))) ∧
      (∀ u t, a = impN w u t → (memberN w J (P a xs) ↔
        (memberN w J (P u xs) → memberN w J (P t xs))))) ?_ ?_
  · unfold verified verifiedClauses
    apply allV
    intro k
    apply allV
    intro a
    apply allV
    intro xs
    have A := (Value.var (r := update r 0 k) (n := 1) (x := a)).up xs
    have X := Value.var (r := update (update r 0 k) 1 a) (n := 2) (x := xs)
    apply impV (andV (formV ((Value.var.up a).up xs) A) (tupleV ((Value.var.up a).up xs) X))
    apply andV
    · exact allV fun i => allV fun ts => impV
        (eqV ((A.up i).up ts) ((Value.var.up ts).atom .var))
        (iffV (memV (((A.up i).up ts).pair ((X.up i).up ts))) (exV fun vs =>
          andV (evalV (((X.up i).up ts).up vs) .one (Value.var.up vs) .var)
            (memV (((Value.var.up ts).up vs).pair .var))))
    apply andV
    · exact allV fun t => allV fun u => impV
        (eqV ((A.up t).up u) ((Value.var.up u).equal .var))
        (iffV (memV (((A.up t).up u).pair ((X.up t).up u))) (exV fun z =>
          andV (evalV (((X.up t).up u).up z) .zero ((Value.var.up u).up z) .var)
            (evalV (((X.up t).up u).up z) .zero (Value.var.up z) .var)))
    exact andV (allV fun u => impV (eqV (A.up u) Value.var.neg)
        (iffV (memV ((A.up u).pair (X.up u))) (negV (memV (Value.var.pair (X.up u))))))
      (allV fun u => allV fun t => impV (eqV ((A.up u).up t) ((Value.var.up t).imp .var))
        (iffV (memV (((A.up u).up t).pair ((X.up u).up t)))
          (impV (memV ((Value.var.up t).pair ((X.up u).up t)))
            (memV (Value.var.pair ((X.up u).up t))))))
  rintro k a xs ⟨p,t⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ _ rfl; exact g.atom t p
  · rintro _ _ rfl; exact g.equality t p
  · rintro _ rfl; exact g.negation t p
  rintro _ _ rfl; exact g.implication t p

theorem setupOfData (h : S w r (data L T I G U)) :
    Setup w r L T I G U (U+1) (U+2) (U+3) (U+4) := by
  have base := (sImp ..).mp (sound w r (construction L T I G U)) h
  simp only [data,context,sAnd] at h
  obtain ⟨⟨⟨⟨⟨⟨_,c⟩,tab⟩,q⟩,f⟩,j⟩,_⟩ := h
  have a := ((sAnd ..).mp base).2
  have interp := ((sAnd ..).mp a).1
  have rest := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp a).2).2).1
  refine ⟨c,tab,(domainV (r := r) (n := 0)).mp q,interp,
    (operationsV (r := r) (n := 0)).mp f,?_,(Assign.restrictedV (r := r) (n := 0)).mp rest⟩
  have rv : View w r 0 (relations U (U+3)) (∀ f xs ts, Vars w xs ts →
      (memberN w (U+3) (P f xs) ↔ affirms w U (atomN w f ts))) :=
    allV fun _ => allV fun xs => allV fun ts => impV (varsV (Value.var.up ts) .var)
      (iffV (memV (((Value.var.up xs).up ts).pair (Value.var.up ts)))
        (namedV (((Value.var.up xs).up ts).atom .var)))
  exact rv.mp j

theorem atomicClauses_conditional (dec : RMDecisions.Expected.decisions) (L T I : Nat) :
    let U := max L (max T I) + 2
    statement L T I (.conj (constructed L T U (U+1) (U+2) (U+3) (U+4) 0)
      (.conj (termGraphs L U (U+1) (U+2) 0) (verified L (U+1) (U+2) (U+3) (U+4) 0))) := by
  intro U
  apply assemble dec L T I
  apply prove
  intro W s
  rw [sImp,sAnd,sAnd]
  intro h
  have setup := setupOfData h
  exact ⟨(sImp ..).mp (sound W s (construction L T I _ _)) h,setup.graphs,verify setup⟩

open Assign (Access accessV)

def UpdateN (w : World) (D : Nat) (k xs i x ys : w.Num) :=
  ((i < k ∧ TupleN w D k ys) ∨ (¬i < k ∧ TupleN w D (i+1) ys)) ∧
    Access w ys i x ∧ ∀ j, j < k ∧ j ≠ i → ∃ y, Access w xs j y ∧ Access w ys j y

theorem updateV {n : Nat} {a b c d e : Tm} {k xs i x ys : N}
    (K : Value w r n a k) (X : Value w r n b xs) (I' : Value w r n c i)
    (Z : Value w r n d x) (Y : Value w r n e ys) :
    View w r n (updateP D a b c d e) (UpdateN w D k xs i x ys) :=
  andV (orV (andV (ltV I' K) (tupleV K Y)) (andV (negV (ltV I' K)) (tupleV I'.succ Y)))
    (andV (accessV Y I' Z) (allV fun j => impV
      (andV (ltV .var (K.up j)) (negV (eqV .var (I'.up j))))
      (exV fun y => andV (accessV ((X.up j).up y) (Value.var.up y) .var)
        (accessV ((Y.up j).up y) (Value.var.up y) .var))))

def Universal (w : World) (L D J : Nat) :=
  ∀ k xs i u, FormN w L k (allN w i u) → TupleN w D k xs →
    (memberN w J (pairN w (allN w i u) xs) ↔
      ∀ x, memberN w D x → ∀ ys, UpdateN w D k xs i x ys → memberN w J (pairN w u ys))

theorem remainingV {n : Nat} {a b c : Tm} {k t xs : N}
    (K : Value w r n a k) (A : Value w r n b t) (X : Value w r n c xs) :
    View w r n (remaining D J a b c)
      (∀ i u, t = allN w i u → (memberN w J (P t xs) ↔
        ∀ x, memberN w D x → ∀ ys, UpdateN w D k xs i x ys → memberN w J (P u ys))) :=
  allV fun i => allV fun u => impV (eqV ((A.up i).up u) (Value.all (Value.var.up u) .var))
    (iffV (memV (((A.up i).up u).pair ((X.up i).up u))) (allV fun x =>
      impV (memV .var) (allV fun ys => impV
        (updateV ((((K.up i).up u).up x).up ys) ((((X.up i).up u).up x).up ys)
          (((Value.var.up u).up x).up ys) (Value.var.up ys) .var)
        (memV (((Value.var.up x).up ys).pair .var)))))

theorem realization_iff (h : S w r (data L T I G U)) :
    S w r (realization L T U (U+1) (U+2) (U+3) (U+4) 0) ↔ Universal w L (U+1) (U+4) := by
  have setup := setupOfData h
  have base := (sImp ..).mp (sound w r (construction L T I G U)) h
  have v := verify setup
  unfold constructed both at base
  simp only [sAnd] at base
  obtain ⟨q,f,str,rst,_,sent⟩ := base
  unfold realization RMModelData.modelP RMModelData.fullP both
  simp only [sAnd]
  constructor
  · intro g k xs i u p t
    have c := g.2.2.2.2.1.2
    have b := (sAll ..).mp ((sAll ..).mp ((sAll ..).mp c k) (allN w i u)) xs
    have z := (sImp ..).mp b ((andV (formV ((Value.var.up (allN w i u)).up xs)
      (Value.var.up xs)) (tupleV ((Value.var.up (allN w i u)).up xs) .var)).mpr ⟨p,t⟩)
    have last := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp z).2).2).2).2
    exact (remainingV ((Value.var.up (allN w i u)).up xs) (Value.var.up xs) .var).mp last i u rfl
  intro univ
  refine ⟨q,f,setup.graphs,rst,⟨str,?_⟩,sent⟩
  apply (sAll ..).mpr
  intro k
  apply (sAll ..).mpr
  intro a
  apply (sAll ..).mpr
  intro xs
  apply (sImp ..).mpr
  intro ht
  have z := (sImp ..).mp ((sAll ..).mp ((sAll ..).mp ((sAll ..).mp v k) a) xs) ht
  obtain ⟨p,t⟩ := (andV (formV ((Value.var.up a).up xs) (Value.var.up xs))
    (tupleV ((Value.var.up a).up xs) .var)).mp ht
  unfold verifiedClauses both at z
  simp only [sAnd] at z
  unfold RMModelData.clauses both
  simp only [sAnd]
  refine ⟨z.1,z.2.1,z.2.2.1,z.2.2.2,?_⟩
  apply (remainingV ((Value.var.up a).up xs) (Value.var.up xs) .var).mpr
  rintro i u rfl
  exact univ k xs i u p t


/-- Build an updated assignment from right to left. The offset m counts
the entries still to be prepended. Outside the old tuple use x for padding. -/
theorem updateExists {k xs i x : N} (t : TupleN w D k xs) (mem : memberN w D x) :
    ∃ ys, UpdateN w D k xs i x ys := by
  let l := max k (i+1)
  let Q := fun n => l < n ∨ ∃ m ys, m+n=l ∧ TupleN w D n ys ∧
    ∀ j < n, (m+j=i ∧ Access w ys j x) ∨ (m+j ≠ i ∧
      (k ≤ m+j ∨ ∃ y, Access w xs (m+j) y ∧ Access w ys j y))
  have pos : Unary w Q := by
    let ρ : Env w := fun j => match j with
      | 0 => l | 1 => k | 2 => i | 3 => xs | _ => x
    have p (j) (h : j < 5) := param ρ h
    refine ⟨ρ,5,?_⟩
    unfold Q
    apply Def.or (Def.lt (p 0 (by decide)) .last)
    iterate 2 apply Def.ex
    apply Def.and (Def.eq (Term.last.up.add Term.last.up.up) (p 0 (by decide)).up.up)
    apply Def.and (tupleDef Term.last.up.up .last)
    apply Def.loop Term.last.up.up
    apply Def.or (Def.and (Def.eq (Term.last.up.up.add .last) (p 2 (by decide)).up.up.up)
      (Assign.accessDef Term.last.up .last (p 4 (by decide)).up.up.up))
    apply Def.and (Def.ne (Term.last.up.up.add .last) (p 2 (by decide)).up.up.up)
    apply Def.or (Def.le (p 1 (by decide)).up.up.up (Term.last.up.up.add .last))
    apply Def.ex
    exact Def.and (Assign.accessDef (p 3 (by decide)).up.up.up.up
      (Term.last.up.up.up.add Term.last.up) .last) (Assign.accessDef Term.last.up.up Term.last.up .last)
  have start : Q 0 := .inr ⟨l,0,add_zero _,emptyTuple _,fun j h => ((w.nn j).not_gt h).elim⟩
  have step : ∀ n, Q n → Q (n+1) := by
    rintro n (lt|⟨m,ys,e,t',f⟩)
    · exact .inl (lt.trans (RMTables.ltNext.mpr le_rfl))
    rcases D03.splitN w m with rfl|⟨u,rfl⟩
    · rw [zero_add] at e
      exact .inl (RMTables.ltNext.mpr e.ge)
    have head : ∃ z, memberN w D z ∧ (u=i ∧ z=x ∨ u≠i ∧ (k ≤ u ∨ Access w xs u z)) := by
      by_cases h : u=i
      · exact ⟨x,mem,.inl ⟨h,rfl⟩⟩
      rcases le_or_gt k u with le|lt
      · exact ⟨x,mem,.inr ⟨h,.inl le⟩⟩
      obtain ⟨z,g,b⟩ := Assign.entries t u lt
      exact ⟨z,b,.inr ⟨h,.inr g⟩⟩
    obtain ⟨z,b,h⟩ := head
    refine .inr ⟨u,P z ys,by rw [← add_assoc,add_right_comm]; exact e,
      Recorded.one tuplePersistent t' (fun _ a => .inr ⟨n,z,ys,b,a,rfl⟩),fun j hj => ?_⟩
    rcases D03.splitN w j with rfl|⟨v,rfl⟩
    · rw [add_zero]
      have a : Access w (P z ys) 0 z := Recorded.zero Assign.accessPersistent fun _ => .inl ⟨ys,rfl⟩
      rcases h with ⟨r,rfl⟩|⟨r,g|g⟩
      · exact .inl ⟨r,a⟩
      · exact .inr ⟨r,.inl g⟩
      exact .inr ⟨r,.inr ⟨z,g,a⟩⟩
    rw [← add_assoc,add_right_comm]
    have pushEntry {y} (a : Access w ys v y) : Access w (P z ys) (v+1) y :=
      Recorded.one Assign.accessPersistent a fun _ d => .inr ⟨v,z,ys,d,rfl⟩
    rcases f v ((add_lt_add_iff_right _).mp hj) with ⟨r,a⟩|⟨r,g|⟨y,g,a⟩⟩
    · exact .inl ⟨r,pushEntry a⟩
    · exact .inr ⟨r,.inl g⟩
    exact .inr ⟨r,.inr ⟨y,g,pushEntry a⟩⟩
  obtain ⟨m,ys,e,g,f⟩ := (Positive.induction pos start step l).resolve_left (lt_irrefl _)
  have mz : m = 0 := add_right_cancel (e.trans (zero_add l).symm)
  simp only [mz,zero_add] at f
  refine ⟨ys,?_,((f i ((w.discrete ..).mp (le_max_right ..))).resolve_right
    (fun h => h.1 rfl)).2,?_⟩
  · by_cases h : i < k
    · exact .inl ⟨h,by rwa [show l = k from max_eq_left ((w.discrete ..).mpr h)] at g⟩
    exact .inr ⟨h,by rwa [show l = i+1 from max_eq_right
      ((le_of_not_gt h).trans (RMTables.ltNext.mpr le_rfl).le)] at g⟩
  rintro j ⟨lt,ne⟩
  exact ((f j (lt.trans_le (le_max_left ..))).resolve_left (fun h => ne h.1)).2.resolve_left lt.not_ge


local notation "E₀" => RMGraphs.entry w

/-- A record update allows an arbitrary choice of padding and any name
equivalent to the new value. -/
def Edited (w : World) (U : Nat) (k i b d y c e : w.Num) :=
  related w U y (RMGraphs.entry w c e i) ∧ ∀ j < k, j ≠ i → RMGraphs.entry w c e j = RMGraphs.entry w b d j

theorem readUpdate {k xs i x ys b d y : N}
    (st : Assign.Stored w U D J) (g : UpdateN w D k xs i x ys)
    (old : ∀ j z, j < k ∧ Access w xs j z → z = E₀ b d j) (rel : related w U y x) :
    ∃ c e, Edited w U k i b d y c e ∧
      ∀ a, memberN w J (P a ys) ↔ decides w U (max k (i+1)) a c e := by
  have t : TupleN w D (max k (i+1)) ys := by
    rcases g.1 with ⟨lt,h⟩|⟨ge,h⟩
    · rwa [max_eq_left ((w.discrete ..).mpr lt)]
    rwa [max_eq_right ((le_of_not_gt ge).trans (RMTables.ltNext.mpr le_rfl).le)]
  obtain ⟨c,e,_,new,v⟩ := st _ _ t
  refine ⟨c,e,⟨?_,?_⟩,v⟩
  · rwa [← new i x ⟨(w.discrete ..).mp (le_max_right ..),g.2.1⟩]
  intro j lt ne
  obtain ⟨z,s,t⟩ := g.2.2 j ⟨lt,ne⟩
  exact (new j z ⟨lt.trans_le (le_max_left ..),t⟩).symm.trans (old j z ⟨lt,s⟩)

/-- Reduce the remaining clause to specialization and counterexamples
for the decision table. -/
theorem universalOfDecisions (st : Assign.Stored w U D J) (dom : DomainN w U D)
    (eqs : S w r (RMDecisions.equality L U 0))
    (specialize : ∀ k i a b d, FormN w L k (allN w i a) →
      decides w U k (allN w i a) b d → ∀ y c e, Edited w U k i b d y c e →
        decides w U (max k (i+1)) a c e)
    (counter : ∀ k i a b d, FormN w L k (allN w i a) →
      ¬decides w U k (allN w i a) b d → ∃ y, ∀ c e, Edited w U k i b d y c e →
        ¬decides w U (max k (i+1)) a c e) : Universal w L D J := by
  intro k xs i a f t
  obtain ⟨b,d,_,old,v⟩ := st _ _ t
  rw [v]
  constructor
  · intro h x _ ys g
    obtain ⟨c,e,p,q⟩ := readUpdate st g old (nameRefl eqs x)
    exact (q a).mpr (specialize k i a b d f h x c e p)
  intro h
  by_contra neg
  obtain ⟨y,bad⟩ := counter k i a b d f neg
  obtain ⟨x,m,r⟩ := dom.2 y
  obtain ⟨ys,g⟩ := updateExists (i := i) t m
  obtain ⟨c,e,p,q⟩ := readUpdate st g old r.1
  exact bad c e p ((q a).mp (h x m ys g))


variable {s a y z : World.Num w}

theorem removeDouble (f : FormN w L (s+1) a) :
    Provable w L T (impN w (allN w s (negN w (negN w a))) (allN w s a)) := by
  have h : FormN w L s (allN w s (negN w (negN w a))) :=
    FormN.bind (CheckN.neg (CheckN.neg f))
  have g := h.openFormula
  have p := f.openFormula
  have spec : Provable w L T (impN w (allN w s (negN w (negN w a))) (negN w (negN w a))) :=
    Recorded.zero hilbertPersistent fun _ =>
      ⟨g.imp p.neg.neg,.inr (.inr (.inl ⟨s,_,_,_,variableTerm L s,CheckN.idInst p.neg.neg s,rfl⟩))⟩
  have undo : Provable w L T (impN w (negN w (negN w a)) a) := by
    apply Provable.taut (p.neg.neg.imp p)
    intro n b d
    rcases p.bits n b d with q|q
    · exact q.negTrue.negFalse.left
    exact q.right
  have h' := h.weaken ((w.discrete s (s+1)).mp le_rfl).le
  have b : FormN w L (s+1) (impN w (allN w s (negN w (negN w a))) a) := CheckN.imp h' f
  have gen := (Provable.trans g p.neg.neg p spec undo).gen b.bind.openFormula
  have r' := g.imp f.bind.openFormula
  exact Provable.mp (Recorded.zero hilbertPersistent fun _ =>
    ⟨gen.checked.imp r',.inr (.inr (.inr (.inl ⟨s,_,a,
      CheckN.mono h (fun _ t => t.ne),rfl⟩)))⟩) gen r'

theorem namedImp {u v : N} (th : TheoryN w L T)
    (c : S w r (commitments L T I G 0)) (tab : S w r (table L T G U 0))
    (f : FormN w L s u) (g : FormN w L s v) (pr : Provable w L T (impN w u v)) :
    affirms w U u → affirms w U v := by
  obtain ⟨p,m,hp⟩ := stageForm c s
  exact (booleanN ((sAnd ..).mp ((sAnd ..).mp tab).2).1 f g).2.mp
    ((stageAgreement tab).proof th m hp (CheckN.imp f g) pr)

theorem namedSpecialize (th : TheoryN w L T)
    (c : S w r (commitments L T I G 0)) (tab : S w r (table L T G U 0))
    (f : FormN w L (s+1) a) (inst : InstN w L s (varN w y) a z) :
    affirms w U (allN w s a) → affirms w U z := by
  obtain ⟨k,g⟩ := instanceBound inst
  apply namedImp th c tab (f.bind.weaken (le_max_left s k)) (g.weaken (le_max_right s k))
  exact Recorded.zero hilbertPersistent fun _ =>
    ⟨f.bind.openFormula.imp g.openFormula,.inr (.inr
      (.inl ⟨s,a,_,z,variableTerm L y,inst,rfl⟩))⟩

theorem namedCounter (th : TheoryN w L T)
    (c : S w r (commitments L T I G 0)) (tab : S w r (table L T G U 0))
    (f : FormN w L (s+1) a) (bad : ¬affirms w U (allN w s a)) :
    ∃ i, ∀ j z, related w U i j → InstN w L s (varN w j) a z → ¬affirms w U z := by
  have boo := ((sAnd ..).mp ((sAnd ..).mp tab).2).1
  have eqs := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp tab).2).2).1
  have insts := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp tab).2).2).2).1
  have h : FormN w L s (allN w s (negN w (negN w a))) :=
    FormN.bind (CheckN.neg (CheckN.neg f))
  have neg := (booleanN boo h h).1.mpr (mt (namedImp th c tab h f.bind (removeDouble f)) bad)
  obtain ⟨i,b,u,v⟩ := instanceWitness (X := s) (A := negN w a) insts (CheckN.neg h) neg
  refine ⟨i,fun j z rel inst yes => ?_⟩
  obtain ⟨k,g⟩ := instanceBound u
  obtain ⟨l,t⟩ := instanceBound inst
  let m := max (max k l) (max (i+1) (j+1))
  have vi : TermAt w L m (varN w i) := nameTerm L ((w.discrete ..).mp
    ((le_max_left ..).trans (le_max_right ..)))
  have vj : TermAt w L m (varN w j) := nameTerm L ((w.discrete ..).mp
    ((le_max_right ..).trans (le_max_right ..)))
  have g' : FormN w L m b := g.weaken ((le_max_left ..).trans (le_max_left ..))
  have t' : FormN w L m z := t.weaken ((le_max_right ..).trans (le_max_left ..))
  have e := replacementN eqs m s _ _ _ _ _
    ⟨termEqForm vi vj,g',CheckN.neg t',u,inst.neg,rel⟩
  exact (booleanN boo t' t').1.mp (e.mp v) yes


/-- The required compatibility of simultaneous substitution and opening a
binder. The fresh index s and open body u are chosen before the update.
The final instance z may depend on every entry of the updated record. -/
def Opening (w : World) (L U : Nat) :=
  ∀ k i a b d, FormN w L k (allN w i a) →
    ∃ s u, FormN w L (s+1) u ∧
      (decides w U k (allN w i a) b d ↔ affirms w U (allN w s u)) ∧
      ∀ y c e, Edited w U k i b d y c e →
        ∃ z, InstN w L s (varN w (RMGraphs.entry w c e i)) u z ∧
          (decides w U (max k (i+1)) a c e ↔ affirms w U z)

theorem realizationOfOpening (h : S w r (data L T I G U)) (op : Opening w L U) :
    S w r (realization L T U (U+1) (U+2) (U+3) (U+4) 0) := by
  have g := setupOfData h
  have st := (Assign.storedV (r := r) (n := 0)).mp ((sAnd ..).mp h).2
  have th := (theoryV (r := r) (n := 0) (L := L) (T := T)).mp
    ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp
      ((sAnd ..).mp ((sAnd ..).mp h).1).1).1).1).1).1
  apply (realization_iff h).mpr
  apply universalOfDecisions st g.dom g.eqs
  · intro k i a b d f yes y c e edit
    obtain ⟨s,u,p,v,t⟩ := op k i a b d f
    obtain ⟨z,inst,eq⟩ := t y c e edit
    exact eq.mpr (namedSpecialize th.2 g.commit g.tab p inst (v.mp yes))
  intro k i a b d f no
  obtain ⟨s,u,p,v,t⟩ := op k i a b d f
  obtain ⟨y,bad⟩ := namedCounter th.2 g.commit g.tab p (mt v.mpr no)
  refine ⟨y,fun c e edit yes => ?_⟩
  obtain ⟨z,inst,eq⟩ := t y c e edit
  exact bad _ z edit.1 inst (eq.mp yes)


namespace Renamings
open RMModelData (languageP)
open RMTruthRename (RenameN SlotsN OpenedN Agreement slotsV openedV renameV compareN)
open RMTruthBinder (opening)

private theorem takePass (pass : RMTruthPass.Expected.passRename)
    (lang : S w r (languageP L 0)) (k l b d a : N) (v : ValidN (w := w) L k l b d a) :
    ∃ z, SubN (w := w) L k l b d a z ∧ RenameN w L (SlotsN k b d) a z := by
  have h := (sImp ..).mp (sound w r (pass L)) lang
  simp only [every,sAll] at h
  obtain ⟨z,t⟩ := (sEx ..).mp ((sImp ..).mp (h k l b d a)
    ((validView ((((Value.var.up l).up b).up d).up a)
      (((Value.var.up b).up d).up a) ((Value.var.up d).up a) (Value.var.up a) .var).mpr v))
  obtain ⟨sub,ren⟩ := (sAnd ..).mp t
  refine ⟨z,(subView ?_ ?_ ?_ ?_ ?_ ?_).mp sub,(renameV (slotsV ?_ ?_ ?_) ?_ ?_).mp ren⟩
  all_goals repeat first | exact Value.var | apply Value.up

private def OpenedAt (w : World) (L : Nat) (k i a b d m : w.Num) :=
  FormN w L m a ∧ ∃ s u, b < s ∧ FormN w L (s+1) u ∧
    RenameN w L (SlotsN k b d) (allN w i a) (allN w s u) ∧
    RenameN w L (OpenedN k i b d s) a u

private theorem unpack {n : Nat} {k i a b d m : Tm} {K X A B D' M : N}
    (h : S w r (opening L k i a b d m n))
    (vk : Value w r n k K) (vi : Value w r n i X) (va : Value w r n a A)
    (vb : Value w r n b B) (vd : Value w r n d D') (vm : Value w r n m M) :
    OpenedAt w L K X A B D' M := by
  obtain ⟨frm,g⟩ := (sAnd ..).mp h
  obtain ⟨s,hs⟩ := (sEx ..).mp g
  obtain ⟨u,hu⟩ := (sEx ..).mp hs
  obtain ⟨lt,rest⟩ := (sAnd ..).mp hu
  obtain ⟨out,both'⟩ := (sAnd ..).mp rest
  obtain ⟨left,right⟩ := (sAnd ..).mp both'
  have k' := (vk.up s).up u
  have b' := (vb.up s).up u
  have d' := (vd.up s).up u
  have i' := (vi.up s).up u
  have a' := (va.up s).up u
  exact ⟨(formV vm va).mp frm,s,u,(ltV b' (Value.var.up u)).mp lt,
    (formV (Value.var.up u).succ .var).mp out,
    (renameV (slotsV k' b' d') (i'.all a') ((Value.var.up u).all .var)).mp left,
    (renameV (openedV k' i' b' d' (Value.var.up u)) a' .var).mp right⟩

private theorem takeBinder (binder : RMTruthBinder.Expected.openRename)
    (lang : S w r (languageP L 0)) (k i a b d : N) (f : FormN w L k (allN w i a)) :
    OpenedAt w L k i a b d (max k (i+1)) := by
  have h := (sImp ..).mp (sound w r (binder L)) lang
  simp only [every,sAll] at h
  obtain ⟨small,big⟩ := (sAnd ..).mp ((sImp ..).mp (h k i a b d)
    ((formV ((((Value.var.up i).up a).up b).up d)
      ((((Value.var.up a).up b).up d).all ((Value.var.up b).up d))).mpr f))
  by_cases e : i < k
  · rw [max_eq_left ((w.discrete ..).mpr e)]
    refine unpack ((sImp ..).mp small ((ltV ?_ ?_).mpr e)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals repeat first | exact Value.var | apply Value.up
  rw [max_eq_right ((le_of_not_gt e).trans (RMTables.ltNext.mpr le_rfl).le)]
  refine unpack ((sImp ..).mp big ((negV (ltV ?_ ?_)).mpr e)) ?_ ?_ ?_ ?_ ?_ (Value.succ ?_)
  all_goals repeat first | exact Value.var | apply Value.up

/-- Both quantified outputs use the same lookup. The comparison using
0 for both indices allows arbitrary choices of bound variables. -/
private theorem sameMap (k b d : N) : Agreement (SlotsN k b d) (SlotsN k b d) 0 0 := by
  rintro x p q ⟨⟨_,hp⟩,⟨_,hq⟩⟩
  have e := hq.trans hp.symm
  by_cases h : p = 0
  · exact .inl ⟨h,e.trans h⟩
  exact .inr ⟨h,e⟩

/-- Only old slots other than i have to be preserved. There is no test
on the other entries added when the tuple is extended. -/
private theorem updatedMap {k i b d s y c e : N}
    (lt : b < s) (edit : Edited w U k i b d y c e) :
    Agreement (OpenedN k i b d s) (SlotsN (max k (i+1)) c e) s (E₀ c e i) := by
  rintro x p q ⟨h,_,rfl⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,hk,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨((remEntry w b d x).le.trans_lt lt).ne,edit.2 x hk ne⟩

/-- Take the output shared by the pass and the trace, at a stage which
contains every entry of the record. -/
private theorem namedPass (pass : RMTruthPass.Expected.passRename)
    (lang : S w r (languageP L 0)) (com : S w r (commitments L T I G 0))
    (tab : S w r (table L T G U 0)) {k a : N} (b d : N) (src : FormN w L k a) :
    ∃ z, RenameN w L (SlotsN k b d) a z ∧ FormN w L (b+1) z ∧
      (decides w U k a b d ↔ affirms w U z) := by
  have valid : ValidN (w := w) L k (b+1) b d a :=
    ⟨src,fun j _ => RMTables.ltNext.mpr (remEntry w b d j).le⟩
  obtain ⟨z,sub,ren⟩ := takePass pass lang _ _ _ _ _ valid
  obtain ⟨p,mem,_⟩ := stageForm com (b+1)
  exact ⟨z,ren,((stageAgreement tab _ p mem).2 k a b d valid).2 z sub⟩

/-- Choose the fresh index and body once. Comparing the two renamings
of the quantified formula identifies the named decision, even at arity
zero. Comparing the opened body with each new pass then specializes
that same body to the updated assignment. -/
theorem openingOfRenamings (binder : RMTruthBinder.Expected.openRename)
    (pass : RMTruthPass.Expected.passRename)
    (h : S w r (data L T I G U)) : Opening w L U := by
  have g := setupOfData h
  have lang : S w r (languageP L 0) := by
    simp only [data,context,sAnd] at h
    exact ((sAnd ..).mp h.1.1.1.1.1.1).1
  have un := Witness.arity lang
  intro k i a b d f
  obtain ⟨fa,s,u,lt,fu,quant,body⟩ := takeBinder binder lang k i a b d f
  obtain ⟨z,plain,fz,dz⟩ := namedPass pass lang g.commit g.tab b d f
  have inst := compareN un plain quant (sameMap k b d)
  have eqv := (replacementN g.eqs).uniqueInstance (nameRefl g.eqs 0) (CheckN.idInst fz 0) inst
  refine ⟨s,u,fu,dz.trans eqv,?_⟩
  intro y c e edit
  obtain ⟨t,other,_,dt⟩ := namedPass pass lang g.commit g.tab c e fa
  exact ⟨t,compareN un body other (updatedMap lt edit),dt⟩

end Renamings
end Assembly

theorem truth_conditional (dec : RMDecisions.Expected.decisions)
    (binder : RMTruthBinder.Expected.openRename) (pass : RMTruthPass.Expected.passRename) :
    Expected.truth := by
  intro L T I
  let U := max L (max T I) + 2
  apply Assembly.assemble dec L T I
    (out := realization L T U (U+1) (U+2) (U+3) (U+4) 0)
  apply prove
  intro W r
  rw [sImp]
  intro h
  exact Assembly.realizationOfOpening h (Assembly.Renamings.openingOfRenamings binder pass h)

end
end PC2D1.FND05.RMTruth

theorem _root_.«PC2D1».«FND05».«RMTruth».«truth» : _root_.«PC2D1».«FND05».«RMTruth».«Expected».«truth» :=
  @_root_.«PC2D1».«FND05».«RMTruth».«truth_conditional» (@_root_.«PC2D1».«FND05».«RMDecisions».«decisions») (@_root_.«PC2D1».«FND05».«RMTruthBinder».«openRename») (@_root_.«PC2D1».«FND05».«RMTruthPass».«passRename»)
