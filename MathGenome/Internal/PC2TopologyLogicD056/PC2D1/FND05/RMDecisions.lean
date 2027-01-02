import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMDecisions
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMDecisionCoherence
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMDecisionOpening
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMPrincipal

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMDecisionCoherence
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMDecisionOpening
/-! FND05-D03-14. Decisions on the names of principal commitments.

The two columns use different bounds. For a formula already on the names
use its code plus one. For a simultaneous substitution use one more than
the dividend of the argument record. Both bounds are internal numbers.
The tests query the given theory on universal closures.

The proof uses Henkin worlds for the derivability calculus of RCA₀.
All decisions about the object theory T use its sentence set. The
comprehension in constructAll produces both columns together. -/

namespace PC2D1.FND05.RMDecisions
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open Arithmetic (zero succ)
open RMSyntax Bridge Subst
open RMPrincipal (commitments existential)
open RMPrincipal.Construction (Sequence sequenceV)

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace Calculus
variable {w : World} {L T I G U : Nat}
local notation "N" => w.Num
local notation "R" => RMGraphs.entry w
local infixr:65 " ⋆ " => pairN w

/- `shift` infers the new value from the environment of the goal. -/
abbrev Val {W : World} := Value W

theorem Val.shift {r : Env w} {n : Nat} {a : Tm} {x y : N}
    (h : Val r n a x) : Val (update r n y) (n+1) a x := Value.up h y

theorem allB {r : Env w} {n : Nat} {f : Tm → RMModelData.Pred} {A : N → Prop}
    (h : ∀ t, Val (update r n t) (n+1) (v n) t →
      View w (update r n t) (n+1) (f (v n)) (A t)) :
    View w r n (RMModelData.every f) (∀ t, A t) :=
  allV fun t => h t .var

theorem exB {r : Env w} {n : Nat} {f : Tm → RMModelData.Pred} {A : N → Prop}
    (h : ∀ t, Val (update r n t) (n+1) (v n) t →
      View w (update r n t) (n+1) (f (v n)) (A t)) :
    View w r n (RMModelData.someNum f) (∃ t, A t) :=
  exV fun t => h t .var

theorem existentialV {r : Env w} {n : Nat} {a b : Tm} {x y : N}
    (ha : Value w r n a x) (hb : Value w r n b y) :
    Value w r n (RMModelData.exCode a b) (existential w x y) :=
  (ha.all hb.neg).neg

/-- The first output may be the source itself for a tuple of the original
slots. This case needs no syntactically identical two-pass computation. -/
def Route (w : World) (L : Nat) (k s b d a c : w.Num) :=
  SubstN w L k s b d a c ∨ (a = c ∧ ∀ i, i < k → i = RMGraphs.entry w b d i)

def Coherent (w : World) (L : Nat) :=
  ∀ k s t b d a c e, Valid w L k s b d a ∧ Valid w L k t b d a ∧
    Route w L k s b d a c ∧ SubstN w L k t b d a e →
    InstN w L 0 (varN w 0) c e

def Opens (w : World) (L : Nat) :=
  ∀ x a y u s c, InstN w L 0 (varN w 0) (existential w x a) (existential w y u) →
    InstN w L y (varN w s) u c → InstN w L x (varN w s) a c

theorem coherenceIn (h : RMDecisionCoherence.Expected.coherence) (w : World) (L : Nat) :
    Coherent w L := by
  have d := RMGraphs.sound w (fun _ => 0) (h L)
  refine Iff.mp ?_ d
  change View w (fun _ => 0) 0 _ (Coherent w L)
  unfold Coherent
  refine allB fun k hk => allB fun s hs => allB fun t ht => allB fun b hb =>
    allB fun d hd => allB fun a ha => allB fun c hc => allB fun e he => ?_
  refine impV (andV ?_ (andV ?_ (andV ?_ ?_))) (instV .zero Value.zero.variableCode hc.shift he)
  · exact validV hk.shift.shift.shift.shift.shift.shift.shift hs.shift.shift.shift.shift.shift.shift
      hb.shift.shift.shift.shift hd.shift.shift.shift ha.shift.shift
  · exact validV hk.shift.shift.shift.shift.shift.shift.shift ht.shift.shift.shift.shift.shift
      hb.shift.shift.shift.shift hd.shift.shift.shift ha.shift.shift
  · unfold Route
    refine orV (substV hk.shift.shift.shift.shift.shift.shift.shift hs.shift.shift.shift.shift.shift.shift
      hb.shift.shift.shift.shift hd.shift.shift.shift ha.shift.shift hc.shift)
      (andV (eqV ha.shift.shift hc.shift) ?_)
    exact allB fun _ hi => impV (ltV hi hk.shift.shift.shift.shift.shift.shift.shift.shift)
      (readV hb.shift.shift.shift.shift.shift hd.shift.shift.shift.shift hi hi)
  · exact substV hk.shift.shift.shift.shift.shift.shift.shift ht.shift.shift.shift.shift.shift
      hb.shift.shift.shift.shift hd.shift.shift.shift ha.shift.shift he

theorem openingIn (h : RMDecisionOpening.Expected.opening) (w : World) (L : Nat) :
    Opens w L := by
  have d := RMGraphs.sound w (fun _ => 0) (h L)
  refine Iff.mp ?_ d
  change View w (fun _ => 0) 0 _ (Opens w L)
  unfold Opens
  refine allB fun x hx => allB fun a ha => allB fun y hy => allB fun u hu =>
    allB fun s hs => allB fun c hc => ?_
  exact impV (instV .zero Value.zero.variableCode
    (existentialV hx.shift.shift.shift.shift.shift ha.shift.shift.shift.shift)
    (existentialV hy.shift.shift.shift hu.shift.shift))
    (impV (instV hy.shift.shift.shift hs.shift.variableCode hu.shift.shift hc)
      (instV hx.shift.shift.shift.shift.shift hs.shift.variableCode ha.shift.shift.shift.shift hc))

/-- Equality replacement compares an identity instance with a possibly
renamed output. Only the two endpoint arities need checking. -/
theorem implicationOfInstance {k a c : N} (theory : TheoryN w L T)
    (fa : FormN w L k a) (fc : FormN w L k c) (ins : InstN w L 0 (varN w 0) a c) :
    forces w T k a c := by
  have same : OpenFormula w L (equalN w (varN w 0) (varN w 0)) :=
    Recorded.one syntaxPersistent (variableTerm L 0) fun _ z =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,z,z⟩)⟩⟩
  exact (theory.generalization.imp fa fc).mpr
    (Provable.replaceUnder fa.openFormula same fa.openFormula fc.openFormula
      (CheckN.idInst fa 0) ins (Provable.under fa.openFormula (Provable.refl same))
      (Provable.identity fa.openFormula))

section Views
variable {ρ : Env w} {i : Nat}

/-- A query already on names, and a query on an arbitrary argument record. -/
def namedN (w : World) (U : Nat) (a : w.Num) := memberN w U (pairN w 0 a)
def decisionN (w : World) (U : Nat) (k a b d : w.Num) :=
  memberN w U (pairN w 1 (pairN w k (pairN w a (pairN w b d))))
def sameNameN (w : World) (U : Nat) (i j : w.Num) :=
  namedN w U (equalN w (varN w i) (varN w j))

theorem namedV {a : Tm} {x : N} (h : Value w ρ i a x) :
    View w ρ i (named U a) (namedN w U x) :=
  memV (Value.zero.pair h)

theorem decisionV {k a b d : Tm} {j x y z : N}
    (hk : Value w ρ i k j) (ha : Value w ρ i a x)
    (hb : Value w ρ i b y) (hd : Value w ρ i d z) :
    View w ρ i (decision U k a b d) (decisionN w U j x y z) :=
  memV (Value.one.pair (hk.pair (ha.pair (hb.pair hd))))

theorem sameNameV {a b : Tm} {x y : N} (h : Value w ρ i a x) (g : Value w ρ i b y) :
    View w ρ i (sameName U a b) (sameNameN w U x y) :=
  namedV (h.variableCode.equal g.variableCode)

variable (w) in
def Agreement (L T G U : Nat) :=
  ∀ s p, memberN w G (s ⋆ p) →
    (∀ a, FormN w L s a → (namedN w U a ↔ forces w T s p a)) ∧
    ∀ k a b d, Valid w L k s b d a →
      (∃ c, SubstN w L k s b d a c) ∧
      ∀ c, SubstN w L k s b d a c →
        FormN w L s c ∧ (decisionN w U k a b d ↔ namedN w U c)

theorem agreementV : View w ρ i (agreement L T G U) (Agreement w L T G U) := by
  unfold agreement Agreement
  refine allB fun s hs => allB fun p hp => impV (memV (hs.shift.pair hp)) (andV ?_ ?_)
  · exact allB fun a ha => impV (formV hs.shift.shift ha)
      (iffV (namedV ha) (impliesV hs.shift.shift hp.shift ha))
  · refine allB fun k hk => allB fun a ha => allB fun b hb => allB fun d hd =>
      impV (validV hk.shift.shift.shift hs.shift.shift.shift.shift.shift hb.shift hd ha.shift.shift)
        (andV ?_ ?_)
    · exact exB fun c hc => substV hk.shift.shift.shift.shift hs.shift.shift.shift.shift.shift.shift
        hb.shift.shift hd.shift ha.shift.shift.shift hc
    · exact allB fun c hc => impV (substV hk.shift.shift.shift.shift
        hs.shift.shift.shift.shift.shift.shift hb.shift.shift hd.shift ha.shift.shift.shift hc)
        (andV (formV hs.shift.shift.shift.shift.shift.shift hc)
          (iffV (decisionV hk.shift.shift.shift.shift ha.shift.shift.shift hb.shift.shift hd.shift)
            (namedV hc)))

variable (w) in
def BooleanLaw (L U : Nat) :=
  ∀ s a, FormN w L s a →
    (namedN w U (negN w a) ↔ ¬namedN w U a) ∧
    ∀ c, FormN w L s c → (namedN w U (impN w a c) ↔ (namedN w U a → namedN w U c))

theorem booleanV : View w ρ i (boolean L U) (BooleanLaw w L U) := by
  unfold boolean BooleanLaw
  exact allB fun s hs => allB fun a ha => impV (formV hs.shift ha)
    (andV (iffV (namedV ha.neg) (negV (namedV ha)))
      (allB fun c hc => impV (formV hs.shift.shift hc)
        (iffV (namedV (ha.shift.imp hc)) (impV (namedV ha.shift) (namedV hc)))))

variable (w) in
def EqualityLaw (L U : Nat) :=
  (∀ i j k, sameNameN w U i i ∧ (sameNameN w U i j → sameNameN w U j i) ∧
    (sameNameN w U i j ∧ sameNameN w U j k → sameNameN w U i k)) ∧
  ∀ n x a t u c e, FormN w L n (equalN w t u) ∧ FormN w L n c ∧ FormN w L n e ∧
    InstN w L x t a c ∧ InstN w L x u a e ∧ namedN w U (equalN w t u) →
    (namedN w U c ↔ namedN w U e)

theorem equalityV : View w ρ i (equality L U) (EqualityLaw w L U) := by
  unfold equality EqualityLaw
  refine andV ?_ ?_
  · exact allB fun _ hi => allB fun _ hj => allB fun _ hk =>
      andV (sameNameV hi.shift.shift hi.shift.shift)
        (andV (impV (sameNameV hi.shift.shift hj.shift) (sameNameV hj.shift hi.shift.shift))
          (impV (andV (sameNameV hi.shift.shift hj.shift) (sameNameV hj.shift hk))
            (sameNameV hi.shift.shift hk)))
  · refine allB fun n hn => allB fun x hx => allB fun a ha => allB fun t ht =>
      allB fun u hu => allB fun c hc => allB fun e he => ?_
    have z := (((((hn.up x).up a).up t).up u).up c).up e
    have q := (((ht.up u).up c).up e).equal ((hu.up c).up e)
    exact impV (andV (formV z q) (andV (formV z hc.shift) (andV (formV z he)
      (andV (instV hx.shift.shift.shift.shift.shift ht.shift.shift.shift
        ha.shift.shift.shift.shift hc.shift)
        (andV (instV hx.shift.shift.shift.shift.shift hu.shift.shift
          ha.shift.shift.shift.shift he) (namedV q)))))) (iffV (namedV hc.shift) (namedV he))

variable (w) in
def Instances (L U : Nat) :=
  ∀ n x a, FormN w L n (existential w x a) →
    (namedN w U (existential w x a) ↔ ∃ i c, InstN w L x (varN w i) a c ∧ namedN w U c) ∧
    ∀ t c, CheckN w L unrestricted 1 t ∧ InstN w L x t a c ∧ namedN w U c →
      namedN w U (existential w x a)

theorem instancesV : View w ρ i (instances L U) (Instances w L U) := by
  unfold instances Instances
  refine allB fun n hn => allB fun x hx => allB fun a ha =>
    impV (formV hn.shift.shift (existentialV hx.shift ha)) (andV ?_ ?_)
  · exact iffV (namedV (existentialV hx.shift ha))
      (exB fun j hj => exB fun c hc => andV
        (instV hx.shift.shift.shift hj.shift.variableCode ha.shift.shift hc) (namedV hc))
  · exact allB fun t ht => allB fun c hc =>
      impV (andV (checkedV anyV .one ht.shift)
        (andV (instV hx.shift.shift.shift ht.shift ha.shift.shift hc) (namedV hc)))
          (namedV (existentialV hx.shift.shift.shift ha.shift.shift))

variable (w) in
def Scheduled (L G U : Nat) :=
  ∀ k x a b d n, let e := existential w x a
    FormN w L k e ∧ decisionN w U k e b d →
      ∃ r, let s := RMPrincipal.Task w k x a b d r
        n < s ∧ Valid w L k s b d e ∧ ∃ y u c p,
          SubstN w L k s b d e (existential w y u) ∧ InstN w L y (varN w s) u c ∧
            memberN w G ((s+1) ⋆ p) ∧ FormN w L (s+1) c ∧ namedN w U c

theorem scheduledV : View w ρ i (scheduledWitnesses L G U) (Scheduled w L G U) := by
  unfold scheduledWitnesses Scheduled
  refine allB fun k hk => allB fun x hx => allB fun a ha => allB fun b hb =>
    allB fun d hd => allB fun n hn => ?_
  have e := (((existentialV (hx.up a) ha).up b).up d).up n
  have j := ((((hk.up x).up a).up b).up d).up n
  refine impV (andV (formV j e) (decisionV j e hb.shift.shift hd.shift)) (exB fun r hr => ?_)
  have s := ((j.up r).pair ((e.up r).pair ((((hb.up d).up n).up r).pair
    ((hd.up n).up r)))).pair hr
  refine andV (ltV hn.shift s) (andV (validV (j.up r) s hb.shift.shift.shift
    hd.shift.shift (e.up r)) ?_)
  refine exB fun y hy => exB fun u hu => exB fun c hc => exB fun p hp => ?_
  have z := (((s.up y).up u).up c).up p
  exact andV (substV (((((j.up r).up y).up u).up c).up p) z
      hb.shift.shift.shift.shift.shift.shift.shift hd.shift.shift.shift.shift.shift.shift
      (((((e.up r).up y).up u).up c).up p) (existentialV hy.shift.shift.shift hu.shift.shift))
    (andV (instV hy.shift.shift.shift z.variableCode hu.shift.shift hc.shift)
      (andV (memV (z.succ.pair hp)) (andV (formV z.succ hc.shift) (namedV hc.shift))))

theorem tableV : View w ρ i (table L T G U)
    (Agreement w L T G U ∧ BooleanLaw w L U ∧ EqualityLaw w L U ∧
      Instances w L U ∧ Scheduled w L G U) :=
  andV agreementV (andV booleanV (andV equalityV (andV instancesV scheduledV)))

end Views

namespace Arity
open RMModelData (node)
variable (w)

abbrev parseStepN (L : Nat) (n b d j : N) :=
  SyntaxN w L (fun x => x < n) none (Before w b d j)

theorem component {m s a b k m' s' a' b' k' : N}
    (e : nodeN w m s a b k = nodeN w m' s' a' b' k') : a = a' :=
  (pInj w (pInj w (pInj w e).2).1).1

/-- Only earlier nodes with source subtrees bounded by the source tree
are used in a parsing step. This permits changing unrelated lines. -/
theorem transfer {l n B D j b d t m s a c k : N}
    (ok : ∀ x, x ≤ a → x < l → x < n)
    (prev : ∀ {g u x y z}, x ≤ a → Before w B D j (nodeN w g u x y z) →
      Before w b d t (nodeN w g u x y z))
    (h : parseStepN w L l B D j (nodeN w m s a c k)) :
    parseStepN w L n b d t (nodeN w m s a c k) := by
  obtain ⟨mode,stack,A,C,len,e,step⟩ := h
  obtain rfl := component w e
  refine ⟨mode,stack,_,C,len,e,?_⟩
  rcases step with ⟨hm,form⟩|⟨hm,term⟩|⟨hm,list⟩
  · refine .inl ⟨hm,?_⟩
    rcases form with ⟨r,f,u,v,letter,rfl,g,p⟩|⟨u,v,q,r,rfl,g,p,hp⟩|
      ⟨u,v,rfl,g,p⟩|⟨u,v,q,r,rfl,g,p,hp⟩|⟨x,y,u,v,rfl,g,p⟩
    · exact .inl ⟨r,f,u,v,letter,rfl,g,prev ((pBound w r u).2.trans (pBound ..).2) p⟩
    · exact .inr (.inl ⟨u,v,q,r,rfl,g,prev ((pBound w u v).1.trans (pBound ..).2) p,
        prev ((pBound w u v).2.trans (pBound ..).2) hp⟩)
    · exact .inr (.inr (.inl ⟨u,v,rfl,g,prev (pBound ..).2 p⟩))
    · exact .inr (.inr (.inr (.inl ⟨u,v,q,r,rfl,g,
        prev ((pBound w u v).1.trans (pBound ..).2) p,
        prev ((pBound w u v).2.trans (pBound ..).2) hp⟩)))
    · exact .inr (.inr (.inr (.inr ⟨x,y,u,v,rfl,g,
        prev ((pBound w x u).2.trans (pBound ..).2) p⟩)))
  · refine .inr (.inl ⟨hm,?_⟩)
    rcases term with ⟨x,rfl,hx⟩|⟨f,r,u,v,letter,rfl,g,p⟩
    · refine .inl ⟨x,rfl,?_⟩
      rcases hx with ins|⟨one',bound'|⟨l',free⟩⟩
      · exact .inl ins
      · exact .inr ⟨one',.inl bound'⟩
      · exact .inr ⟨one',.inr ⟨ok _ (pBound ..).2 l',free⟩⟩
    · exact .inr ⟨f,r,u,v,letter,rfl,g,prev ((pBound w f u).2.trans (pBound ..).2) p⟩
  · refine .inr (.inr ⟨hm,?_⟩)
    rcases list with nil|⟨r,i,q,u,v,g,m',k',rfl,f,p,hp⟩
    · exact .inl nil
    · exact .inr ⟨r,i,q,u,v,g,m',k',rfl,f,prev (pBound ..).1 p,prev (pBound ..).2 hp⟩

/-- Replace a node whose source tree exceeds the root code by the
empty list judgment. Such lines can be present in a nondense trace. -/
def dummy (w : World) := nodeN w (tag w 2) 0 0 0 0

theorem dummyStep (n b d j : N) : parseStepN w L n b d j (dummy w) :=
  ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩

def trimTest := Formula.disj (le (v 2) (v 14))
  (.ex 16 (.ex 17 (.ex 18 (.ex 19 (.ex 20
    (.conj (read (v 0) (v 1) (v 14) (node (v 16) (v 17) (v 18) (v 19) (v 20)))
      (.disj (.conj (le (v 18) (v 3)) (read (v 0) (v 1) (v 14) (v 15)))
        (.conj (lt (v 3) (v 18)) (.equal (v 15)
          (node (Arithmetic.numeral 2) zero zero zero zero))))))))))

theorem trimP : Pos trimTest :=
  .either (.basic (.cmp false ..)) (.ex _ (.ex _ (.ex _ (.ex _ (.ex _
    (.both (.basic (readD ..)) (.either (.both (.basic (.cmp false ..)) (.basic (readD ..)))
      (.both (.basic (.cmp true ..)) (.basic (.equal ..))))))))))

def Trim (b d n a j y : N) := n ≤ j ∨ ∃ m s x u k,
  nodeN w m s x u k = R b d j ∧
    ((x ≤ a ∧ y = R b d j) ∨ (a < x ∧ y = dummy w))

theorem trim {l b d n a : N}
    (steps : Record w (SyntaxN w L (fun x => x < l) none) b d n) :
    ∃ B D, ∀ j, j < n → Trim w b d n a j (R B D j) := by
  let r : Env w := update (update (update (update (fun _ => 0) 0 b) 1 d) 2 n) 3 a
  refine D03.tabulate w r trimP (Trim w b d n a) ?_ ?_ n
  · intros
    simp [r,trimTest,Trim,sOr,sAnd,sLe,sEx,sRead,sLt,sEq,node,nodeN,dummy,tag,ep,
      Arithmetic.numeral]
  · intro j
    rcases le_or_gt n j with g|g
    · exact ⟨0,.inl g⟩
    obtain ⟨m,s,x,u,k,h,_⟩ := steps j g
    rcases le_or_gt x a with f|f
    · exact ⟨_,.inr ⟨m,s,x,u,k,h.symm,.inl ⟨f,rfl⟩⟩⟩
    · exact ⟨_,.inr ⟨m,s,x,u,k,h.symm,.inr ⟨f,rfl⟩⟩⟩

/-- Arity for the named-formula column can be computed from the code
alone. The argument does not assume all lines of the trace are used. -/
theorem codeArity {l a : N} (h : FormN w L l a) : FormN w L (a+1) a := by
  obtain ⟨b,d,n,e,steps⟩ := h
  obtain ⟨B,D,edits⟩ := trim w (a := a) steps
  have keep {j m s x u k : N} (hj : j < n+1) (small : x ≤ a)
      (old : nodeN w m s x u k = R b d j) : nodeN w m s x u k = R B D j := by
    obtain ⟨m',s',x',u',k',eq,change⟩ := (edits j hj).resolve_left hj.not_ge
    rcases change with ⟨_,f⟩|⟨lt,_⟩
    · exact old.trans f.symm
    · obtain rfl := component w (old.trans eq.symm)
      exact (lt.not_ge small).elim
  refine ⟨B,D,n,keep ((D03.ltNext w).mpr le_rfl) le_rfl e,?_⟩
  intro j hj
  obtain ⟨m,s,x,u,k,eq,change⟩ := (edits j hj).resolve_left hj.not_ge
  rcases change with ⟨small,hj'⟩|⟨_,f⟩
  · have step := steps j hj
    rw [← eq] at step
    rw [hj',← eq]
    refine transfer w (fun _ le _ => (D03.ltNext w).mpr (le.trans small)) ?_ step
    rintro g r t y z le ⟨i,hi,old⟩
    exact ⟨i,hi,keep (hi.trans hj) (le.trans small) old⟩
  · rw [f]
    exact dummyStep w ..

end Arity

section Tests
variable (w)

/-- Delta comprehension for two positive searches, under the local
hypotheses that guarantee they are complementary. Return the precise
normalization used in the comprehension instance. -/
theorem comprehendTests (extra : Finset Nat) (h a b : Formula) (ha : Pos a) (hb : Pos b)
    (comp : ∀ (W : World) (ρ : Env W), S W ρ h →
      ∀ x, S W (update ρ 0 x) a ↔ ¬ S W (update ρ 0 x) b) :
    ∃ (p : Formula) (u : Nat), Sigma1 p ∧ u ∉ p.fs ∧ u ∉ h.fs ∧ u ∉ extra ∧
      Derives RCA0 (.iff a p) ∧
      Derives RCA0 (.imp h (.exSet u (.all 0 (.iff (.mem (v 0) u) p)))) := by
  obtain ⟨p,hp,dp⟩ := normal a ha
  obtain ⟨q,hq,dq⟩ := normal b hb
  let l := p.fs ∪ q.fs ∪ h.fs ∪ extra
  let u := fresh l
  have hu : u ∉ p.fs ∪ q.fs ∪ h.fs ∪ extra := fun e => lt_irrefl _ (freshGt l u e)
  simp only [Finset.mem_union,not_or] at hu
  have c : Derives RCA0 (.imp h (.all 0 (.iff p q.neg))) := by
    apply prove
    intro W ρ
    simp only [sImp,sAll,sIff,sNeg,normS _ _ dp,normS _ _ dq]
    exact comp W ρ
  have mem : deltaInstance 0 u p q ∈ RCA0 :=
    Or.inr ⟨0,u,p,q,hp,hq,hu.1.1.1,hu.1.1.2,rfl⟩
  exact ⟨p,u,hp,hu.1.1.1,hu.1.2,hu.2,dp,applyD (liftD h (RMLogic.specializeClosure
    ⟨.premise _ mem⟩)) c⟩

/-- Reject keys outside the two columns by a bounded test. -/
def keyRange :=
  Formula.disj (boundedEx false 2 (v 0) (.equal (v 0) (pair zero (v 2))))
    (boundedEx false 1 (v 0) (boundedEx false 2 (v 0) (boundedEx false 3 (v 0)
      (boundedEx false 4 (v 0) (.equal (v 0)
        (pair one (pair (v 1) (pair (v 2) (pair (v 3) (v 4))))))))))

theorem keyRangeD : Delta0 keyRange :=
  .imp (.neg (.ex false 2 (v 0) (by decide) (.equal ..)))
    (.ex false 1 (v 0) (by decide) (.ex false 2 (v 0) (by decide)
      (.ex false 3 (v 0) (by decide) (.ex false 4 (v 0) (by decide) (.equal ..)))))

theorem keyRangeV (ρ : Env w) : S w ρ keyRange ↔
    (∃ a, ρ 0 = 0 ⋆ a) ∨ ∃ k a b d, ρ 0 = 1 ⋆ k ⋆ a ⋆ b ⋆ d := by
  simp [keyRange,sOr,sBound _ _ 1 0 _ (by decide),sBound _ _ 2 0 _ (by decide),
    sBound _ _ 3 0 _ (by decide),sBound _ _ 4 0 _ (by decide),sEq,ep]
  apply or_congr
  · exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,h.symm ▸ (pBound w 0 a).2,h⟩⟩
  · constructor
    · rintro ⟨k,_,a,_,b,_,d,_,h⟩
      exact ⟨k,a,b,d,h⟩
    · rintro ⟨k,a,b,d,h⟩
      rw [h]
      have l := (pBound w 1 (k ⋆ a ⋆ b ⋆ d)).2
      have m := (pBound w k (a ⋆ b ⋆ d)).2.trans l
      have n := (pBound w a (b ⋆ d)).2.trans m
      exact ⟨k,(pBound ..).1.trans l,a,(pBound ..).1.trans m,
        b,(pBound ..).1.trans n,d,(pBound ..).2.trans n,rfl⟩

def keys (a b : Formula) :=
  Formula.disj (.ex 2 (.conj (.equal (v 0) (pair zero (v 2))) a))
    (.ex 1 (.ex 2 (.ex 3 (.ex 4 (.conj (.equal (v 0)
      (pair one (pair (v 1) (pair (v 2) (pair (v 3) (v 4)))))) b)))))

theorem keysP {a b : Formula} (ha : Pos a) (hb : Pos b) : Pos (keys a b) :=
  .either (.ex _ (.both (.basic (.equal ..)) ha))
    (.ex _ (.ex _ (.ex _ (.ex _ (.both (.basic (.equal ..)) hb)))))

def args (ρ : Env w) (k a b d : N) :=
  update (update (update (update ρ 1 k) 2 a) 3 b) 4 d

theorem keysV (ρ : Env w) (a b : Formula) :
    S w ρ (keys a b) ↔ (∃ x, ρ 0 = 0 ⋆ x ∧ S w (update ρ 2 x) a) ∨
      ∃ k x y z, ρ 0 = 1 ⋆ k ⋆ x ⋆ y ⋆ z ∧ S w (args w ρ k x y z) b := by
  simp [keys,sOr,sEx,sAnd,sEq,ep,args]

theorem keysComplement (ρ : Env w) (a b c d : Formula)
    (h : ∀ x, S w (update ρ 2 x) a ↔ ¬ S w (update ρ 2 x) c)
    (g : ∀ k x y z, S w (args w ρ k x y z) b ↔ ¬ S w (args w ρ k x y z) d) :
    S w ρ (keys a b) ↔ ¬ S w ρ (.disj keyRange.neg (keys c d)) := by
  rw [keysV,sOr,sNeg,keyRangeV,keysV,not_or,not_not]
  constructor
  · rintro (⟨x,e,hx⟩|⟨k,x,y,z,e,hx⟩)
    · refine ⟨.inl ⟨x,e⟩,?_⟩
      rintro (⟨t,f,ht⟩|⟨i,t,u,v,f,_⟩)
      · obtain rfl := (pInj w (e.symm.trans f)).2
        exact (h _).mp hx ht
      · exact zero_ne_one (pInj w (e.symm.trans f)).1
    · refine ⟨.inr ⟨k,x,y,z,e⟩,?_⟩
      rintro (⟨t,f,_⟩|⟨i,t,u,v,f,ht⟩)
      · exact one_ne_zero (pInj w (e.symm.trans f)).1
      · obtain ⟨rfl,q⟩ := pInj w (pInj w (e.symm.trans f)).2
        obtain ⟨rfl,r⟩ := pInj w q
        obtain ⟨rfl,rfl⟩ := pInj w r
        exact (g ..).mp hx ht
  · rintro ⟨⟨x,e⟩|⟨k,x,y,z,e⟩,hn⟩
    · exact .inl ⟨x,e,(h _).mpr fun t => hn (.inl ⟨x,e,t⟩)⟩
    · exact .inr ⟨k,x,y,z,e,(g ..).mpr fun t => hn (.inr ⟨k,x,y,z,e,t⟩)⟩

/-- P parses formulas, X selects simultaneous substitutions, G lists
commitments, and T answers queries on sentences. -/
structure Oracles where
  P : Nat
  X : Nat
  G : Nat
  T : Nat

namespace Oracles

/-- Pass the arity, implication and output to the positive closure test
before its bound variables shadow the query variables. -/
def closureTest (tuple : Bool) := Formula.ex 0 (.conj (.equal (v 0) (succ (if tuple then v 3 else v 2)))
  (.ex 1 (.conj (.equal (v 1) (RMModelData.impCode (v 7) (v 6)))
    (.ex 3 (.conj (.equal (v 3) zero)
      (.ex 4 (.conj (.equal (v 4) (v 8)) (reachF false))))))))

theorem closureTestP (t : Bool) : Pos (closureTest t) :=
  .ex _ (.both (.basic (.equal ..)) (.ex _ (.both (.basic (.equal ..))
    (.ex _ (.both (.basic (.equal ..)) (.ex _ (.both (.basic (.equal ..)) (reachPos _))))))))

theorem closureTestV (ρ : Env w) (t : Bool) : S w ρ (closureTest t) ↔
    Reach w false ((if t then ρ 3 else ρ 2) + 1) (impN w (ρ 7) (ρ 6)) 0 (ρ 8) := by
  cases t <;> simp [closureTest,sEx,sAnd,sEq,sReach,RMModelData.impCode,ep,Arithmetic.numeral,impN]

variable (o : Oracles)
def test (tuple yes : Bool) :=
  let s := succ (if tuple then v 3 else v 2)
  let valid := Formula.mem (pair (if tuple then v 1 else s) (v 2)) o.P
  let output := if tuple then Formula.mem
      (pair (pair (v 1) (pair s (pair (v 3) (pair (v 4) (v 2))))) (v 6)) o.X
    else Formula.equal (v 6) (v 2)
  let check := Formula.mem (v 8) o.T
  let run := Formula.ex 6 (.ex 7 (.ex 8 (.conj output
    (.conj (.mem (pair s (v 7)) o.G)
      (.conj (closureTest tuple)
        (if yes then check else check.neg))))))
  if yes then valid.conj run else valid.neg.disj (valid.conj run)

theorem testP (t y : Bool) : Pos (o.test t y) := by
  cases t <;> cases y <;> unfold test <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    repeat' first | apply closureTestP | apply Pos.either | apply Pos.both | apply Pos.ex | apply Pos.basic
                  | apply Delta0.neg | apply Delta0.mem | apply Delta0.equal

variable {w}
def out (t : Bool) (ρ : Env w) (c : w.Num) :=
  if t then memberN w o.X ((ρ 1 ⋆ (ρ 3+1) ⋆ ρ 3 ⋆ ρ 4 ⋆ ρ 2) ⋆ c)
  else c = ρ 2

def atStage (t : Bool) (ρ : Env w) := (if t then ρ 3 else ρ 2) + 1
def ok (t : Bool) (ρ : Env w) :=
  memberN w o.P ((if t then ρ 1 else atStage t ρ) ⋆ ρ 2)

def query (t : Bool) (ρ : Env w) (z : w.Num) :=
  ∃ c p, o.out t ρ c ∧ memberN w o.G (atStage t ρ ⋆ p) ∧
    Reach w false (atStage t ρ) (impN w p c) 0 z

theorem testV (t y : Bool) (ρ : Env w) :
    S w ρ (o.test t y) ↔
      (if y then o.ok t ρ ∧ ∃ z, o.query t ρ z ∧ memberN w o.T z
       else ¬ o.ok t ρ ∨ o.ok t ρ ∧ ∃ z, o.query t ρ z ∧ ¬ memberN w o.T z) := by
  cases t <;> cases y <;>
    simp [test,ok,query,out,atStage,closureTestV,sOr,sAnd,sNeg,sEx,sEq,sMember,ep,
      impN] <;> grind

variable (w)
structure Total : Prop where
  subst : ∀ k a b d : w.Num, memberN w o.P (k ⋆ a) →
    Tot w (fun c => memberN w o.X ((k ⋆ (b+1) ⋆ b ⋆ d ⋆ a) ⋆ c))
  graph : ∀ s : w.Num, Tot w (fun p => memberN w o.G (s ⋆ p))

variable {w}
theorem queryTot (H : o.Total w) (t : Bool) (ρ : Env w) (h : o.ok t ρ) :
    Tot w (o.query t ρ) := by
  have q : Tot w (o.out t ρ) := by
    cases t
    · exact ⟨⟨ρ 2,rfl⟩,fun _ e _ f => Eq.trans f (Eq.symm e)⟩
    · exact H.subst _ _ _ _ h
  have g := H.graph (atStage t ρ)
  constructor
  · obtain ⟨c,hc⟩ := q.1
    obtain ⟨p,hp⟩ := g.1
    obtain ⟨z,hz⟩ := reachZero w false (atStage t ρ) (impN w p c)
    exact ⟨z,c,p,hc,hp,hz⟩
  · rintro x ⟨c,p,hc,hp,hx⟩ y ⟨d,r,hd,hr,hy⟩
    obtain rfl := q.2 c hc d hd
    obtain rfl := g.2 p hp r hr
    exact reachUnique w hy hx

theorem complement (H : o.Total w) (t : Bool) (ρ : Env w) :
    S w ρ (o.test t true) ↔ ¬ S w ρ (o.test t false) := by
  rw [testV,testV]
  by_cases h : o.ok t ρ
  · obtain ⟨⟨x,hx⟩,u⟩ := o.queryTot H t ρ h
    have eq (z) : o.query t ρ z ↔ z = x := ⟨u x hx z,fun e => e.symm ▸ hx⟩
    simp [h,eq]
  · simp [h]

def positive := keys (o.test false true) (o.test true true)
def negative := Formula.disj keyRange.neg (keys (o.test false false) (o.test true false))

variable (w)

/-- Read a comprehension obtained from the two tests at a fixed assignment. -/
def ReadsTable (U : Nat) (ρ : Env w) :=
  ∀ z, memberN w U z ↔ S w (update ρ 0 z) o.positive

theorem readTable {U : Nat} {ρ : Env w} {p : Formula}
    (d : Derives RCA0 (.iff o.positive p))
    (h : S w ρ (.all 0 (.iff (.mem (v 0) U) p))) : ReadsTable w o U ρ := by
  intro z
  simpa [sIff,sMember,normS _ _ d] using (sAll ..).mp h z

def forced (s a : N) :=
  ∃ p z, memberN w o.G (s ⋆ p) ∧ Reach w false s (impN w p a) 0 z ∧
    memberN w o.T z

theorem readNamed {U : Nat} {ρ : Env w} (h : ReadsTable w o U ρ) (a : N) :
    memberN w U (0 ⋆ a) ↔ memberN w o.P ((a+1) ⋆ a) ∧ forced w o (a+1) a := by
  rw [h,positive,keysV,update_self]
  have f : (∃ x, (0 ⋆ a) = (0 ⋆ x) ∧
      S w (update (update ρ 0 (0 ⋆ a)) 2 x) (o.test false true)) ↔
      S w (update (update ρ 0 (0 ⋆ a)) 2 a) (o.test false true) :=
    ⟨fun ⟨_,e,g⟩ => (pInj w e).2.symm ▸ g,fun g => ⟨a,rfl,g⟩⟩
  rw [f,or_iff_left (by
    rintro ⟨k,x,y,z,e,_⟩
    exact zero_ne_one (pInj w e).1)]
  simp [testV,query,ok,atStage,out,forced]
  grind

theorem readTuple {U : Nat} {ρ : Env w} (h : ReadsTable w o U ρ) (k a b d : N) :
    memberN w U (1 ⋆ k ⋆ a ⋆ b ⋆ d) ↔ memberN w o.P (k ⋆ a) ∧
      ∃ c, memberN w o.X ((k ⋆ (b+1) ⋆ b ⋆ d ⋆ a) ⋆ c) ∧ forced w o (b+1) c := by
  let r := update ρ 0 (1 ⋆ k ⋆ a ⋆ b ⋆ d)
  rw [h,positive,keysV,update_self,or_iff_right (by
    rintro ⟨x,e,_⟩
    exact one_ne_zero (pInj w e).1)]
  trans S w (args w r k a b d) (o.test true true)
  · constructor
    · rintro ⟨i,x,y,z,e,g⟩
      obtain ⟨rfl,q⟩ := pInj w (pInj w e).2
      obtain ⟨rfl,t⟩ := pInj w q
      obtain ⟨rfl,rfl⟩ := pInj w t
      exact g
    · exact fun g => ⟨k,a,b,d,rfl,g⟩
  simp [testV,query,ok,atStage,out,args,forced]
  grind

end Oracles

end Tests

section Inputs
open RMModelData (every someNum both entails equiv has form theoryP)
variable (w)

def parses (P : Nat) (L : Nat) := ∀ k a : N, memberN w P (k ⋆ a) ↔ FormN w L k a

def substitutes (X L : Nat) := ∀ k l b d a : N, Valid w L k l b d a →
  ∃ c, memberN w X ((k ⋆ l ⋆ b ⋆ d ⋆ a) ⋆ c) ∧ SubstN w L k l b d a c ∧
    (∀ z, memberN w X ((k ⋆ l ⋆ b ⋆ d ⋆ a) ⋆ z) → z = c) ∧
    (∀ z, SubstN w L k l b d a z → FormN w L l z)

local infixr:35 " ⋏ " => both
local infixr:28 " ⟹ " => entails
local infix:26 " ⟺ " => equiv

def parseSpec (P L : Nat) := every fun k => every fun a =>
  has P (pair k a) ⟺ form L k a
def subSpec (X L : Nat) :=
  every fun k => every fun l => every fun b => every fun d => every fun a =>
    validInput L k l b d a ⟹ someNum fun c =>
      (let key := pair k (pair l (pair b (pair d a)))
       has X (pair key c) ⋏ substP L k l b d a c ⋏
       (every fun z => has X (pair key z) ⟹ RMModelData.eq z c) ⋏
       (every fun z => substP L k l b d a z ⟹ form L l z))

theorem parsesV (P L : Nat) (r : Env w) :
    S w r (parseSpec P L 0) ↔ parses w P L := by
  change View w r 0 (parseSpec P L) (parses w P L)
  unfold parseSpec parses
  exact allB fun k hk => allB fun a ha => iffV (memV (hk.shift.pair ha)) (formV hk.shift ha)

theorem substitutesV (X L : Nat) (r : Env w) :
    S w r (subSpec X L 0) ↔ substitutes w X L := by
  change View w r 0 (subSpec X L) (substitutes w X L)
  unfold subSpec substitutes
  refine allB fun k hk => allB fun l hl => allB fun b hb => allB fun d hd => allB fun a ha =>
    impV (validV hk.shift.shift.shift.shift hl.shift.shift.shift hb.shift.shift hd.shift ha) ?_
  have key := ((((hk.up l).up b).up d).up a).pair
    ((((hl.up b).up d).up a).pair (((hb.up d).up a).pair ((hd.up a).pair ha)))
  refine exB fun c hc => andV (memV ((key.up c).pair hc))
    (andV (substV hk.shift.shift.shift.shift.shift hl.shift.shift.shift.shift
      hb.shift.shift.shift hd.shift.shift ha.shift hc) (andV ?_ ?_))
  · exact allB fun z hz => impV (memV (((key.up c).up z).pair hz)) (eqV hz hc.shift)
  · exact allB fun z hz => impV (substV hk.shift.shift.shift.shift.shift.shift
      hl.shift.shift.shift.shift.shift hb.shift.shift.shift.shift hd.shift.shift.shift
      ha.shift.shift hz) (formV hl.shift.shift.shift.shift.shift hz)

def inputs (o : Oracles) (L I : Nat) :=
  Formula.conj (.conj (.conj (theoryP L o.T 0) (commitments L o.T I o.G 0))
    (parseSpec o.P L 0)) (subSpec o.X L 0)

theorem interpretInputs {o : Oracles} {ρ : Env w} (h : S w ρ (inputs o L I)) :
    TheoryN w L o.T ∧ Sequence w L o.T I o.G ∧ parses w o.P L ∧ substitutes w o.X L := by
  obtain ⟨h,sub⟩ := (sAnd ..).mp h
  obtain ⟨h,parse⟩ := (sAnd ..).mp h
  obtain ⟨t,g⟩ := (sAnd ..).mp h
  exact ⟨(theoryV (L := L) (T := o.T) (n := 0) (r := ρ)).mp t |>.2,
    sequenceV.mp g, (parsesV ..).mp parse,(substitutesV ..).mp sub⟩

theorem graphTotal (h : Sequence w L T I G) (s : N) :
    Tot w (fun x => memberN w G (s ⋆ x)) := by
  obtain ⟨p,hp,uniq,_⟩ := h.2 s
  exact ⟨⟨p,hp⟩,fun x hx y hy => (uniq y hy).trans (uniq x hx).symm⟩

/-- Every beta entry is bounded by the dividend, regardless of the length. -/
theorem atBase {k a : N} (formA : FormN w L k a) (b d : N) :
    Valid w L k (b+1) b d a :=
  ⟨formA,fun j _ => (D03.ltNext w).mpr (remEntry w b d j).le⟩

theorem testsTotal (o : Oracles) (run : Sequence w L o.T I o.G) (parse : parses w o.P L)
    (sub : substitutes w o.X L) : o.Total w := by
  refine ⟨?_,graphTotal w run⟩
  intro k a b d h
  obtain ⟨c,hc,_,uniq,_⟩ := sub _ _ _ _ _ (atBase w ((parse k a).mp h) b d)
  exact ⟨⟨c,hc⟩,fun x hx y hy => (uniq y hy).trans (uniq x hx).symm⟩

/-- Finite restrictions of a total graph can be tabulated at arbitrary
internal lengths. The induction formula uses only positive record tests. -/
theorem graphSegment (G : Nat) (totalG : ∀ i : N, ∃ x, memberN w G (i ⋆ x)) (n : N) :
    ∃ b d : N, ∀ i, i < n → memberN w G (i ⋆ entry w b d i) := by
  refine D03.tabulate w (fun _ => 0) (a := .mem (pair (v 14) (v 15)) G)
    (.basic (.mem ..)) (fun i x => memberN w G (i ⋆ x)) ?_ totalG n
  intros
  simp [sMember,ep]

end Inputs

section Stability
variable {s t p q a b c : World.Num w}

/-- The commitment at a given stage is unique, so its isolation and
successor clause apply to any graph entry at that stage. -/
theorem stageFacts (run : Sequence w L T I G) (hp : memberN w G (s ⋆ p)) :
    RMPrincipal.Iso w L T s p ∧ ∀ q, memberN w G ((s+1) ⋆ q) → forces w T (s+1) q p := by
  obtain ⟨x,hx,u,_,iso,y,hy,edge,_⟩ := run.2 s
  obtain rfl := u _ hp
  exact ⟨iso,fun z hz => ((graphTotal w run _).2 y hy z hz).symm ▸ edge⟩

/-- Tabulate just the graph up to the later stage. The chain law uses
internal induction on implication certificates, without induction on
isolation itself. -/
theorem refines (theory : TheoryN w L T) (run : Sequence w L T I G)
    (le : s ≤ t) (hp : memberN w G (s ⋆ p)) (hq : memberN w G (t ⋆ q)) :
    forces w T t q p := by
  obtain ⟨b,d,g⟩ := graphSegment w G (fun i => (graphTotal w run i).1) (t+1)
  have get (j : N) (hj : j ≤ t) := g j ((D03.ltNext w).mpr hj)
  refine theory.generalization.chainLaw b d s t ⟨le.not_gt,?_⟩ p q
    ⟨(graphTotal w run s).2 _ (get s le) p hp, (graphTotal w run t).2 _ (get t le_rfl) q hq⟩
  rintro j ⟨_,h⟩
  have hj := stageFacts run (get j (le_of_not_gt h))
  exact ⟨_,rfl,hj.1.1.1,fun lt => ⟨_,rfl,hj.2 _ (get _ ((w.discrete ..).mpr lt))⟩⟩

theorem transitive (theory : TheoryN w L T)
    (fa : FormN w L s a) (fb : FormN w L s b) (fc : FormN w L s c)
    (ab : forces w T s a b) (bc : forces w T s b c) : forces w T s a c :=
  (((theory.logic s a fa).2.1 b fb).2.2 c fc).1 ⟨ab,bc⟩

theorem stable (theory : TheoryN w L T) (run : Sequence w L T I G)
    (le : s ≤ t) (hp : memberN w G (s ⋆ p)) (hq : memberN w G (t ⋆ q))
    (fa : FormN w L s a) : forces w T s p a ↔ forces w T t q a := by
  have i := (stageFacts run hp).1
  have j := (stageFacts run hq).1
  have move {b : N} (fb : FormN w L s b) (f : forces w T s p b) : forces w T t q b :=
    transitive theory j.1.1 (i.1.1.weaken le) (fb.weaken le) (refines theory run le hp hq)
      (((theory.logic s p i.1.1).2.1 b fb).2.1 t le.not_gt f)
  refine ⟨move fa,fun h => ?_⟩
  by_contra bad
  exact ((theory.logic t q j.1.1).2.1 a (fa.weaken le)).1 j.1
    ⟨h,move (CheckN.neg fa) ((i.2 _ fa).resolve_left bad)⟩

end Stability

section Agreement
variable {o : Oracles} {ρ : Env w}

theorem forcedAt (run : Sequence w L o.T I o.G) {s p : N}
    (hp : memberN w o.G (s ⋆ p)) (a : N) : Oracles.forced w o s a ↔ forces w o.T s p a := by
  constructor
  · rintro ⟨q,z,hq,hz,t⟩
    obtain rfl := (graphTotal w run s).2 p hp q hq
    exact ⟨z,hz,t⟩
  · rintro ⟨z,hz,t⟩
    exact ⟨p,z,hp,hz,t⟩

theorem namedCorrect (theory : TheoryN w L o.T) (run : Sequence w L o.T I o.G)
    (parse : parses w o.P L) (read : Oracles.ReadsTable w o U ρ)
    {s p a : N} (hp : memberN w o.G (s ⋆ p)) (fa : FormN w L s a) :
    namedN w U a ↔ forces w o.T s p a := by
  have base := Arity.codeArity w fa
  obtain ⟨q,hq,_⟩ := run.2 (a+1)
  unfold namedN
  rw [Oracles.readNamed w o read,parse,and_iff_right base,forcedAt run hq]
  rcases le_total (a+1) s with l|l
  · exact stable theory run l hq hp base
  · exact (stable theory run l hp hq fa).symm

/-- The graph chooses one output for the computation of a decision.
Comparison in both directions makes the answer apply to every legal
output at every suitable stage. -/
theorem agreementOfTests (coh : Coherent w L) (theory : TheoryN w L o.T)
    (run : Sequence w L o.T I o.G) (parse : parses w o.P L) (sub : substitutes w o.X L)
    (read : Oracles.ReadsTable w o U ρ) : Agreement w L o.T o.G U := by
  intro s p hp
  refine ⟨fun a fa => namedCorrect theory run parse read hp fa,?_⟩
  intro k a b d valid
  obtain ⟨z,_,sz,_,forms⟩ := sub _ _ _ _ _ valid
  refine ⟨⟨z,sz⟩,?_⟩
  intro c sc
  have fc := forms c sc
  refine ⟨fc,?_⟩
  have input := atBase w valid.1 b d
  obtain ⟨e,he,se,uniq,out⟩ := sub _ _ _ _ _ input
  have fe := out e se
  have chosen : (∃ y, memberN w o.X ((k ⋆ (b+1) ⋆ b ⋆ d ⋆ a) ⋆ y) ∧
      Oracles.forced w o (b+1) y) ↔ Oracles.forced w o (b+1) e :=
    ⟨fun ⟨y,hy,test⟩ => uniq y hy ▸ test,fun h => ⟨e,he,h⟩⟩
  let t := max (b+1) s
  have l : b+1 ≤ t := le_max_left ..
  have r : s ≤ t := le_max_right ..
  obtain ⟨u,hu,_⟩ := run.2 (b+1)
  obtain ⟨q,hq,_,_,iso,_⟩ := run.2 t
  unfold decisionN
  rw [Oracles.readTuple w o read,parse,and_iff_right valid.1,chosen,forcedAt run hu,
    namedCorrect theory run parse read hp fc,stable theory run l hu hq fe,
    stable theory run r hp hq fc]
  have A := fe.weaken l
  have B := fc.weaken r
  have ec := implicationOfInstance theory A B (coh _ _ _ _ _ _ _ _ ⟨input,valid,.inl se,sc⟩)
  have ce := implicationOfInstance theory B A (coh _ _ _ _ _ _ _ _ ⟨valid,input,.inl sc,se⟩)
  exact ⟨fun g => transitive theory iso.1.1 A B g ec,fun g => transitive theory iso.1.1 B A g ce⟩

theorem booleanOfAgreement (theory : TheoryN w L T) (run : Sequence w L T I G)
    (agree : Agreement w L T G U) : BooleanLaw w L U := by
  intro s a fa
  obtain ⟨p,hp,_,_,iso,_⟩ := run.2 s
  have read := (agree _ _ hp).1
  have rules := (theory.logic s p iso.1.1).2.1 a fa
  constructor
  · rw [read _ (CheckN.neg fa),read _ fa]
    exact ⟨fun g h => rules.1 iso.1 ⟨h,g⟩,fun h => (iso.2 _ fa).resolve_left h⟩
  · intro b fb
    rw [read _ (CheckN.imp fa fb),read _ fa,read _ fb]
    obtain ⟨mp',left,right⟩ := (rules.2.2 b fb).2
    exact ⟨fun g h => mp' ⟨h,g⟩,fun h => (iso.2 _ fa).elim (fun x => right (h x)) left⟩

end Agreement

section Equality
variable {n x y : World.Num w}

theorem freeAtRoot (x : N) : Recorded w (MatchStep w true x x) 0 :=
  Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl

theorem variableAt (h : x < n) : CheckN w L (fun i => i < n) 1 (varN w x) :=
  Recorded.zero syntaxPersistent fun _ =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl
      ⟨x,rfl,.inr ⟨rfl,.inr ⟨h,rfl,freeAtRoot x⟩⟩⟩⟩)⟩

theorem equalForm (hx : x < n) (hy : y < n) : FormN w L n (equalN w (varN w x) (varN w y)) :=
  Recorded.two syntaxPersistent (variableAt hx) (variableAt hy) fun _ p q =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,p,q⟩)⟩⟩

/-- Substitute z for the first variable of x = y, keeping y fixed.
The resulting two names may coincide. -/
theorem equalInstance (ne : y ≠ x) (z : N) : InstN w L x (varN w z)
    (equalN w (varN w x) (varN w y)) (equalN w (varN w z) (varN w y)) := by
  let t := varN w z
  let F := SyntaxN w L unrestricted (some (x,t))
  have insertTerm : Recorded w F (nodeN w (tag w 3) 0 t t 0) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inr rfl,.inl
        ⟨z,rfl,.inl ⟨rfl,rfl,freeAbsent true (freeAtRoot z)⟩⟩⟩)⟩
  have first : Recorded w F (nodeN w 1 0 (varN w x) t 0) :=
    Recorded.one syntaxPersistent insertTerm fun _ p =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,
        .inr ⟨rfl,.inr ⟨rfl,.inl ⟨rfl,freeAbsent false (freeAtRoot x),rfl,p⟩⟩⟩⟩⟩)⟩
  have second : Recorded w F (nodeN w 1 0 (varN w y) (varN w y) 0) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨y,rfl,
        .inr ⟨rfl,.inr ⟨rfl,.inr ⟨ne,rfl,freeAtRoot y⟩⟩⟩⟩⟩)⟩
  exact Recorded.two syntaxPersistent first second fun _ p q =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,p,q⟩)⟩⟩

/-- Directed replacement suffices in both directions, since replacing
in a negated context transfers a negative answer as well. -/
theorem equalityOfAgreement (theory : TheoryN w L T) (run : Sequence w L T I G)
    (agree : Agreement w L T G U) (bool : BooleanLaw w L U) : EqualityLaw w L U := by
  have forward {n x a t u c e} (ft : FormN w L n (equalN w t u))
      (fc : FormN w L n c) (fe : FormN w L n e)
      (ic : InstN w L x t a c) (ie : InstN w L x u a e)
      (eq : namedN w U (equalN w t u)) (yes : namedN w U c) : namedN w U e := by
    obtain ⟨p,hp,_,_,iso,_⟩ := run.2 n
    have read := (agree n p hp).1
    exact (read _ fe).mpr (theory.generalization.replacementLaw n p x a t u c e
      ⟨iso.1.1,ft,fc,fe,ic,ie,(read _ ft).mp eq,(read _ fc).mp yes⟩)
  have self (i : N) : sameNameN w U i i := by
    obtain ⟨p,hp,_,_,iso,_⟩ := run.2 (i+1)
    have hi : i < i+1 := (D03.ltNext w).mpr le_rfl
    have f := equalForm (L := L) hi hi
    exact ((agree _ _ hp).1 _ f).mpr ((theory.generalization.imp iso.1.1 f).mpr
      (Provable.under iso.1.1.openFormula (Provable.refl f.openFormula)))
  have move {i j k : N} (ij : sameNameN w U i j) (ik : sameNameN w U i k) :
      sameNameN w U j k := by
    let n := max i (max j k) + 1
    have hi : i < n := (D03.ltNext w).mpr (le_max_left ..)
    have hj : j < n := (D03.ltNext w).mpr ((le_max_left ..).trans (le_max_right ..))
    have hk : k < n := (D03.ltNext w).mpr ((le_max_right ..).trans (le_max_right ..))
    exact forward (equalForm hi hj) (equalForm hi hk) (equalForm hj hk)
      (equalInstance hk.ne i) (equalInstance hk.ne j) ij ik
  constructor
  · exact fun i j _ => ⟨self i,fun ij => move ij (self i),
      fun ⟨ij,jk⟩ => move (move ij (self i)) jk⟩
  · rintro n x a t u c e ⟨ft,fc,fe,ic,ie,eq⟩
    refine ⟨forward ft fc fe ic ie eq,fun he => ?_⟩
    by_contra hn
    have g := forward ft (CheckN.neg fc) (CheckN.neg fe) ic.neg ie.neg eq ((bool _ _ fc).1.mpr hn)
    exact (bool _ _ fe).1.mp g he

end Equality

section Existentials

variable (w)
def visit (k a b d r : N) := (k ⋆ a ⋆ b ⋆ d) ⋆ r

theorem visits (k a b d n : N) :
    ∃ r, n < visit w k a b d r ∧
      ∀ i, i < k → entry w b d i < visit w k a b d r := by
  have h := sound w (fun _ => 0) RMPrincipal.cofinal
  simp only [RMModelData.every, RMModelData.someNum, RMModelData.both,
    RMModelData.below, RMSyntax.each, RMModelData.entails, RMModelData.reads,
    RMPrincipal.stage, sAll,sEx,sAnd,sImp,sLt,sRead,ep] at h
  specialize h k a b d n
  change (∃ r, _ ∧ _) at h
  simpa [visit,show ∀ i, (FirstOrder.Language.Term.var i : Tm) = v i from fun _ => rfl] using h

variable {w}

/-- Obtain a witness at an actual visit past any specified bound. -/
theorem scheduledOfAgreement (run : Sequence w L T I G) (agree : Agreement w L T G U) :
    Scheduled w L G U := by
  intro k x a b d n
  dsimp only
  rintro ⟨formE,yes⟩
  let e := existential w x a
  obtain ⟨r,late,small⟩ := visits w k e b d n
  let s := RMPrincipal.Task w k x a b d r
  have valid : Valid w L k s b d e := ⟨formE,small⟩
  obtain ⟨p,hp,_,_,_,q,hq,_,scheduledAt⟩ := run.2 s
  obtain ⟨y,u,sub,fy,give⟩ := scheduledAt k x a b d r ⟨rfl,valid⟩
  have test := agree s p hp
  have namedE := ((test.2 k e b d valid).2 _ sub).2.mp yes
  obtain ⟨c,instC,fc,_,_,forcedC⟩ := give ((test.1 _ fy).mp namedE)
  exact ⟨r,late,valid,y,u,c,q,sub,instC,hq,fc,((agree _ q hq).1 _ fc).mpr forcedC⟩

theorem identityExists (n : N) : ∃ b d, ∀ i, i < n → i = R b d i := by
  exact D03.tabulate w (fun _ => 0) (a := .equal (v 14) (v 15)) (.basic (.equal ..))
    (fun i y => i = y) (by intros; simp [sEq]) (fun i => ⟨i,rfl⟩) n

/-- Use the identity record twice. First, the actual substitution output
at arity n follows from the given positive test by equality replacement.
Second, compare the scheduled substitution at its own arity with the
original existential before opening the outer binder. -/
theorem positiveInstance (coh : Coherent w L) (op : Opens w L)
    (theory : TheoryN w L T) (run : Sequence w L T I G) (agree : Agreement w L T G U)
    (schedule : Scheduled w L G U) {n x a : N}
    (ex : FormN w L n (existential w x a)) (yes : namedN w U (existential w x a)) :
    ∃ i c, InstN w L x (varN w i) a c ∧ namedN w U c := by
  obtain ⟨b,d,hid⟩ := identityExists n
  let e := existential w x a
  have valid : Valid w L n n b d e := ⟨ex,fun i hi => (hid i hi) ▸ hi⟩
  have start : Route w L n n b d e e := .inr ⟨rfl,hid⟩
  obtain ⟨p,hp,_,_,iso,_⟩ := run.2 n
  have read := agree n p hp
  obtain ⟨⟨f,sf⟩,all⟩ := read.2 n e b d valid
  obtain ⟨ff,key⟩ := all f sf
  have ef := implicationOfInstance theory ex ff (coh _ _ _ _ _ _ _ _ ⟨valid,valid,start,sf⟩)
  have ans := key.mpr ((read.1 f ff).mpr
    (transitive theory iso.1.1 ex ff ((read.1 e ex).mp yes) ef))
  obtain ⟨r,_,later,y,u,c,q,out,ins,_,_,hc⟩ := schedule n x a b d n ⟨ex,ans⟩
  have rename := coh _ _ _ _ _ _ _ _ ⟨valid,later,start,out⟩
  exact ⟨_,c,op x a y u _ c rename ins,hc⟩

/-- Move a positive term instance and its existential to a common stage
before applying existential introduction. -/
theorem introduce (theory : TheoryN w L T) (run : Sequence w L T I G)
    (agree : Agreement w L T G U) (parse : ∀ a, namedN w U a → FormN w L (a+1) a)
    {n x a t c : N} (ex : FormN w L n (existential w x a)) (ht : CheckN w L unrestricted 1 t)
    (ic : InstN w L x t a c) (hc : namedN w U c) : namedN w U (existential w x a) := by
  let s := max n (c+1)
  obtain ⟨p,hp,_,_,iso,_⟩ := run.2 s
  have f := ex.weaken (le_max_left n (c+1))
  have g := (parse _ hc).weaken (le_max_right n (c+1))
  have read := (agree s p hp).1
  exact (read _ f).mpr (theory.generalization.witness iso.1.1 ht ic g f ((read _ g).mp hc))

theorem instancesOfSchedule (coh : Coherent w L) (op : Opens w L)
    (theory : TheoryN w L T) (run : Sequence w L T I G) (agree : Agreement w L T G U)
    (schedule : Scheduled w L G U) (parse : ∀ a, namedN w U a → FormN w L (a+1) a) :
    Instances w L U := by
  intro n x a ex
  refine ⟨⟨positiveInstance coh op theory run agree schedule ex,?_⟩,?_⟩
  · rintro ⟨i,c,ins,yes⟩
    exact introduce theory run agree parse ex (variableTerm L i) ins yes
  · rintro t c ⟨ht,ins,yes⟩
    exact introduce theory run agree parse ex ht ins yes

end Existentials

/-- All clauses for the *same* comprehension, including positive
term instances whose arities are not part of the query. -/
theorem verifyAll {o : Oracles} {ρ : Env w} (coh : Coherent w L) (op : Opens w L)
    (h : S w ρ (inputs o L I)) (read : Oracles.ReadsTable w o U ρ) :
    S w ρ (table L o.T o.G U 0) := by
  obtain ⟨theory,run,parse,sub⟩ := interpretInputs w h
  have agree := agreementOfTests coh theory run parse sub read
  have bool := booleanOfAgreement theory run agree
  have schedule := scheduledOfAgreement run agree
  have checked (a) (yes : namedN w U a) : FormN w L (a+1) a :=
    (parse _ _).mp ((Oracles.readNamed w o read a).mp yes).1
  exact (tableV (w := w) (ρ := ρ) (i := 0)).mpr
    ⟨agree,bool,equalityOfAgreement theory run agree bool,
      instancesOfSchedule coh op theory run agree schedule checked,schedule⟩

section SetRules
open RMLogic.Derivation
open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
local notation "D" => Derives RCA0
local notation "V" => (FirstOrder.Language.Term.var : Nat → Tm)
set_option maxHeartbeats 2000000

/-- Elimination of a set auxiliary to both the input and the goal. -/
theorem bindSet {u : Nat} {h a b : Formula} (freshH : u ∉ h.fs) (freshB : u ∉ b.fs)
    (produce : D (.imp h (.exSet u a)))
    (useSet : D (.imp h (.imp a b))) : D (.imp h b) := by
  have k : D (.imp (.exSet u a) (.imp h b)) := by
    apply Transport.eliminateGraph (by simp [Formula.fs,freshH,freshB])
    apply Henkin.complete
    intro W
    rw [W.imp,W.imp]
    exact fun ha hh => W.elim₂ useSet hh ha
  exact applyD (composeD k produce) (assumeD h)

theorem extendSet {u : Nat} {h a b : Formula} (freshH : u ∉ h.fs)
    (produce : D (.imp h (.exSet u a)))
    (extend : D (.imp h (.imp a b))) : D (.imp h (.exSet u (.conj a b))) := by
  refine bindSet freshH (by simp [Formula.exSet,Formula.fs]) produce ?_
  apply prove
  intro W ρ
  rw [sImp,sImp]
  intro hh ha
  have hb := (sImp ..).mp ((sImp ..).mp (RMGraphs.sound W ρ extend) hh) ha
  exact RMPrincipal.Construction.setIntro u ((sAnd ..).mpr ⟨ha,hb⟩)

open RMModelData

private theorem fsArith (a : Arithmetic.Fm []) : (ofArithmetic a).fs = ∅ := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | _ => simp_all [ofArithmetic,Formula.fs]

private theorem fsRead (b d i x : Tm) : (read b d i x).fs = ∅ := by
  simp [RMRecords.read,residue,division,boundedEx,comparison,le,lt,Formula.ex,Formula.conj,
    Formula.fs,fsArith]

private theorem fsChecked (L : Nat) (ok : Tm → Pred) (m a : Tm) (n : Nat)
    (ho : ∀ x i, (ok x i).fs = ∅) : (checked L ok m a n).fs = {L} := by
  simp [checked,syntaxStep,absent,matchVar,trace,someNum,every,both,either,entails,
    no,RMModelData.eq,RMModelData.below,letter,has,reads,Formula.ex,Formula.conj,
    Formula.disj,Formula.fs,fsRead,lt,fsArith,ho]

private theorem fsForm (L : Nat) (k a : Tm) (n : Nat) : (form L k a n).fs = {L} :=
  fsChecked L _ _ _ _ (fun _ _ => fsArith _)

private theorem fsInst (L : Nat) (x t a b : Tm) (n : Nat) : (inst L x t a b n).fs = {L} := by
  simp [inst,syntaxStep,absent,matchVar,trace,someNum,every,both,either,entails,
    no,RMModelData.eq,RMModelData.below,letter,has,reads,Formula.ex,Formula.conj,
    Formula.disj,Formula.fs,fsRead,lt,fsArith,anyName]

theorem setIntro {u v : Nat} {a b : Formula} (eq : a.instSet u v = b) :
    D (.imp b (.exSet u a)) := by
  have d : D (.imp (.allSet u a.neg) b.neg) :=
    ⟨.instSet u a.neg v _ (by subst b; rfl)⟩
  apply Henkin.complete
  intro W
  rw [W.imp,Formula.exSet,W.neg]
  exact fun hb hn => (W.neg _).mp (W.elim d hn) hb

theorem substAll (i : Nat) (a : Formula) (τ : Nat → Nat) :
    (Formula.all i a).subst V τ = .all i (a.subst V τ) := by
  simp [Formula.subst,Formula.binder]

theorem substArith (a : Arithmetic.Fm []) (τ : Nat → Nat) :
    (ofArithmetic a).subst V τ = ofArithmetic a := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | _ => simp_all only [ofArithmetic,substAll,Formula.subst,tid]

theorem subNeg (a : Formula) (τ : Nat → Nat) :
    a.neg.subst V τ = (a.subst V τ).neg := rfl
theorem subImp (a b : Formula) (τ : Nat → Nat) :
    (a.imp b).subst V τ = (a.subst V τ).imp (b.subst V τ) := rfl
theorem subEq (a b : Tm) (τ : Nat → Nat) :
    (Formula.equal a b).subst V τ = .equal a b := by simp [Formula.subst,tid]
theorem subMem (a : Tm) (n : Nat) (τ : Nat → Nat) :
    (Formula.mem a n).subst V τ = .mem a (τ n) := by simp [Formula.subst,tid]

theorem substRead (b d i x : Tm) (τ : Nat → Nat) :
    (RMRecords.read b d i x).subst V τ = RMRecords.read b d i x := by
  simp only [RMRecords.read,residue,division,boundedEx,comparison,le,lt,Formula.ex,Formula.conj,
    substAll,subNeg,subImp,subEq,substArith]

theorem substForm (L : Nat) (k a : Tm) (i : Nat) (τ : Nat → Nat) :
    (form L k a i).subst V τ = form (τ L) k a i := by
  simp only [form,checked,syntaxStep,absent,matchVar,trace,someNum,every,both,either,entails,
    no,RMModelData.eq,RMModelData.below,letter,has,reads,Formula.ex,Formula.conj,
    Formula.disj,lt,substAll,subNeg,subImp,subMem,subEq,substArith,substRead,ite_true,ite_false,
    Bool.false_eq_true]

theorem substInst (L : Nat) (x t a b : Tm) (i : Nat) (τ : Nat → Nat) :
    (inst L x t a b i).subst V τ = inst (τ L) x t a b i := by
  simp only [inst,syntaxStep,absent,matchVar,trace,someNum,every,both,either,entails,
    no,RMModelData.eq,RMModelData.below,letter,has,reads,Formula.ex,Formula.conj,
    Formula.disj,lt,substAll,subNeg,subImp,subMem,subEq,substArith,substRead,ite_true,ite_false,
    Bool.false_eq_true,anyName]

theorem substTerm (L : Nat) (a : Tm) (i : Nat) (τ : Nat → Nat) :
    (checked L anyName one a i).subst V τ = checked (τ L) anyName one a i := by
  simp only [checked,syntaxStep,absent,matchVar,trace,someNum,every,both,either,entails,
    no,RMModelData.eq,RMModelData.below,letter,has,reads,Formula.ex,Formula.conj,
    Formula.disj,lt,substAll,subNeg,subImp,subMem,subEq,substArith,substRead,ite_true,ite_false,
    Bool.false_eq_true,anyName]

theorem substTable (L T G U : Nat) (τ : Nat → Nat) :
    (table L T G U 0).subst V τ = table (τ L) (τ T) (τ G) (τ U) 0 := by
  simp only [table,agreement,boolean,equality,instances,scheduledWitnesses,sameName,named,
    decision,validInput,each,substP,pass,impliesP,belongs,closureP,trace,
    someNum,every,both,either,entails,equiv,no,RMModelData.eq,RMModelData.below,has,reads,
    Formula.ex,Formula.conj,Formula.disj,Formula.iff,lt,substAll,subNeg,subImp,subMem,subEq,
    substArith,substRead,substForm,substInst,substTerm,ite_true,ite_false,Bool.false_eq_true]

theorem freshTable {L T G U x : Nat} (l : x ≠ L) (t : x ≠ T) (g : x ≠ G) :
    x ∉ (Formula.exSet U (table L T G U 0)).fs := by
  have ht (a : Tm) (i : Nat) : (checked L anyName one a i).fs = {L} :=
    fsChecked L _ _ _ _ (fun _ _ => rfl)
  by_cases h : x = U
  · simp [Formula.exSet,Formula.fs,h]
  simp [Formula.exSet,table,agreement,boolean,equality,instances,scheduledWitnesses,
    sameName,named,decision,validInput,each,substP,pass,impliesP,belongs,closureP,trace,
    someNum,every,both,either,entails,equiv,no,RMModelData.eq,RMModelData.below,has,reads,
    Formula.ex,Formula.conj,Formula.disj,Formula.iff,Formula.fs,lt,fsArith,fsRead,fsForm,
    fsInst,ht,h,l,t,g]

theorem rebindTable {L T G U X : Nat}
    (l : X ≠ L) (t : X ≠ T) (g : X ≠ G)
    (l' : U ≠ L) (t' : U ≠ T) (g' : U ≠ G) :
    D (.imp (.exSet X (table L T G X 0)) (.exSet U (table L T G U 0))) := by
  apply Transport.eliminateGraph (freshTable l t g)
  apply setIntro (v := X)
  simp [Formula.instSet,substTable,l'.symm,t'.symm,g'.symm]

theorem rebindParse {L P Q : Nat} (p : P ≠ L) (q : Q ≠ L) :
    D (.imp (.exSet P (parseSpec P L 0)) (.exSet Q (parseSpec Q L 0))) := by
  apply Transport.eliminateGraph
  · by_cases h : P = Q
    · simp [h,Formula.exSet,Formula.fs]
    simp [Formula.exSet,parseSpec,every,equiv,has,Formula.iff,Formula.conj,Formula.fs,fsForm,h,p]
  apply setIntro (v := P)
  simp [Formula.instSet,parseSpec,every,equiv,has,Formula.iff,Formula.conj,substAll,
    subNeg,subImp,subMem,substForm,q.symm]

theorem rebindSub {L P Q : Nat} (p : P ≠ L) (q : Q ≠ L) :
    D (.imp (.exSet P (subSpec P L 0)) (.exSet Q (subSpec Q L 0))) := by
  apply Transport.eliminateGraph
  · by_cases h : P = Q
    · simp [h,Formula.exSet,Formula.fs]
    simp [Formula.exSet,subSpec,validInput,each,substP,pass,someNum,every,both,entails,
      RMModelData.eq,RMModelData.below,has,reads,Formula.ex,Formula.conj,Formula.fs,
      lt,fsArith,fsRead,fsForm,fsInst,h,p]
  apply setIntro (v := P)
  simp [Formula.instSet,subSpec,validInput,each,substP,pass,someNum,every,both,entails,
    RMModelData.eq,RMModelData.below,has,reads,Formula.ex,Formula.conj,lt,substAll,subNeg,
    subImp,subMem,subEq,substArith,substRead,substForm,substInst,q.symm]

/-- Eliminate a temporarily named graph. Choosing the name after the
other formulas have been built avoids side conditions between graphs. -/
theorem temporary (L : Nat) (H B : Formula) (A : Nat → Formula)
    (produce : ∀ u, u ≠ L → D (.imp H (.exSet u (A u))))
    (useGraph : ∀ u, D (.imp (.conj H (A u)) B)) : D (.imp H B) := by
  let l := insert L (H.fs ∪ B.fs)
  let u := fresh l
  have f : u ∉ insert L (H.fs ∪ B.fs) := fun e => lt_irrefl _ (freshGt l u e)
  simp only [Finset.mem_insert,Finset.mem_union,not_or] at f
  exact bindSet f.2.1 f.2.2 (produce u f.1) (curryD (useGraph u))

end SetRules

section Assembly
local notation "D" => Derives RCA0
open RMModelData (theoryP language)

theorem languageOfTheory (L T : Nat) : D (.imp (theoryP L T 0) (language L)) := by
  apply prove
  intro W r
  rw [sImp]
  intro h
  have lang := ((theoryV (w := W) (r := r) (n := 0) (L := L) (T := T)).mp h).1
  exact (Transport.langView (env := r) (n := 1) (L := L)).mpr
    ((Transport.langView (env := r) (n := 0) (L := L)).mp lang)

/-- Use complementary positive searches to form the decision set, then
identify its sections and all their laws before discharging the graph
hypotheses. -/
theorem constructAll (coh : ∀ W, Coherent W L) (op : ∀ W, Opens W L)
    (o : Oracles) (I U : Nat) (l : U ≠ L) (t : U ≠ o.T) (g : U ≠ o.G) :
    D (.imp (inputs o L I) (.exSet U (table L o.T o.G U 0))) := by
  have comp (W : World) (r : Env W) (h : S W r (inputs o L I)) (x : W.Num) :
      S W (update r 0 x) o.positive ↔ ¬ S W (update r 0 x) o.negative := by
    obtain ⟨_,run,parse,sub⟩ := interpretInputs W h
    have tot := testsTotal W o run parse sub
    exact keysComplement W _ _ _ _ _ (fun _ => o.complement tot false _)
      (fun _ _ _ _ => o.complement tot true _)
  have pos : Pos o.positive := keysP (o.testP ..) (o.testP ..)
  have neg : Pos o.negative :=
    .either (.basic (.neg keyRangeD)) (keysP (o.testP ..) (o.testP ..))
  obtain ⟨p,X,_,_,freshX,f,dp,prod⟩ :=
    comprehendTests {L,o.T,o.G} _ _ _ pos neg comp
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at f
  refine composeD (rebindTable f.1 f.2.1 f.2.2 l t g) ?_
  refine bindSet freshX (by simp [Formula.exSet,Formula.fs]) prod ?_
  apply prove
  intro W r
  rw [sImp,sImp]
  intro h m
  exact RMPrincipal.Construction.setIntro X
    (verifyAll (coh W) (op W) h (Oracles.readTable W o dp m))

theorem eliminateGraphs (coh : ∀ W, Coherent W L) (op : ∀ W, Opens W L)
    (T I G U : Nat) (l : U ≠ L) (t : U ≠ T) (g : U ≠ G) :
    D (.imp (.conj (theoryP L T 0) (commitments L T I G 0))
      (.exSet U (table L T G U 0))) := by
  have lang := composeD (languageOfTheory L T) (leftD _ (commitments L T I G 0))
  refine temporary L _ _ (fun P => parseSpec P L 0) ?_ ?_
  · intro P hp
    exact composeD (rebindParse (Nat.succ_ne_self L) hp)
      (composeD (RMSyntax.parsing L) lang)
  intro P
  refine temporary L _ _ (fun X => subSpec X L 0) ?_ ?_
  · intro X hx
    exact composeD (rebindSub (Nat.succ_ne_self L) hx)
      (composeD (RMSyntax.substitution L) (composeD lang (leftD ..)))
  intro X
  exact constructAll coh op ⟨P,X,G,T⟩ I U l t g

/-- Extend the actual principal commitments by their decision table.
The language, theory and covering list are the original free parameters. -/
theorem fromRenaming (coh : ∀ W L, Coherent W L) (op : ∀ W L, Opens W L) :
    RMDecisions.Expected.decisions := by
  intro L T I
  let G := max L (max T I) + 1
  have hl : L < G := Nat.lt_succ_of_le (le_max_left ..)
  have ht : T < G := Nat.lt_succ_of_le ((le_max_left T I).trans (le_max_right ..))
  refine extendSet (RMPrincipal.Construction.freshHyp L T I) (RMPrincipal.principal L T I) ?_
  have h := eliminateGraphs (fun W => coh W L) (fun W => op W L) T I G (G+1)
    (Nat.lt_succ_of_lt hl).ne' (Nat.lt_succ_of_lt ht).ne' (Nat.succ_ne_self _)
  exact composeD (curryD h) (leftD ..)

end Assembly

end Calculus
end

/-- Conditional assembly with exactly the two pending syntactic judgments. -/
theorem decisions_conditional (coherence : RMDecisionCoherence.Expected.coherence)
    (opening : RMDecisionOpening.Expected.opening) : RMDecisions.Expected.decisions :=
  Calculus.fromRenaming (Calculus.coherenceIn coherence) (Calculus.openingIn opening)

end PC2D1.FND05.RMDecisions

theorem _root_.«PC2D1».«FND05».«RMDecisions».«decisions» : _root_.«PC2D1».«FND05».«RMDecisions».«Expected».«decisions» :=
  @_root_.«PC2D1».«FND05».«RMDecisions».«decisions_conditional» (@_root_.«PC2D1».«FND05».«RMDecisionCoherence».«coherence») (@_root_.«PC2D1».«FND05».«RMDecisionOpening».«opening»)
