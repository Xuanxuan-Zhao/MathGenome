import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMPrincipal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMPrincipal
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open Arithmetic (zero succ)

theorem cofinal : Expected.cofinal := by
  apply prove
  intro w ρ
  change S w ρ (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.ex 5
    (.conj (lt (v 4) (stage (v 0) (v 1) (v 2) (v 3) (v 5)))
      (.all 6 (.imp (lt (v 6) (v 0)) (.ex 7 (.conj (read (v 2) (v 3) (v 6) (v 7))
        (lt (v 7) (stage (v 0) (v 1) (v 2) (v 3) (v 5))))))))))))))
  simp [sAll,sEx,sAnd,sImp,sLt,sRead,stage,ep]
  intro k a b d n
  let q := pairN w k (pairN w a (pairN w b d))
  let r := max b n + 1
  have h : max b n < pairN w q r := (w.discrete ..).mp (pBound w q r).2
  exact ⟨r,lt_of_le_of_lt (le_max_right ..) h,fun i _ =>
    lt_of_le_of_lt ((remEntry w b d i).le.trans (le_max_left ..)) h⟩

section Histories
variable (w : World) (ρ : Env w)
variable (A : w.Num → Prop) (B : w.Num → w.Num → w.Num → Prop)
variable (listed : w.Num → w.Num → Prop)

/-- Membership of the final output follows from the last certificate,
even at a nonstandard time. No induction on the list promise is needed. -/
theorem lastListed (base : ∀ x, A x → listed 0 x)
    (cert : ∀ i x y, B i x y → listed (i+1) y)
    {n y} (run : Run w A B n y) : listed n y := by
  obtain ⟨b,d,⟨init,steps⟩,rfl⟩ := run
  rcases (w.nn n).eq_or_lt with e|h
  · subst n
    exact base _ init
  obtain ⟨i,hi⟩ := w.diff (w.oneLe h)
  rw [add_comm] at hi
  subst n
  exact cert i _ _ (steps i ((w.discrete ..).mp le_rfl))

theorem extendHistory {n x y} (run : Run w A B n x) (step : B n x y) :
    Run w A B (n+1) y := by
  obtain ⟨b,d,⟨initial,steps⟩,rfl⟩ := run
  obtain ⟨u,t,p,last⟩ := push w b d (n+1) y
  have hn : n < n+1 := (w.discrete ..).mp le_rfl
  refine ⟨u,t,⟨?_,?_⟩,last.symm⟩
  · rw [p 0 ((w.nn n).trans_lt hn)]
    exact initial
  intro i hi
  rw [p i hi]
  rcases below w hi with e|rfl
  · rw [p (i+1) (add_lt_add_left e _)]
    exact steps i e
  · rw [last]
    exact step

/-- Only the history of the two positive tests is normalized. The
listing predicate can entail arbitrary additional information. -/
theorem listedTotal {a b : Formula} (ha : Pos a) (hb : Pos b) (h : compatible a b)
    (initial : Tot w (Init w ρ a))
    (base : ∀ x, Init w ρ a x → listed 0 x)
    (cert : ∀ i x y, Step w ρ b i x y → listed (i+1) y)
    (unique : ∀ i x, Un w (Step w ρ b i x))
    (advance : ∀ i x, listed i x → ∃ y, Step w ρ b i x y)
    (n : w.Num) : Tot w (Run w (Init w ρ a) (Step w ρ b) n) := by
  constructor
  · obtain ⟨p,hp,e⟩ := normal _ (.ex 3 (historyP ha hb))
    refine inductionS w ρ 7 p hp (fun i => ∃ y, Run w (Init w ρ a) (Step w ρ b) i y)
      ?_ (startRun w _ _ initial.1) ?_ n
    · intro i
      simp only [normS _ _ e,sEx,sHistory _ _ h]
    rintro i ⟨x,run⟩
    obtain ⟨y,step⟩ := advance i x (lastListed w _ _ listed base cert run)
    exact ⟨y,extendHistory w _ _ run step⟩
  · rintro _ ⟨u,t,k,rfl⟩ _ ⟨c,d,l,rfl⟩
    exact agreeTrace w _ _ initial.2 unique l k le_rfl

/-- The zeroth column of this binary graph gives the sequence. The
parameter in slot 0 can also be used for a family of searches. -/
theorem listedGraph {a b hyp : Formula} (ha : Pos a) (hb : Pos b) (h : compatible a b)
    (rules : ∀ (W : World) (r : Env W), S W r hyp → ∀ z,
      let s := update r 0 z
      ∃ P : W.Num → W.Num → Prop,
        Tot W (Init W s a) ∧
        (∀ x, Init W s a x → P 0 x) ∧
        (∀ i x y, Step W s b i x y → P (i+1) y) ∧
        (∀ i x, Un W (Step W s b i x)) ∧
        (∀ i x, P i x → ∃ y, Step W s b i x y)) :
    graph true hyp (history a b) := by
  have f4 := histFresh h 4 (Or.inl rfl)
  refine makeGraph (historyP ha hb) f4 (histFresh h 9 (Or.inr rfl)) (prove _ ?_)
  intro W r
  simp only [sImp,function,inputs,ite_true,sAll,sTotal _ _ 3 _ (by decide) f4,sHistory _ _ h]
  intro g z n
  obtain ⟨P,ini,base,cert,uni,adv⟩ := rules W r g z
  exact listedTotal W (update r 0 z) P ha hb h ini base cert uni adv n

end Histories

section Selection
variable (w : World) (ρ : Env w)

/-- Slot 10 indexes a successful list entry with output in 3.
Slot 11 indexes an earlier failure, with its own certificate. -/
def selectFirst (p q : Formula) : Formula :=
  .ex 10 (.conj p (boundedAll true 11 (v 10) q))

theorem selectPos {p q} (hp : Pos p) (hq : Pos q) : Pos (selectFirst p q) :=
  .ex 10 (.both hp (.loop 11 10 (by decide) hq))

def First (P : w.Num → w.Num → Prop) (Q : w.Num → Prop) (x : w.Num) :=
  ∃ i, P i x ∧ ∀ j, j < i → Q j

theorem selectView {p q : Formula} (h10 : 10 ∉ q.fv) (h3 : 3 ∉ q.fv) (x : w.Num) :
    S w (update ρ 3 x) (selectFirst p q) ↔
      First w (fun i y => S w (update (update ρ 3 y) 10 i) p)
        (fun j => S w (update ρ 11 j) q) x := by
  simp only [First,selectFirst,sEx,sAnd,sLoop _ _ 11 10 _ (by decide),update_self,
    update_comm (show (10:Nat) ≠ 11 by decide),sIdle w _ h10,
    update_comm (show (3:Nat) ≠ 11 by decide),sIdle w _ h3]

variable (P : w.Num → w.Num → Prop) (Q : w.Num → Prop)

theorem firstUnique (single : ∀ i, Un w (P i))
    (exclusive : ∀ i x, P i x → ¬ Q i) : Un w (First w P Q) := by
  rintro x ⟨i,a,b⟩ y ⟨j,c,d⟩
  rcases lt_trichotomy i j with e|rfl|e
  · exact (exclusive i x a (d i e)).elim
  · exact single i _ a _ c
  · exact (exclusive j y c (b j e)).elim

/-- The unbounded search needs induction only on the positive statement
that all earlier entries have rejection certificates. -/
theorem firstExists {q : Formula} (hq : Pos q) (h10 : 10 ∉ q.fv)
    (view : ∀ j, S w (update ρ 11 j) q ↔ Q j)
    (decision : ∀ i, Q i ↔ ¬ ∃ x, P i x)
    (cover : ∃ i x, P i x) : ∃ x, First w P Q x := by
  obtain ⟨i,x,hx⟩ := cover
  obtain ⟨p,hp,e⟩ := normal _ (.loop 11 10 (by decide) hq)
  by_contra h
  have all : ∀ j, j < i+1 → Q j := by
    refine inductionS w ρ 10 p hp (fun n => ∀ j, j < n → Q j) ?_
      (fun j hj => ((w.nn j).not_gt hj).elim) ?_ (i+1)
    · intro n
      simp only [normS _ _ e,sLoop _ _ 11 10 _ (by decide),update_self,
        update_comm (show (10:Nat) ≠ 11 by decide),sIdle w _ h10,view]
    intro n ih j hj
    rcases below w hj with k|rfl
    · exact ih j k
    apply (decision j).mpr
    rintro ⟨y,hy⟩
    exact h ⟨y,j,hy,ih⟩
  exact (decision i).mp (all i ((w.discrete ..).mp le_rfl)) ⟨x,hx⟩

end Selection

section Certificates
open RMModelData RMSyntax
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- The closure trace with an extra variable for the bound of the
universal loop. The internal arity and formula occupy slots 0 and 1. -/
def closureLine (e : Bool) : Formula :=
  .ex 7 (.conj (RMRecords.read (v 3) (v 4) (v 6) (v 7))
    (.disj (.equal (v 7) (pair (v 0) (v 1)))
      (.ex 8 (.ex 9 (.conj
        (.ex 10 (.conj (lt (v 10) (v 6))
          (RMRecords.read (v 3) (v 4) (v 10) (pair (succ (v 8)) (v 9)))))
        (.equal (v 7) (pair (v 8) (if e then exCode (v 8) (v 9) else allCode (v 8) (v 9)))))))))

def closureCert (e : Bool) : Formula :=
  .ex 3 (.ex 4 (.ex 5 (.conj (RMRecords.read (v 3) (v 4) (v 5) (pair zero (v 2)))
    (.ex 11 (.conj (.equal (v 11) (succ (v 5)))
      (boundedAll true 6 (v 11) (closureLine e)))))))

theorem closurePositive (e) : Pos (closureCert e) := by
  exact .ex _ (.ex _ (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (.basic (.equal ..))
    (.loop 6 11 (by decide) (.ex _ (.both (.basic (readD ..))
      (.either (.basic (.equal ..)) (.ex _ (.ex _ (.both
        (.ex _ (.both (.basic (.cmp true ..)) (.basic (readD ..)))) (.basic (.equal ..))))))))))))))

variable (w : World) (ρ : Env w)

theorem certView (e) :
    S w ρ (closureCert e) ↔ S w ρ (closureP e (v 0) (v 1) (v 2) 3) := by
  change _ ↔ S w ρ (.ex 3 (.ex 4 (.ex 5 (.conj
    (RMRecords.read (v 3) (v 4) (v 5) (pair zero (v 2)))
    (.all 6 (.imp (lt (v 6) (succ (v 5))) (closureLine e)))))))
  have h : 11 ∉ (closureLine e).fv := by cases e <;> decide
  simp [closureCert,sEx,sAnd,sEq,sLoop w _ 6 11 _ (by decide),sAll,sImp,sLt,
    update_comm (show (11:Nat) ≠ 6 by decide),sIdle w _ h]

private theorem varVal (i : Nat) : E w ρ (.var i) = ρ i := ev ..

theorem certShift (e) (x y : w.Num) :
    S w (update (update ρ 2 x) 3 y) (closureP e (v 0) (v 1) (v 3) 4) ↔
      S w (update ρ 2 y) (closureP e (v 0) (v 1) (v 2) 3) := by
  cases e <;>
    simp [closureP,trace,someNum,both,reads,every,entails,RMModelData.below,RMModelData.eq,either,
      sEx,sAnd,sAll,sImp,sLt,sRead,sOr,sEq,ep,exCode,allCode,negCode,Arithmetic.numeral,varVal]

theorem certTotal (e) :
    Tot w (fun x => S w (update ρ 2 x) (closureCert e)) := by
  have f := sound w ρ (RMSyntax.closures e)
  change S w ρ (.ex 2 (.conj (closureP e (v 0) (v 1) (v 2) 3)
    (.all 3 (.imp (closureP e (v 0) (v 1) (v 3) 4) (.equal (v 3) (v 2)))))) at f
  simp only [sEx,sAnd,sAll,sImp,sEq,ev,certShift,update_self,
    update_of_ne (show (2:Nat) ≠ 3 by decide)] at f
  obtain ⟨x,hx,u⟩ := f
  simp only [Tot,Un,certView]
  exact ⟨⟨x,hx⟩,fun y hy z hz => (u z hz).trans (u y hy).symm⟩

/-- Positive and negative answers use the same trace. Only the final
membership literal changes polarity. -/
def answer (T : Nat) (e yes : Bool) : Formula :=
  .ex 2 (.conj (closureCert e)
    (if yes then .mem (v 2) T else .neg (.mem (v 2) T)))

theorem answerPos (T e yes) : Pos (answer T e yes) := by
  apply Pos.ex
  refine .both (closurePositive e) (.basic ?_)
  cases yes
  · exact .neg (.mem ..)
  · exact .mem ..

theorem answerYes (T e) :
    Derives RCA0 (.iff (answer T e true) (belongs T e (v 0) (v 1) 2)) := by
  apply prove
  intro W r
  change S W r (.iff (answer T e true) (.ex 2 (.conj
    (closureP e (v 0) (v 1) (v 2) 3) (.mem (v 2) T))))
  simp only [sIff,answer,ite_true,sEx,sAnd,certView,iff_self]

theorem answerNo (T e) :
    Derives RCA0 (.iff (answer T e false) (belongs T e (v 0) (v 1) 2).neg) := by
  apply prove
  intro W r
  rw [sIff,sNeg,← (sIff ..).mp (sound W r (answerYes T e))]
  obtain ⟨⟨x,hx⟩,u⟩ := certTotal W r e
  simp only [answer,Bool.false_eq_true,ite_false,ite_true,sEx,sAnd,sNeg]
  constructor
  · rintro ⟨a,ha,hn⟩ ⟨b,hb,hm⟩
    obtain rfl := u a ha b hb
    exact hn hm
  exact fun h => ⟨x,hx,fun m => h ⟨x,hx,m⟩⟩

theorem membershipCertificates (T e) :
    normalized (belongs T e (v 0) (v 1) 2) ∧
    normalized (belongs T e (v 0) (v 1) 2).neg := by
  obtain ⟨p,hp,dp⟩ := normal _ (answerPos T e true)
  obtain ⟨q,hq,dq⟩ := normal _ (answerPos T e false)
  refine ⟨⟨p,hp,prove _ ?_⟩,⟨q,hq,prove _ ?_⟩⟩
  · intro W r
    exact (sIff ..).mpr ((normS W r (answerYes T e)).trans (normS W r dp).symm)
  · intro W r
    exact (sIff ..).mpr ((normS W r (answerNo T e)).trans (normS W r dq).symm)

end Certificates

noncomputable section
open RMSyntax Bridge Bridge.Positive
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {w : World} {L T I : Nat}
local notation "N" => World.Num w
local notation "P" => pairN w
local notation "R" => RMGraphs.entry w
variable {k l a b c d x y s t : World.Num w}

def existential (w : World) (x a : w.Num) := negN w (allN w x (negN w a))
def Shape (w : World) (a : w.Num) := ∃ x u, a = existential w x u

def Link (w : World) (L : Nat) (x t s a b : w.Num) :=
  Recorded w (SyntaxN w L unrestricted (some (x,t))) (nodeN w 0 s a b 0)

theorem linkCases (g : Link w L x t s a b) :
    (∃ r u v, a = atomN w r u ∧ b = atomN w r v) ∨
    (∃ u v, a = equalN w u v) ∨
    (∃ u v, a = negN w u ∧ b = negN w v ∧ Link w L x t s u v) ∨
    (∃ u v, a = impN w u v) ∨
    (∃ i j u v, a = allN w i u ∧ b = allN w j v ∧ Link w L x t (P (P i j) s) u v) := by
  obtain ⟨m,z,f,h,n,e,H⟩ := Recorded.casesLast syntaxPersistent g
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Witness.nodeInj e
  rcases H with ⟨_,H⟩|⟨h|h,_⟩|⟨h|h,_⟩
  · rcases H with ⟨r,_,u,v,_,f,h,_⟩|⟨u,v,_,_,f,_⟩|h|⟨u,v,_,_,f,_⟩|h
    · exact .inl ⟨r,u,v,f,h⟩
    · exact .inr (.inl ⟨u,v,f⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨u,v,f⟩)))
    exact .inr (.inr (.inr (.inr h)))
  · exact (zero_ne_one h).elim
  · exact (tag_ne (w := w) 2 h.symm).elim
  · exact (tag_ne (w := w) 1 h.symm).elim
  · exact (tag_ne (w := w) 3 h.symm).elim

theorem linkNeg (g : Link w L x t s (negN w a) b) :
    ∃ v, b = negN w v ∧ Link w L x t s a v := by
  rcases linkCases g with ⟨_,_,_,e,_⟩|⟨_,_,e⟩|⟨_,v,e,h,p⟩|⟨_,_,e⟩|⟨_,_,_,_,e,_⟩
  · exact (Witness.diffTag (i := 4) (j := 2) (by decide) e).elim
  · exact (Witness.diffTag (i := 4) (j := 3) (by decide) e).elim
  · obtain rfl := (pInj w e).2
    exact ⟨v,h,p⟩
  · rw [Witness.impPair] at e
    exact (Witness.diffTag (i := 4) (j := 5) (by decide) e).elim
  exact (Witness.diffTag (i := 4) (j := 6) (by decide) e).elim

theorem linkShape (g : InstN w L x t a b) (h : Shape w a) : Shape w b := by
  obtain ⟨i,u,rfl⟩ := h
  obtain ⟨v,rfl,f⟩ := linkNeg (x := x) (t := t) (s := 0) (L := L) g
  rcases linkCases f with ⟨_,_,_,e,_⟩|⟨_,_,e⟩|⟨_,_,e,_⟩|⟨_,_,e⟩|⟨_,j,_,_,e,rfl,p⟩
  · exact (Witness.diffTag (i := 6) (j := 2) (by decide) e).elim
  · exact (Witness.diffTag (i := 6) (j := 3) (by decide) e).elim
  · exact (Witness.diffTag (i := 6) (j := 4) (by decide) e).elim
  · rw [Witness.impPair] at e
    exact (Witness.diffTag (i := 6) (j := 5) (by decide) e).elim
  obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
  obtain ⟨z,rfl,_⟩ := linkNeg p
  exact ⟨j,z,rfl⟩

theorem prefixShape {e : Bool} (g : Subst.Prefix w L e l b d a k c)
    (h : Shape w a) : Shape w c := by
  obtain ⟨u,v,rfl,rfl,steps⟩ := g
  let r : Env w := fun j => match j with | 0 => k | 1 => u | _ => v
  have z (j) (hj : j < 3) := param r hj
  have pos : Unary w (fun i => k < i ∨ Shape w (R u v i)) := by
    refine ⟨r,3,Def.or (.lt (z 0 (by decide)) .last) ?_⟩
    unfold Shape
    apply Def.ex
    apply Def.ex
    simp_rw [show ∀ i x y, R u v i = existential w x y ↔ existential w x y = R u v i from fun _ _ _ => eq_comm]
    exact Def.read (z 1 (by decide)).up.up (z 2 (by decide)).up.up Term.last.up.up
      (Term.last.up.all Term.last.neg).neg
  refine Positive.interval (Q := fun i => Shape w (R u v i)) pos h ?_ k le_rfl
  intro i hi a
  have f := steps i hi
  cases e <;> exact linkShape f a

theorem substShape (g : Subst.SubstN w L k l b d a c) (h : Shape w a) : Shape w c := by
  obtain ⟨_,p,q⟩ := g
  exact prefixShape q (prefixShape p h)


/-- Delete the outermost binder from every nonempty stack in a bounded table. -/
def Pop (w : World) (b d n : w.Num) :=
  ∀ i, i < n → ∃ z, z = RMGraphs.entry w b d i ∧ ∀ h, h < i+1 → ∀ u, u < i+1 →
    i ≠ pairN w h u ∨ ((u = 0 ∧ z = 0) ∨ (u ≠ 0 ∧ ∃ v, v = RMGraphs.entry w b d u ∧ z = pairN w h v))

theorem popTable (n : N) : ∃ b d, Pop w b d n := by
  have pos : Unary w (fun i => ∃ b d, Pop w b d i) := by
    refine ⟨fun _ => 0,0,?_⟩
    unfold Pop
    apply Def.ex
    apply Def.ex
    apply Def.loop Term.last.up.up
    apply Def.ex
    apply Def.and (Def.read Term.last.up.up.up Term.last.up.up Term.last.up .last)
    apply Def.loop Term.last.up.succ
    apply Def.loop Term.last.up.up.succ
    apply Def.or (Def.ne Term.last.up.up.up (.pair Term.last.up .last))
    apply Def.or (Def.and (Def.eq .last .zero) (Def.eq Term.last.up.up .zero))
    apply Def.and (Def.ne .last .zero)
    apply Def.ex
    exact Def.and (.read Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up .last)
      (.eq Term.last.up.up.up (.pair Term.last.up.up .last))
  refine Positive.induction pos ⟨0,0,fun _ e => ((w.nn _).not_gt e).elim⟩ ?_ n
  rintro i ⟨b,d,h⟩
  have choice : ∃ z, ∀ j u, i = P j u →
      (u = 0 ∧ z = 0) ∨ (u ≠ 0 ∧ z = P j (R b d u)) := by
    by_cases e : ∃ j u, i = P j u
    · obtain ⟨j,u,rfl⟩ := e
      refine ⟨if u = 0 then 0 else P j (R b d u),?_⟩
      intro a c f
      obtain ⟨rfl,rfl⟩ := pInj w f
      split
      · exact .inl ⟨by assumption,rfl⟩
      exact .inr ⟨by assumption,rfl⟩
    exact ⟨0,fun j u f => (e ⟨j,u,f⟩).elim⟩
  obtain ⟨z,hz⟩ := choice
  obtain ⟨r,t,keep,last⟩ := push w b d i z
  refine ⟨r,t,?_⟩
  intro a ha
  rcases RMGraphs.below w ha with f|rfl
  · obtain ⟨v,rfl,g⟩ := h a f
    refine ⟨_,(keep a f).symm,?_⟩
    intro j hj u hu
    rw [keep u ((RMTables.ltNext.mp hu).trans_lt f)]
    exact g j hj u hu
  refine ⟨z,last.symm,?_⟩
  intro j _ u _
  by_cases e : a = P j u
  · rcases hz j u e with p|⟨p,q⟩
    · exact .inr (.inl p)
    exact .inr (.inr ⟨p,_,(keep u (e.symm ▸ tailSmall j u)).symm,q⟩)
  exact .inl e

theorem Pop.atPair (g : Pop w b d k) (h : P x s < k) :
    (s = 0 ∧ R b d (P x s) = 0) ∨ (s ≠ 0 ∧ R b d (P x s) = P x (R b d s)) := by
  obtain ⟨_,rfl,f⟩ := g _ h
  obtain ⟨u,v⟩ := pBound w x s
  rcases (f x (RMTables.ltNext.mpr u) s (RMTables.ltNext.mpr v)).resolve_left
    (not_not.mpr rfl) with p|⟨p,_,rfl,q⟩
  · exact .inl p
  exact .inr ⟨p,q⟩

theorem Pop.matching {e : Bool} (g : Pop w b d k) (h : s < k)
    (m : Recorded w (MatchStep w e x x) s) (ne : s ≠ 0) :
    Recorded w (MatchStep w true x x) (R b d s) ∨
    Recorded w (MatchStep w false x x) (R b d s) := by
  let Q := fun i => k ≤ i ∨ i = 0 ∨ ∃ z, z = R b d i ∧
    (Recorded w (MatchStep w true x x) z ∨ Recorded w (MatchStep w false x x) z)
  have pos : Unary w Q := by
    let r : Env w := fun i => match i with | 0 => k | 1 => b | 2 => d | _ => x
    have f (j) (hj : j < 4) := param r hj
    have a := (f 3 (by decide)).up
    refine ⟨r,4,Def.or (.le (f 0 (by decide)) .last) (.or (.eq .last .zero) ?_)⟩
    apply Def.ex
    exact Def.and (.read (f 1 (by decide)).up (f 2 (by decide)).up Term.last.up .last)
      (.or (.matchStack a a .last) (.matchStack a a .last))
  have q : Q s := by
    refine onTrace pos m ?_
    rintro p z (f|⟨i,j,u,rfl,t⟩) ih
    · cases e
      · exact (f rfl).elim
      exact .inr (.inl f)
    rcases le_or_gt k (P (P i j) u) with l|l
    · exact .inl l
    refine .inr (.inr ⟨_,rfl,?_⟩)
    rcases g.atPair l with ⟨_,a⟩|⟨n,a⟩
    · rw [a]
      exact .inl (Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl)
    rw [a]
    rcases t with f|⟨v,r,f⟩
    · cases e
      · exact .inr (Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨i,j,_,rfl,.inl f⟩)
      exact (f rfl).elim
    obtain ⟨_,rfl,y|y⟩ := ((ih _ f).resolve_left ((tailSmall _ _).trans l).not_ge).resolve_left n
    · exact .inl (Recorded.one (matchPersistent _ _ _) y fun _ p => .inr ⟨i,j,_,rfl,.inr ⟨v,r,p⟩⟩)
    exact .inr (Recorded.one (matchPersistent _ _ _) y fun _ p => .inr ⟨i,j,_,rfl,.inr ⟨v,r,p⟩⟩)
  obtain ⟨_,rfl,f⟩ := (q.resolve_left h.not_ge).resolve_left ne
  exact f


variable (w) in
def Interior (z : N) := ∃ m s a n, z = nodeN w m s a a n ∧ s ≠ 0

theorem interiorPos : Unary w (Interior w) := by
  refine ⟨fun _ => 0,0,?_⟩
  unfold Interior
  iterate 4 apply Def.ex
  exact Def.and (.eq Term.last.up.up.up.up
    (.node Term.last.up.up.up Term.last.up.up Term.last.up Term.last.up .last))
    (.ne Term.last.up.up .zero)

theorem popStep {p : N → Prop} {z : N} (g : Pop w b d k)
    (f : SyntaxN w L (fun i => i < l) none p z) (hz : z < k)
    (small : ∀ i, p i → i < k)
    (ih : ∀ i, p i → Interior w i → Shifted w L (fun x => x < k) none (R b d) i)
    (h : Interior w z) : Shifted w L (fun x => x < k) none (R b d) z := by
  obtain ⟨m,s,a,n,rfl,ne⟩ := h
  obtain ⟨_,_,_,_,_,e,F⟩ := f
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Witness.nodeInj e
  have recChild {i t u r : N} (hn : t ≠ 0) (tst : p (nodeN w i t u u r))
      {j : Nat} (le : j ≤ 2) (eq : i = tag w j) :=
    (ih _ tst ⟨_,_,_,_,rfl,hn⟩).get le eq
  refine ⟨_,_,_,_,_,rfl,?_⟩
  rcases F with ⟨rfl,F⟩|⟨rfl|e,F⟩|⟨rfl|e,F⟩
  · right; right
    rcases F with ⟨r,q,u,v,h,rfl,e,t⟩|⟨u,v,c,y,rfl,e,t,j⟩|⟨u,v,rfl,e,t⟩|
      ⟨u,v,c,y,rfl,e,t,j⟩|⟨x,y,u,v,rfl,e,t⟩
    · obtain rfl := (pInj w (pInj w e).2).2
      exact Recorded.one syntaxPersistent (recChild ne t (j := 2) le_rfl rfl)
        fun _ i => ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inl ⟨r,q,u,u,h,rfl,rfl,i⟩⟩⟩
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
      exact Recorded.two syntaxPersistent (recChild ne t (j := 1) (by decide) tagOne.symm)
        (recChild ne j (j := 1) (by decide) tagOne.symm) fun _ i o =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inl ⟨u,v,u,v,rfl,rfl,i,o⟩)⟩⟩
    · obtain rfl := (pInj w e).2
      exact Recorded.one syntaxPersistent (recChild ne t (j := 0) (by decide) rfl)
        fun _ i => ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨u,u,rfl,rfl,i⟩))⟩⟩
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
      exact Recorded.two syntaxPersistent (recChild ne t (j := 0) (by decide) rfl)
        (recChild ne j (j := 0) (by decide) rfl) fun _ i o =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨u,v,u,v,rfl,rfl,i,o⟩)))⟩⟩
    obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    have q := recChild (Witness.nonemptyStack _ _) t (j := 0) (by decide) rfl
    rw [((g.atPair (nodeBound.trans_lt (small _ t))).resolve_left (fun h => ne h.1)).2] at q
    exact Recorded.one syntaxPersistent q fun _ i =>
      ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,x,u,u,rfl,rfl,i⟩)))⟩⟩
  · right; right
    rcases F with ⟨x,rfl,h⟩|⟨r,q,u,v,h,rfl,e,t⟩
    · have hx : x < k := (pBound w 0 x).2.trans_lt ((pBound w _ _).1.trans_lt
        ((pBound w _ _).1.trans_lt ((pBound w _ _).2.trans_lt hz)))
      have q : ∃ e, Recorded w (MatchStep w e x x) s := by
        rcases h with ⟨f,_⟩|⟨_,⟨y,e,m⟩|⟨_,_,m⟩⟩
        · exact absurd (tagInj (tagOne.trans f)) (by decide)
        · obtain rfl := (pInj w e).2
          exact ⟨false,m⟩
        exact ⟨true,m⟩
      obtain ⟨_,m⟩ := q
      refine Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,?_⟩⟩⟩)⟩
      rcases g.matching (nodeBound.trans_lt hz) m ne with o|o
      · exact .inr ⟨hx,rfl,o⟩
      exact .inl ⟨x,rfl,o⟩
    obtain rfl := (pInj w (pInj w e).2).2
    exact Recorded.one syntaxPersistent (recChild ne t (j := 2) le_rfl tagTwo.symm)
      fun _ i => ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,q,u,u,h,rfl,rfl,i⟩⟩)⟩
  · exact .inl e
  · right; right
    rcases F with ⟨rfl,_,rfl⟩|⟨q,i,j,u,v,r,f,rfl,e,rfl,t,o⟩
    · exact Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    have er : r = tag w 1 := add_right_cancel f.symm
    exact Recorded.two syntaxPersistent (recChild ne t (j := 1) (by decide) er)
      (recChild ne o (j := 2) le_rfl rfl)
      fun _ A B => ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨q,_,_,_,_,r,f,rfl,rfl,rfl,A,B⟩⟩)⟩
  exact .inr (.inl e)

theorem openBody (h : FormN w L k (existential w x a)) : OpenFormula w L a := by
  have f : Parsing.syn w L k 0 (P (P x x) 0) a 0 :=
    Witness.negInv (Witness.allInv (Witness.negInv h))
  obtain ⟨u,v,n,e,r⟩ := f
  obtain ⟨b,d,g⟩ := popTable (u+1)
  let rule : Rule w := fun p q => SyntaxN w L (fun i => i < k) none p q ∧
    q < u+1 ∧ ∀ i, p i → i < u+1
  have bound (i) : R u v i < u+1 := RMTables.ltNext.mpr (remEntry w u v i).le
  have recd : Recorded w rule (nodeN w 0 (P (P x x) 0) a a 0) := by
    refine ⟨u,v,n,e,fun i hi => ⟨r i hi,bound i,?_⟩⟩
    rintro _ ⟨j,_,rfl⟩
    exact bound j
  have q := Witness.transfer interiorPos (shiftTablePos L (u+1) b d) recd
    (fun _ _ H => popStep g H.1 H.2.1 H.2.2) ⟨_,_,_,_,rfl,Witness.nonemptyStack _ _⟩
  have z := q.get (j := 0) (by decide) rfl
  have small : P (P x x) 0 < u+1 := nodeBound.trans_lt (e.symm ▸ bound n)
  rw [((g.atPair small).resolve_right (fun h => h.1 rfl)).2] at z
  exact FormN.openFormula (k := u+1) z


open Witness (Cons)
variable (w) in
def Iso (L T : Nat) (k a : N) :=
  Cons w L T k a ∧ ∀ b, FormN w L k b →
    forces w T k a b ∨ forces w T k a (negN w b)
variable (w) in
def Cover (L T I : Nat) :=
  (∀ i, ∃ k a, memberN w I (P i (P k a)) ∧ Iso w L T k a ∧
    ∀ y, memberN w I (P i y) → y = P k a) ∧
  (∀ k b, Cons w L T k b → ∃ i a, memberN w I (P i (P k a)) ∧ forces w T k a b)
variable (w) in
def Listed (I : Nat) (k a : N) := ∃ i, memberN w I (P i (P k a))

theorem Cover.iso (g : Cover w L T I) (h : Listed w I k a) : Iso w L T k a := by
  obtain ⟨i,e⟩ := h
  obtain ⟨_,_,_,f,u⟩ := g.1 i
  obtain ⟨rfl,rfl⟩ := pInj w (u _ e)
  exact f

theorem Cover.select (g : Cover w L T I) (h : Cons w L T k a) :
    ∃ c, Listed w I k c ∧ forces w T k c a := by
  obtain ⟨i,c,e,f⟩ := g.2 _ _ h
  exact ⟨c,⟨i,e⟩,f⟩

variable (w) in
def Task (k x u b d r : N) := P (P k (P (existential w x u) (P b d))) r
variable (w) in
def Decoded (s : N) := ∃ k x u b d r, s = Task w k x u b d r
variable (w) in
def Reject (T : Nat) (s a e : N) :=
  ∃ z, Reach w false s (impN w a e) 0 z ∧ ¬memberN w T z

theorem rejectIff : Reject w T s a b ↔ ¬forces w T s a b := by
  constructor
  · rintro ⟨z,h,f⟩ ⟨y,g,p⟩
    exact f (reachUnique w g h ▸ p)
  intro h
  obtain ⟨z,f⟩ := reachZero w false s (impN w a b)
  exact ⟨z,f,fun p => h ⟨z,f,p⟩⟩

variable (w) in
def Action (L T : Nat) (s a y k b d e : N) :=
  ¬FormN w L k e ∨ (∃ j z, j < k ∧ z = R b d j ∧ s ≤ z) ∨
  ∃ x u, Subst.SubstN w L k s b d e (existential w x u) ∧
    (Reject w T s a (existential w x u) ∨ ∃ c, InstN w L x (varN w s) u c ∧
      forces w T (s+1) y (andN w a c))

variable (w) in
def Process (L T : Nat) (s a y : N) :=
  ¬Decoded w s ∨ ∃ k x u b d r, s = Task w k x u b d r ∧
    Action w L T s a y k b d (existential w x u)

variable (w) in
def Offer (L T I : Nat) (n a y : N) :=
  Listed w I n y ∧ ((n = 0 ∧ forces w T n y (initN w)) ∨
    ∃ s, n = s+1 ∧ forces w T n y a ∧ Process w L T s a y)

theorem initOffer (t : TheoryN w L T) (g : Cover w L T I) :
    ∃ y, Offer w L T I 0 0 y := by
  have f : FormN w L 0 (initN w) := CheckN.truth
  obtain ⟨y,h,e⟩ := g.select ⟨f,(t.zeroArity f true).mpr Provable.truth⟩
  exact ⟨y,h,.inl ⟨rfl,e⟩⟩

theorem advanceOffer (u : Witness.UniqueArity w L) (t : TheoryN w L T)
    (g : Cover w L T I) (h : Listed w I s a) : ∃ y, Offer w L T I (s+1) a y := by
  have ca := (g.iso h).1
  have pad := (Witness.law u t s a ca.1).1 ca
  obtain ⟨z,hz,f⟩ := g.select pad
  have idle (p : Process w L T s a z) : ∃ y, Offer w L T I (s+1) a y :=
    ⟨z,hz,.inr ⟨s,rfl,f,p⟩⟩
  by_cases dec : Decoded w s
  swap
  · exact idle (.inl dec)
  obtain ⟨k,x,v,b,d,r,e⟩ := dec
  have act (p : Action w L T s a z k b d (existential w x v)) :=
    idle (.inr ⟨k,x,v,b,d,r,e,p⟩)
  by_cases valid : Subst.Valid w L k s b d (existential w x v)
  swap
  · apply act
    by_cases p : FormN w L k (existential w x v)
    · have bad : ¬∀ i, i < k → R b d i < s := fun q => valid ⟨p,q⟩
      push Not at bad
      obtain ⟨i,hi,o⟩ := bad
      exact .inr (.inl ⟨i,_,hi,rfl,o⟩)
    exact .inl p
  obtain ⟨c,p⟩ := Subst.total valid.1 s b d
  obtain ⟨i,j,rfl⟩ := substShape p ⟨x,v,rfl⟩
  have form := Subst.arity valid p
  by_cases forced : forces w T s a (existential w i j)
  swap
  · exact act (.inr (.inr ⟨i,j,p,.inl (rejectIff.mpr forced)⟩))
  obtain ⟨c,inst,_⟩ := Subst.instantiate w L j i s (openBody form)
  have cc := Witness.freshConsistent u t ca form inst forced
  obtain ⟨y,hy,q⟩ := g.select cc
  have ref := ((t.generalization.conjIff (g.iso hy).1.1 pad.1
    (Witness.freshBody u form inst).1).mp q).1
  exact ⟨y,hy,.inr ⟨s,rfl,ref,.inr ⟨k,x,v,b,d,r,e,.inr (.inr ⟨i,j,p,.inr ⟨c,inst,q⟩⟩)⟩⟩⟩


variable (w) in
def Scheduled (L T : Nat) (s a y : N) :=
  ∀ k x u b d r, s = Task w k x u b d r ∧ Subst.Valid w L k s b d (existential w x u) →
  ∃ i j, Subst.SubstN w L k s b d (existential w x u) (existential w i j) ∧
    FormN w L s (existential w i j) ∧ (forces w T s a (existential w i j) →
      ∃ c, InstN w L i (varN w s) j c ∧ FormN w L (s+1) c ∧
        Cons w L T (s+1) (andN w a c) ∧ forces w T (s+1) y (andN w a c) ∧
        forces w T (s+1) y c)

theorem offerSound (u : Witness.UniqueArity w L) (t : TheoryN w L T)
    (g : Cover w L T I) (h : Listed w I s a) (f : Offer w L T I (s+1) a y) :
    forces w T (s+1) y a ∧ Scheduled w L T s a y := by
  obtain ⟨hy,⟨e,_⟩|⟨j,e,p,q⟩⟩ := f
  · exact (((w.nn s).trans_lt (RMTables.ltNext.mpr le_rfl)).ne' e).elim
  obtain rfl := add_right_cancel e
  refine ⟨p,?_⟩
  rintro k x v b d r ⟨st,valid⟩
  rcases q with bad|⟨i,z,o,m,n,l,e,f⟩
  · exact (bad ⟨k,x,v,b,d,r,st⟩).elim
  obtain ⟨e1,rfl⟩ := pInj w (st.symm.trans e)
  obtain ⟨rfl,e2⟩ := pInj w e1
  obtain ⟨ee,e3⟩ := pInj w e2
  obtain ⟨rfl,rfl⟩ := pInj w e3
  rw [← ee] at f
  rcases f with bad|⟨j,_,hj,rfl,bad⟩|⟨i,j,sub,ans⟩
  · exact (bad valid.1).elim
  · exact ((valid.2 j hj).not_ge bad).elim
  have form := Subst.arity valid sub
  refine ⟨i,j,sub,form,?_⟩
  intro forced
  obtain ⟨c,inst,fc⟩ := ans.resolve_left (fun b => rejectIff.mp b forced)
  have body := (Witness.freshBody u form inst).1
  have ca := (g.iso h).1
  exact ⟨c,inst,body,Witness.freshConsistent u t ca form inst forced,fc,
    ((t.generalization.conjIff (g.iso hy).1.1 (ca.1.weaken
      (RMTables.ltNext.mpr le_rfl).le) body).mp fc).2⟩

section Views
variable {ρ : Env w} {n : Nat} {K A Y : Tm}
theorem isoV (hk : Value w ρ n K k) (ha : Value w ρ n A a) :
    View w ρ n (RMModelData.isolatesP L T K A) (Iso w L T k a) :=
  andV (Witness.consV hk ha) (allV fun b => impV (formV (hk.up b) .var)
    (orV (impliesV (hk.up b) (ha.up b) .var) (impliesV (hk.up b) (ha.up b) Value.var.neg)))

theorem coverV : View w ρ n (RMModelData.coveringP L T I) (Cover w L T I) := by
  unfold RMModelData.coveringP Cover
  apply andV
  · apply allV
    intro i
    apply exV
    intro j
    apply exV
    intro a
    apply andV (memV (((Value.var.up j).up a).pair ((Value.var.up a).pair .var)))
    apply andV (isoV (Value.var.up a) .var)
    exact allV fun y => impV (memV ((((Value.var.up j).up a).up y).pair .var))
      (eqV .var (((Value.var.up a).up y).pair (Value.var.up y)))
  exact allV fun k => allV fun b => impV (Witness.consV (Value.var.up b) .var)
    (exV fun i => exV fun a => andV
      (memV ((Value.var.up a).pair ((((Value.var.up b).up i).up a).pair .var)))
      (impliesV (((Value.var.up b).up i).up a) .var ((Value.var.up i).up a)))

theorem scheduleV (hs : Value w ρ n K s) (ha : Value w ρ n A a) (hy : Value w ρ n Y y) :
    View w ρ n (scheduled L T K A Y) (Scheduled w L T s a y) := by
  unfold scheduled Scheduled
  apply allV
  intro k
  apply allV
  intro x
  apply allV
  intro v
  apply allV
  intro b
  apply allV
  intro d
  apply allV
  intro r
  have sv := (((((hs.up k).up x).up v).up b).up d).up r
  have av := (((((ha.up k).up x).up v).up b).up d).up r
  have yv := (((((hy.up k).up x).up v).up b).up d).up r
  have kv := ((((Value.var (w := w) (r := ρ) (n := n) (x := k)).up x).up v).up b).up d |>.up r
  have ev := (((((Value.var (w := w) (r := update ρ n k) (n := n+1) (x := x)).up v).all
    Value.var.neg).neg.up b).up d).up r
  apply impV (andV (eqV sv ((kv.pair (ev.pair (((Value.var.up d).up r).pair
    (Value.var.up r)))).pair .var)) (Subst.validV kv sv ((Value.var.up d).up r) (Value.var.up r) ev))
  apply exV
  intro i
  apply exV
  intro j
  have ss := (sv.up i).up j
  have aa := (av.up i).up j
  apply andV (Subst.substV ((kv.up i).up j) ss ((((Value.var.up d).up r).up i).up j)
    (((Value.var.up r).up i).up j) ((ev.up i).up j) ((Value.var.up j).all Value.var.neg).neg)
  apply andV (formV ss ((Value.var.up j).all Value.var.neg).neg)
  apply impV (impliesV ss aa ((Value.var.up j).all Value.var.neg).neg)
  apply exV
  intro c
  have z := (ss.up c).succ
  have o := ((yv.up i).up j).up c
  exact andV (instV ((Value.var.up j).up c) (ss.up c).variableCode (Value.var.up c) .var)
    (andV (formV z .var) (andV (Witness.consV z (conjV (aa.up c) .var))
      (andV (impliesV z o (conjV (aa.up c) .var)) (impliesV z o .var))))
end Views


namespace Construction
open Parsing.Uniform Subst.Search
variable {C : Ctx} {f g h j m o z : Fn C}

theorem negE (a : Expr C f) : Expr C (fun W i => negN W (f W i)) :=
  (Expr.tag 4).pair a
theorem impE (a : Expr C f) (b : Expr C g) :
    Expr C (fun W i => impN W (f W i) (g W i)) := by
  simp_rw [Witness.impPair]
  exact (Expr.tag 5).pair (a.pair b)
theorem andE (a : Expr C f) (b : Expr C g) :
    Expr C (fun W i => andN W (f W i) (g W i)) := by
  simp_rw [andCode]
  exact negE (impE a (negE b))
theorem exE (x : Expr C f) (a : Expr C g) :
    Expr C (fun W i => existential W (f W i) (g W i)) :=
  negE ((Expr.tag 6).pair (x.pair (negE a)))
theorem initE : Expr C (fun W _ => initN W) := by
  have e (W : World) : initN W = pairN W (tag W 6) (pairN W 0
      (pairN W (tag W 3) (pairN W (pairN W 0 0) (pairN W 0 0)))) := by simp [tag,initN]
  simp_rw [e]
  exact (Expr.tag 6).pair (.pair .zero (.pair (.tag 3) (.pair (.pair .zero .zero) (.pair .zero .zero))))

theorem reachTest (k : Expr C f) (a : Expr C g) (y : Expr C h) :
    Finds C (fun W i => Reach W false (f W i) (g W i) 0 (h W i)) := by
  change Finds C (fun W i => Recorded W (ClosureStep W false (f W i) (g W i))
    (pairN W 0 (h W i)))
  apply Subst.Search.trace (.pair .zero y)
  unfold ClosureStep
  simp_rw [show ∀ (W : World) i u, bindN W false i u = allN W i u from
    fun _ _ _ => by simp [bindN,allN,tag]]
  apply either (basic (.eq Arg.last.val (.pair k.up.up.up.up.up.up a.up.up.up.up.up.up)))
  apply ex
  apply ex
  exact both (prior Arg.last.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.val
    Arg.last.up.up.up.val (.pair Arg.last.up.val.succ Arg.last.val))
    (basic (.eq Arg.last.up.up.val (.pair Arg.last.up.val
      (.pair (.tag 6) (.pair Arg.last.up.val Arg.last.val)))))

theorem forceTest (ht : C.U ≠ T) (k : Expr C f) (a : Expr C g) (b : Expr C h) :
    Finds C (fun W i => forces W T (f W i) (g W i) (h W i)) := by
  unfold forces
  apply ex
  exact both (reachTest k.up (impE a.up b.up) Arg.last.val) (basic (.mem Arg.last.val ht))

theorem substTest (hl : C.U ≠ L) (k : Arg C f) (s : Expr C g)
    (b : Expr C h) (d : Expr C j) (a : Expr C m) (v : Expr C o) :
    Finds C (fun W i => Subst.SubstN W L (f W i) (g W i) (h W i) (j W i) (m W i) (o W i)) := by
  unfold Subst.SubstN
  apply ex
  have off := k.val.add s
  exact both (passTest (c := C.push) hl false off.up b.up d.up a.up k.up Arg.last.val)
    (passTest (c := C.push) hl true off.up b.up d.up Arg.last.val k.up v.up)

theorem actionTest (hl : C.U ≠ L) (ht : C.U ≠ T)
    (s : Arg C f) (a : Arg C g) (y : Arg C h) (k : Arg C j)
    (b : Arg C m) (d : Arg C o) (e : Arg C z) :
    Finds C (fun W i => Action W L T (f W i) (g W i) (h W i) (j W i)
      (m W i) (o W i) (z W i)) := by
  unfold Action
  apply either (invalid hl k e)
  apply either
  · apply ex
    apply ex
    exact basic (.and (.lt Arg.last.up.val k.up.up.val)
      (.and (.read b.up.up.val d.up.up.val Arg.last.up.val Arg.last.val)
        (.le s.up.up.val Arg.last.val)))
  apply ex
  apply ex
  apply both (substTest (C := C.push.push) hl k.up.up s.up.up.val b.up.up.val d.up.up.val e.up.up.val
    (exE Arg.last.up.val Arg.last.val))
  apply either
  · unfold Reject
    apply ex
    exact both (reachTest s.up.up.up.val (impE a.up.up.up.val
      (exE Arg.last.up.up.val Arg.last.up.val)) Arg.last.val) (basic (.neg (.mem Arg.last.val ht)))
  apply ex
  exact both (instanceTest (c := C.push.push.push) hl Arg.last.up.up.val s.up.up.up.val Arg.last.up.val Arg.last.val)
    (forceTest (C := C.push.push.push) ht s.up.up.up.val.succ y.up.up.up.val (andE a.up.up.up.val Arg.last.val))

theorem taskE (k : Expr C f) (x : Expr C g) (u : Expr C h) (b : Expr C j)
    (d : Expr C m) (r : Expr C o) :
    Expr C (fun W i => Task W (f W i) (g W i) (h W i) (j W i) (m W i) (o W i)) :=
  (k.pair ((exE x u).pair (b.pair d))).pair r

theorem decodedBd (s : Arg C f) : Bd C (fun W i => Decoded W (f W i)) := by
  have rep (W : World) (n : W.Num) : Decoded W n ↔
      ∃ k ≤ n, ∃ x ≤ n, ∃ u ≤ n, ∃ b ≤ n, ∃ d ≤ n, ∃ r ≤ n, n = Task W k x u b d r := by
    constructor
    · rintro ⟨k,x,u,b,d,r,rfl⟩
      obtain ⟨a,z⟩ := pBound W (pairN W k (pairN W (existential W x u) (pairN W b d))) r
      obtain ⟨p,q⟩ := pBound W k (pairN W (existential W x u) (pairN W b d))
      obtain ⟨l,t⟩ := pBound W (existential W x u) (pairN W b d)
      have big : pairN W x (negN W u) ≤ Task W k x u b d r :=
        (pBound W _ _).2.trans ((pBound W _ _).2.trans (l.trans (q.trans a)))
      exact ⟨k,p.trans a,x,(pBound ..).1.trans big,u,(pBound ..).2.trans ((pBound ..).2.trans big),
        b,(pBound ..).1.trans (t.trans (q.trans a)),d,(pBound ..).2.trans (t.trans (q.trans a)),r,z,rfl⟩
    rintro ⟨k,_,x,_,u,_,b,_,d,_,r,_,e⟩
    exact ⟨k,x,u,b,d,r,e⟩
  simp_rw [rep]
  apply Bd.ex s
  apply Bd.ex s.up
  apply Bd.ex s.up.up
  apply Bd.ex s.up.up.up
  apply Bd.ex s.up.up.up.up
  apply Bd.ex s.up.up.up.up.up
  exact Bd.eq s.up.up.up.up.up.up.val (taskE Arg.last.up.up.up.up.up.val
    Arg.last.up.up.up.up.val Arg.last.up.up.up.val Arg.last.up.up.val Arg.last.up.val Arg.last.val)


theorem processTest (hl : C.U ≠ L) (ht : C.U ≠ T)
    (s : Arg C f) (a : Arg C g) (y : Arg C h) :
    Finds C (fun W i => Process W L T (f W i) (g W i) (h W i)) := by
  unfold Process
  apply either (basic (.neg (decodedBd s)))
  iterate 6 apply ex
  apply both (basic (.eq s.up.up.up.up.up.up.val (taskE Arg.last.up.up.up.up.up.val
    Arg.last.up.up.up.up.val Arg.last.up.up.up.val Arg.last.up.up.val Arg.last.up.val Arg.last.val)))
  have ext (W : World) (S A Y K X U B D : W.Num) :
      Action W L T S A Y K B D (existential W X U) ↔
      ∃ e, e = existential W X U ∧ Action W L T S A Y K B D e := by simp
  simp_rw [ext]
  apply ex
  apply both (basic (.eq Arg.last.val (exE Arg.last.up.up.up.up.up.val Arg.last.up.up.up.up.val)))
  exact actionTest (C := C.push.push.push.push.push.push.push) hl ht
    s.up.up.up.up.up.up.up a.up.up.up.up.up.up.up y.up.up.up.up.up.up.up
    Arg.last.up.up.up.up.up.up Arg.last.up.up.up Arg.last.up.up Arg.last

def limit (L T I : Nat) := max L (max T I)
def offers (L T I : Nat) (W : World) (i : Data W) :=
  Offer W L T I i.1 i.2.1 i.2.2.2.2.2

theorem offerTest (L T I : Nat) : Finds (inputs (limit L T I)) (offers L T I) := by
  let C := inputs (limit L T I)
  have slot (j) (h : j < 6) : Arg C (fun W i => assign W i j) := ⟨j,h,fun _ _ => rfl⟩
  have ht : C.U ≠ T := by change max L (max T I) + 1 ≠ T; omega
  have hl : C.U ≠ L := by change max L (max T I) + 1 ≠ L; omega
  have hi : C.U ≠ I := by change max L (max T I) + 1 ≠ I; omega
  have n := slot 0 (by decide)
  have a := slot 1 (by decide)
  have y := slot 5 (by decide)
  unfold offers Offer Listed
  apply both
  · apply ex
    exact basic (.mem (.pair Arg.last.val (.pair n.up.val y.up.val)) hi)
  apply either (both (basic (.eq n.val .zero)) (forceTest ht n.val y.val initE))
  apply ex
  exact both (basic (.eq n.up.val Arg.last.val.succ))
    (both (forceTest (C := C.push) ht n.up.val y.up.val a.up.val)
      (processTest (C := C.push) hl ht Arg.last a.up y.up))

variable {D : Trials} {M : Nat}
variable (w) in
def Pick (D : Trials) (n a y : N) := chosen D n a n n n y

theorem pickTest (test : Test (inputs M) D) (hu : C.U = M+1)
    (n : Arg C f) (a : Arg C g) (y : Arg C h) :
    Finds C (fun W i => Pick W D (f W i) (g W i) (h W i)) := by
  unfold Pick chosen
  apply ex
  apply ex
  apply basic
  exact Bd.and (.eq Arg.last.val (.pair y.up.up.val Arg.last.up.val))
    (.and (testBd test hu n.up.up a.up.up n.up.up n.up.up n.up.up y.up.up Arg.last.up)
      (bestBd test hu n.up.up a.up.up n.up.up n.up.up n.up.up Arg.last))

def Represents (D : Trials) (L T I : Nat) :=
  ∀ W i, offers L T I W i ↔ ∃ s, D W i s

theorem pickSound (r : Represents D L T I) (p : Pick w D k a y) : Offer w L T I k a y := by
  obtain ⟨s,_,_,e,_⟩ := p
  exact (r w (k,a,k,k,k,y)).mpr ⟨s,e⟩

theorem pickTotal (test : Test (inputs M) D) (r : Represents D L T I)
    (h : ∃ y, Offer w L T I k a y) : Tot w (Pick w D k a) := by
  refine ⟨?_,fun _ f _ g => unique f g⟩
  obtain ⟨y,h⟩ := h
  obtain ⟨s,g⟩ := (r w (k,a,k,k,k,y)).mp h
  have e : trial D k a k k k (P y s) := ⟨y,(pBound ..).1,s,(pBound ..).2,rfl,g⟩
  obtain ⟨q,t⟩ := minimum test e
  obtain ⟨z,_,v,_,u,f⟩ := t.1
  exact ⟨z,v,q,u,f,t⟩


variable (w) in
def History (D : Trials) (n y : N) :=
  Run w (Pick w D 0 0) (fun i => Pick w D (i+1)) n y

theorem historyTest (test : Test (inputs M) D) (hu : C.U = M+1)
    (n : Arg C f) (y : Arg C g) :
    Finds C (fun W i => History W D (f W i) (g W i)) := by
  have rep (W : World) (N' Y : W.Num) : History W D N' Y ↔
      ∃ b d z a, z = 0 ∧ a = entry W b d z ∧ Pick W D z z a ∧
        Y = entry W b d N' ∧ ∀ i < N', ∃ j x v, j = i+1 ∧
          x = entry W b d i ∧ v = entry W b d j ∧ Pick W D j x v := by
    simp [History,Run,Trace,and_comm,and_left_comm]
  simp_rw [rep]
  iterate 4 apply ex
  apply both (basic (.eq Arg.last.up.val .zero))
  apply both (basic (.read Arg.last.up.up.up.val Arg.last.up.up.val Arg.last.up.val Arg.last.val))
  apply both (pickTest (C := C.push.push.push.push) test hu Arg.last.up Arg.last.up Arg.last)
  apply both (basic (.read Arg.last.up.up.up.val Arg.last.up.up.val n.up.up.up.up.val y.up.up.up.up.val))
  apply loop n.up.up.up.up
  iterate 3 apply ex
  apply both (basic (.eq Arg.last.up.up.val Arg.last.up.up.up.val.succ))
  apply both (basic (.read Arg.last.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.val
    Arg.last.up.up.up.val Arg.last.up.val))
  apply both (basic (.read Arg.last.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.val
    Arg.last.up.up.val Arg.last.val))
  exact pickTest test hu Arg.last.up.up Arg.last.up Arg.last

theorem sigmaTest {p : Pr C} (e : Finds C p) : Sig C p := by
  obtain ⟨F,⟨m,t⟩,h⟩ := e
  obtain ⟨a,d,u,_,f⟩ := t m le_rfl
  exact ⟨.ex m a,sx m (sd d),u,fun W i r hr =>
    (sEx ..).trans ((exists_congr (f W i r hr)).trans (h W i).symm)⟩

theorem historyListed (r : Represents D L T I) (h : History w D k a) : Listed w I k a :=
  lastListed w _ _ (Listed w I) (fun _ f => (pickSound r f).1)
    (fun _ _ _ f => (pickSound r f).1) h

theorem historyTotal (test : Test (inputs M) D) (r : Represents D L T I)
    (u : Witness.UniqueArity w L) (t : TheoryN w L T) (g : Cover w L T I)
    (n : N) : Tot w (History w D n) := by
  have base := pickTotal test r (initOffer t g)
  constructor
  · have pos : Sig (start (M+1) 1) (fun W i => ∃ y, History W D (i 0) y) := by
      apply Sig.ex
      exact sigmaTest (historyTest test rfl (slotArg (by decide : 0 < 1)).up Arg.last)
    obtain ⟨p,hp,_,view⟩ := pos
    let env : Env w := fun _ => 0
    refine inductionS w env 0 p hp (fun i => ∃ y, History w D i y) ?_
      (startRun w _ _ base.1) ?_ n
    · intro i
      simpa only [update_self] using view w (update env 0 i) (update env 0 i) (fun _ _ => rfl)
    rintro i ⟨x,h⟩
    obtain ⟨y,p⟩ := (pickTotal test r (advanceOffer u t g (historyListed r h))).1
    exact ⟨y,extendHistory w _ _ h p⟩
  rintro _ ⟨b,d,f,rfl⟩ _ ⟨v,z,h,rfl⟩
  exact agreeTrace w _ (fun i => Pick w D (i+1)) base.2
    (fun _ _ _ e _ l => unique e l) h f le_rfl

variable (w) in
def GraphYes (D : Trials) (z : N) := ∃ n y, z = P n y ∧ History w D n y
variable (w) in
def GraphNo (D : Trials) (z : N) :=
  (¬∃ n y, z = P n y) ∨ ∃ n y, z = P n y ∧ ∃ v, History w D n v ∧ v ≠ y

theorem yesTest (test : Test (inputs M) D) :
    Sig (start (M+1) 1) (fun W i => GraphYes W D (i 0)) := by
  have z := slotArg (U := M+1) (by decide : 0 < 1)
  unfold GraphYes
  apply sigmaTest
  apply ex
  apply ex
  apply both (basic (.eq z.up.up.val (.pair Arg.last.up.val Arg.last.val)))
  exact historyTest test rfl Arg.last.up Arg.last

theorem noTest (test : Test (inputs M) D) :
    Sig (start (M+1) 1) (fun W i => GraphNo W D (i 0)) := by
  have z := slotArg (U := M+1) (by decide : 0 < 1)
  unfold GraphNo
  apply sigmaTest
  apply either
  · apply basic
    apply Bd.neg
    have eq (W : World) (x : W.Num) : (∃ n y, x = pairN W n y) ↔
        ∃ n ≤ x, ∃ y ≤ x, x = pairN W n y := by
      constructor
      · rintro ⟨n,y,rfl⟩
        exact ⟨n,(pBound ..).1,y,(pBound ..).2,rfl⟩
      exact fun ⟨n,_,y,_,h⟩ => ⟨n,y,h⟩
    simp_rw [eq]
    exact Bd.ex z (.ex z.up (.eq z.up.up.val (.pair Arg.last.up.val Arg.last.val)))
  apply ex
  apply ex
  apply both (basic (.eq z.up.up.val (.pair Arg.last.up.val Arg.last.val)))
  apply ex
  exact both (historyTest test rfl Arg.last.up.up Arg.last)
    (basic (.neg (.eq Arg.last.val Arg.last.up.val)))


variable (w) in
def Sequence (L T I G : Nat) :=
  (∃ a, memberN w G (P 0 a) ∧ forces w T 0 a (initN w)) ∧
  ∀ s, ∃ a, memberN w G (P s a) ∧ (∀ z, memberN w G (P s z) → z = a) ∧
    Listed w I s a ∧ Iso w L T s a ∧
    ∃ y, memberN w G (P (s+1) y) ∧ forces w T (s+1) y a ∧ Scheduled w L T s a y

theorem sequenceV {ρ : Env w} {G : Nat} :
    View w ρ 0 (commitments L T I G) (Sequence w L T I G) := by
  unfold commitments Sequence
  apply andV
  · exact exV fun _ => andV (memV (Value.zero.pair .var)) (impliesV .zero .var truthV)
  apply allV
  intro s
  apply exV
  intro a
  have vs := (Value.var (w := w) (r := ρ) (n := 0) (x := s)).up a
  apply andV (memV (vs.pair .var))
  apply andV (allV fun z => impV (memV ((vs.up z).pair .var)) (eqV .var (Value.var.up z)))
  apply andV
  · unfold listed Listed
    exact exV fun i => memV (Value.var.pair ((vs.up i).pair (Value.var.up i)))
  apply andV (isoV vs .var)
  exact exV fun y => andV (memV ((vs.up y).succ.pair .var))
    (andV (impliesV (vs.up y).succ .var (Value.var.up y))
      (scheduleV (vs.up y) (Value.var.up y) .var))

theorem realize {G : Nat} (test : Test (inputs M) D) (r : Represents D L T I)
    (u : Witness.UniqueArity w L) (t : TheoryN w L T) (g : Cover w L T I)
    (graph : ∀ z, memberN w G z ↔ GraphYes w D z) : Sequence w L T I G := by
  have atPair (s a : N) : memberN w G (P s a) ↔ History w D s a := by
    rw [graph]
    constructor
    · rintro ⟨n,y,e,h⟩
      obtain ⟨rfl,rfl⟩ := pInj w e
      exact h
    exact fun h => ⟨s,a,rfl,h⟩
  have total := historyTotal test r u t g
  constructor
  · obtain ⟨a,h⟩ := (total 0).1
    refine ⟨a,(atPair _ _).mpr h,?_⟩
    obtain ⟨b,d,⟨init,_⟩,rfl⟩ := h
    rcases (pickSound r init).2 with p|⟨s,e,_⟩
    · exact p.2
    exact (((w.nn s).trans_lt (RMTables.ltNext.mpr le_rfl)).ne e).elim
  intro s
  obtain ⟨a,h⟩ := (total s).1
  have ha := historyListed r h
  obtain ⟨y,p⟩ := (pickTotal test r (advanceOffer u t g ha)).1
  exact ⟨a,(atPair _ _).mpr h,fun z hz => (total s).2 a h z ((atPair _ _).mp hz),
    ha,g.iso ha,y,(atPair _ _).mpr (extendHistory w _ _ h p),offerSound u t g ha (pickSound r p)⟩

def hypothesis (L T I : Nat) :=
  (RMModelData.both (RMModelData.theoryP L T) (RMModelData.coveringP L T I)) 0

theorem assumptions {ρ : Env w} (h : S w ρ (hypothesis L T I)) :
    Witness.UniqueArity w L ∧ TheoryN w L T ∧ Cover w L T I := by
  obtain ⟨⟨l,t⟩,g⟩ := (andV theoryV coverV).mp h
  exact ⟨Witness.arity l,t,g⟩

open RMModelData in
theorem freshHyp (L T I : Nat) : limit L T I + 1 ∉ (hypothesis L T I).fs := by
  have fr (s t i x : Tm) : (RMRecords.read s t i x).fs = ∅ := by
    simp [RMRecords.read,residue,boundedEx,division,Formula.ex,Formula.conj,Formula.fs,
      show ∀ x y, (comparison false x y).fs = ∅ from fun _ _ => rfl,
      show ∀ x y, (TwoSort.le x y).fs = ∅ from fun _ _ => rfl,
      show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]
  have hl : limit L T I + 1 ≠ L := by unfold limit; omega
  have ht : limit L T I + 1 ≠ T := by unfold limit; omega
  have hi : limit L T I + 1 ≠ I := by unfold limit; omega
  simp [hypothesis,theoryP,coveringP,languageP,isolatesP,consistentP,impliesP,belongs,closureP,
    derivesP,taut,form,inst,RMModelData.checked,RMModelData.trace,syntaxStep,matchVar,absent,
    letter,anyName,has,RMModelData.below,RMModelData.eq,no,RMModelData.either,reads,every,
    someNum,entails,RMModelData.both,equiv,Formula.iff,Formula.ex,Formula.conj,Formula.disj,
    Formula.fs,fr,show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl,hl,ht,hi]

open RMLogic.Derivation
open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation

theorem setIntro {ρ : Env w} {p : Formula} (G : Nat) (a : S w ρ p) :
    S w ρ (.exSet G p) := by
  have inst : Derives RCA0 (.imp (.allSet G p.neg) p.neg) :=
    ⟨.instSet G p.neg G p.neg (by
      have e : update id G G = (id : Nat → Nat) := by
        funext z
        by_cases g : z = G <;> simp [g]
      simp [Formula.instSet,e,unchanged,Formula.Alpha])⟩
  exact (sNeg ..).mpr fun h => (sNeg ..).mp ((sImp ..).mp (sound w ρ inst) h) a

end Construction
open Construction
theorem principal : Expected.principal := by
  intro L T I
  let G := limit L T I + 1
  let H := hypothesis L T I
  let A := commitments L T I G 0
  obtain ⟨D,test,r⟩ := offerTest L T I
  have cert : Represents D L T I := r
  obtain ⟨p,hp,fp,sp⟩ := yesTest test
  obtain ⟨q,hq,fq,sq⟩ := noTest test
  have pos (W : World) (ρ : Env W) : S W ρ p ↔ GraphYes W D (ρ 0) :=
    sp W ρ ρ fun _ _ => rfl
  have neg (W : World) (ρ : Env W) : S W ρ q ↔ GraphNo W D (ρ 0) :=
    sq W ρ ρ fun _ _ => rfl
  have dec : Derives RCA0 (.imp H (.all 0 (.iff p q.neg))) := by
    apply prove
    intro W ρ
    rw [sImp,sAll]
    intro h z
    obtain ⟨u,t,g⟩ := assumptions h
    rw [sIff,sNeg,pos,neg]
    exact decPair W id injective_id (History W D) (historyTotal test cert u t g) _
  have ax : deltaInstance 0 G p q ∈ RCA0 :=
    Or.inr ⟨0,G,p,q,hp,hq,fp,fq,rfl⟩
  let B := Formula.all 0 (.iff (.mem (v 0) G) p)
  have graph : Derives RCA0 (.imp H (.exSet G B)) :=
    applyD (liftD H (RMLogic.specializeClosure ⟨.premise _ ax⟩)) dec
  have f : G ∉ (Formula.imp H (.exSet G A)).fs := by
    simp [Formula.fs,Formula.exSet,H,G,freshHyp]
  have lift : Derives RCA0 (.imp (.exSet G B) (.imp H (.exSet G A))) := by
    apply Transport.eliminateGraph f
    apply prove
    intro W ρ
    rw [sImp,sImp]
    intro b h
    obtain ⟨u,t,g⟩ := assumptions h
    have graphW (x : W.Num) : memberN W G x ↔ GraphYes W D x := by
      have e := (sIff ..).mp ((sAll ..).mp b x)
      rwa [sMember,ev,pos,update_self] at e
    exact setIntro G (sequenceV.mpr (realize test cert u t g graphW))
  exact applyD (composeD lift graph) (assumeD H)

end
end PC2D1.FND05.RMPrincipal

