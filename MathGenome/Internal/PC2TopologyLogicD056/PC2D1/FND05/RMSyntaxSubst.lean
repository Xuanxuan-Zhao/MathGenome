import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxSubst
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxParsing

namespace PC2D1.FND05.RMSyntax.Subst
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function Bridge Bridge.Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w

def Change (L : Nat) (second : Bool) (offset i x a c : N) :=
  if second then InstN w L (offset+i) (varN w x) a c
  else InstN w L i (varN w (offset+i)) a c

def Prefix (L : Nat) (second : Bool) (offset b d a n c : N) :=
  ∃ r s, a = R r s 0 ∧ c = R r s n ∧ ∀ i, i < n →
    Change w L second offset i (R b d i) (R r s i) (R r s (i+1))

def SubstN (L : Nat) (k l b d a c : N) :=
  ∃ u, Prefix w L false (k+l) b d a k u ∧ Prefix w L true (k+l) b d u k c

def Valid (L : Nat) (k l b d a : N) :=
  FormN w L k a ∧ ∀ i, i < k → R b d i < l

variable {w} {L : Nat} {r : Env w} {n : Nat} {k l b d a c : Tm}
  {K J B D A C : World.Num w}

theorem addV (h : Value w r n k K) (g : Value w r n l J) :
    Value w r n (Arithmetic.add k l) (K+J) :=
  fun s f => (D03.ea ..).trans (congrArg₂ (·+·) (h s f) (g s f))

theorem validV (hk : Value w r n k K) (hl : Value w r n l J)
    (hb : Value w r n b B) (hd : Value w r n d D) (ha : Value w r n a A) :
    View w r n (validInput L k l b d a) (Valid w L K J B D A) :=
  andV (formV hk ha) (eachV hk hb hd (by intro s m e t x h; exact ltV h (hl.lift e)))

theorem passV (second : Bool) (hk : Value w r n k K) (hl : Value w r n l J)
    (hb : Value w r n b B) (hd : Value w r n d D) (ha : Value w r n a A)
    (hc : Value w r n c C) :
    View w r n (pass L second k l b d a c) (Prefix w L second (K+J) B D A K C) := by
  have rep : Prefix w L second (K+J) B D A K C ↔
      ∃ p q, A = R p q 0 ∧ C = R p q K ∧ ∀ i, i < K →
        ∃ u v x, u = R p q i ∧ v = R p q (i+1) ∧ x = R B D i ∧
          Change w L second (K+J) i x u v := by simp [Prefix]
  refine Iff.trans ?_ rep.symm
  change View w r n (pass L second k l b d a c) _
  unfold pass
  apply exV
  intro p
  apply exV
  intro q
  apply andV (readV (Value.var.up q) .var .zero ((ha.up p).up q))
  apply andV (readV (Value.var.up q) .var ((hk.up p).up q) ((hc.up p).up q))
  apply allV
  intro i
  apply impV (ltV .var (((hk.up p).up q).up i))
  apply exV
  intro u
  apply exV
  intro v
  apply exV
  intro x
  have I := ((Value.var (w := w) (r := update (update r n p) (n+1) q)
    (n := n+2) (x := i) |>.up u).up v).up x
  apply andV (readV (((((Value.var.up q).up i).up u).up v).up x)
    ((((Value.var.up i).up u).up v).up x) I ((Value.var.up v).up x))
  apply andV (readV (((((Value.var.up q).up i).up u).up v).up x)
    ((((Value.var.up i).up u).up v).up x) I.succ (Value.var.up x))
  apply andV (readV ((((((hb.up p).up q).up i).up u).up v).up x)
    ((((((hd.up p).up q).up i).up u).up v).up x) I .var)
  have z := addV (((((((addV hk hl).up p).up q).up i).up u).up v).up x) I
  cases second
  · exact instV I (.pair .zero z) ((Value.var.up v).up x) (Value.var.up x)
  exact instV z (.pair .zero .var) ((Value.var.up v).up x) (Value.var.up x)

theorem substV (hk : Value w r n k K) (hl : Value w r n l J)
    (hb : Value w r n b B) (hd : Value w r n d D) (ha : Value w r n a A)
    (hc : Value w r n c C) :
    View w r n (substP L k l b d a c) (SubstN w L K J B D A C) :=
  exV fun u => andV (passV false (hk.up u) (hl.up u) (hb.up u) (hd.up u) (ha.up u) .var)
    (passV true (hk.up u) (hl.up u) (hb.up u) (hd.up u) .var (hc.up u))

section
variable {ι : Type} {Γ : Context w ι} {f g h t u v : ι → World.Num w}

theorem changeDef (second : Bool) (o : Term Γ f) (i : Term Γ g) (x : Term Γ h)
    (a : Term Γ t) (c : Term Γ u) :
    Def Γ (fun j => Change w L second (f j) (g j) (h j) (t j) (u j)) := by
  cases second
  · exact Def.inst i (.pair .zero (o.add i)) a c
  exact Def.inst (o.add i) (.pair .zero x) a c

theorem prefixDef (second : Bool) (o : Term Γ f) (b : Term Γ g) (d : Term Γ h)
    (a : Term Γ t) (n : Term Γ u) (c : Term Γ v) :
    Def Γ (fun j => Prefix w L second (f j) (g j) (h j) (t j) (u j) (v j)) := by
  unfold Prefix
  apply Def.ex
  apply Def.ex
  apply Def.and (Def.read Term.last.up .last .zero a.up.up)
  apply Def.and (Def.read Term.last.up .last n.up.up c.up.up)
  apply Def.loop n.up.up
  have rep (o i b d r s : N) :
      Change w L second o i (R b d i) (R r s i) (R r s (i+1)) ↔
      ∃ x a c, x = R b d i ∧ a = R r s i ∧ c = R r s (i+1) ∧ Change w L second o i x a c := by simp
  simp_rw [rep]
  apply Def.ex
  apply Def.ex
  apply Def.ex
  exact Def.and (.read b.up.up.up.up.up.up d.up.up.up.up.up.up Term.last.up.up.up Term.last.up.up)
    (.and (.read Term.last.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up Term.last.up)
    (.and (.read Term.last.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up.succ .last)
      (changeDef second o.up.up.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last)))

theorem substDef (k : Term Γ f) (l : Term Γ g) (b : Term Γ h) (d : Term Γ t)
    (a : Term Γ u) (c : Term Γ v) :
    Def Γ (fun j => SubstN w L (f j) (g j) (h j) (t j) (u j) (v j)) := by
  unfold SubstN
  apply Def.ex
  exact Def.and (prefixDef false (k.add l).up b.up d.up a.up k.up .last)
    (prefixDef true (k.add l).up b.up d.up .last k.up c.up)
end

/-- Extend a witness record without assuming uniqueness of instances. -/
theorem Prefix.extend {e : Bool} {O i u : N}
    (h : Prefix w L e O B D A i u) (g : Change w L e O i (R B D i) u C) :
    Prefix w L e O B D A (i+1) C := by
  obtain ⟨b,d,a,rfl,t⟩ := h
  obtain ⟨r,s,p,q⟩ := push w b d (i+1) C
  have hi := (w.discrete i (i+1)).mp le_rfl
  refine ⟨r,s,a.trans (p 0 ((w.nn _).trans_lt hi)).symm,q.symm,?_⟩
  intro j hj
  rw [p j hj]
  rcases RMGraphs.below w hj with lt|rfl
  · rw [p (j+1) (add_lt_add_left lt _)]
    exact t j lt
  rw [q]
  exact g

def CanInstantiate (w : World) (L : Nat) :=
  ∀ a x y : World.Num w, OpenFormula w L a → ∃ c, InstN w L x (varN w y) a c ∧ OpenFormula w L c

theorem passExists (h : CanInstantiate w L) (e : Bool) (O b d n : N)
    (a : OpenFormula w L A) :
    ∃ c, Prefix w L e O b d A n c ∧ OpenFormula w L c := by
  let Q := fun i => ∃ c, Prefix w L e O b d A i c ∧ OpenFormula w L c
  have pos : Unary w Q := by
    let r : Env w := fun i => match i with | 0 => O | 1 => b | 2 => d | _ => A
    have t (i) (hi : i < 4) := param r hi
    refine ⟨r,4,?_⟩
    unfold Q
    apply Def.ex
    exact Def.and (prefixDef e (t 0 (by decide)).up (t 1 (by decide)).up
      (t 2 (by decide)).up (t 3 (by decide)).up Term.last.up .last) (.checked .zero .last)
  obtain ⟨r,s,_,z⟩ := push w 0 0 0 A
  refine Positive.induction pos ⟨A,⟨r,s,z.symm,z.symm,fun i hi =>
    ((w.nn i).not_gt hi).elim⟩,a⟩ ?_ n
  rintro i ⟨u,p,f⟩
  cases e
  · obtain ⟨c,g,k⟩ := h u i (O+i) f
    exact ⟨c,p.extend g,k⟩
  obtain ⟨c,g,k⟩ := h u (O+i) (R b d i) f
  exact ⟨c,p.extend g,k⟩

theorem substExists (h : CanInstantiate w L) (a : FormN w L K A) (l b d : N) :
    ∃ c, SubstN w L K l b d A c := by
  obtain ⟨u,p,f⟩ := passExists h false (K+l) b d K a.openFormula
  obtain ⟨c,q,_⟩ := passExists h true (K+l) b d K f
  exact ⟨c,u,p,q⟩

/-- The low block contains completed target variables. The upper block
contains remaining sources and temporary names. -/
def slots (l i t u v x : N) := x < l ∨ (i ≤ x ∧ x < t) ∨ (u ≤ x ∧ x < v)

section
variable {ι : Type} {Γ : Context w ι} {f g h t m n : ι → World.Num w}

theorem rangeSyntax (l : Term Γ f) (i : Term Γ g) (t' : Term Γ h) (u : Term Γ m) (v : Term Γ n) (a : Term Γ t) :
    Def Γ (fun j => Recorded w (SyntaxN w L (slots (f j) (g j) (h j) (m j) (n j)) none) (t j)) := by
  apply Def.recorded a
  unfold SyntaxN
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  exact (Def.or (Def.and (Def.eq Term.last.up.up.up.up Term.zero)
  (Def.or (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.mem (Term.pair Term.one (Term.pair Term.last.up.up.up Term.last.up.up)))
  (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair (Term.tag 2) (Term.pair Term.last.up.up.up Term.last.up)))
  (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair (Term.tag 2) (Term.pair Term.last.up.up.up Term.last)))
  (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.node (Term.tag 2) Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up)))))))))
  (Def.or (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair (Term.tag 3) (Term.pair Term.last.up.up.up Term.last.up.up)))
  (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair (Term.tag 3) (Term.pair Term.last.up Term.last)))
  (Def.and (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.node Term.one Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up Term.zero))
  (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.node Term.one Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last Term.zero)))))))))
  (Def.or (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up (Term.pair (Term.tag 4) Term.last.up))
  (Def.and (Def.eq Term.last.up.up.up (Term.pair (Term.tag 4) Term.last))
  (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up (Term.node Term.zero Term.last.up.up.up.up.up Term.last.up Term.last Term.zero))))))
  (Def.or (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.imp Term.last.up.up.up Term.last.up.up))
  (Def.and (Def.eq Term.last.up.up.up.up.up (Term.imp Term.last.up Term.last))
  (Def.and (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.node Term.zero Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up Term.zero))
  (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.node Term.zero Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last Term.zero)))))))))
  (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair (Term.tag 6) (Term.pair Term.last.up.up.up Term.last.up)))
  (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair (Term.tag 6) (Term.pair Term.last.up.up Term.last)))
  (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.node Term.zero (Term.pair (Term.pair Term.last.up.up.up Term.last.up.up) Term.last.up.up.up.up.up.up.up) Term.last.up Term.last Term.zero)))))))))))))
  (Def.or (Def.and (Def.or (Def.eq Term.last.up.up.up.up Term.one)
  (Def.eq Term.last.up.up.up.up (Term.tag 3)))
  (Def.or (Def.ex (Def.and (Def.eq Term.last.up.up.up (Term.pair Term.zero Term.last))
  (Def.or (Def.and (Def.eq Term.last.up.up.up.up.up (Term.tag 3))
  (Def.and (Def.eq Term.last.up.up.up Term.last.up.up)
  (Def.stack Term.last Term.last.up.up.up.up)))
  (Def.and (Def.eq Term.last.up.up.up.up.up Term.one)
  (Def.or (Def.ex (Def.and (Def.eq Term.last.up.up.up (Term.pair Term.zero Term.last))
  (Def.matchStack Term.last.up Term.last Term.last.up.up.up.up.up)))
  (Def.and (Def.or (Def.lt Term.last l.up.up.up.up.up.up.up.up.up.up.up) (Def.or (Def.and (Def.le i.up.up.up.up.up.up.up.up.up.up.up Term.last) (Def.lt Term.last t'.up.up.up.up.up.up.up.up.up.up.up)) (Def.and (Def.le u.up.up.up.up.up.up.up.up.up.up.up Term.last) (Def.lt Term.last v.up.up.up.up.up.up.up.up.up.up.up))))
  (Def.and (Def.eq Term.last.up.up.up Term.last.up.up)
  (Def.matchStack Term.last Term.last Term.last.up.up.up.up))))))))
  (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.mem (Term.pair Term.zero (Term.pair Term.last.up.up.up Term.last.up.up)))
  (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair Term.one (Term.pair Term.last.up.up.up Term.last.up)))
  (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair Term.one (Term.pair Term.last.up.up.up Term.last)))
  (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.node (Term.succ Term.last.up.up.up.up.up.up.up.up) Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up)))))))))))
  (Def.and (Def.or (Def.eq Term.last.up.up.up.up (Term.tag 2))
  (Def.eq Term.last.up.up.up.up (Term.tag 4)))
  (Def.or (Def.and (Def.eq Term.last Term.zero)
  (Def.and (Def.eq Term.last.up.up Term.zero)
  (Def.eq Term.last.up Term.zero)))
  (Def.ex (Def.ex (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up.up.up.up.up (Term.succ Term.last))
  (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.succ Term.last.up.up.up.up.up))
  (Def.and (Def.eq Term.last.up.up.up.up.up.up.up.up (Term.pair Term.last.up.up.up.up Term.last.up.up))
  (Def.and (Def.eq Term.last.up.up.up.up.up.up.up (Term.pair Term.last.up.up.up Term.last.up))
  (Def.and (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up (Term.node Term.last Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up Term.zero))
  (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up (Term.node Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up Term.last.up Term.last.up.up.up.up.up)))))))))))))))))

theorem slotsDef (l : Term Γ f) (i : Term Γ g) (t' : Term Γ h) (u : Term Γ m) (v : Term Γ n) (a : Term Γ t) :
    Def Γ (fun j => CheckN w L (slots (f j) (g j) (h j) (m j) (n j)) 0 (t j)) :=
  rangeSyntax l i t' u v (.node .zero .zero a a .zero)
end

def PreservesSlots (w : World) (L : Nat) :=
  ∀ l i t u v a c y : World.Num w, CheckN w L (slots l i t u v) 0 a →
    InstN w L i (varN w y) a c → slots l (i+1) t u v y →
    CheckN w L (slots l (i+1) t u v) 0 c

theorem advance (h : PreservesSlots w L) (l o t u v : N)
    (a : CheckN w L (slots l o t u v) 0 A)
    (g : ∀ j, j < K → ∃ y, InstN w L (o+j) (varN w y) (R B D j) (R B D (j+1)) ∧
      slots l (o+j+1) t u v y) (p : A = R B D 0) :
    CheckN w L (slots l (o+K) t u v) 0 (R B D K) := by
  let Q := fun j => CheckN w L (slots l (o+j) t u v) 0 (R B D j)
  have pos : Unary w (fun j => K < j ∨ Q j) := by
    let r : Env w := fun x => match x with
      | 0 => K | 1 => l | 2 => o | 3 => t | 4 => B | 5 => D | 6 => u | _ => v
    have par (i) (hi : i < 8) := param r hi
    refine ⟨r,8,Def.or (.lt (par 0 (by decide)) .last) ?_⟩
    exact Def.readAt (F := fun j z => CheckN w L (slots l (o+j.2) t u v) 0 z)
      (par 4 (by decide)) (par 5 (by decide)) .last
      (slotsDef (par 1 (by decide)).up ((par 2 (by decide)).add .last).up
        (par 3 (by decide)).up (par 6 (by decide)).up (par 7 (by decide)).up .last)
  refine interval (Q := Q) pos ?_ ?_ K le_rfl
  · unfold Q
    rwa [add_zero,← p]
  intro j hj ih
  obtain ⟨y,f,s⟩ := g j hj
  unfold Q
  rw [← add_assoc]
  exact h _ _ _ _ _ _ _ _ ih f s

theorem targetArity (h : PreservesSlots w L) (a : Valid w L K J B D A)
    (s : SubstN w L K J B D A C) : FormN w L J C := by
  obtain ⟨u,⟨r,v,p,rfl,f⟩,⟨b,d,q,rfl,g⟩⟩ := s
  have init : CheckN w L (slots 0 0 K (K+J) (K+J+K)) 0 A :=
    CheckN.mono a.1 fun x hx => Or.inr (.inl ⟨w.nn _,hx⟩)
  have first := advance (K := K) h _ _ _ _ _ init (by
    intro j hj
    rw [zero_add]
    exact ⟨K+J+j,f j hj,.inr (.inr ⟨le_add_of_nonneg_right (w.nn _),add_lt_add_right hj _⟩)⟩) p
  rw [zero_add] at first
  have mid : CheckN w L (slots J (K+J) (K+J+K) 0 0) 0 (R r v K) := by
    apply CheckN.mono first
    rintro x (lt|⟨lo,hi⟩|g')
    · exact .inl (lt.trans_le (w.nn _))
    · exact (hi.not_ge lo).elim
    exact .inr (.inl g')
  have last := advance (K := K) h _ _ _ _ _ mid
    (fun j hj => ⟨R B D j,g j hj,.inl (a.2 j hj)⟩) q
  apply CheckN.mono last
  rintro x (e|⟨lo,hi⟩|⟨lo,hi⟩)
  · exact e
  · exact (hi.not_ge lo).elim
  exact (hi.not_ge lo).elim

/-- Maps on binder pairs needed to construct a fresh instance and to
check its output against itself. Both maps use the left projection. -/
def renamePair (diag : Bool) (t i : N) :=
  P (if diag then t+i else i) (t+i)

def Mapped (rev diag : Bool) (t b d n : N) :=
  ∀ s, s < n → ∃ z, z = R b d s ∧ (s ≠ 0 ∨ z = 0) ∧
    ∀ i, i < s+1 → ∀ j, j < s+1 → ∀ r, r < s+1 →
      s ≠ P (P i j) r ∨ ∃ v, v = R b d r ∧ z = P (renamePair diag t (if rev then j else i)) v

theorem mappedExists (rev diag : Bool) (t n : N) : ∃ b d, Mapped rev diag t b d n := by
  have pos : Unary w (fun m => ∃ b d, Mapped rev diag t b d m) := by
    let r : Env w := fun _ => t
    have z := param r (by decide : 0 < 1)
    refine ⟨r,1,?_⟩
    unfold Mapped
    apply Def.ex
    apply Def.ex
    apply Def.loop Term.last.up.up
    apply Def.ex
    apply Def.and (Def.read Term.last.up.up.up Term.last.up.up Term.last.up .last)
    apply Def.and (Def.or (Def.ne Term.last.up .zero) (Def.eq .last .zero))
    apply Def.loop Term.last.up.succ
    apply Def.loop Term.last.up.up.succ
    apply Def.loop Term.last.up.up.up.succ
    apply Def.or (Def.ne Term.last.up.up.up.up (.pair (.pair Term.last.up.up Term.last.up) .last))
    apply Def.ex
    apply Def.and (Def.read Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up Term.last.up .last)
    cases rev
    case true =>
      cases diag
      · exact Def.eq Term.last.up.up.up.up (.pair (.pair Term.last.up.up
          (z.up.up.up.up.up.up.up.up.add Term.last.up.up)) .last)
      exact Def.eq Term.last.up.up.up.up (.pair (.pair
        (z.up.up.up.up.up.up.up.up.add Term.last.up.up)
        (z.up.up.up.up.up.up.up.up.add Term.last.up.up)) .last)
    cases diag
    · exact Def.eq Term.last.up.up.up.up (.pair (.pair Term.last.up.up.up
        (z.up.up.up.up.up.up.up.up.add Term.last.up.up.up)) .last)
    exact Def.eq Term.last.up.up.up.up (.pair (.pair
      (z.up.up.up.up.up.up.up.up.add Term.last.up.up.up)
      (z.up.up.up.up.up.up.up.up.add Term.last.up.up.up)) .last)
  refine Positive.induction pos ⟨0,0,fun s h => ((w.nn _).not_gt h).elim⟩ ?_ n
  rintro s ⟨b,d,H⟩
  have pick : ∃ z, (s ≠ 0 ∨ z = 0) ∧ ∀ i j r, s = P (P i j) r →
      z = P (renamePair diag t (if rev then j else i)) (R b d r) := by
    by_cases h : ∃ i j r, s = P (P i j) r
    · obtain ⟨i,j,r,rfl⟩ := h
      refine ⟨P (renamePair diag t (if rev then j else i)) (R b d r),.inl ((w.nn r).trans_lt (tailSmall _ _)).ne',?_⟩
      intro x y u e
      obtain ⟨eqp,rfl⟩ := pInj w e
      obtain ⟨rfl,rfl⟩ := pInj w eqp
      rfl
    exact ⟨0,.inr rfl,fun i j r e => (h ⟨i,j,r,e⟩).elim⟩
  obtain ⟨z,hz,h⟩ := pick
  obtain ⟨b',d',f,g⟩ := push w b d s z
  refine ⟨b',d',?_⟩
  intro u hu
  rcases RMGraphs.below w hu with lt|rfl
  · obtain ⟨y,e,a,q⟩ := H u lt
    refine ⟨y,e.trans (f u lt).symm,a,?_⟩
    intro i hi j hj r hr
    rw [f r ((RMTables.ltNext.mp hr).trans_lt lt)]
    exact q i hi j hj r hr
  refine ⟨z,g.symm,hz,?_⟩
  intro i _ j _ r _
  by_cases e : u = P (P i j) r
  · exact .inr ⟨_,(f r ((tailSmall _ _).trans_eq e.symm)).symm,h i j r e⟩
  exact .inl e

variable {rev diag : Bool} {M X Y Z O : World.Num w}
theorem Mapped.nil (h : Mapped rev diag O B D M) (e : 0 < M) : R B D 0 = 0 := by
  obtain ⟨_,rfl,a,_⟩ := h 0 e
  exact a.resolve_left (not_not.mpr rfl)

theorem Mapped.cons (h : Mapped rev diag O B D M) (e : P (P X Y) Z < M) :
    R B D (P (P X Y) Z) = P (renamePair diag O (if rev then Y else X)) (R B D Z) := by
  obtain ⟨_,rfl,_,a⟩ := h _ e
  obtain ⟨p,q⟩ := pBound w (P X Y) Z
  obtain ⟨i,j⟩ := pBound w X Y
  obtain ⟨_,rfl,g⟩ := (a X (RMTables.ltNext.mpr (i.trans p)) Y (RMTables.ltNext.mpr
    (j.trans p)) Z (RMTables.ltNext.mpr q)).resolve_left (not_not.mpr rfl)
  exact g

/-- Transfer a nearest-binder match. In the free case the new target
name is arbitrary below the fresh block. -/
theorem mappedMatch {e : Bool} (tab : Mapped false diag O B D M)
    (h : Recorded w (MatchStep w e X Y) Z) (hz : Z < M)
    (x y : N) (bound : e = false → x = (if diag then O+X else X) ∧ y = O+X)
    (free : e = true → (x = (if diag then y else X)) ∧ y < O) :
    Recorded w (MatchStep w e x y) (R B D Z) := by
  let Q := fun s => M ≤ s ∨ ∃ u, u = R B D s ∧ Recorded w (MatchStep w e x y) u
  have pos : Unary w Q := by
    let r : Env w := fun j => match j with | 0 => M | 1 => B | 2 => D | 3 => x | _ => y
    have u (j) (hj : j < 5) := param r hj
    refine ⟨r,5,Def.or (.le (u 0 (by decide)) .last) ?_⟩
    apply Def.ex
    exact Def.and (.read (u 1 (by decide)).up (u 2 (by decide)).up Term.last.up .last)
      (.matchStack (u 3 (by decide)).up (u 4 (by decide)).up .last)
  suffices Q Z by simpa using this.resolve_left hz.not_ge
  refine onTrace pos h ?_
  intro p s a ih
  rcases le_or_gt M s with g|g
  · exact .inl g
  refine .inr ⟨_,rfl,?_⟩
  rcases a with f|⟨i,j,t,rfl,f|⟨ne,_,q⟩⟩
  · cases e
    · exact (f rfl).elim
    change s = 0 at f
    subst s
    rw [tab.nil g]
    exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  · cases e
    · change X = i ∧ Y = j at f
      rw [tab.cons g,← f.1]
      exact Recorded.zero (matchPersistent _ _ _) fun _ =>
        .inr ⟨_,_,_,rfl,.inl (bound rfl)⟩
    exact (f rfl).elim
  rw [tab.cons g]
  obtain ⟨_,rfl,k⟩ := (ih _ q).resolve_left ((tailSmall _ _).trans g).not_ge
  have ny : y ≠ O+i := by
    cases e
    · rw [(bound rfl).2]
      exact fun eq => ne (add_left_cancel eq)
    exact ((free rfl).2.trans_le (le_add_of_nonneg_right (w.nn _))).ne
  have nx : x ≠ (if diag then O+i else i) := by
    cases e
    · rw [(bound rfl).1]
      cases diag
      · exact ne
      exact fun eq => ne (add_left_cancel eq)
    rw [(free rfl).1]
    cases diag
    · exact ne
    exact ny
  exact Recorded.one (matchPersistent _ _ _) k fun _ z =>
    .inr ⟨_,_,_,rfl,.inr ⟨nx,ny,z⟩⟩

theorem absentPair (h : Recorded w (MatchStep w true X Y) Z) :
    Recorded w (StackStep w false X) Z ∧ Recorded w (StackStep w true Y) Z := by
  let Q := fun s => Recorded w (StackStep w false X) s ∧ Recorded w (StackStep w true Y) s
  have pos : Unary w Q := by
    let r : Env w := fun i => if i = 0 then X else Y
    exact ⟨r,2,Def.and (.stack (param r (by decide : 0 < 2)) .last)
      (.stack (param r (by decide : 1 < 2)) .last)⟩
  refine onTrace pos h ?_
  rintro p q (e|⟨i,j,u,rfl,e|⟨l,g,f⟩⟩) ih
  · exact ⟨Recorded.zero (stackPersistent _ _) fun _ => .inl e,
      Recorded.zero (stackPersistent _ _) fun _ => .inl e⟩
  · exact (e rfl).elim
  exact ⟨Recorded.one (stackPersistent _ _) (ih _ f).1 fun _ t => .inr ⟨i,j,u,rfl,l,t⟩,
    Recorded.one (stackPersistent _ _) (ih _ f).2 fun _ t => .inr ⟨i,j,u,rfl,g,t⟩⟩

variable (w)
def Built (L : Nat) (x y b d f g m s a k c : N) :=
  Recorded w (SyntaxN w L unrestricted (some (x,varN w y)))
    (nodeN w m (R b d s) a c k) ∧
  Recorded w (SyntaxN w L unrestricted none) (nodeN w m (R f g s) c c k)

def Rebuild (L : Nat) (x y b d f g z : N) :=
  ∃ m s a u k, z = nodeN w m s a u k ∧
    (m = tag w 3 ∨ m = tag w 4 ∨ ∃ c, Built w L x y b d f g m s a k c)
variable {w} {F G : World.Num w}

theorem rebuildPos (L : Nat) (x y b d f g : N) :
    Unary w (Rebuild w L x y b d f g) := by
  let r : Env w := fun i => match i with
    | 0 => x | 1 => y | 2 => b | 3 => d | 4 => f | _ => g
  have p (i) (hi : i < 6) := param r hi
  refine ⟨r,6,?_⟩
  unfold Rebuild
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
  apply Def.ex
  unfold Built
  apply Def.and
  · simp_rw [show ∀ m s a c k, Recorded w (SyntaxN w L unrestricted (some (x,varN w y)))
        (nodeN w m (R b d s) a c k) ↔ ∃ z, z = R b d s ∧
        Recorded w (SyntaxN w L unrestricted (some (x,varN w y))) (nodeN w m z a c k)
        from fun _ _ _ _ _ => by simp]
    apply Def.ex
    exact Def.and (.read (p 2 (by decide)).up.up.up.up.up.up.up (p 3 (by decide)).up.up.up.up.up.up.up
      Term.last.up.up.up.up.up .last)
      (.syntaxTrace true true .zero (p 0 (by decide)).up.up.up.up.up.up.up
        (.pair .zero (p 1 (by decide)).up.up.up.up.up.up.up)
        (.node Term.last.up.up.up.up.up.up .last Term.last.up.up.up.up Term.last.up Term.last.up.up))
  simp_rw [show ∀ m s c k, Recorded w (SyntaxN w L unrestricted none)
      (nodeN w m (R f g s) c c k) ↔ ∃ z, z = R f g s ∧
      Recorded w (SyntaxN w L unrestricted none) (nodeN w m z c c k)
      from fun _ _ _ _ => by simp]
  apply Def.ex
  exact Def.and (.read (p 4 (by decide)).up.up.up.up.up.up.up (p 5 (by decide)).up.up.up.up.up.up.up
    Term.last.up.up.up.up.up .last)
    (.syntaxTrace true false .zero .zero .zero
      (.node Term.last.up.up.up.up.up.up .last Term.last.up Term.last.up Term.last.up.up))

theorem Rebuild.get {m s a u k : N}
    (h : Rebuild w L X Y B D F G (nodeN w m s a u k))
    {j : Nat} (hj : j ≤ 2) (e : m = tag w j) :
    ∃ c, Built w L X Y B D F G m s a k c := by
  obtain ⟨_,_,_,_,_,q,g⟩ := h
  obtain ⟨p,t⟩ := pInj w q
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨p,rfl⟩ := pInj w t
  obtain ⟨rfl,rfl⟩ := pInj w p
  rcases g with h|h|h
  · have := tagInj (e.symm.trans h)
    omega
  · have := tagInj (e.symm.trans h)
    omega
  exact h

theorem buildVariable {s x u k : N}
    (a : Mapped false false O B D M) (b : Mapped false true O F G M)
    (hs : s < M) (hx : x < O) (hy : Y < O)
    (g : (∃ y, u = varN w y ∧ Recorded w (MatchStep w false x y) s) ∨
      (unrestricted x ∧ varN w x = u ∧ Recorded w (MatchStep w true x x) s)) :
    ∃ c, Built w L X Y B D F G 1 s (varN w x) k c := by
  rcases g with ⟨y,_,g⟩|⟨_,_,g⟩
  · have l := mappedMatch a g hs x (O+x) (by simp) (by simp)
    have r := mappedMatch b g hs (O+x) (O+x) (by simp) (by simp)
    exact ⟨varN w (O+x),Recorded.zero syntaxPersistent (fun _ =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨_,rfl,l⟩⟩⟩⟩)⟩),
      Recorded.zero syntaxPersistent fun _ =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨_,rfl,.inr ⟨rfl,.inl ⟨_,rfl,r⟩⟩⟩⟩)⟩⟩
  have out (y : N) (h : y < O) :
      Recorded w (SyntaxN w L unrestricted none) (nodeN w 1 (R F G s) (varN w y) (varN w y) k) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨y,rfl,.inr ⟨rfl,
        .inr ⟨rfl,rfl,mappedMatch b g hs y y (by simp) (fun _ => ⟨rfl,h⟩)⟩⟩⟩⟩)⟩
  by_cases e : x = X
  · obtain ⟨l,r⟩ := absentPair (mappedMatch a g hs x Y (by simp) (fun _ => ⟨rfl,hy⟩))
    have aux : Recorded w (SyntaxN w L unrestricted (some (X,varN w Y)))
        (nodeN w (tag w 3) (R B D s) (varN w Y) (varN w Y) 0) :=
      Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨Y,rfl,.inl ⟨rfl,rfl,r⟩⟩⟩)⟩
    exact ⟨_,Recorded.one syntaxPersistent aux (fun _ p =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,
        .inr ⟨rfl,.inl ⟨e,l,rfl,p⟩⟩⟩⟩⟩)⟩),out Y hy⟩
  have l := mappedMatch a g hs x x (by simp) (fun _ => ⟨rfl,hx⟩)
  exact ⟨_,Recorded.zero syntaxPersistent (fun _ =>
    ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,
      .inr ⟨rfl,.inr ⟨e,rfl,l⟩⟩⟩⟩⟩)⟩),out x hx⟩

theorem buildStep {p : N → Prop} {q : N}
    (left : Mapped false false O B D M) (right : Mapped false true O F G M)
    (hy : Y < O) (mo : M ≤ O)
    (h : SyntaxN w L unrestricted none p q) (lt : q < M)
    (small : ∀ z, p z → z < M)
    (ih : ∀ z, p z → Rebuild w L X Y B D F G z) :
    Rebuild w L X Y B D F G q := by
  obtain ⟨m,s,a,u,k,rfl,h⟩ := h
  refine ⟨m,s,a,u,k,rfl,?_⟩
  rcases h with ⟨rfl,h⟩|⟨e,h⟩|⟨e,h⟩
  · right; right
    rcases h with ⟨r,n,i,j,g,rfl,_,t⟩|⟨i,j,c,d,rfl,_,t,l⟩|⟨i,j,rfl,_,t⟩|
      ⟨i,j,c,d,rfl,_,t,l⟩|⟨x,y,i,j,rfl,_,t⟩
    · obtain ⟨z,f,b⟩ := (ih _ t).get (j := 2) le_rfl rfl
      exact ⟨atomN w r z,Recorded.one syntaxPersistent f (fun _ v =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inl ⟨r,n,i,z,g,rfl,rfl,v⟩⟩⟩),
        Recorded.one syntaxPersistent b fun _ v =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inl ⟨r,n,z,z,g,rfl,rfl,v⟩⟩⟩⟩
    · obtain ⟨z,f,b⟩ := (ih _ t).get (j := 1) (by decide) tagOne.symm
      obtain ⟨v,g,a⟩ := (ih _ l).get (j := 1) (by decide) tagOne.symm
      exact ⟨equalN w z v,Recorded.two syntaxPersistent f g (fun _ e q =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inl ⟨i,j,z,v,rfl,rfl,e,q⟩)⟩⟩),
        Recorded.two syntaxPersistent b a fun _ e q =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inl ⟨z,v,z,v,rfl,rfl,e,q⟩)⟩⟩⟩
    · obtain ⟨z,f,b⟩ := (ih _ t).get (j := 0) (by decide) rfl
      exact ⟨negN w z,Recorded.one syntaxPersistent f (fun _ v =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨i,z,rfl,rfl,v⟩))⟩⟩),
        Recorded.one syntaxPersistent b fun _ v =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨z,z,rfl,rfl,v⟩))⟩⟩⟩
    · obtain ⟨z,f,b⟩ := (ih _ t).get (j := 0) (by decide) rfl
      obtain ⟨v,g,a⟩ := (ih _ l).get (j := 0) (by decide) rfl
      exact ⟨impN w z v,Recorded.two syntaxPersistent f g (fun _ e q =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨i,j,z,v,rfl,rfl,e,q⟩)))⟩⟩),
        Recorded.two syntaxPersistent b a fun _ e q =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨z,v,z,v,rfl,rfl,e,q⟩)))⟩⟩⟩
    obtain ⟨z,f,b⟩ := (ih _ t).get (j := 0) (by decide) rfl
    have hs := nodeBound.trans_lt (small _ t)
    rw [left.cons hs] at f
    rw [right.cons hs] at b
    exact ⟨allN w (O+x) z,Recorded.one syntaxPersistent f (fun _ v =>
      ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,O+x,i,z,rfl,rfl,v⟩)))⟩⟩),
      Recorded.one syntaxPersistent b fun _ v =>
      ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨O+x,O+x,z,z,rfl,rfl,v⟩)))⟩⟩⟩
  · rcases e with rfl|e
    case inr => exact .inl e
    right; right
    rcases h with ⟨x,rfl,⟨e,_⟩|⟨_,g⟩⟩|⟨r,n,i,j,g,rfl,_,t⟩
    · exact ((by decide : (1:Nat) ≠ 3) (tagInj (tagOne.trans e))).elim
    · refine buildVariable left right (nodeBound.trans_lt lt) ?_ hy g
      have hx : x ≤ varN w x := (pBound w _ _).2
      exact (hx.trans ((pBound w _ _).1.trans ((pBound w _ _).1.trans
        (pBound w _ _).2))).trans_lt (lt.trans_le mo)
    obtain ⟨z,f,b⟩ := (ih _ t).get (j := 2) le_rfl tagTwo.symm
    exact ⟨appN w r z,Recorded.one syntaxPersistent f (fun _ v =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,n,i,z,g,rfl,rfl,v⟩⟩)⟩),
      Recorded.one syntaxPersistent b fun _ v =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,n,z,z,g,rfl,rfl,v⟩⟩)⟩⟩
  rcases e with rfl|e
  case inr => exact .inr (.inl e)
  right; right
  rcases h with ⟨rfl,rfl,_⟩|⟨n,i,j,a,c,m,h,rfl,rfl,_,t,l⟩
  · refine ⟨0,?_,?_⟩ <;> exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
  have em : m = tag w 1 := add_right_cancel h.symm
  obtain ⟨z,f,b⟩ := (ih _ t).get (j := 1) (by decide) em
  obtain ⟨v,g,d⟩ := (ih _ l).get (j := 2) le_rfl rfl
  exact ⟨P z v,Recorded.two syntaxPersistent f g (fun _ e q =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨n,i,z,a,v,m,h,rfl,rfl,rfl,e,q⟩⟩)⟩),
    Recorded.two syntaxPersistent b d fun _ e q =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨n,z,z,v,v,m,h,rfl,rfl,rfl,e,q⟩⟩)⟩⟩

theorem instantiate (w : World) (L : Nat) : CanInstantiate w L := by
  rintro a x y ⟨b,d,l,e,h⟩
  let o := b+1+y
  have hy : y < o := by
    unfold o
    rw [add_right_comm]
    exact RMTables.ltNext.mpr (le_add_of_nonneg_left (w.nn _))
  obtain ⟨u,v,f⟩ := mappedExists false false o (b+1)
  obtain ⟨r,s,g⟩ := mappedExists false true o (b+1)
  have small (j) : entry w b d j < b+1 := RMTables.ltNext.mpr (remEntry w b d j).le
  have h' := throughRecord (rebuildPos L x y u v r s) b d (l+1) (step := by
    intro i hi ih
    refine buildStep f g hy (le_add_of_nonneg_right (w.nn y)) (h _ hi) (small _) ?_ ?_
    · rintro _ ⟨j,_,rfl⟩
      exact small j
    rintro _ ⟨j,hj,rfl⟩
    exact ih j hj) l ((w.discrete ..).mp le_rfl)
  rw [← e] at h'
  obtain ⟨c,p,q⟩ := h'.get (j := 0) (by decide) rfl
  rw [f.nil (RMTables.ltNext.mpr (w.nn _))] at p
  rw [g.nil (RMTables.ltNext.mpr (w.nn _))] at q
  exact ⟨c,p,q⟩

theorem total (a : FormN w L K A) (l b d : N) :
    ∃ c, SubstN w L K l b d A c := substExists (instantiate w L) a l b d

/-- Boolean combinations of positive tests can be used along a fixed
record by tabulating the tests up to its dividend. -/
theorem throughImp {U V : N → Prop} (u : Unary w U) (v : Unary w V) (b d n : N)
    (step : ∀ i, i < n → (∀ j, j < i → U (R b d j) → V (R b d j)) →
      U (R b d i) → V (R b d i)) :
    ∀ i, i < n → U (R b d i) → V (R b d i) := by
  obtain ⟨l,a,c,h⟩ := Parsing.finiteTable u b
  obtain ⟨m,f,g,k⟩ := Parsing.finiteTable v b
  let Q := fun x => (∀ j, j < l → x ≠ R a c j) ∨ Before w f g m x
  have pos : Unary w Q := by
    let r : Env w := fun j => match j with
      | 0 => l | 1 => a | 2 => c | 3 => m | 4 => f | _ => g
    have t (j) (hj : j < 6) := param r hj
    refine ⟨r,6,Def.or ?_ (.before (t 4 (by decide)) (t 5 (by decide)) (t 3 (by decide)) .last)⟩
    apply Def.loop (t 0 (by decide))
    exact Def.readAt (F := fun i z => i.1.2 ≠ z) (t 1 (by decide)).up (t 2 (by decide)).up
      .last (.ne Term.last.up.up .last)
  have eq (i) : Q (R b d i) ↔ (U (R b d i) → V (R b d i)) := by
    rw [h _ (remEntry w b d i).le,k _ (remEntry w b d i).le,imp_iff_not_or]
    simp [Q,Before]
  intro i hi
  apply (eq i).mp
  exact throughRecord pos b d n (fun j hj ih =>
    (eq j).mpr (step j hj fun z hz => (eq z).mp (ih z hz))) i hi

theorem incompatible (a : Recorded w (MatchStep w true X X) Z)
    (b : Recorded w (MatchStep w false X Y) Z) : False := by
  let U := Recorded w (MatchStep w true X X)
  have u : Unary w U := by
    let t := param (w := w) (fun _ => X) (by decide : 0 < 1)
    exact ⟨fun _ => X,1,Def.matchStack t t .last⟩
  have v : Unary w (fun _ => False) :=
    ⟨fun _ => 0,0,(Def.ne Term.zero Term.zero).congr (by simp)⟩
  obtain ⟨r,s,l,rfl,h⟩ := b
  refine throughImp u v r s (l+1) ?_ l ((w.discrete ..).mp le_rfl) a
  intro i hi ih e
  rcases h i hi with f|⟨j,k,t,g,q⟩
  · exact f rfl
  rcases Recorded.casesLast (matchPersistent _ _ _) e with z|⟨j',k',t',g',f|⟨ne,_,p⟩⟩
  · change R r s i = 0 at z
    exact ((w.nn t).trans_lt (tailSmall _ _)).ne (z.symm.trans g)
  · exact f rfl
  obtain ⟨r1,rfl⟩ := pInj w (g.symm.trans g')
  obtain ⟨rfl,rfl⟩ := pInj w r1
  rcases q with f|⟨_,_,j,hj,rfl⟩
  · exact ne f.1
  exact ih j hj p

theorem projected {e : Bool} (tab : Mapped rev true 0 B D M)
    (h : Recorded w (MatchStep w e X Y) Z) (hz : Z < M) :
    Recorded w (MatchStep w e (if rev then Y else X) (if rev then Y else X)) (R B D Z) := by
  let x := if rev then Y else X
  let Q := fun s => M ≤ s ∨ ∃ u, u = R B D s ∧ Recorded w (MatchStep w e x x) u
  have pos : Unary w Q := by
    let r : Env w := fun j => match j with | 0 => M | 1 => B | 2 => D | _ => x
    have u (j) (hj : j < 4) := param r hj
    refine ⟨r,4,Def.or (.le (u 0 (by decide)) .last) ?_⟩
    apply Def.ex
    exact Def.and (.read (u 1 (by decide)).up (u 2 (by decide)).up Term.last.up .last)
      (.matchStack (u 3 (by decide)).up (u 3 (by decide)).up .last)
  suffices Q Z by simpa [x] using this.resolve_left hz.not_ge
  refine onTrace pos h ?_
  intro p s a ih
  rcases le_or_gt M s with g|g
  · exact .inl g
  refine .inr ⟨_,rfl,?_⟩
  rcases a with f|⟨i,j,t,rfl,f⟩
  · cases e
    · exact (f rfl).elim
    change s = 0 at f
    subst s
    rw [tab.nil g]
    exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  rw [tab.cons g]
  simp only [renamePair,ite_true,zero_add]
  rcases f with f|⟨l,k,a⟩
  · cases e
    · change X = i ∧ Y = j at f
      rw [← f.1,← f.2]
      exact Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩
    exact (f rfl).elim
  have ne : x ≠ (if rev then j else i) := by
    unfold x
    cases rev
    · exact l
    exact k
  obtain ⟨_,rfl,u⟩ := (ih _ a).resolve_left ((tailSmall _ _).trans g).not_ge
  exact Recorded.one (matchPersistent _ _ _) u fun _ z => .inr ⟨_,_,_,rfl,.inr ⟨ne,ne,z⟩⟩

theorem projectedAbsent (tab : Mapped rev true 0 B D M)
    (h : Recorded w (StackStep w rev X) Z) (hz : Z < M) :
    Recorded w (MatchStep w true X X) (R B D Z) := by
  let Q := fun s => M ≤ s ∨ ∃ u, u = R B D s ∧ Recorded w (MatchStep w true X X) u
  have pos : Unary w Q := by
    let r : Env w := fun j => match j with | 0 => M | 1 => B | 2 => D | _ => X
    have u (j) (hj : j < 4) := param r hj
    refine ⟨r,4,Def.or (.le (u 0 (by decide)) .last) ?_⟩
    apply Def.ex
    exact Def.and (.read (u 1 (by decide)).up (u 2 (by decide)).up Term.last.up .last)
      (.matchStack (u 3 (by decide)).up (u 3 (by decide)).up .last)
  suffices Q Z by simpa using this.resolve_left hz.not_ge
  refine onTrace pos h ?_
  intro p s a ih
  rcases le_or_gt M s with g|g
  · exact .inl g
  refine .inr ⟨_,rfl,?_⟩
  rcases a with rfl|⟨i,j,t,rfl,ne,a⟩
  · rw [tab.nil g]
    exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  rw [tab.cons g]
  simp only [renamePair,ite_true,zero_add]
  obtain ⟨_,rfl,u⟩ := (ih _ a).resolve_left ((tailSmall _ _).trans g).not_ge
  exact Recorded.one (matchPersistent _ _ _) u fun _ z => .inr ⟨_,_,_,rfl,.inr ⟨ne,ne,z⟩⟩

variable (w)
def SelfCheck (L : Nat) (U : N → Prop) (m s a n : N) :=
  Recorded w (SyntaxN w L U none) (nodeN w m s a a n)
def Source (L : Nat) (U : N → Prop) (m s a : N) :=
  ∃ n, SelfCheck w L U m s a n
def Side (L : Nat) (U : N → Prop) (out : Bool) (b d z : N) :=
  ∃ m s a c k, z = nodeN w m s a c k ∧ ∃ r, r = R b d s ∧
    (if out then m = tag w 3 ∨ m = tag w 4 ∨ SelfCheck w L U m r c k
     else Source w L U m r a)
variable {w} {U V : World.Num w → Prop}

set_option maxHeartbeats 160000
theorem sidePos (L : Nat) (l i t u v : N) (out : Bool) (b d : N) :
    Unary w (Side w L (slots l i t u v) out b d) := by
  let r : Env w := fun j => match j with
    | 0 => l | 1 => i | 2 => t | 3 => u | 4 => v | 5 => b | _ => d
  have z (j) (hj : j < 7) := (param r hj).up.up.up.up.up.up
  refine ⟨r,7,?_⟩
  unfold Side
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.ex
  apply Def.and (Def.read (z 5 (by decide)) (z 6 (by decide)) Term.last.up.up.up.up .last)
  cases out
  · simp only [Bool.false_eq_true, ite_false,Source]
    apply Def.ex
    exact rangeSyntax (z 0 (by decide)).up (z 1 (by decide)).up (z 2 (by decide)).up
      (z 3 (by decide)).up (z 4 (by decide)).up
      (.node Term.last.up.up.up.up.up.up Term.last.up Term.last.up.up.up.up Term.last.up.up.up.up .last)
  exact Def.or (.eq Term.last.up.up.up.up.up (.tag 3)) (.or (.eq Term.last.up.up.up.up.up (.tag 4))
    (rangeSyntax (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide)) (z 4 (by decide))
      (.node Term.last.up.up.up.up.up .last Term.last.up.up Term.last.up.up Term.last.up)))

theorem sideNode {out : Bool} {m s a c k : N} :
    Side w L U out B D (nodeN w m s a c k) ↔
    (if out then m = tag w 3 ∨ m = tag w 4 ∨ SelfCheck w L U m (R B D s) c k
     else Source w L U m (R B D s) a) := by
  constructor
  · rintro ⟨_,_,_,_,_,e,_,rfl,h⟩
    obtain ⟨ms,t⟩ := pInj w e
    obtain ⟨rfl,rfl⟩ := pInj w ms
    obtain ⟨ac,rfl⟩ := pInj w t
    obtain ⟨rfl,rfl⟩ := pInj w ac
    exact h
  exact fun h => ⟨_,_,_,_,_,rfl,_,rfl,h⟩

theorem transferChild {p : N → Prop} {m s a c k : N}
    (ih : ∀ z, p z → Side w L U false B D z → Side w L V true F G z)
    (h : p (nodeN w m s a c k)) {j : Nat} (lt : j ≤ 2) (e : m = tag w j)
    (a' : Source w L U m (R B D s) a) : SelfCheck w L V m (R F G s) c k := by
  have g := sideNode.mp (ih _ h (sideNode.mpr a'))
  change m = tag w 3 ∨ m = tag w 4 ∨ _ at g
  rcases g with f|f|f
  · have := tagInj (e.symm.trans f)
    omega
  · have := tagInj (e.symm.trans f)
    omega
  exact f

theorem formCases {s a : N} (h : Source w L U 0 s a) :
    (∃ r u, a = atomN w r u ∧ Source w L U (tag w 2) s u) ∨
    (∃ u v, a = equalN w u v ∧ Source w L U 1 s u ∧ Source w L U 1 s v) ∨
    (∃ u, a = negN w u ∧ Source w L U 0 s u) ∨
    (∃ u v, a = impN w u v ∧ Source w L U 0 s u ∧ Source w L U 0 s v) ∨
    (∃ x u, a = allN w x u ∧ Source w L U 0 (P (P x x) s) u) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,_,_,_,_,q,g⟩ := Recorded.casesLast syntaxPersistent h
  obtain ⟨p,t⟩ := pInj w q
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨p,rfl⟩ := pInj w t
  obtain ⟨rfl,rfl⟩ := pInj w p
  rcases g with ⟨_,g⟩|⟨e|e,_⟩|⟨e|e,_⟩
  · rcases g with ⟨r,n,i,j,_,rfl,e,t⟩|⟨i,j,c,d,rfl,e,t,f⟩|⟨i,j,rfl,e,t⟩|
      ⟨i,j,c,d,rfl,e,t,f⟩|⟨x,y,i,j,rfl,e,t⟩
    · obtain rfl := (pInj w (pInj w e).2).2
      exact .inl ⟨_,_,rfl,_,t⟩
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
      exact .inr (.inl ⟨_,_,rfl,⟨_,t⟩,_,f⟩)
    · obtain rfl := (pInj w e).2
      exact .inr (.inr (.inl ⟨_,rfl,_,t⟩))
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
      exact .inr (.inr (.inr (.inl ⟨_,_,rfl,⟨_,t⟩,_,f⟩)))
    obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact .inr (.inr (.inr (.inr ⟨_,_,rfl,_,t⟩)))
  · exact (zero_ne_one e).elim
  · exact (tag_ne 2 e.symm).elim
  · exact (tag_ne 1 e.symm).elim
  exact (tag_ne 3 e.symm).elim

theorem inv0 {s x y : N} (h : Source w L U 0 s (atomN w x y)) :
    Source w L U (tag w 2) s y := by
  rcases formCases h with ⟨_,_,e,g⟩|⟨_,_,e,g⟩|⟨_,e,g⟩|⟨_,_,e,g⟩|⟨_,_,e,g⟩
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact g
  · have q : tag w 2 = tag w 3 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 2 = tag w 4 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 2 = tag w 5 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 2 = tag w 6 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)

theorem inv1 {s x y : N} (h : Source w L U 0 s (equalN w x y)) :
    Source w L U 1 s x ∧ Source w L U 1 s y := by
  rcases formCases h with ⟨_,_,e,g⟩|⟨_,_,e,g⟩|⟨_,e,g⟩|⟨_,_,e,g⟩|⟨_,_,e,g⟩
  · have q : tag w 3 = tag w 2 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact g
  · have q : tag w 3 = tag w 4 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 3 = tag w 5 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 3 = tag w 6 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)

theorem inv2 {s x : N} (h : Source w L U 0 s (negN w x)) :
    Source w L U 0 s x := by
  rcases formCases h with ⟨_,_,e,g⟩|⟨_,_,e,g⟩|⟨_,e,g⟩|⟨_,_,e,g⟩|⟨_,_,e,g⟩
  · have q : tag w 4 = tag w 2 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 4 = tag w 3 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · obtain rfl := (pInj w e).2
    exact g
  · have q : tag w 4 = tag w 5 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 4 = tag w 6 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)

theorem inv3 {s x y : N} (h : Source w L U 0 s (impN w x y)) :
    Source w L U 0 s x ∧ Source w L U 0 s y := by
  rcases formCases h with ⟨_,_,e,g⟩|⟨_,_,e,g⟩|⟨_,e,g⟩|⟨_,_,e,g⟩|⟨_,_,e,g⟩
  · have q : tag w 5 = tag w 2 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 5 = tag w 3 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 5 = tag w 4 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact g
  · have q : tag w 5 = tag w 6 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)

theorem inv4 {s x y : N} (h : Source w L U 0 s (allN w x y)) :
    Source w L U 0 (P (P x x) s) y := by
  rcases formCases h with ⟨_,_,e,g⟩|⟨_,_,e,g⟩|⟨_,e,g⟩|⟨_,_,e,g⟩|⟨_,_,e,g⟩
  · have q : tag w 6 = tag w 2 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 6 = tag w 3 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 6 = tag w 4 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · have q : tag w 6 = tag w 5 := by simpa [tag] using (pInj w e).1
    exact absurd (tagInj q) (by decide)
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact g

theorem termCases {s a : N} (h : Source w L U 1 s a) :
    (∃ x, a = varN w x ∧ (Recorded w (MatchStep w false x x) s ∨ U x)) ∨
    (∃ r u, a = appN w r u ∧ Source w L U (1+1) s u) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,_,_,_,_,q,g⟩ := Recorded.casesLast syntaxPersistent h
  obtain ⟨p,t⟩ := pInj w q
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨p,rfl⟩ := pInj w t
  obtain ⟨rfl,rfl⟩ := pInj w p
  rcases g with ⟨e,_⟩|⟨_,g⟩|⟨e|e,_⟩
  · exact (one_ne_zero e).elim
  · rcases g with ⟨x,rfl,⟨e,_⟩|⟨_,⟨y,e,g⟩|⟨h,_⟩⟩⟩|⟨r,n,u,v,_,rfl,e,t⟩
    · exact absurd (tagInj (tagOne.trans e)) (by decide)
    · obtain rfl := (pInj w e).2
      exact .inl ⟨_,rfl,.inl g⟩
    · exact .inl ⟨_,rfl,.inr h⟩
    obtain rfl := (pInj w (pInj w e).2).2
    exact .inr ⟨_,_,rfl,_,t⟩
  · exact absurd (tagInj (tagOne.trans e)) (by decide)
  exact absurd (tagInj (tagOne.trans e)) (by decide)

theorem listChildren {s a b : N} (h : Source w L U (tag w 2) s (P a b)) :
    Source w L U 1 s a ∧ Source w L U (tag w 2) s b := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,_,_,_,_,q,g⟩ := Recorded.casesLast syntaxPersistent h
  obtain ⟨p,t⟩ := pInj w q
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨p,rfl⟩ := pInj w t
  obtain ⟨rfl,rfl⟩ := pInj w p
  rcases g with ⟨e,_⟩|⟨e|e,_⟩|⟨_,g⟩
  · exact (tag_ne 1 e).elim
  · exact absurd (tagInj (e.trans tagOne.symm)) (by decide)
  · exact absurd (tagInj e) (by decide)
  rcases g with ⟨_,e,_⟩|⟨n,i,j,u,v,m,f,_,e,d,t,l⟩
  · exact ((w.nn b).trans_lt (tailSmall _ _)).ne' e |>.elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w d
  have em : m = 1 := add_right_cancel (f.symm.trans tagTwo)
  subst m
  exact ⟨⟨_,t⟩,_,l⟩

theorem captureTest {s : N}
    (h : Recorded w (SyntaxN w L unrestricted (some (X,varN w Y)))
      (nodeN w (tag w 3) s (varN w Y) (varN w Y) 0)) :
    Recorded w (StackStep w true Y) s := by
  obtain ⟨_,_,_,_,_,q,g⟩ := Recorded.casesLast syntaxPersistent h
  obtain ⟨p,t⟩ := pInj w q
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨p,rfl⟩ := pInj w t
  obtain ⟨rfl,rfl⟩ := pInj w p
  rcases g with ⟨e,_⟩|⟨_,g⟩|⟨e|e,_⟩
  · exact (tag_ne 2 e).elim
  · rcases g with ⟨x,e,⟨_,_,g⟩|⟨f,_⟩⟩|⟨_,_,_,_,_,e,_⟩
    · obtain rfl := (pInj w e).2
      exact g
    · exact absurd (tagInj (f.trans tagOne.symm)) (by decide)
    exact (zero_ne_one (pInj w e).1).elim
  · exact absurd (tagInj e) (by decide)
  exact absurd (tagInj e) (by decide)

set_option maxHeartbeats 600000

theorem transferStep {p : N → Prop} {q : N}
    (left : Mapped false true 0 B D M) (right : Mapped true true 0 F G M)
    (survive : ∀ x, U x → x ≠ X → V x) (inserted : V Y)
    (h : SyntaxN w L unrestricted (some (X,varN w Y)) p q) (lt : q < M)
    (small : ∀ z, p z → z < M)
    (cert : ∀ z, p z → Recorded w (SyntaxN w L unrestricted (some (X,varN w Y))) z)
    (ih : ∀ z, p z → Side w L U false B D z → Side w L V true F G z) :
    Side w L U false B D q → Side w L V true F G q := by
  obtain ⟨m,s,a,c,k,rfl,g⟩ := h
  rw [sideNode,sideNode]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  intro src
  rcases g with ⟨rfl,g⟩|⟨e,g⟩|⟨e,g⟩
  · right; right
    rcases g with ⟨r,n,i,j,h,rfl,rfl,t⟩|⟨i,j,c,d,rfl,rfl,t,l⟩|⟨i,j,rfl,rfl,t⟩|
      ⟨i,j,c,d,rfl,rfl,t,l⟩|⟨x,y,i,j,rfl,rfl,t⟩
    · have a := transferChild ih t (j := 2) le_rfl rfl (inv0 src)
      exact Recorded.one syntaxPersistent a fun _ v =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inl ⟨r,n,j,j,h,rfl,rfl,v⟩⟩⟩
    · obtain ⟨u,v⟩ := inv1 src
      exact Recorded.two syntaxPersistent (transferChild ih t (j := 1) (by decide) tagOne.symm u)
        (transferChild ih l (j := 1) (by decide) tagOne.symm v) fun _ e q =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inl ⟨c,d,c,d,rfl,rfl,e,q⟩)⟩⟩
    · exact Recorded.one syntaxPersistent (transferChild ih t (j := 0) (by decide) rfl (inv2 src))
        fun _ v => ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨j,j,rfl,rfl,v⟩))⟩⟩
    · obtain ⟨u,v⟩ := inv3 src
      exact Recorded.two syntaxPersistent (transferChild ih t (j := 0) (by decide) rfl u)
        (transferChild ih l (j := 0) (by decide) rfl v) fun _ e q =>
        ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨c,d,c,d,rfl,rfl,e,q⟩)))⟩⟩
    have hs := nodeBound.trans_lt (small _ t)
    have f := transferChild ih t (j := 0) (by decide) rfl (by
      rw [left.cons hs]
      simpa [renamePair] using inv4 src)
    rw [right.cons hs] at f
    simp only [renamePair,ite_true,zero_add] at f
    exact Recorded.one syntaxPersistent f fun _ v =>
      ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨y,y,j,j,rfl,rfl,v⟩)))⟩⟩
  · rcases e with rfl|e
    case inr => exact .inl e
    right; right
    have hs := nodeBound.trans_lt lt
    rcases g with ⟨x,rfl,⟨e,_⟩|⟨_,g⟩⟩|⟨r,n,i,j,h,rfl,rfl,t⟩
    · exact absurd (tagInj (tagOne.trans e)) (by decide)
    · rcases g with ⟨y,rfl,a⟩|⟨_,g⟩
      · exact Recorded.zero syntaxPersistent fun _ =>
          ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨y,rfl,.inr ⟨rfl,
            .inl ⟨y,rfl,projected right a hs⟩⟩⟩⟩)⟩
      change (x = X ∧ _ ∧ _ ∧ _) ∨ (x ≠ X ∧ _ ∧ _) at g
      rcases g with ⟨_,_,rfl,t⟩|⟨ne,rfl,a⟩
      · have h := projectedAbsent right (captureTest (cert _ t)) hs
        exact Recorded.zero syntaxPersistent fun _ =>
          ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨Y,rfl,.inr ⟨rfl,
            .inr ⟨inserted,rfl,h⟩⟩⟩⟩)⟩
      have ux : U x := by
        rcases termCases src with ⟨y,e,b⟩|⟨_,_,e,_⟩
        · obtain rfl := (pInj w e).2
          exact b.resolve_left (incompatible (projected left a hs))
        exact (zero_ne_one (pInj w e).1).elim
      exact Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,
          .inr ⟨survive _ ux ne,rfl,projected right a hs⟩⟩⟩⟩)⟩
    rcases termCases src with ⟨_,e,_⟩|⟨_,_,e,a⟩
    · exact (one_ne_zero (pInj w e).1).elim
    obtain rfl := (pInj w (pInj w e).2).2
    exact Recorded.one syntaxPersistent (transferChild ih t (j := 2) le_rfl tagTwo.symm a)
      fun _ v => ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,n,j,j,h,rfl,rfl,v⟩⟩)⟩
  rcases e with rfl|e
  case inr => exact .inr (.inl e)
  right; right
  rcases g with ⟨rfl,rfl,rfl⟩|⟨n,i,j,a,c,m,h,rfl,rfl,rfl,t,l⟩
  · exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
  have em : m = 1 := add_right_cancel (h.symm.trans tagTwo)
  subst m
  obtain ⟨u,v⟩ := listChildren src
  exact Recorded.two syntaxPersistent (transferChild ih t (j := 1) (by decide) tagOne.symm u)
    (transferChild ih l (j := 2) le_rfl rfl v) fun _ e q =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨n,j,j,c,c,1,h,rfl,rfl,rfl,e,q⟩⟩)⟩

/-- Free names surviving a variable instance lie among the old free
names other than the replaced name, together with the inserted name.
The two tests use unions of initial segments and bounded intervals. -/
theorem instFree {l i t u v l' i' t' u' v' : N}
    (src : CheckN w L (slots l i t u v) 0 A)
    (inst : InstN w L X (varN w Y) A C)
    (survive : ∀ x, slots l i t u v x → x ≠ X → slots l' i' t' u' v' x)
    (inserted : slots l' i' t' u' v' Y) :
    CheckN w L (slots l' i' t' u' v') 0 C := by
  obtain ⟨b,d,n,e,h⟩ := inst
  obtain ⟨p,q,left⟩ := mappedExists false true 0 (b+1)
  obtain ⟨r,s,right⟩ := mappedExists true true 0 (b+1)
  have small (j) : R b d j < b+1 := RMTables.ltNext.mpr (remEntry w b d j).le
  have g := throughImp (sidePos L l i t u v false p q) (sidePos L l' i' t' u' v' true r s)
    b d (n+1) (step := by
      intro j hj ih
      refine transferStep left right survive inserted (h j hj) (small j) ?_ ?_ ?_
      · rintro _ ⟨k,_,rfl⟩
        exact small k
      · rintro _ ⟨k,hk,rfl⟩
        exact h.get (hk.trans hj)
      rintro _ ⟨k,hk,rfl⟩
      exact ih k hk) n ((w.discrete ..).mp le_rfl)
  rw [← e,sideNode,sideNode,left.nil (RMTables.ltNext.mpr (w.nn _)),
    right.nil (RMTables.ltNext.mpr (w.nn _))] at g
  simp only [Bool.false_eq_true,ite_false,ite_true] at g
  exact ((g ⟨0,src⟩).resolve_left (Ne.symm (tag_ne 2))).resolve_left (Ne.symm (tag_ne 3))

/-- A single checking record only consults names bounded by its dividend. -/
theorem checkedBound (src : CheckN w L U 0 A) :
    ∃ n, CheckN w L (fun x => U x ∧ x < n) 0 A := by
  obtain ⟨b,d,l,e,h⟩ := src
  refine ⟨b+1,b,d,l,e,?_⟩
  intro i hi
  obtain ⟨m,s,a,c,k,g,r⟩ := h i hi
  refine ⟨m,s,a,c,k,g,?_⟩
  rcases r with f|⟨t,r⟩|f
  · exact .inl f
  · refine .inr (.inl ⟨t,?_⟩)
    rcases r with ⟨x,rfl,v⟩|v
    · refine .inl ⟨x,rfl,?_⟩
      rcases v with u|⟨p,f|⟨a,q⟩⟩
      · exact .inl u
      · exact .inr ⟨p,.inl f⟩
      have hx : x ≤ varN w x := (pBound w _ _).2
      have bound : x ≤ nodeN w m s (varN w x) c k :=
        hx.trans ((pBound w _ _).1.trans ((pBound w _ _).1.trans (pBound w _ _).2))
      exact .inr ⟨p,.inr ⟨⟨a,RMTables.ltNext.mpr
        ((bound.trans_eq g.symm).trans (remEntry w b d i).le)⟩,q⟩⟩
    exact .inr v
  exact .inr (.inr f)

/-- Pointwise form of the free-name inclusion, using the same absence
test as the generalization axiom of the coded theory. -/
theorem instFreeName (src : OpenFormula w L A) (inst : InstN w L X (varN w Y) A C)
    (free : ¬ CheckN w L (fun z => z ≠ Z) 0 C) :
    (Z ≠ X ∧ ¬ CheckN w L (fun z => z ≠ Z) 0 A) ∨ Z = Y := by
  by_cases e : Z = Y
  · exact .inr e
  left
  have contra (h : Z = X ∨ CheckN w L (fun z => z ≠ Z) 0 A) : False := by
    have f : CheckN w L (fun z => z ≠ Z ∨ z = X) 0 A := by
      rcases h with rfl|h
      · exact CheckN.mono src fun x _ => or_iff_not_imp_left.mpr fun g => not_not.mp g
      exact CheckN.mono h fun _ g => .inl g
    obtain ⟨n,g⟩ := checkedBound f
    have s : CheckN w L (slots Z (Z+1) n X (X+1)) 0 A := by
      apply CheckN.mono g
      rintro x ⟨ne|rfl,lt⟩
      · rcases ne.lt_or_gt with a|a
        · exact .inl a
        exact .inr (.inl ⟨(w.discrete ..).mpr a,lt⟩)
      exact .inr (.inr ⟨le_rfl,RMTables.ltNext.mpr le_rfl⟩)
    have t : CheckN w L (slots Z (Z+1) n Y (Y+1)) 0 C := by
      refine instFree s inst ?_ (.inr (.inr ⟨le_rfl,RMTables.ltNext.mpr le_rfl⟩))
      rintro x (lt|mid|⟨lo,hi⟩) ne
      · exact .inl lt
      · exact .inr (.inl mid)
      exact (ne (le_antisymm (RMTables.ltNext.mp hi) lo)).elim
    apply free
    apply CheckN.mono t
    rintro x (lt|⟨lo,_⟩|⟨lo,hi⟩)
    · exact lt.ne
    · exact ((w.discrete ..).mp lo).ne'
    exact fun a => e (a.symm.trans (le_antisymm (RMTables.ltNext.mp hi) lo))
  exact ⟨fun g => contra (.inl g),fun g => contra (.inr g)⟩

theorem preserves (w : World) (L : Nat) : PreservesSlots w L := by
  intro l i t u v a c y src h ins
  refine instFree src h ?_ ins
  rintro x (e|⟨lo,hi⟩|e) ne
  · exact .inl e
  · exact .inr (.inl ⟨(w.discrete ..).mpr (lo.lt_of_ne ne.symm),hi⟩)
  exact .inr (.inr e)

theorem arity (a : Valid w L K J B D A) (s : SubstN w L K J B D A C) :
    FormN w L J C := targetArity (preserves w L) a s

/- Bounded approximations uniform in the Henkin world. Each successful
stage remains successful, and the stage test avoids the graph set. -/
namespace Search
open Parsing Parsing.Uniform
abbrev Stage (c : Ctx) := ∀ w, c.I w → w.Num → Prop
def Test (c : Ctx) (F : Stage c) :=
  ∃ m, ∀ k : Nat, m ≤ k → ∃ a, Delta0 a ∧ c.U ∉ a.fs ∧
    (∀ (w : World) (r : Env w), Monotone (fun x => S w (update r k x) a)) ∧
    ∀ w i r, (∀ j < c.n, r j = c.env w i j) → ∀ x, S w (update r k x) a ↔ F w i x

def Finds (c : Ctx) (p : Pr c) :=
  ∃ F : Stage c, Test c F ∧ ∀ w i, p w i ↔ ∃ x, F w i x

variable {c : Ctx} {p q : Pr c} {f g h z : Fn c}
  {H : ∀ w, c.I w → w.Num → Prop}

theorem basic (b : Bd c p) : Finds c p := by
  obtain ⟨a,d,h,s⟩ := b
  refine ⟨fun w i _ => p w i,⟨fresh a.fv,fun k hk =>
    ⟨a,d,h,?_,?_⟩⟩,fun w i => ⟨fun g => ⟨0,g⟩,fun ⟨_,g⟩ => g⟩⟩
  · have e : k ∉ a.fv := fun t => (freshGt _ _ t).not_ge hk
    intro W r
    simp only [sIdle _ _ e]
    exact monotone_const
  have e : k ∉ a.fv := fun t => (freshGt _ _ t).not_ge hk
  exact fun W i r hr x => (sIdle W r e x).trans (s W i r hr)

theorem Finds.congr (a : Finds c p) (e : ∀ w i, p w i ↔ q w i) : Finds c q := by
  rw [← show p = q from funext fun w => funext fun i => propext (e w i)]
  exact a

theorem Test.mono {F : Stage c} (t : Test c F) (W : World) (i : c.I W) :
    Monotone (F W i) := by
  obtain ⟨n,h⟩ := t
  obtain ⟨a,_,_,m,e⟩ := h n le_rfl
  intro x y xy
  simp only [← e W i (c.env W i) (fun _ _ => rfl)]
  exact m W _ xy

theorem both (a : Finds c p) (b : Finds c q) : Finds c (fun w i => p w i ∧ q w i) := by
  obtain ⟨F,t,l⟩ := a
  obtain ⟨G,s,h⟩ := b
  refine ⟨fun w i x => F w i x ∧ G w i x,?_,?_⟩
  · obtain ⟨m,t⟩ := t
    obtain ⟨n,s⟩ := s
    refine ⟨max m n,fun k hk => ?_⟩
    obtain ⟨a,d,u,r,e⟩ := t k ((le_max_left ..).trans hk)
    obtain ⟨b,f,v,y,g⟩ := s k ((le_max_right ..).trans hk)
    refine ⟨a.conj b,dc d f,by simp [Formula.conj,Formula.fs,u,v],?_,?_⟩
    · intro W ρ x z xz
      simp only [sAnd]
      exact And.imp (r W _ xz) (y W _ xz)
    exact fun W i ρ he x => (sAnd ..).trans (and_congr (e W i ρ he x) (g W i ρ he x))
  intro W i
  simp only [l,h]
  constructor
  · rintro ⟨⟨x,g⟩,y,f⟩
    exact ⟨max x y,t.mono W i (le_max_left ..) g,s.mono W i (le_max_right ..) f⟩
  exact fun ⟨x,g,f⟩ => ⟨⟨x,g⟩,x,f⟩

theorem either (a : Finds c p) (b : Finds c q) : Finds c (fun w i => p w i ∨ q w i) := by
  obtain ⟨F,⟨m,t⟩,l⟩ := a
  obtain ⟨G,⟨n,s⟩,h⟩ := b
  refine ⟨fun w i x => F w i x ∨ G w i x,⟨max m n,fun k hk => ?_⟩,by simp [l,h,exists_or]⟩
  obtain ⟨a,d,u,r,e⟩ := t k ((le_max_left ..).trans hk)
  obtain ⟨b,f,v,y,g⟩ := s k ((le_max_right ..).trans hk)
  refine ⟨a.disj b,.imp (.neg d) f,by simp [Formula.disj,Formula.fs,u,v],?_,?_⟩
  · intro W ρ x z xz
    simp only [sOr]
    exact Or.imp (r W _ xz) (y W _ xz)
  exact fun W i ρ he x => (sOr ..).trans (or_congr (e W i ρ he x) (g W i ρ he x))

theorem ex (a : Finds c.push (fun w i => H w i.1 i.2)) :
    Finds c (fun w i => ∃ x, H w i x) := by
  obtain ⟨F,t,l⟩ := a
  refine ⟨fun w i x => ∃ y ≤ x, F w (i,y) x,?_,?_⟩
  · obtain ⟨m,t⟩ := t
    refine ⟨max m (c.n+1),fun k hk => ?_⟩
    have ne : c.n ≠ k := Nat.ne_of_lt ((le_max_right ..).trans hk)
    obtain ⟨a,d,u,r,e⟩ := t k ((le_max_left ..).trans hk)
    refine ⟨boundedEx false c.n (v k) a,.ex _ _ _
      (by simp [v,FirstOrder.Language.Term.varFinset,ne]) d,
      by simp [boundedEx,Formula.ex,Formula.conj,Formula.fs,fsCmp]; exact u,?_,?_⟩
    · intro W ρ x y xy
      change S W _ (.ex _ (.conj (le (v c.n) (v k)) _)) → S W _ (.ex _ (.conj (le (v c.n) (v k)) _))
      simp only [sEx,sAnd,sLe,ev,update_self,update_of_ne ne,update_comm ne.symm]
      exact fun ⟨z,hz,g⟩ => ⟨z,hz.trans xy,r W _ xy g⟩
    intro W i ρ hr x
    change S W _ (.ex _ (.conj (le (v c.n) (v k)) _)) ↔ _
    simp only [sEx,sAnd,sLe,ev,update_self,update_of_ne ne,update_comm ne.symm]
    exact exists_congr fun y => and_congr_right fun _ => e W (i,y) _ (pushEq hr y) x
  intro W i
  constructor
  · rintro ⟨y,g⟩
    obtain ⟨x,hx⟩ := (l W (i,y)).mp g
    exact ⟨max x y,y,le_max_right ..,t.mono W _ (le_max_left ..) hx⟩
  exact fun ⟨x,y,_,g⟩ => ⟨y,(l W (i,y)).mpr ⟨x,g⟩⟩

theorem loop (b : Arg c f) (a : Finds c.push (fun w i => H w i.1 i.2)) :
    Finds c (fun w i => ∀ j < f w i, H w i j) := by
  obtain ⟨j,hj,b⟩ := b
  obtain ⟨F,⟨m,t⟩,l⟩ := a
  refine ⟨fun w i x => ∀ y < f w i, F w (i,y) x,?_,?_⟩
  · refine ⟨max m (c.n+1),fun k hk => ?_⟩
    have ne : c.n ≠ k := Nat.ne_of_lt ((le_max_right ..).trans hk)
    have jk := (hj.trans_le (Nat.le_of_lt (Nat.lt_of_succ_le ((le_max_right ..).trans hk)))).ne
    obtain ⟨a,d,u,r,e⟩ := t k ((le_max_left ..).trans hk)
    refine ⟨boundedAll true c.n (v j) a,dl hj.ne' d,by simp [boundedAll,Formula.fs,fsCmp]; exact u,?_,?_⟩
    · intro W ρ x y xy
      simp only [sLoop _ _ _ _ _ hj.ne',update_of_ne jk,update_comm ne.symm]
      exact fun g z hz => r W _ xy (g z hz)
    intro W i ρ hr x
    simp only [sLoop _ _ _ _ _ hj.ne',update_of_ne jk,update_comm ne.symm,hr j hj,b]
    exact forall_congr' fun y => imp_congr_right fun _ => e W (i,y) _ (pushEq hr y) x
  intro W i
  constructor
  · intro g
    let k := max m (c.n+1)
    have ne : c.n < k := le_max_right m (c.n+1)
    obtain ⟨a,d,u,r,e⟩ := t k (le_max_left ..)
    have E (y x : W.Num) := e W (i,y) _ (pushEq (r := c.env W i) (i := i) (fun _ _ => rfl) y) x
    obtain ⟨x,f'⟩ := collect W (c.env W i) hj.ne' ne.ne' (hj.trans ne).ne' d (r W)
      (fun y hy => by rw [b] at hy; simpa only [E] using (l W (i,y)).mp (g y hy))
    exact ⟨x,fun y hy => (E y x).mp (f' y (by rwa [b]))⟩
  exact fun ⟨x,g⟩ y hy => (l W (i,y)).mpr ⟨x,g y hy⟩

theorem trace {T : ∀ w, c.I w → Rule w} (goal : Expr c f)
    (step : Finds c.push.push.push.push.push.push (fun w i =>
      T w i.1.1.1.1.1.1 (Before w i.1.1.1.1.1.2 i.1.1.1.1.2 i.1.2) i.2)) :
    Finds c (fun w i => Recorded w (T w i) (f w i)) := by
  have rep (W : World) (i : c.I W) : Recorded W (T W i) (f W i) ↔
      ∃ b d l n, f W i = entry W b d l ∧ n = l+1 ∧ ∀ j < n, ∃ z,
        z = entry W b d j ∧ T W i (Before W b d j) z := by simp [Recorded,Record]
  simp_rw [rep]
  iterate 4 apply ex
  apply both (basic (.read Arg.last.up.up.up.val Arg.last.up.up.val Arg.last.up.val goal.up.up.up.up))
  apply both (basic (.eq Arg.last.val Arg.last.up.val.succ))
  apply loop Arg.last
  apply ex
  exact both (basic (.read Arg.last.up.up.up.up.up.val Arg.last.up.up.up.up.val Arg.last.up.val Arg.last.val)) step

theorem prior (a : Expr c f) (b : Expr c g) (d : Expr c h) (x : Expr c z) :
    Finds c (fun w i => Before w (f w i) (g w i) (h w i) (z w i)) := by
  unfold Before
  apply ex
  exact basic (.and (.lt Arg.last.val d.up) (.read a.up b.up Arg.last.val x.up))

theorem stack {e : Bool} (x : Expr c f) (s : Expr c g) :
    Finds c (fun w i => Recorded w (StackStep w e (f w i)) (g w i)) := by
  apply trace s
  unfold StackStep
  apply either (basic (.eq Arg.last.val .zero))
  iterate 3 apply ex
  apply both (basic (.eq Arg.last.up.up.up.val (.pair (.pair Arg.last.up.up.val Arg.last.up.val) Arg.last.val)))
  refine both ?_ (prior Arg.last.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.val
    Arg.last.up.up.up.up.val Arg.last.val)
  cases e
  · exact basic (.neg (.eq x.up.up.up.up.up.up.up.up.up Arg.last.up.up.val))
  exact basic (.neg (.eq x.up.up.up.up.up.up.up.up.up Arg.last.up.val))

theorem mat {e : Bool} (x : Expr c f) (y : Expr c g) (s : Expr c h) :
    Finds c (fun w i => Recorded w (MatchStep w e (f w i) (g w i)) (h w i)) := by
  apply trace s
  unfold MatchStep
  apply either
  · cases e
    · exact basic (.neg (.eq .zero .zero))
    exact basic (.eq Arg.last.val .zero)
  iterate 3 apply ex
  apply both (basic (.eq Arg.last.up.up.up.val (.pair (.pair Arg.last.up.up.val Arg.last.up.val) Arg.last.val)))
  apply either
  · cases e
    · exact basic (.and (.eq x.up.up.up.up.up.up.up.up.up Arg.last.up.up.val)
        (.eq y.up.up.up.up.up.up.up.up.up Arg.last.up.val))
    exact basic (.neg (.eq .zero .zero))
  exact both (basic (.neg (.eq x.up.up.up.up.up.up.up.up.up Arg.last.up.up.val)))
    (both (basic (.neg (.eq y.up.up.up.up.up.up.up.up.up Arg.last.up.val)))
      (prior Arg.last.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.val
        Arg.last.up.up.up.up.val Arg.last.val))

theorem instanceTest {L} (hl : c.U ≠ L) (X : Expr c f) (Y : Expr c g)
    (a : Expr c h) (b : Expr c z) :
    Finds c (fun w i => InstN w L (f w i) (varN w (g w i)) (h w i) (z w i)) := by
  unfold InstN
  apply trace (Expr.pair (.pair .zero .zero) (.pair (.pair a b) .zero))
  unfold SyntaxN
  iterate 5 apply ex
  apply both (basic (.eq Arg.last.up.up.up.up.up.val
    (.pair (.pair Arg.last.up.up.up.up.val Arg.last.up.up.up.val)
      (.pair (.pair Arg.last.up.up.val Arg.last.up.val) Arg.last.val))))
  exact (either (both (basic (.eq Arg.last.up.up.up.up.val Expr.zero))
  (either (ex (ex (ex (ex (both (basic (.mem (Expr.pair Expr.one (Expr.pair Arg.last.up.up.up.val Arg.last.up.up.val)) hl))
  (both (basic (.eq Arg.last.up.up.up.up.up.up.val (Expr.pair (Expr.tag 2) (Expr.pair Arg.last.up.up.up.val Arg.last.up.val))))
  (both (basic (.eq Arg.last.up.up.up.up.up.val (Expr.pair (Expr.tag 2) (Expr.pair Arg.last.up.up.up.val Arg.last.val))))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair (Expr.tag 2) Arg.last.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.val Arg.last.val) Arg.last.up.up.val))))))))))
  (either (ex (ex (ex (ex (both (basic (.eq Arg.last.up.up.up.up.up.up.val (Expr.pair (Expr.tag 3) (Expr.pair Arg.last.up.up.up.val Arg.last.up.up.val))))
  (both (basic (.eq Arg.last.up.up.up.up.up.val (Expr.pair (Expr.tag 3) (Expr.pair Arg.last.up.val Arg.last.val))))
  (both (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Expr.one Arg.last.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.up.up.val Arg.last.up.val) Expr.zero)))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Expr.one Arg.last.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.up.val Arg.last.val) Expr.zero))))))))))
  (either (ex (ex (both (basic (.eq Arg.last.up.up.up.up.val (Expr.pair (Expr.tag 4) Arg.last.up.val)))
  (both (basic (.eq Arg.last.up.up.up.val (Expr.pair (Expr.tag 4) Arg.last.val)))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Expr.zero Arg.last.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.val Arg.last.val) Expr.zero)))))))
  (either (ex (ex (ex (ex (both (basic (.eq Arg.last.up.up.up.up.up.up.val (Expr.pair (Expr.succ (Expr.succ (Expr.succ (Expr.succ Expr.one)))) (Expr.pair Arg.last.up.up.up.val Arg.last.up.up.val))))
  (both (basic (.eq Arg.last.up.up.up.up.up.val (Expr.pair (Expr.succ (Expr.succ (Expr.succ (Expr.succ Expr.one)))) (Expr.pair Arg.last.up.val Arg.last.val))))
  (both (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Expr.zero Arg.last.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.up.up.val Arg.last.up.val) Expr.zero)))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Expr.zero Arg.last.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.up.val Arg.last.val) Expr.zero))))))))))
  (ex (ex (ex (ex (both (basic (.eq Arg.last.up.up.up.up.up.up.val (Expr.pair (Expr.tag 6) (Expr.pair Arg.last.up.up.up.val Arg.last.up.val))))
  (both (basic (.eq Arg.last.up.up.up.up.up.val (Expr.pair (Expr.tag 6) (Expr.pair Arg.last.up.up.val Arg.last.val))))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Expr.zero (Expr.pair (Expr.pair Arg.last.up.up.up.val Arg.last.up.up.val) Arg.last.up.up.up.up.up.up.up.val)) (Expr.pair (Expr.pair Arg.last.up.val Arg.last.val) Expr.zero))))))))))))))
  (either (both (either (basic (.eq Arg.last.up.up.up.up.val Expr.one))
  (basic (.eq Arg.last.up.up.up.up.val (Expr.tag 3))))
  (either (ex (both (basic (.eq Arg.last.up.up.up.val (Expr.pair Expr.zero Arg.last.val)))
  (either (both (basic (.eq Arg.last.up.up.up.up.up.val (Expr.tag 3)))
  (both (basic (.eq Arg.last.up.up.up.val Arg.last.up.up.val))
  (stack Arg.last.val Arg.last.up.up.up.up.val)))
  (both (basic (.eq Arg.last.up.up.up.up.up.val Expr.one))
  (either (ex (both (basic (.eq Arg.last.up.up.up.val (Expr.pair Expr.zero Arg.last.val)))
  (mat Arg.last.up.val Arg.last.val Arg.last.up.up.up.up.up.val)))
  (both (basic (.eq Expr.zero Expr.zero))
  (either (both (basic (.eq Arg.last.val X.up.up.up.up.up.up.up.up.up.up.up.up))
  (both (stack Arg.last.val Arg.last.up.up.up.up.val)
  (both (basic (.eq Arg.last.up.up.val (Expr.pair Expr.zero Y.up.up.up.up.up.up.up.up.up.up.up.up)))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair (Expr.tag 3) Arg.last.up.up.up.up.val) (Expr.pair (Expr.pair (Expr.pair Expr.zero Y.up.up.up.up.up.up.up.up.up.up.up.up) (Expr.pair Expr.zero Y.up.up.up.up.up.up.up.up.up.up.up.up)) Expr.zero))))))
  (both (basic (.neg (.eq Arg.last.val X.up.up.up.up.up.up.up.up.up.up.up.up)))
  (both (basic (.eq Arg.last.up.up.up.val Arg.last.up.up.val))
  (mat Arg.last.val Arg.last.val Arg.last.up.up.up.up.val))))))))))
  (ex (ex (ex (ex (both (basic (.mem (Expr.pair Expr.zero (Expr.pair Arg.last.up.up.up.val Arg.last.up.up.val)) hl))
  (both (basic (.eq Arg.last.up.up.up.up.up.up.val (Expr.pair Expr.one (Expr.pair Arg.last.up.up.up.val Arg.last.up.val))))
  (both (basic (.eq Arg.last.up.up.up.up.up.val (Expr.pair Expr.one (Expr.pair Arg.last.up.up.up.val Arg.last.val))))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair (Expr.succ Arg.last.up.up.up.up.up.up.up.up.val) Arg.last.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.val Arg.last.val) Arg.last.up.up.val))))))))))))
  (both (either (basic (.eq Arg.last.up.up.up.up.val (Expr.tag 2)))
  (basic (.eq Arg.last.up.up.up.up.val (Expr.tag 4))))
  (either (both (basic (.eq Arg.last.val Expr.zero))
  (both (basic (.eq Arg.last.up.up.val Expr.zero))
  (basic (.eq Arg.last.up.val Expr.zero))))
  (ex (ex (ex (ex (ex (ex (both (basic (.eq Arg.last.up.up.up.up.up.up.up.up.up.up.val (Expr.succ Arg.last.val)))
  (both (basic (.eq Arg.last.up.up.up.up.up.up.val (Expr.succ Arg.last.up.up.up.up.up.val)))
  (both (basic (.eq Arg.last.up.up.up.up.up.up.up.up.val (Expr.pair Arg.last.up.up.up.up.val Arg.last.up.up.val)))
  (both (basic (.eq Arg.last.up.up.up.up.up.up.up.val (Expr.pair Arg.last.up.up.up.val Arg.last.up.val)))
  (both (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Arg.last.val Arg.last.up.up.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.up.up.up.val Arg.last.up.up.up.val) Expr.zero)))
  (prior Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.up.up.up.val (Expr.pair (Expr.pair Arg.last.up.up.up.up.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.up.up.up.up.val) (Expr.pair (Expr.pair Arg.last.up.up.val Arg.last.up.val) Arg.last.up.up.up.up.up.val))))))))))))))))))

variable {j m : Fn c}
theorem passTest {L} (hl : c.U ≠ L) (e : Bool) (o : Expr c f) (b : Expr c g)
    (d : Expr c h) (a : Expr c z) (n : Arg c j) (v : Expr c m) :
    Finds c (fun w i => Prefix w L e (f w i) (g w i) (h w i) (z w i) (j w i) (m w i)) := by
  have rep (W : World) (o b d r s i : W.Num) :
      Change W L e o i (entry W b d i) (entry W r s i) (entry W r s (i+1)) ↔
      ∃ x u y, x = entry W b d i ∧ u = entry W r s i ∧ y = entry W r s (i+1) ∧
        Change W L e o i x u y := by simp
  unfold Prefix
  simp_rw [rep]
  apply ex
  apply ex
  apply both (basic (.read Arg.last.up.val Arg.last.val .zero a.up.up))
  apply both (basic (.read Arg.last.up.val Arg.last.val n.up.up.val v.up.up))
  apply loop n.up.up
  iterate 3 apply ex
  apply both (basic (.read b.up.up.up.up.up.up d.up.up.up.up.up.up Arg.last.up.up.up.val Arg.last.up.up.val))
  apply both (basic (.read Arg.last.up.up.up.up.up.val Arg.last.up.up.up.up.val
    Arg.last.up.up.up.val Arg.last.up.val))
  apply both (basic (.read Arg.last.up.up.up.up.up.val Arg.last.up.up.up.up.val
    Arg.last.up.up.up.val.succ Arg.last.val))
  cases e
  · exact instanceTest hl Arg.last.up.up.up.val (o.up.up.up.up.up.up.add Arg.last.up.up.up.val)
      Arg.last.up.val Arg.last.val
  exact instanceTest hl (o.up.up.up.up.up.up.add Arg.last.up.up.up.val) Arg.last.up.up.val
    Arg.last.up.val Arg.last.val

theorem invalid {L} (hl : c.U ≠ L) (k : Arg c f) (a : Arg c g) :
    Finds c (fun w i => ¬FormN w L (f w i) (g w i)) := by
  have rep (W : World) (K A : W.Num) : ¬FormN W L K A ↔
      ∃ B D l b d, grows A B D ∧ stackRules W A B (lookup l b d) ∧
        rules W L K A B D (lookup l b d) ∧ ¬lookup l b d 0 0 A 0 := by
    constructor
    · intro h
      obtain ⟨B,D,e⟩ := growth A
      obtain ⟨l,b,d,p,q,g⟩ := correctTable L K e
      exact ⟨B,D,l,b,d,e,p,q,h ∘ g.mp⟩
    rintro ⟨B,D,l,b,d,e,p,q,h⟩ t
    obtain ⟨l',b',d',p',q',g⟩ := correctTable L K e
    exact h ((Parsing.compare e p q p' q').mpr (g.mpr t))
  simp_rw [rep]
  iterate 5 apply ex
  apply basic
  exact Bd.and (.growth a.up.up.up.up.up Arg.last.up.up.up.up Arg.last.up.up.up)
    (.and (.stack Arg.last.up.up Arg.last.up .last a.up.up.up.up.up Arg.last.up.up.up.up)
    (.and (.rules Arg.last.up.up Arg.last.up .last a.up.up.up.up.up Arg.last.up.up.up.up
      Arg.last.up.up.up k.up.up.up.up.up hl)
    (.neg (.hit 0 Arg.last.up.up Arg.last.up .last .zero a.up.up.up.up.up.val .zero))))

abbrev Data (w : World) := w.Num × w.Num × w.Num × w.Num × w.Num × w.Num
def assign (w : World) (i : Data w) : Env w := fun x => match x with
  | 0 => i.1 | 1 => i.2.1 | 2 => i.2.2.1 | 3 => i.2.2.2.1 | 4 => i.2.2.2.2.1 | _ => i.2.2.2.2.2
def inputs (L : Nat) : Ctx := ⟨L+1,6,Data,assign⟩
def candidate (W : World) (L : Nat) (i : Data W) :=
  ¬ FormN W L i.1 i.2.2.2.2.1 ∨ SubstN W L i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2

theorem candidates (L : Nat) : Finds (inputs L) (fun w i => candidate w L i) := by
  have s (j) (h : j < 6) : Arg (inputs L) (fun w i => assign w i j) := ⟨j,h,fun _ _ => rfl⟩
  have e : (inputs L).U ≠ L := Nat.succ_ne_self _
  unfold candidate
  apply either (invalid e (s 0 (by decide)) (s 4 (by decide)))
  unfold SubstN
  apply ex
  have o := (s 0 (by decide)).val.add (s 1 (by decide)).val
  exact both (passTest (c := (inputs L).push) e false o.up (s 2 (by decide)).up.val (s 3 (by decide)).up.val
    (s 4 (by decide)).up.val (s 0 (by decide)).up Arg.last.val)
    (passTest (c := (inputs L).push) e true o.up (s 2 (by decide)).up.val (s 3 (by decide)).up.val
      Arg.last.val (s 0 (by decide)).up (s 5 (by decide)).up.val)

/-- Copy a number variable without extending the matrix complexity. -/
def copySlot (i j : Nat) (a : Formula) :=
  boundedEx false i (v j) (.conj (.equal (v i) (v j)) a)

theorem copyD {i j L : Nat} {a : Formula} (h : i ≠ j) (g : Delta0 a ∧ L ∉ a.fs) :
    Delta0 (copySlot i j a) ∧ L ∉ (copySlot i j a).fs := by
  refine ⟨.ex _ _ _ (by simp [v,FirstOrder.Language.Term.varFinset,h]) (dc (.equal ..) g.1),?_⟩
  simp [copySlot,boundedEx,Formula.ex,Formula.conj,Formula.fs,fsCmp]
  exact g.2

theorem copyS {i j : Nat} (h : i ≠ j) (ρ : Env w) (a : Formula) :
    S w ρ (copySlot i j a) ↔ S w (update ρ i (ρ j)) a := by
  change S w ρ (.ex i (.conj (le (v i) (v j)) (.conj (.equal (v i) (v j)) a))) ↔ _
  simp [sEx,sAnd,sLe,sEq,h.symm]

abbrev Trials := ∀ W : World, Data W → W.Num → Prop
variable {T : Trials} {u : Fn c}
set_option maxHeartbeats 1800000 in
theorem testBd (t : Test (inputs L) T) (hl : c.U = L+1)
    (k : Arg c f) (l : Arg c g) (b : Arg c h) (d : Arg c z)
    (a : Arg c j) (y : Arg c m) (s : Arg c u) :
    Bd c (fun W i => T W (f W i,g W i,h W i,z W i,j W i,m W i) (u W i)) := by
  obtain ⟨n,v'⟩ := t
  let p := n+c.n+7
  have pc : c.n < p := by unfold p; omega
  have hp : 6 < p := by unfold p; omega
  obtain ⟨q,dq,fq,_,e⟩ := v' p (by unfold p; omega)
  have df : Delta0 q ∧ c.U ∉ q.fs := ⟨dq,hl.symm ▸ (show L+1 ∉ q.fs from fq)⟩
  obtain ⟨v0,h0,e0⟩ := k
  obtain ⟨v1,h1,e1⟩ := l
  obtain ⟨v2,h2,e2⟩ := b
  obtain ⟨v3,h3,e3⟩ := d
  obtain ⟨v4,h4,e4⟩ := a
  obtain ⟨v5,h5,e5⟩ := y
  obtain ⟨v6,h6,e6⟩ := s
  let mat := (copySlot (p+1) v0 (copySlot (p+2) v1 (copySlot (p+3) v2 (copySlot (p+4) v3 (copySlot (p+5) v4 (copySlot (p+6) v5 (copySlot (p+7) v6 (copySlot 0 (p+1) (copySlot 1 (p+2) (copySlot 2 (p+3) (copySlot 3 (p+4) (copySlot 4 (p+5) (copySlot 5 (p+6) (copySlot p (p+7) q))))))))))))))
  have good : Delta0 mat ∧ c.U ∉ mat.fs := by
    unfold mat
    iterate 14 apply copyD (by omega)
    exact df
  refine ⟨mat,good.1,good.2,?_⟩
  intro W i ρ he
  unfold mat
  iterate 14
    rw [copyS (by omega)]
    simp (disch := omega) only [update_of_ne,he v0 h0,he v1 h1,he v2 h2,he v3 h3,
      he v4 h4,he v5 h5,he v6 h6,e0,e1,e2,e3,e4,e5,e6,update_self]
  apply e
  intro x hx
  change x < 6 at hx
  have cases' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [inputs,assign,update_of_ne]

def trial (T : Trials) (k l b d a q : N) :=
  ∃ y ≤ q, ∃ s ≤ q, q = P y s ∧ T w (k,l,b,d,a,y) s

def best (T : Trials) (k l b d a q : N) :=
  trial T k l b d a q ∧ ∀ p < q, ¬trial T k l b d a p

theorem trialBd (t : Test (inputs L) T) (hl : c.U = L+1)
    (k : Arg c f) (l : Arg c g) (b : Arg c h) (d : Arg c z)
    (a : Arg c j) (r : Arg c m) :
    Bd c (fun W i => trial T (f W i) (g W i) (h W i) (z W i) (j W i) (m W i)) := by
  unfold trial
  apply Bd.ex r
  apply Bd.ex r.up
  exact Bd.and (.eq r.up.up.val (.pair Arg.last.up.val Arg.last.val))
    (testBd t hl k.up.up l.up.up b.up.up d.up.up a.up.up Arg.last.up .last)

theorem bestBd (t : Test (inputs L) T) (hl : c.U = L+1)
    (k : Arg c f) (l : Arg c g) (b : Arg c h) (d : Arg c z)
    (a : Arg c j) (r : Arg c m) :
    Bd c (fun W i => best T (f W i) (g W i) (h W i) (z W i) (j W i) (m W i)) := by
  unfold best
  apply Bd.and (trialBd t hl k l b d a r)
  apply Bd.strict r
  exact Bd.neg (trialBd t hl k.up l.up b.up d.up a.up .last)

theorem minimum (t : Test (inputs L) T) {q : N} (hq : trial T K J B D A q) :
    ∃ i, best T K J B D A i := by
  let Q := fun n => (∀ i < n, ¬ trial T K J B D A i) ∨ ∃ i < n, best T K J B D A i
  have pos : Unary w Q := by
    let r : Env w := fun j => match j with | 0 => K | 1 => J | 2 => B | 3 => D | _ => A
    have u (i) (hi : i < 5) := (slotArg (U := L+1) hi).up.up
    have e : Bd (start (L+1) 5).push (fun W j =>
        (∀ i < j.2, ¬ trial T (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) i) ∨
        ∃ i < j.2, best T (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) i) := by
      apply Bd.or
      · apply Bd.strict Arg.last
        exact Bd.neg (trialBd t rfl (u 0 (by decide)) (u 1 (by decide)) (u 2 (by decide))
          (u 3 (by decide)) (u 4 (by decide)) .last)
      apply Bd.someLt Arg.last
      exact bestBd t rfl (u 0 (by decide)) (u 1 (by decide)) (u 2 (by decide))
        (u 3 (by decide)) (u 4 (by decide)) .last
    exact unary e r
  have g : Q (q+1) := by
    refine Positive.induction pos (.inl (fun i hi => ((w.nn _).not_gt hi).elim)) ?_ _
    intro n ih
    rcases ih with h|⟨i,hi,f⟩
    · by_cases e : trial T K J B D A n
      · exact .inr ⟨n,RMTables.ltNext.mpr le_rfl,e,h⟩
      left
      intro i hi
      rcases RMGraphs.below w hi with f|rfl
      · exact h i f
      exact e
    exact .inr ⟨i,RMTables.ltNext.mpr hi.le,f⟩
  obtain ⟨i,_,h⟩ := g.resolve_left (fun h => h q (RMTables.ltNext.mpr le_rfl) hq)
  exact ⟨i,h⟩

def chosen (T : Trials) (k l b d a y : N) :=
  ∃ s q, q = P y s ∧ T w (k,l,b,d,a,y) s ∧ best T k l b d a q

theorem unique {y : N} (a : chosen T K J B D A C) (b : chosen T K J B D A y) : y = C := by
  obtain ⟨s,_,rfl,_,g⟩ := a
  obtain ⟨t,_,rfl,_,h⟩ := b
  exact (pInj w (le_antisymm (le_of_not_gt fun e => h.2 _ e g.1)
    (le_of_not_gt fun e => g.2 _ e h.1))).1

def Covers (L : Nat) (T : Trials) :=
  ∀ W i, candidate W L i ↔ ∃ s, T W i s

theorem choose (test : Test (inputs L) T) (covers : Covers L T) (k l b d a : N) :
    ∃ y, chosen T k l b d a y := by
  have g : ∃ y, candidate w L (k,l,b,d,a,y) := by
    by_cases h : FormN w L k a
    · obtain ⟨y,e⟩ := total h l b d
      exact ⟨y,.inr e⟩
    exact ⟨0,.inl h⟩
  obtain ⟨y,h⟩ := g
  obtain ⟨s,e⟩ := (covers _ _).mp h
  have z : trial T k l b d a (P y s) := ⟨y,(pBound ..).1,s,(pBound ..).2,rfl,e⟩
  obtain ⟨i,f⟩ := minimum test z
  obtain ⟨x,_,r,_,g,j⟩ := f.1
  exact ⟨x,r,i,g,j,f⟩

def pack (k l b d a y : N) := P (P k (P l (P b (P d a)))) y
def outside (x : N) :=
  ¬∃ k ≤ x, ∃ l ≤ x, ∃ b ≤ x, ∃ d ≤ x, ∃ a ≤ x, ∃ y ≤ x, x = pack k l b d a y

theorem inside (k l b d a y : N) : ¬outside (pack k l b d a y) := by
  obtain ⟨i,j⟩ := pBound w (P k (P l (P b (P d a)))) y
  obtain ⟨e,f⟩ := pBound w k (P l (P b (P d a)))
  obtain ⟨g,h⟩ := pBound w l (P b (P d a))
  obtain ⟨u,v⟩ := pBound w b (P d a)
  exact fun t => t ⟨k,e.trans i,l,g.trans (f.trans i),b,u.trans (h.trans (f.trans i)),
    d,(pBound ..).1.trans (v.trans (h.trans (f.trans i))),
    a,(pBound ..).2.trans (v.trans (h.trans (f.trans i))),y,j,rfl⟩

def graphTest (T : Trials) (yes : Bool) (x : N) :=
  ∃ k l b d a y c s q,
    (if yes then ¬ (0:N) = 0 else outside x) ∨
    (x = pack k l b d a y ∧ (if yes then y = c else ¬ y = c) ∧
     q = P c s ∧ T w (k,l,b,d,a,c) s ∧ best T k l b d a q)

theorem packed (yes : Bool) {y : N} (h : chosen T K J B D A C) :
    graphTest T yes (pack K J B D A y) ↔ (if yes then y = C else ¬y = C) := by
  constructor
  · rintro ⟨k,l,b,d,a,z,c,s,q,e|⟨e,f,g,t,p⟩⟩
    · cases yes
      · exact (inside _ _ _ _ _ _ e).elim
      exact (e rfl).elim
    obtain ⟨e1,rfl⟩ := pInj w e
    obtain ⟨rfl,e2⟩ := pInj w e1
    obtain ⟨rfl,e3⟩ := pInj w e2
    obtain ⟨rfl,e4⟩ := pInj w e3
    obtain ⟨rfl,rfl⟩ := pInj w e4
    rwa [unique h (y := c) ⟨s,q,g,t,p⟩] at f
  obtain ⟨s,q,g,t,p⟩ := h
  exact fun f => ⟨_,_,_,_,_,_,C,s,q,.inr ⟨rfl,f,g,t,p⟩⟩

theorem complements (test : Test (inputs L) T) (covers : Covers L T) (x : N) :
    graphTest T true x ↔ ¬graphTest T false x := by
  by_cases e : outside x
  · have f : graphTest T false x := ⟨0,0,0,0,0,0,0,0,0,.inl e⟩
    refine ⟨?_,fun g => (g f).elim⟩
    rintro ⟨_,_,_,_,_,_,_,_,_,h|⟨rfl,_⟩⟩
    · exact (h rfl).elim
    exact (inside _ _ _ _ _ _ e).elim
  unfold outside at e
  obtain ⟨k,_,l,_,b,_,d,_,a,_,y,_,rfl⟩ := not_not.mp e
  obtain ⟨c,h⟩ := choose test covers k l b d a
  simp [packed _ h]

theorem outsideBd (x : Arg c f) : Bd c (fun W i => outside (f W i)) := by
  unfold outside
  apply Bd.neg
  apply Bd.ex x
  apply Bd.ex x.up
  apply Bd.ex x.up.up
  apply Bd.ex x.up.up.up
  apply Bd.ex x.up.up.up.up
  apply Bd.ex x.up.up.up.up.up
  exact Bd.eq x.up.up.up.up.up.up.val (.pair (.pair Arg.last.up.up.up.up.up.val
    (.pair Arg.last.up.up.up.up.val (.pair Arg.last.up.up.up.val
      (.pair Arg.last.up.up.val Arg.last.up.val)))) Arg.last.val)

set_option maxHeartbeats 1800000 in
theorem representGraph (t : Test (inputs L) T) (yes : Bool) :
    Sig (start (L+1) 1) (fun _W r => graphTest T yes (r 0)) := by
  have x := (slotArg (U := L+1) (by decide : 0 < 1)).up.up.up.up.up.up.up.up.up
  unfold graphTest
  iterate 9 apply Sig.ex
  apply Bd.sig
  apply Bd.or
  · cases yes
    · exact outsideBd x
    exact Bd.neg (.eq .zero .zero)
  apply Bd.and (Bd.eq x.val (.pair (.pair Arg.last.up.up.up.up.up.up.up.up.val
    (.pair Arg.last.up.up.up.up.up.up.up.val (.pair Arg.last.up.up.up.up.up.up.val
      (.pair Arg.last.up.up.up.up.up.val Arg.last.up.up.up.up.val)))) Arg.last.up.up.up.val))
  apply Bd.and
  · cases yes
    · exact Bd.neg (.eq Arg.last.up.up.up.val Arg.last.up.up.val)
    exact Bd.eq Arg.last.up.up.up.val Arg.last.up.up.val
  apply Bd.and (Bd.eq Arg.last.val (.pair Arg.last.up.up.val Arg.last.up.val))
  exact Bd.and (testBd t rfl Arg.last.up.up.up.up.up.up.up.up Arg.last.up.up.up.up.up.up.up
    Arg.last.up.up.up.up.up.up Arg.last.up.up.up.up.up Arg.last.up.up.up.up
    Arg.last.up.up Arg.last.up)
    (bestBd t rfl Arg.last.up.up.up.up.up.up.up.up Arg.last.up.up.up.up.up.up.up
      Arg.last.up.up.up.up.up.up Arg.last.up.up.up.up.up Arg.last.up.up.up.up Arg.last)
end Search

open RMLogic.Derivation Search
open RMModelData (every someNum both entails eq has)

def resultP (L : Nat) (k l b d a : Tm) :=
  entails (validInput L k l b d a) (someNum fun c =>
    let key := pair k (pair l (pair b (pair d a)))
    both (has (L+1) (pair key c)) (both (substP L k l b d a c)
      (both (every fun z => entails (has (L+1) (pair key z)) (eq z c))
        (every fun z => entails (substP L k l b d a z) (RMModelData.form L l z)))))

def ResultN (W : World) (L : Nat) (k l b d a : W.Num) :=
  Valid W L k l b d a → ∃ c,
    memberN W (L+1) (pack k l b d a c) ∧ SubstN W L k l b d a c ∧
    (∀ z, memberN W (L+1) (pack k l b d a z) → z = c) ∧
    (∀ z, SubstN W L k l b d a z → FormN W L l z)

theorem resultV (hk : Value w r n k K) (hl : Value w r n l J)
    (hb : Value w r n b B) (hd : Value w r n d D) (ha : Value w r n a A) :
    View w r n (resultP L k l b d a) (ResultN w L K J B D A) := by
  have key := hk.pair (hl.pair (hb.pair (hd.pair ha)))
  unfold resultP ResultN
  apply impV (validV hk hl hb hd ha)
  apply exV
  intro y
  apply andV (memV ((key.up y).pair .var))
  apply andV (substV (hk.up y) (hl.up y) (hb.up y) (hd.up y) (ha.up y) .var)
  apply andV (allV fun z => impV (memV (((key.up y).up z).pair .var)) (eqV .var (Value.var.up z)))
  exact allV fun z => impV (substV ((hk.up y).up z) ((hl.up y).up z)
    ((hb.up y).up z) ((hd.up y).up z) ((ha.up y).up z) .var) (formV ((hl.up y).up z) .var)

theorem selection {T : Trials} (test : Test (inputs L) T) (covers : Covers L T)
    (set : ∀ x : N, memberN w (L+1) x ↔ graphTest T true x)
    (k l b d a : N) : ResultN w L k l b d a := by
  intro h
  obtain ⟨y,g⟩ := choose test covers k l b d a
  have char (z : N) : memberN w (L+1) (pack k l b d a z) ↔ z = y :=
    (set _).trans (packed true g)
  obtain ⟨s,_,_,t,_⟩ := g
  have cand := (covers w (k,l,b,d,a,y)).mpr ⟨s,t⟩
  exact ⟨y,(char _).mpr rfl,cand.resolve_left (not_not.mpr h.1),
    fun z => (char z).mp,fun _ => arity h⟩

theorem substitution : Expected.substitution := by
  intro L
  obtain ⟨T,t,h⟩ := candidates L
  have covers : Covers L T := h
  obtain ⟨p,hp,fp,sp⟩ := representGraph t true
  obtain ⟨q,hq,fq,sq⟩ := representGraph t false
  have pos (W : World) (ρ : Env W) : S W ρ p ↔ graphTest T true (ρ 0) :=
    sp W ρ ρ fun _ _ => rfl
  have neg (W : World) (ρ : Env W) : S W ρ q ↔ graphTest T false (ρ 0) :=
    sq W ρ ρ fun _ _ => rfl
  have dec : Derives RCA0 (.all 0 (.iff p q.neg)) := by
    apply prove
    intro W ρ
    rw [sAll]
    intro x
    rw [sIff,sNeg,pos,neg]
    exact complements t covers _
  have ax : deltaInstance 0 (L+1) p q ∈ RCA0 :=
    Or.inr ⟨0,L+1,p,q,hp,hq,fp,fq,rfl⟩
  have graph := mp (RMLogic.specializeClosure ⟨.premise _ ax⟩) dec
  apply liftD
  refine mp (Parsing.liftSetExists (L+1) ?_) graph
  apply prove
  intro W ρ
  rw [sImp]
  intro g
  have set (x : W.Num) : memberN W (L+1) x ↔ graphTest T true x := by
    have e := (sIff ..).mp ((sAll ..).mp g x)
    rwa [sMember,varE,pos,update_self] at e
  change S W ρ ((every fun k => every fun l => every fun b => every fun d =>
    every fun a => resultP L k l b d a) 0)
  apply discharge (allV fun k => allV fun l => allV fun b => allV fun d => allV fun a =>
    resultV ((((Value.var.up l).up b).up d).up a) (((Value.var.up b).up d).up a)
      ((Value.var.up d).up a) (Value.var.up a) .var)
  exact selection t covers set

end
end PC2D1.FND05.RMSyntax.Subst
