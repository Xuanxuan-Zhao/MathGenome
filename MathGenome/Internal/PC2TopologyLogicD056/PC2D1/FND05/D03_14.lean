import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_14
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntax

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTruth
namespace PC2D1.FND05.D03_14
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open RMSyntax RMSyntax.Bridge RMSyntax.Bridge.Positive
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {w : World} {L T : Nat}
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w
local notation "V" => varN w
local notation "Neg" => negN w
local notation "Imp" => impN w
local notation "All" => allN w
local notation "Pr" => Provable w L T
local notation "Op" => OpenFormula w L
variable {a b c x y k : World.Num w}

def existsN (x a : N) := Neg (All x (Neg a))
def diagonal (y x : N) := equalN w (V y) (V x)
def pull (x y a : N) := andN w (existsN (w := w) x a) (diagonal (w := w) y x)

theorem bounded (h : Op a) : ∃ n, FormN w L n a := by
  obtain ⟨n,f⟩ := Subst.checkedBound h
  exact ⟨n,CheckN.mono f fun _ e => e.2⟩

theorem bindOpen (h : Op a) (x : N) : Op (All x a) := by
  obtain ⟨_,f⟩ := bounded h
  exact Transport.bindAny f x

theorem diagOpen (L : Nat) (y x : N) : OpenFormula w L (diagonal (w := w) y x) :=
  Recorded.two syntaxPersistent (variableTerm L y) (variableTerm L x) fun _ u v' =>
    ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,u,v'⟩)⟩⟩

theorem diagInst (L : Nat) (h : x ≠ y) :
    InstN w L x (V y) (diagonal (w := w) y x) (diagonal (w := w) y y) := by
  let F := SyntaxN w L unrestricted (some (x,V y))
  have m : Recorded w (MatchStep w true y y) 0 :=
    Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  have l : Recorded w F (nodeN w 1 0 (V y) (V y) 0) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨y,rfl,.inr ⟨rfl,
        .inr ⟨rfl,.inr ⟨h.symm,rfl,m⟩⟩⟩⟩⟩)⟩
  have f : Recorded w F (nodeN w (tag w 3) 0 (V y) (V y) 0) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨tag w 3,0,_,_,0,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨y,rfl,.inl
        ⟨rfl,rfl,freeAbsent true m⟩⟩⟩)⟩
  have r : Recorded w F (nodeN w 1 0 (V x) (V y) 0) :=
    Recorded.one syntaxPersistent f fun _ p =>
      ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,
        .inr ⟨rfl,.inl ⟨rfl,Recorded.zero (stackPersistent _ _) (fun _ => .inl rfl),rfl,p⟩⟩⟩⟩⟩)⟩
  exact Recorded.two syntaxPersistent l r fun _ u v' =>
    ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,u,v'⟩)⟩⟩

/-- Substitution in a formula beginning with its own binder is vacuous.
Rebuild the body with the binder appended to each scope stack. -/
theorem vacuous (h : Op a) (x y : N) :
    InstN w L x (V y) (All x a) (All x a) := by
  obtain ⟨B,D,l,last,src⟩ := h
  obtain ⟨u,v,tab⟩ := suffixTable (w := w) (P (P x x) 0) (B+1)
  let F := SyntaxN w L unrestricted (some (x,V y))
  have pos : Unary w (Shifted w L unrestricted (some (x,V y)) (R u v)) := by
    let r : Env w := fun i => match i with | 0 => x | 1 => y | 2 => u | _ => v
    have t (i) (hi : i < 4) := param r hi
    refine ⟨r,4,?_⟩
    unfold Shifted
    iterate 5 apply Def.ex
    apply Def.and (Def.eq Term.last.up.up.up.up.up
      (Term.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
    apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
    apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
    simp_rw [show ∀ m s a c n, Recorded w (SyntaxN w L unrestricted (some (x,V y)))
        (nodeN w m (R u v s) a c n) ↔ ∃ z, z = R u v s ∧
        Recorded w (SyntaxN w L unrestricted (some (x,V y))) (nodeN w m z a c n) from
        fun _ _ _ _ _ => by simp]
    apply Def.ex
    exact Def.and (.read (t 2 (by decide)).up.up.up.up.up.up (t 3 (by decide)).up.up.up.up.up.up Term.last.up.up.up.up .last)
      (.syntaxTrace true true .zero (t 0 (by decide)).up.up.up.up.up.up
        (.pair .zero (t 1 (by decide)).up.up.up.up.up.up)
        (Term.node Term.last.up.up.up.up.up .last Term.last.up.up.up Term.last.up.up Term.last.up))
  have H : Recorded w F (nodeN w 0 (R u v 0) a a 0) := by
    refine moveRoot src last pos (fun _ _ _ e => tab.cons e) ?_
    rintro i c s n hs (⟨j,e,m⟩|⟨_,rfl,m⟩)
    · have f := suffixMatch (f := false) tab m hs (by simp) (by simp)
      exact Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inl ⟨j,e,f⟩⟩⟩⟩)⟩
    by_cases eq : i = x
    · subst i
      have t : Recorded w (MatchStep w false x x) (P (P x x) 0) :=
        Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨x,x,0,rfl,.inl ⟨rfl,rfl⟩⟩
      have f := suffixMatch (f := false) tab m hs (fun _ => t) (by simp)
      exact Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨x,rfl,f⟩⟩⟩⟩)⟩
    have t : Recorded w (MatchStep w true i i) (P (P x x) 0) :=
      Recorded.one (matchPersistent _ _ _) (Recorded.zero (matchPersistent true i i)
        (x := 0) fun _ => .inl rfl) fun _ p => .inr ⟨x,x,0,rfl,.inr ⟨eq,eq,p⟩⟩
    have f := suffixMatch (f := true) tab m hs (fun _ => t) (by simp)
    exact Recorded.zero syntaxPersistent fun _ =>
      ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨eq,rfl,f⟩⟩⟩⟩⟩)⟩
  rw [tab.nil (RMTables.ltNext.mpr (w.nn _))] at H
  exact Recorded.one syntaxPersistent H fun _ p =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,x,a,a,rfl,rfl,p⟩)))⟩⟩

def viable (w : World) (L T : Nat) (a : w.Num) :=
  OpenFormula w L a ∧ ¬ Provable w L T (negN w a)

theorem exOpen (h : Op a) (x : N) : Op (existsN (w := w) x a) :=
  (bindOpen h.neg x).neg

theorem pullViable (h : viable w L T a) (ne : x ≠ y) :
    viable w L T (pull (w := w) x y a) := by
  have E := exOpen h.1 x
  have D := diagOpen L y y
  refine ⟨E.conj (diagOpen L y x),fun bad => h.2 ?_⟩
  have i : InstN w L x (V y) (pull (w := w) x y a)
      (andN w (existsN (w := w) x a) (diagonal (w := w) y y)) := by
    unfold pull
    rw [andCode,andCode]
    exact InstN.neg (Transport.combineInst true (vacuous h.1.neg x y).neg (diagInst L ne).neg)
  have f := E.conj D
  have g := (bad.gen (bindOpen bad.checked x)).specialize (variableTerm L y) i.neg f.neg
  have pos : Pr (Imp a (andN w (existsN (w := w) x a) (diagonal (w := w) y y))) :=
    (Provable.conjIff h.1 E D).mpr
      ⟨Provable.existsIntro (variableTerm L x) (CheckN.idInst h.1 x) h.1 E,
        Provable.under h.1 (Provable.refl D)⟩
  exact Provable.refute h.1 f pos (Provable.under h.1 g)


theorem projectProof (A : Op a) (B : Op b)
    (free : CheckN w L (fun z => z ≠ x) 0 b) (p : Pr (Imp a b)) :
    Pr (Imp (existsN (w := w) x a) b) := by
  have q : Pr (Imp (Neg b) (Neg a)) := by
    refine Provable.mp (Provable.taut (p.checked.imp (B.neg.imp A.neg)) ?_) p (B.neg.imp A.neg)
    intro n u v
    rcases B.bits n u v with t|t
    · rcases A.bits n u v with h|h
      · exact h.negTrue.right.right
      exact (h.failed t).left
    exact t.negFalse.left.right
  have g := q.gen (bindOpen q.checked x)
  have C := bindOpen A.neg x
  have r := B.neg.imp C
  have h : Pr (Imp (Neg b) (All x (Neg a))) :=
    Provable.mp (Recorded.zero hilbertPersistent fun _ =>
      ⟨g.checked.imp r,.inr (.inr (.inr (.inl ⟨x,Neg b,Neg a,free.neg,rfl⟩)))⟩) g r
  refine Provable.mp (Provable.taut (r.imp (C.neg.imp B)) ?_) h (C.neg.imp B)
  intro n u v
  rcases B.bits n u v with t|t
  · rcases C.bits n u v with f|f
    · exact (t.negTrue.failed f).left
    exact f.negFalse.left.right
  exact t.right.right

theorem pullProof (A : Op a) (B : Op b) (C : Op c)
    (ne : x ≠ y) (i : InstN w L x (V y) b c) (p : Pr (Imp a c)) :
    Pr (Imp (pull (w := w) x y a) b) := by
  have free : CheckN w L (fun z => z ≠ x) 0 c := by
    by_contra h
    rcases Subst.instFreeName B i h with f|e
    · exact f.1 rfl
    exact ne e
  have E := exOpen A x
  have D := diagOpen L y x
  have H := E.conj D
  obtain ⟨l,r⟩ := (Provable.conjIff (T := T) H E D).mp (Provable.identity H)
  exact Provable.replaceUnder H D C B i (CheckN.idInst B x) r
    (Provable.trans H E C l (projectProof A C free p))


section PositiveTests
variable {ι : Type} {Γ : Context w ι} {f g h q : ι → World.Num w}

theorem reachTest (a : Term Γ f) (b : Term Γ g) (c : Term Γ h) (d : Term Γ q) :
    Def Γ (fun i => Reach w true (f i) (g i) (h i) (q i)) := by
  change Def Γ (fun i => Recorded w (ClosureStep w true (f i) (g i)) (P (h i) (q i)))
  apply Def.recorded (c.pair d)
  unfold ClosureStep
  simp only [bindEx]
  apply Def.or (Def.eq .last (.pair a.up.up.up.up.up b.up.up.up.up.up))
  apply Def.ex
  apply Def.ex
  exact Def.and (.before Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up
    Term.last.up.up.up (.pair Term.last.up.succ .last))
    (.eq Term.last.up.up (.pair Term.last.up (Term.last.up.all Term.last.neg).neg))

theorem viableTest (t : TheoryN w L T) (a : Term Γ f) :
    Def Γ (fun i => viable w L T (f i)) := by
  have e : Def Γ (fun i => ∃ n, FormN w L n (f i) ∧ BelongsN w T true n (f i)) := by
    apply Def.ex
    apply Def.and (Def.form .last a.up)
    unfold BelongsN
    apply Def.ex
    exact Def.and (reachTest Term.last.up a.up.up .zero .last) (.mem .last)
  apply e.congr
  intro i
  constructor
  · rintro ⟨_,p,r⟩
    exact ⟨p.openFormula,(t.consistency p).mp r⟩
  rintro ⟨p,r⟩
  obtain ⟨n,u⟩ := bounded p
  exact ⟨n,u,(t.consistency u).mpr r⟩

theorem proofTest (t : TheoryN w L T) (a : Term Γ f) :
    Def Γ (fun i => Pr (f i)) := by
  have e : Def Γ (fun i => Transport.Certified (w := w) L T (f i)) := by
    unfold Transport.Certified BelongsN
    apply Def.ex
    apply Def.and (Def.form .last a.up)
    apply Def.ex
    exact Def.and (.reach Term.last.up a.up.up .zero .last) (.mem .last)
  apply e.congr
  intro i
  constructor
  · rintro ⟨n,u,v⟩
    exact (t.generalization n _ u).mp v
  intro p
  exact (Transport.certIff t.generalization (bounded p.checked)).mpr p

theorem pullTerm (x : Term Γ f) (y : Term Γ g) (a : Term Γ h) :
    Term Γ (fun i => pull (w := w) (f i) (g i) (h i)) := by
  unfold pull
  simp only [andCode]
  exact ((x.all a.neg).neg.imp ((Term.tag 3).pair
    ((Term.zero.pair y).pair (Term.zero.pair x))).neg).neg
end PositiveTests


/-- Invert the two passes separately. At reverse time i the corresponding
forward step has index j with i+1+j=k. -/
def src (second : Bool) (o j : N) := if second then o+j else j
def dst (second : Bool) (o j z : N) := if second then z else o+j

def History (second : Bool) (o k b d a n r s : N) :=
  a = R r s 0 ∧ ∀ i, i < n → ∃ j u v z, i+1+j=k ∧
    u = R r s i ∧ v = R r s (i+1) ∧ z = R b d j ∧
    v = pull (w := w) (src (w := w) second o j) (dst (w := w) second o j z) u

variable {o d r s : World.Num w} {e : Bool}

theorem historyExists (t : TheoryN w L T) (h : viable w L T a)
    (ne : ∀ j, j < k → src (w := w) e o j ≠ dst (w := w) e o j (R b d j)) :
    ∃ r s, History (w := w) e o k b d a k r s ∧ viable w L T (R r s k) := by
  let Q := fun n => ∃ r s, History (w := w) e o k b d a n r s ∧ viable w L T (R r s n)
  refine interval (Q := Q) ?_ ?_ ?_ k le_rfl
  · let env : Env w := fun i => match i with
      | 0 => k | 1 => o | 2 => b | 3 => d | _ => a
    have m (i) (hi : i < 5) := param env hi
    refine ⟨env,5,?_⟩
    apply Def.or (Def.lt (m 0 (by decide)) .last)
    apply Def.ex
    apply Def.ex
    apply Def.and
    · unfold History
      apply Def.and (Def.read Term.last.up .last .zero (m 4 (by decide)).up.up)
      apply Def.loop Term.last.up.up
      iterate 4 apply Def.ex
      apply Def.and (Def.eq (Term.last.up.up.up.up.succ.add Term.last.up.up.up)
        (m 0 (by decide)).up.up.up.up.up.up.up)
      apply Def.and (Def.read Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up
        Term.last.up.up.up.up Term.last.up.up)
      apply Def.and (Def.read Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up
        Term.last.up.up.up.up.succ Term.last.up)
      apply Def.and (Def.read (m 2 (by decide)).up.up.up.up.up.up.up
        (m 3 (by decide)).up.up.up.up.up.up.up Term.last.up.up.up .last)
      cases e
      · exact Def.eq Term.last.up (pullTerm Term.last.up.up.up
          ((m 1 (by decide)).up.up.up.up.up.up.up.add Term.last.up.up.up) Term.last.up.up)
      exact Def.eq Term.last.up (pullTerm
        ((m 1 (by decide)).up.up.up.up.up.up.up.add Term.last.up.up.up) .last Term.last.up.up)
    exact Def.readAt (F := fun _ z => viable w L T z) Term.last.up .last Term.last.up.up
      (viableTest t .last)
  · obtain ⟨u,v,_,f⟩ := push w 0 0 0 a
    exact ⟨u,v,⟨f.symm,fun i g => ((w.nn i).not_gt g).elim⟩,f.symm ▸ h⟩
  rintro i hi ⟨u,v,⟨base,steps⟩,g⟩
  obtain ⟨j,hj⟩ := w.diff ((w.discrete ..).mpr hi)
  have jk := (w.discrete ..).mp (show j+1 ≤ k by
    rw [← hj,add_comm j,add_comm i]
    exact add_le_add_left (le_add_of_nonneg_right (w.nn i)) _)
  have next := pullViable g (ne j jk)
  obtain ⟨B,D,old,new⟩ := push w u v (i+1)
    (pull (w := w) (src (w := w) e o j) (dst (w := w) e o j (R b d j)) (R u v i))
  refine ⟨B,D,⟨base.trans (old _ (RMTables.ltNext.mpr (w.nn i))).symm,?_⟩,new.symm ▸ next⟩
  intro l hl
  rcases RMGraphs.below w hl with lt|rfl
  · rw [old l hl,old (l+1) (RMTables.ltNext.mpr ((w.discrete ..).mpr lt))]
    exact steps l lt
  rw [old l hl]
  exact ⟨j,_,_,_,hj,rfl,rfl,rfl,new⟩

def signed (neg : Bool) (a : N) := if neg then Neg a else a

theorem historyTransfer (neg : Bool) (t : TheoryN w L T)
    (ne : ∀ j, j < k → src (w := w) e o j ≠ dst (w := w) e o j (R b d j))
    (H : History (w := w) e o k b d a k r s)
    (A : Op a) {z : N} (Z : Op z)
    (f : Subst.Prefix w L e o b d c k z) (p : Pr (Imp a (signed (w := w) neg z))) :
    Pr (Imp (R r s k) (signed (w := w) neg c)) := by
  obtain ⟨u,v,rfl,rfl,F⟩ := f
  let Q := fun i => ∃ j X Y, i+j=k ∧ X = R r s i ∧ Y = R u v j ∧ Op X ∧ Pr (Imp X (signed (w := w) neg Y))
  suffices Q k by
    obtain ⟨j,_,_,hj,rfl,rfl,_,g⟩ := this
    have : j = 0 := add_left_cancel (hj.trans (add_zero k).symm)
    exact this ▸ g
  refine interval (Q := Q) ?_ ?_ ?_ k le_rfl
  · let env : Env w := fun i => match i with
      | 0 => k | 1 => r | 2 => s | 3 => u | _ => v
    have m (i) (hi : i < 5) := param env hi
    refine ⟨env,5,?_⟩
    apply Def.or (Def.lt (m 0 (by decide)) .last)
    iterate 3 apply Def.ex
    apply Def.and (Def.eq (Term.last.up.up.up.add Term.last.up.up) (m 0 (by decide)).up.up.up)
    apply Def.and (Def.read (m 1 (by decide)).up.up.up (m 2 (by decide)).up.up.up
      Term.last.up.up.up Term.last.up)
    apply Def.and (Def.read (m 3 (by decide)).up.up.up (m 4 (by decide)).up.up.up
      Term.last.up.up .last)
    apply Def.and (Def.checked .zero Term.last.up)
    cases neg
    · exact proofTest t (Term.last.up.imp .last)
    exact proofTest t (Term.last.up.imp Term.last.neg)
  · exact ⟨k,_,_,zero_add _,H.1,rfl,A,p⟩
  rintro i hi ⟨j,_,_,hj,rfl,rfl,g,q⟩
  obtain ⟨l,_,_,_,hl,rfl,rfl,rfl,m⟩ := H.2 i hi
  have jl : j = l+1 := add_left_cancel (hj.trans (by rw [← hl,add_assoc,add_comm (1:N)]))
  subst j
  have lk := (w.discrete ..).mp ((le_add_of_nonneg_left (w.nn i)).trans_eq hj)
  have ins : InstN w L (src (w := w) e o l) (V (dst (w := w) e o l (R b d l)))
      (R u v l) (R u v (l+1)) := by cases e <;> exact F l lk
  have left := (Transport.inputForm ins).choose_spec.openFormula
  have right : Op (R u v (l+1)) := by
    rcases ((w.discrete ..).mpr lk).eq_or_lt with eq|lt
    · rw [eq]; exact Z
    have next : ∃ x y, InstN w L x (V y) (R u v (l+1)) (R u v (l+1+1)) := by
      cases e <;> exact ⟨_,_,F _ lt⟩
    obtain ⟨_,_,n⟩ := next
    exact (Transport.inputForm n).choose_spec.openFormula
  refine ⟨l,_,_,hl,rfl,rfl,?_⟩
  rw [m]
  refine ⟨(exOpen g _).conj (diagOpen L _ _),?_⟩
  cases neg
  · exact pullProof g left right (ne l lk) ins q
  exact pullProof g left.neg right.neg (ne l lk) ins.neg q


/-- Close the auxiliary slots above k. The induction runs on certificates
of consistency and implication, never on isolation. -/
theorem projection (t : TheoryN w L T) (h : viable w L T a) (k : N) :
    ∃ q, FormN w L k q ∧ viable w L T q ∧
      ∀ b, FormN w L k b → Pr (Imp a b) → Pr (Imp q b) := by
  obtain ⟨n,f⟩ := bounded h.1
  let M := max k n
  have F := f.weaken (show n ≤ M from le_max_right ..)
  have run (b) (B : FormN w L k b) (p : Pr (Imp a b)) :
      ∃ q, Reach w true M a k q ∧ viable w L T q ∧ Pr (Imp q b) := by
    let Q := fun i => i < k ∨ ∃ q, Reach w true M a i q ∧ viable w L T q ∧ Pr (Imp q b)
    suffices Q k from this.resolve_left (lt_irrefl _)
    have persist : Persistent w (ClosureStep w true M a) := by
      rintro _ _ e _ (g|⟨i,u,r,j⟩)
      · exact Or.inl g
      exact Or.inr ⟨i,u,e _ r,j⟩
    refine backwards (Q := Q) (n := M) ?_ (.inr ⟨a,?_,h,p⟩) ?_ k (le_max_left ..)
    · let env : Env w := fun i => match i with
        | 0 => M | 1 => k | 2 => a | _ => b
      have m (i) (hi : i < 4) := param env hi
      refine ⟨env,4,?_⟩
      apply Def.or (Def.lt (m 0 (by decide)) .last)
      apply Def.ex
      apply Def.and (Def.eq (Term.last.up.add .last) (m 0 (by decide)).up)
      apply Def.or (Def.lt .last (m 1 (by decide)).up)
      apply Def.ex
      exact Def.and (reachTest (m 0 (by decide)).up.up (m 2 (by decide)).up.up Term.last.up .last)
        ((viableTest t .last).and (proofTest t (Term.last.imp (m 3 (by decide)).up.up)))
    · exact Recorded.zero persist fun _ => .inl rfl
    intro i _ ih
    rcases lt_or_ge i k with lt|le
    · exact Or.inl lt
    obtain ⟨q,r,g,l⟩ := ih.resolve_left
      (le.trans (le_add_of_nonneg_right (w.nn 1))).not_gt
    have E := exOpen g.1 i
    have incl : Pr (Imp q (existsN (w := w) i q)) :=
      Provable.existsIntro (variableTerm L i) (CheckN.idInst g.1 i) g.1 E
    refine Or.inr ⟨existsN (w := w) i q,?_,⟨E,fun bad =>
      g.2 (Provable.refute g.1 E incl (Provable.under g.1 bad))⟩,
      projectProof g.1 B.openFormula (CheckN.mono B (fun _ z => (z.trans_le le).ne)) l⟩
    change Recorded w (ClosureStep w true M a) (P (i+1) q) at r
    exact Recorded.one persist r fun _ z => .inr ⟨i,q,z,by rw [bindEx]; rfl⟩
  obtain ⟨q,r,g,_⟩ := run _ CheckN.truth (Provable.under h.1 Provable.truth)
  refine ⟨q,(exUp F r).1,g,?_⟩
  intro b B p
  obtain ⟨z,e,_,u⟩ := run b B p
  exact reachUnique w e r ▸ u

def Iso (w : World) (L T : Nat) (k a : w.Num) :=
  (FormN w L k a ∧ BelongsN w T true k a) ∧
    ∀ b, FormN w L k b → forces w T k a b ∨ forces w T k a (negN w b)

theorem isolate (t : TheoryN w L T) (h : Iso w L T s a)
    (bounds : ∀ j, j < k → R b d j < s) :
    ∃ q, Iso w L T k q ∧ ∃ c, Subst.SubstN w L k s b d q c ∧ forces w T s a c := by
  have A := h.1.1
  have g : viable w L T a := ⟨A.openFormula,(t.consistency A).mp h.1.2⟩
  have right : ∀ j, j < k → src (w := w) true (k+s) j ≠ dst (w := w) true (k+s) j (R b d j) :=
    fun j hj => ((bounds j hj).trans_le
      ((le_add_of_nonneg_left (w.nn k)).trans (le_add_of_nonneg_right (w.nn j)))).ne'
  have left : ∀ j, j < k → src (w := w) false (k+s) j ≠ dst (w := w) false (k+s) j (R b d j) :=
    fun j hj => (hj.trans_le
      ((le_add_of_nonneg_right (w.nn s)).trans (le_add_of_nonneg_right (w.nn j)))).ne
  obtain ⟨u,v,H,g'⟩ := historyExists t g right
  obtain ⟨r,m,J,g''⟩ := historyExists t g' left
  obtain ⟨q,Q,f,proj⟩ := projection t g'' k
  have decideTest (z) (Z : FormN w L k z) :
      ∃ c, Subst.SubstN w L k s b d z c ∧
        ((forces w T s a c ∧ Pr (Imp q z)) ∨ Pr (Imp q (Neg z))) := by
    obtain ⟨y,l,Y⟩ := Subst.passExists (Subst.instantiate w L) false (k+s) b d k Z.openFormula
    obtain ⟨c,i,C⟩ := Subst.passExists (Subst.instantiate w L) true (k+s) b d k Y
    have sub : Subst.SubstN w L k s b d z c := ⟨y,l,i⟩
    have Cf := Subst.arity ⟨Z,bounds⟩ sub
    refine ⟨c,sub,?_⟩
    rcases h.2 c Cf with p|p
    · exact .inl ⟨p,proj _ Z (historyTransfer false t left J g'.1 Y l
        (historyTransfer false t right H g.1 C i ((t.generalization.imp A Cf).mp p)))⟩
    exact .inr (proj _ (CheckN.neg Z) (historyTransfer true t left J g'.1 Y l
      (historyTransfer true t right H g.1 C i ((t.generalization.imp A (CheckN.neg Cf)).mp p))))
  refine ⟨q,⟨⟨Q,(t.consistency Q).mpr f.2⟩,?_⟩,?_⟩
  · intro z Z
    obtain ⟨_,_,p⟩ := decideTest z Z
    exact p.imp (fun e => (t.generalization.imp Q Z).mpr e.2)
      (t.generalization.imp Q (CheckN.neg Z)).mpr
  obtain ⟨c,i,p⟩ := decideTest q Q
  exact ⟨c,i,(p.resolve_right (fun n =>
    f.2 (Provable.refute f.1 f.1 (Provable.identity f.1) n))).1⟩


open RMModelData RMPrincipal RMDecisions RMTruth
variable {G U I D F J W : Nat} {ρ : Env w} {m : Nat}

theorem isoView {K A : Tm} (u : Value w ρ m K k) (v' : Value w ρ m A a) :
    View w ρ m (isolatesP L T K A) (Iso w L T k a) := by
  unfold isolatesP Iso consistentP
  apply andV (andV (formV u v') (belongsV u v'))
  apply allV
  intro z
  exact impV (formV (u.up z) .var) (orV (impliesV (u.up z) (v'.up z) .var)
    (impliesV (u.up z) (v'.up z) Value.var.neg))

theorem stageIso (h : S w ρ (commitments L T I G 0)) (s : N) :
    ∃ a, memberN w G (P s a) ∧ Iso w L T s a := by
  obtain ⟨a,g⟩ := (sEx ..).mp ((sAll ..).mp ((sAnd ..).mp h).2 s)
  have u := Value.var (w := w) (r := ρ) (n := 0) (x := s) |>.up a
  have v' := Value.var (w := w) (r := update ρ 0 s) (n := 1) (x := a)
  obtain ⟨p,q⟩ := (sAnd ..).mp g
  exact ⟨a,(memV (u.pair v')).mp p,(isoView u v').mp
    ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp q).2).2).1⟩

def yes (w : World) (U : Nat) (k a b d : w.Num) :=
  memberN w U (pairN w 1 (pairN w k (pairN w a (pairN w b d))))

theorem tupleDecision (t : TheoryN w L T) (h : S w ρ (commitments L T I G 0))
    (g : S w ρ (agreement L T G U 0)) (k b d : N) :
    ∃ q, Iso w L T k q ∧ yes w U k q b d := by
  let n := b+1
  have bound (i) (_ : i < k) : R b d i < n := RMTables.ltNext.mpr (remEntry w b d i).le
  obtain ⟨p,hp,f⟩ := stageIso h n
  obtain ⟨q,Q,c,sub,impl⟩ := isolate t f bound
  have vn := Value.var (w := w) (r := ρ) (n := 0) (x := n) |>.up p
  have vp := Value.var (w := w) (r := update ρ 0 n) (n := 1) (x := p)
  have atStage := (sImp ..).mp ((sAll ..).mp ((sAll ..).mp g n) p)
    ((memV (vn.pair vp)).mpr hp)
  obtain ⟨name,test⟩ := (sAnd ..).mp atStage
  let r := update (update ρ 0 n) 1 p
  have K := Value.var (w := w) (r := r) (n := 2) (x := k)
  have A := Value.var (w := w) (r := update r 2 k) (n := 3) (x := q)
  have B := Value.var (w := w) (r := update (update r 2 k) 3 q) (n := 4) (x := b)
  have E := Value.var (w := w) (r := update (update (update r 2 k) 3 q) 4 b) (n := 5) (x := d)
  have vk := ((K.up q).up b).up d
  have va := (A.up b).up d
  have vb := B.up d
  have vs := (((vn.up k).up q).up b).up d
  have valid := (Subst.validV vk vs vb E va).mpr ⟨Q.1.1,bound⟩
  have z := (sImp ..).mp ((sAll ..).mp ((sAll ..).mp ((sAll ..).mp
    ((sAll ..).mp test k) q) b) d) valid
  have i := (Subst.substV (vk.up c) (vs.up c) (vb.up c) (E.up c) (va.up c) .var).mpr sub
  have res := (sImp ..).mp ((sAll ..).mp ((sAnd ..).mp z).2 c) i
  have cf := Subst.arity ⟨Q.1.1,bound⟩ sub
  have vc := Value.var (w := w) (r := r) (n := 2) (x := c)
  have ans := (sImp ..).mp ((sAll ..).mp name c) ((formV (vn.up c) vc).mpr cf)
  have namedC := (iffV (memV (.pair .zero vc)) (impliesV (vn.up c) (vp.up c) vc)).mp ans
  have ok := (iffV (memV (.pair .one ((vk.up c).pair
    ((va.up c).pair ((vb.up c).pair (E.up c)))))) (memV (.pair .zero Value.var))).mp
      ((sAnd ..).mp res).2
  exact ⟨q,Q,ok.mpr (namedC.mpr impl)⟩

def context (L T I G U : Nat) : Formula :=
  .conj (.conj (theoryP L T 0) (commitments L T I G 0)) (table L T G U 0)

theorem atomicStep (L T I G U D F J W : Nat) :
    Derives RCA0 (.imp (context L T I G U)
      (.imp (realization L T U D F J W 0) (atomicP L T D F J W 0))) := by
  apply prove
  intro w ρ
  rw [sImp,sImp]
  intro h g
  obtain ⟨h,tableH⟩ := (sAnd ..).mp h
  obtain ⟨theoryH,commitH⟩ := (sAnd ..).mp h
  have t := (theoryV (w := w) (r := ρ) (n := 0) (L := L) (T := T)).mp theoryH
  have ag := ((sAnd ..).mp tableH).1
  obtain ⟨restrictH,modelH⟩ := (sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp g).2).2).2
  refine (sAnd ..).mpr ⟨modelH,(sAll ..).mpr fun k => (sAll ..).mpr fun xs =>
    (sImp ..).mpr fun tupleH => ?_⟩
  obtain ⟨ex,rest⟩ := (sAnd ..).mp ((sImp ..).mp ((sAll ..).mp
    ((sAll ..).mp restrictH k) xs) tupleH)
  obtain ⟨b,e⟩ := (sEx ..).mp ex
  obtain ⟨d,repH⟩ := (sEx ..).mp e
  obtain ⟨q,Q,pos⟩ := tupleDecision t.2 commitH ag k b d
  have K := Value.var (w := w) (r := ρ) (n := 0) (x := k) |>.up xs
  have X := Value.var (w := w) (r := update ρ 0 k) (n := 1) (x := xs)
  let r := update (update ρ 0 k) 1 xs
  have B := Value.var (w := w) (r := r) (n := 2) (x := b) |>.up d
  have E := Value.var (w := w) (r := update r 2 b) (n := 3) (x := d)
  have z := (sImp ..).mp ((sAll ..).mp ((sAll ..).mp rest b) d) repH
  have vk := ((K.up b).up d).up q
  have vx := ((X.up b).up d).up q
  have vq := Value.var (w := w) (r := update (update r 2 b) 3 d) (n := 4) (x := q)
  have eqv := (sImp ..).mp ((sAll ..).mp z q) ((formV vk vq).mpr Q.1.1)
  have yesQ := (iffV (memV (vq.pair vx))
    (memV (.pair .one (vk.pair (vq.pair ((B.up q).pair (E.up q))))))).mp eqv
  refine (sEx ..).mpr ⟨q,(sAnd ..).mpr ⟨(isoView (K.up q) .var).mpr Q,?_⟩⟩
  exact (memV (Value.var.pair (X.up q))).mpr (yesQ.mpr pos)


local notation "Der" => Derives RCA0
local infixr:28 " ⟶₀ " => Formula.imp
open RMLogic.Derivation
open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation

theorem introduce (u : Nat) (p : Formula) : Der (p ⟶₀ .exSet u p) := by
  have inst : Der (.imp (.allSet u p.neg) p.neg) :=
    ⟨.instSet u p.neg u p.neg (by
      have e : update id u u = (id : Nat → Nat) := by
        funext z
        by_cases g : z = u <;> simp [g]
      simp [Formula.instSet,e,unchanged,Formula.Alpha])⟩
  apply complete
  intro M
  exact (M.imp ..).mpr fun h => (M.neg ..).mpr fun g =>
    (M.neg ..).mp (M.elim inst g) h

theorem carry {p q h : Formula} {u : Nat} (fresh : u ∉ h.fs) (d : Der (h ⟶₀ p ⟶₀ q)) :
    Der (h ⟶₀ .exSet u p ⟶₀ .exSet u q) := by
  apply flipD
  apply Transport.eliminateGraph (by simp [Formula.fs,Formula.exSet,fresh])
  apply flipD
  apply complete
  intro M
  exact (M.imp ..).mpr fun a => (M.imp ..).mpr fun b =>
    M.elim (introduce u q) (M.elim₂ d a b)

theorem readFS (a b c d : Tm) : (RMRecords.read a b c d).fs = ∅ := by
  simp [RMRecords.read,residue,boundedEx,division,Formula.ex,Formula.conj,Formula.fs,
    show ∀ x y, (comparison false x y).fs = ∅ from fun _ _ => rfl,
    show ∀ x y, (TwoSort.le x y).fs = ∅ from fun _ _ => rfl,
    show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]

local macro "setsimp" : tactic =>
  `(tactic| simp -failIfUnchanged (config := {maxSteps := 500000}) [context,theoryP,languageP,derivesP,taut,commitments,listed,scheduled,
    table,agreement,boolean,equality,instances,scheduledWitnesses,sameName,named,decision,
    atomicP,modelP,fullP,structureP,clauses,evalP,updateP,tupleP,RMModelData.entry,holds,
    isolatesP,consistentP,impliesP,belongs,closureP,validInput,each,substP,pass,form,
    inst,checked,RMModelData.trace,syntaxStep,matchVar,absent,letter,anyName,has,
    RMModelData.below,RMModelData.eq,no,either,reads,every,someNum,entails,both,equiv,
    Formula.ex,Formula.conj,Formula.disj,Formula.iff,Formula.fs,readFS,
    show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl, *])

theorem theoryFresh {u : Nat} (l : u ≠ L) (t : u ≠ T) : u ∉ (theoryP L T 0).fs := by
  setsimp

theorem commitFresh {u : Nat} (l : u ≠ L) (t : u ≠ T) (i : u ≠ I) (g : u ≠ G) :
    u ∉ (commitments L T I G 0).fs := by
  setsimp

theorem tableFresh {u : Nat} (l : u ≠ L) (t : u ≠ T) (g : u ≠ G) (v : u ≠ U) :
    u ∉ (table L T G U 0).fs := by
  setsimp

theorem atomicFresh {u : Nat} (l : u ≠ L) (t : u ≠ T) (a : u ≠ D) (b : u ≠ F)
    (c : u ≠ J) (d : u ≠ W) : u ∉ (atomicP L T D F J W 0).fs := by
  setsimp


theorem joinHyp {h p q z : Formula} (d : Der (.conj h p ⟶₀ q ⟶₀ z)) :
    Der (h ⟶₀ .conj p q ⟶₀ z) := by
  apply complete
  intro M
  refine (M.imp ..).mpr fun a => (M.imp ..).mpr fun b => ?_
  obtain ⟨c,e⟩ := (M.conj ..).mp b
  exact M.elim₂ d ((M.conj ..).mpr ⟨a,c⟩) e

theorem removeSet {h p q : Formula} {u : Nat} (f : u ∉ h.fs) (g : u ∉ q.fs)
    (d : Der (h ⟶₀ p ⟶₀ q)) : Der (h ⟶₀ .exSet u p ⟶₀ q) :=
  flipD (Transport.eliminateGraph (by simp [Formula.fs,f,g]) (flipD d))

def four (U : Nat) (p : Formula) :=
  Formula.exSet (U+1) (.exSet (U+2) (.exSet (U+3) (.exSet (U+4) p)))

def result (L T U : Nat) :=
  four U (atomicP L T (U+1) (U+2) (U+3) (U+4) 0)

theorem resultFresh {u : Nat} (l : u ≠ L) (t : u ≠ T) (v : u ≤ U) :
    u ∉ (result L T U).fs := by
  have g := atomicFresh (D := U+1) (F := U+2) (J := U+3) (W := U+4) l t
    (by omega) (by omega) (by omega) (by omega)
  simp [result,four,Formula.exSet,Formula.fs,g]

theorem underSets (l : L < G) (t : T < G) (i : I < G) (v : G < U) :
    Der (context L T I G U ⟶₀ four U (realization L T U (U+1) (U+2) (U+3) (U+4) 0)
      ⟶₀ result L T U) := by
  have fresh (u) (hu : U < u) : u ∉ (context L T I G U).fs := by
    have a := (l.trans (v.trans hu)).ne'
    have b := (t.trans (v.trans hu)).ne'
    have c := (i.trans (v.trans hu)).ne'
    have e := (v.trans hu).ne'
    simp [context,Formula.conj,Formula.fs,theoryFresh a b,commitFresh a b c e,
      tableFresh a b e hu.ne']
  exact carry (fresh (U+1) (by omega)) (carry (fresh (U+2) (by omega))
    (carry (fresh (U+3) (by omega)) (carry (fresh (U+4) (by omega))
      (atomicStep L T I G U (U+1) (U+2) (U+3) (U+4)))))

theorem atomicModel_conditional (truth : RMTruth.Expected.truth) :
    PC2D1.FND05.D03_14.Expected.atomicModel := by
  intro L T I
  let G := max L (max T I) + 1
  let U := G+1
  have l : L < G := by unfold G; omega
  have t : T < G := by unfold G; omega
  have i : I < G := by unfold G; omega
  have v : G < U := Nat.lt_succ_self _
  have f : U ∉ (Formula.conj (theoryP L T 0) (commitments L T I G 0)).fs := by
    have a := (l.trans v).ne'
    have b := (t.trans v).ne'
    simp [Formula.conj,Formula.fs,theoryFresh a b,commitFresh a b (i.trans v).ne' v.ne']
  have step := removeSet (theoryFresh l.ne' t.ne') (resultFresh l.ne' t.ne' v.le)
    (joinHyp (removeSet f (resultFresh (l.trans v).ne' (t.trans v).ne' (le_refl U))
      (joinHyp (underSets l t i v))))
  exact applyD (composeD step (leftD (theoryP L T 0) (coveringP L T I 0))) (truth L T I)

end
end PC2D1.FND05.D03_14

theorem _root_.«PC2D1».«FND05».«D03_14».«atomicModel» : _root_.«PC2D1».«FND05».«D03_14».«Expected».«atomicModel» :=
  @_root_.«PC2D1».«FND05».«D03_14».«atomicModel_conditional» (@_root_.«PC2D1».«FND05».«RMTruth».«truth»)
