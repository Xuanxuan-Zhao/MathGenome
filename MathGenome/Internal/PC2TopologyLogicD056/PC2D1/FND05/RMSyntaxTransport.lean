import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxTransport
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxSubst
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxCore

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxSubst
namespace PC2D1.FND05.RMSyntax.Transport
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function Bridge Bridge.Positive
open RMModelData (someNum every both entails reads form inst variableCode)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {w : World}
local notation "N" => w.Num
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w

/-- Replace each old/new binder pair by the old name twice. -/
def Diag (b d n : N) :=
  ∀ i, i < n → ∃ z, z = R b d i ∧ (i ≠ 0 ∨ z = 0) ∧
    ∀ x, x < i+1 → ∀ y, y < i+1 → ∀ s, s < i+1 →
      i ≠ P (P x y) s ∨ ∃ t, t = R b d s ∧ z = P (P x x) t

theorem diagPos : Unary w (fun n => ∃ b d, Diag (w := w) b d n) := by
  refine ⟨fun _ => 0,0,?_⟩
  unfold Diag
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
  exact Def.and (.read Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up Term.last.up .last)
    (.eq Term.last.up.up.up.up (.pair (.pair Term.last.up.up.up Term.last.up.up.up) .last))

theorem diagTable (n : N) : ∃ b d, Diag (w := w) b d n := by
  refine Positive.induction diagPos ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩ ?_ n
  rintro i ⟨b,d,h⟩
  have choice : ∃ z, (i = 0 → z = 0) ∧
      ∀ x y s, i = P (P x y) s → z = P (P x x) (R b d s) := by
    by_cases g : ∃ x y s, i = P (P x y) s
    · obtain ⟨x,y,s,rfl⟩ := g
      refine ⟨P (P x x) (R b d s),fun e => ((lt_of_le_of_lt (w.nn _) (tailSmall (P x y) s)).ne' e).elim,?_⟩
      intro a c t e
      obtain ⟨p,rfl⟩ := pInj w e
      obtain ⟨rfl,rfl⟩ := pInj w p
      exact (rfl : P (P x x) (R b d s) = _)
    exact ⟨0,fun _ => rfl,fun x y s e => (g ⟨x,y,s,e⟩).elim⟩
  obtain ⟨z,hz,f⟩ := choice
  obtain ⟨B,D,e,g⟩ := push w b d i z
  refine ⟨B,D,?_⟩
  intro j hj
  rcases RMGraphs.below w hj with ji|rfl
  · obtain ⟨u,v,k,H⟩ := h j ji
    refine ⟨u,v.trans (e j ji).symm,k,?_⟩
    intro a ha c hc s hs
    rw [e s (lt_of_le_of_lt (RMTables.ltNext.mp hs) ji)]
    exact H a ha c hc s hs
  refine ⟨z,g.symm,or_iff_not_imp_left.mpr (fun y => hz (not_not.mp y)),?_⟩
  intro a _ c _ s _
  by_cases p : j = P (P a c) s
  · have sj := tailSmall (w := w) (P a c) s
    rw [← p] at sj
    exact Or.inr ⟨_,(e s sj).symm,f a c s p⟩
  exact Or.inl p

variable {B D M X Y Z : World.Num w} {L T : Nat}

theorem Diag.nil (h : Diag (w := w) B D M) (hn : 0 < M) : R B D 0 = 0 := by
  obtain ⟨_,rfl,p,_⟩ := h 0 hn
  exact p.resolve_left (not_not.mpr rfl)

theorem Diag.cons (h : Diag (w := w) B D M) {x y s : N}
    (hn : P (P x y) s < M) : R B D (P (P x y) s) = P (P x x) (R B D s) := by
  obtain ⟨_,rfl,_,q⟩ := h _ hn
  obtain ⟨f,g⟩ := pBound w (P x y) s
  obtain ⟨a,b⟩ := pBound w x y
  obtain ⟨_,rfl,e⟩ := (q x (RMTables.ltNext.mpr (a.trans f)) y (RMTables.ltNext.mpr (b.trans f))
    s (RMTables.ltNext.mpr g)).resolve_left (not_not.mpr rfl)
  exact e

theorem diagMatch {e : Bool} (tab : Diag (w := w) B D M)
    (h : Recorded w (MatchStep w e X Y) Z) (hz : Z < M) :
    Recorded w (MatchStep w e X X) (R B D Z) := by
  let Q := fun i => M ≤ i ∨ ∃ z, z = R B D i ∧ Recorded w (MatchStep w e X X) z
  have pos : Unary w Q := by
    let r : Env w := fun i => match i with
      | 0 => M | 1 => B | 2 => D | _ => X
    have v' (j) (hj : j < 4) := param r hj
    refine ⟨r,4,?_⟩
    unfold Q
    apply Def.or (Def.le (v' 0 (by decide)) .last)
    apply Def.ex
    exact Def.and (.read (v' 1 (by decide)).up (v' 2 (by decide)).up Term.last.up .last)
      (.matchStack (v' 3 (by decide)).up (v' 3 (by decide)).up .last)
  suffices Q Z by
    obtain ⟨_,rfl,g⟩ := this.resolve_left hz.not_ge
    exact g
  refine Positive.onTrace pos h ?_
  intro p q step ih
  rcases le_or_gt M q with g|g
  · exact Or.inl g
  refine Or.inr ⟨_,rfl,?_⟩
  rcases step with l|⟨i,j,u,rfl,t⟩
  · cases e
    · exact (l rfl).elim
    change q = 0 at l
    subst q
    rw [tab.nil g]
    exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  rw [tab.cons g]
  rcases t with t|⟨l,_,a⟩
  · cases e
    · exact Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨i,i,_,rfl,.inl ⟨t.1,t.1⟩⟩
    exact (t rfl).elim
  obtain ⟨_,rfl,b⟩ := (ih _ a).resolve_left ((tailSmall _ _).trans g).not_ge
  exact Recorded.one (matchPersistent _ _ _) b fun _ c => .inr ⟨i,i,_,rfl,.inr ⟨l,l,c⟩⟩

theorem diagAbsent (tab : Diag (w := w) B D M)
    (h : Recorded w (StackStep w false X) Z) (hz : Z < M) :
    Recorded w (MatchStep w true X X) (R B D Z) := by
  let Q := fun i => M ≤ i ∨ ∃ z, z = R B D i ∧ Recorded w (MatchStep w true X X) z
  have pos : Unary w Q := by
    let r : Env w := fun i => match i with
      | 0 => M | 1 => B | 2 => D | _ => X
    have v' (j) (hj : j < 4) := param r hj
    refine ⟨r,4,?_⟩
    unfold Q
    apply Def.or (Def.le (v' 0 (by decide)) .last)
    apply Def.ex
    exact Def.and (.read (v' 1 (by decide)).up (v' 2 (by decide)).up Term.last.up .last)
      (.matchStack (v' 3 (by decide)).up (v' 3 (by decide)).up .last)
  suffices Q Z by
    obtain ⟨_,rfl,g⟩ := this.resolve_left hz.not_ge
    exact g
  refine Positive.onTrace pos h ?_
  intro p q step ih
  rcases le_or_gt M q with g|g
  · exact Or.inl g
  refine Or.inr ⟨_,rfl,?_⟩
  rcases step with rfl|⟨i,j,u,rfl,t,a⟩
  · rw [tab.nil g]
    exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  rw [tab.cons g]
  obtain ⟨_,rfl,b⟩ := (ih _ a).resolve_left ((tailSmall _ _).trans g).not_ge
  exact Recorded.one (matchPersistent _ _ _) b fun _ c => .inr ⟨i,i,_,rfl,.inr ⟨t,t,c⟩⟩

def Project (L : Nat) (M B D q : N) :=
  ∃ m s a b k, q = nodeN w m s a b k ∧
    (m = tag w 3 ∨ m = tag w 4 ∨ ∃ z, z = R B D s ∧
      Recorded w (SyntaxN w L (fun x => x < M) none) (nodeN w m z a a k))

theorem projectPos (L : Nat) (M B D : N) : Unary w (Project (w := w) L M B D) := by
  let r : Env w := fun i => match i with | 0 => M | 1 => B | _ => D
  have v' (j) (hj : j < 3) := param r hj
  refine ⟨r,3,?_⟩
  unfold Project
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (Term.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
  apply Def.ex
  exact Def.and (.read (v' 1 (by decide)).up.up.up.up.up.up (v' 2 (by decide)).up.up.up.up.up.up
    Term.last.up.up.up.up .last)
    (.syntaxTrace false false (v' 0 (by decide)).up.up.up.up.up.up .zero .zero
      (Term.node Term.last.up.up.up.up.up .last Term.last.up.up.up Term.last.up.up.up Term.last.up))

theorem Project.get {m s a b k : N}
    (h : Project L M B D (nodeN w m s a b k)) {j : Nat} (hj : j ≤ 2) (e : m = tag w j) :
    Recorded w (SyntaxN w L (fun x => x < M) none) (nodeN w m (R B D s) a a k) := by
  obtain ⟨u,t,c,d,l,g,H⟩ := h
  obtain ⟨p,r⟩ := pInj w g
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨ab,rfl⟩ := pInj w r
  obtain ⟨rfl,rfl⟩ := pInj w ab
  rcases H with h|h|⟨_,rfl,h⟩
  · have := tagInj (e.symm.trans h)
    omega
  · have := tagInj (e.symm.trans h)
    omega
  exact h

theorem projectStep {p : N → Prop} {q} (tab : Diag (w := w) B D M)
    (h : SyntaxN w L unrestricted (some (X,Y)) p q) (bound : q < M)
    (small : ∀ x, p x → x < M) (ih : ∀ x, p x → Project (w := w) L M B D x) :
    Project (w := w) L M B D q := by
  obtain ⟨m,s,a,b,k,rfl,H⟩ := h
  refine ⟨m,s,a,b,k,rfl,?_⟩
  rcases H with ⟨rfl,H⟩|⟨hm,H⟩|⟨hm,H⟩
  · refine Or.inr (.inr ⟨_,rfl,?_⟩)
    rcases H with ⟨r,n,u,v,g,rfl,rfl,t⟩|⟨u,v,c,d,rfl,rfl,t,l⟩|⟨u,v,rfl,rfl,t⟩|
      ⟨u,v,c,d,rfl,rfl,t,l⟩|⟨x,y,u,v,rfl,rfl,t⟩
    · exact Recorded.one syntaxPersistent ((ih _ t).get (j := 2) le_rfl rfl)
        fun _ i => ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inl ⟨r,n,u,u,g,rfl,rfl,i⟩⟩⟩
    · exact Recorded.two syntaxPersistent
        ((ih _ t).get (j := 1) (by decide) tagOne.symm)
        ((ih _ l).get (j := 1) (by decide) tagOne.symm)
        fun _ i j => ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inl ⟨u,v,u,v,rfl,rfl,i,j⟩)⟩⟩
    · exact Recorded.one syntaxPersistent ((ih _ t).get (j := 0) (by decide) rfl)
        fun _ i => ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨u,u,rfl,rfl,i⟩))⟩⟩
    · exact Recorded.two syntaxPersistent ((ih _ t).get (j := 0) (by decide) rfl)
        ((ih _ l).get (j := 0) (by decide) rfl) fun _ i j =>
          ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨u,v,u,v,rfl,rfl,i,j⟩)))⟩⟩
    have f := (ih _ t).get (j := 0) (by decide) rfl
    rw [tab.cons (nodeBound.trans_lt (small _ t))] at f
    exact Recorded.one syntaxPersistent f fun _ i =>
      ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,x,u,u,rfl,rfl,i⟩)))⟩⟩
  · rcases hm with rfl|hm
    case inr => exact Or.inl hm
    refine Or.inr (.inr ⟨_,rfl,?_⟩)
    rcases H with ⟨x,rfl,g⟩|⟨r,n,u,v,g,rfl,rfl,t⟩
    · have hs := nodeBound.trans_lt bound
      have hx : x < M := (pBound w 0 x).2.trans_lt ((pBound w (varN w x) b).1.trans_lt
        ((pBound w _ k).1.trans_lt ((pBound w _ _).2.trans_lt bound)))
      rcases g with ⟨e,_⟩|⟨_,g⟩
      · exact ((by decide : (1:Nat) ≠ 3) (tagInj (tagOne.trans e))).elim
      refine Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,?_⟩⟩⟩)⟩
      rcases g with ⟨y,_,f⟩|⟨_,g⟩
      · exact .inl ⟨x,rfl,diagMatch tab f hs⟩
      refine Or.inr ⟨hx,rfl,?_⟩
      rcases g with ⟨_,f,_⟩|⟨_,_,f⟩
      · exact diagAbsent tab f hs
      exact diagMatch tab f hs
    exact Recorded.one syntaxPersistent ((ih _ t).get (j := 2) le_rfl tagTwo.symm)
      fun _ i => ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,n,u,u,g,rfl,rfl,i⟩⟩)⟩
  · rcases hm with rfl|hm
    case inr => exact Or.inr (.inl hm)
    refine Or.inr (.inr ⟨_,rfl,?_⟩)
    rcases H with ⟨rfl,rfl,rfl⟩|⟨n,i,j,u,v,r,f,g,c,d,t,l⟩
    · exact Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
    have er : r = tag w 1 := add_right_cancel f.symm
    subst a b k
    exact Recorded.two syntaxPersistent ((ih _ t).get (j := 1) (by decide) er)
      ((ih _ l).get (j := 2) le_rfl rfl)
      fun _ A C => ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨n,i,i,u,u,r,f,rfl,rfl,rfl,A,C⟩⟩)⟩

theorem inputForm {a c : N} (h : InstN w L X Y a c) : ∃ n, FormN w L n a := by
  obtain ⟨b,d,l,last,src⟩ := h
  obtain ⟨u,v,tab⟩ := diagTable (w := w) (b+1)
  have bound (j) : R b d j < b+1 := RMTables.ltNext.mpr (remEntry w b d j).le
  have H := Positive.throughRecord (projectPos (w := w) L (b+1) u v) b d (l+1) (step := by
    intro j hj ih
    refine projectStep tab (src j hj) (bound j) ?_ ?_
    · rintro _ ⟨i,_,rfl⟩
      exact bound i
    rintro _ ⟨i,hi,rfl⟩
    exact ih i hi) l ((w.discrete ..).mp le_rfl)
  rw [← last] at H
  have f := H.get (j := 0) (by decide) rfl
  rw [tab.nil (RMTables.ltNext.mpr (w.nn _))] at f
  exact ⟨_,f⟩

/-- Generalization is allowed at any index, including a repeated target. -/
theorem bindAny {a n : N} (h : FormN w L n a) (x : N) :
    OpenFormula w L (allN w x a) := by
  obtain ⟨b,d,l,last,src⟩ := h
  obtain ⟨u,v,tab⟩ := suffixTable (w := w) (P (P x x) 0) (b+1)
  have H : Recorded w (SyntaxN w L (fun i => i < n) none)
      (nodeN w 0 (R u v 0) a a 0) := by
    refine moveRoot src last (shiftTablePos L n u v) (fun _ _ _ e => tab.cons e) ?_
    rintro i c s k hs (⟨j,e,m⟩|⟨lt,rfl,m⟩)
    · have f := suffixMatch (f := false) tab m hs (by simp) (by simp)
      exact Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inl ⟨j,e,f⟩⟩⟩⟩)⟩
    by_cases eq : i = x
    · subst i
      have t : Recorded w (MatchStep w false x x) (P (P x x) 0) :=
        Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨x,x,0,rfl,.inl ⟨rfl,rfl⟩⟩
      have f := suffixMatch (f := false) tab m hs (fun _ => t) (by simp)
      exact Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨x,rfl,f⟩⟩⟩⟩)⟩
    have t : Recorded w (MatchStep w true i i) (P (P x x) 0) :=
      Recorded.one (matchPersistent _ _ _) (Recorded.zero (matchPersistent true i i)
        (x := 0) fun _ => .inl rfl) fun _ p => .inr ⟨x,x,0,rfl,.inr ⟨eq,eq,p⟩⟩
    have f := suffixMatch (f := true) tab m hs (fun _ => t) (by simp)
    exact Recorded.zero syntaxPersistent fun _ =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inr ⟨lt,rfl,f⟩⟩⟩⟩)⟩
  rw [tab.nil (RMTables.ltNext.mpr (w.nn _))] at H
  apply FormN.openFormula (k := n)
  exact Recorded.one syntaxPersistent H fun _ p =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,x,a,a,rfl,rfl,p⟩)))⟩⟩

def combine (dual : Bool) (a b : N) := if dual then impN w a b else a

theorem combineInst (dual : Bool) {a b c d : N}
    (h : InstN w L X Y a c) (g : InstN w L X Y b d) :
    InstN w L X Y (combine (w := w) dual a b) (combine (w := w) dual c d) := by
  cases dual
  · exact h
  exact Recorded.two syntaxPersistent h g fun _ f k =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨a,b,c,d,rfl,rfl,f,k⟩)))⟩⟩

theorem combineForm (dual : Bool) {a b k : N} (h : FormN w L k a) (g : FormN w L k b) :
    FormN w L k (combine (w := w) dual a b) := by
  cases dual
  · exact h
  exact CheckN.imp h g

def Certified (L T : Nat) (a : N) :=
  ∃ k, FormN w L k a ∧ BelongsN w T false k a

theorem certIff (gen : Generalization w L T) {a : N} (f : ∃ k, FormN w L k a) :
    Certified (w := w) L T a ↔ Provable w L T a := by
  constructor
  · rintro ⟨k,h,g⟩
    exact (gen k a h).mp g
  obtain ⟨k,h⟩ := f
  exact fun p => ⟨k,h,(gen k a h).mpr p⟩

theorem certPos (L T : Nat) (dual : Bool) (k b d u v : N) :
    Unary w (fun i => k < i ∨ Certified (w := w) L T
      (combine (w := w) dual (R b d i) (R u v i))) := by
  let r : Env w := fun i => match i with
    | 0 => k | 1 => b | 2 => d | 3 => u | _ => v
  have t (j) (hj : j < 5) := param r hj
  refine ⟨r,5,?_⟩
  apply Def.or (Def.lt (t 0 (by decide)) .last)
  apply Def.readAt (F := fun i x => Certified (w := w) L T (combine (w := w) dual x (R u v i.2))) (t 1 (by decide)) (t 2 (by decide)) .last
  apply Def.readAt (F := fun i y => Certified (w := w) L T (combine (w := w) dual i.2 y)) (t 3 (by decide)).up (t 4 (by decide)).up Term.last.up
  have a : Term (fixed r 5).push.push.push
      (fun i => combine (w := w) dual i.1.2 i.2) := by
    cases dual
    · exact Term.last.up
    exact Term.last.up.imp .last
  unfold Certified BelongsN
  apply Def.ex
  apply Def.and (Def.form .last a.up)
  apply Def.ex
  exact Def.and (.reach Term.last.up a.up.up .zero .last) (.mem .last)

theorem walk (gen : Generalization w L T) (dual : Bool) (k b d u v : N)
    (step : ∀ i, i < k → ∃ x y, InstN w L x (varN w y)
      (combine (w := w) dual (R b d i) (R u v i))
      (combine (w := w) dual (R b d (i+1)) (R u v (i+1))))
    (last : ∃ n, FormN w L n (combine (w := w) dual (R b d k) (R u v k)))
    (start : Provable w L T (combine (w := w) dual (R b d 0) (R u v 0))) :
    Provable w L T (combine (w := w) dual (R b d k) (R u v k)) := by
  let f := fun i => combine (w := w) dual (R b d i) (R u v i)
  have ok (i) (hi : i ≤ k) : ∃ n, FormN w L n (f i) := by
    rcases hi.eq_or_lt with rfl|lt
    · exact last
    obtain ⟨_,_,h⟩ := step i lt
    exact inputForm h
  apply (certIff gen last).mp
  refine Positive.interval (Q := fun i => Certified (w := w) L T (f i))
    (certPos L T dual k b d u v) ((certIff gen (ok _ (w.nn _))).mpr start) ?_ k le_rfl
  intro i hi ih
  obtain ⟨x,y,h⟩ := step i hi
  obtain ⟨n,hn,mem⟩ := ih
  have g := ((gen _ _ hn).mp mem).gen (bindAny hn x)
  have a := ok _ ((w.discrete ..).mpr hi)
  exact (certIff gen a).mpr (g.specialize (variableTerm L y) h a.choose_spec.openFormula)

def PassN (L : Nat) (second : Bool) (k l b d a c : N) :=
  ∃ r s, a = R r s 0 ∧ c = R r s k ∧
    ∀ i, i < k → ∃ u v x, u = R r s i ∧ v = R r s (i+1) ∧ x = R b d i ∧
      (if second then InstN w L (k+l+i) (varN w x) u v
       else InstN w L i (varN w (k+l+i)) u v)

def SubN (L : Nat) (k l b d a c : N) :=
  ∃ u, PassN (w := w) L false k l b d a u ∧ PassN (w := w) L true k l b d u c

variable {k l b d a c z : World.Num w}

theorem passWalk {e : Bool} {a' c' : N} (gen : Generalization w L T) (dual : Bool)
    (h : PassN (w := w) L e k l b d a c) (g : PassN (w := w) L e k l b d a' c')
    (last : ∃ n, FormN w L n (combine (w := w) dual c c'))
    (start : Provable w L T (combine (w := w) dual a a')) :
    Provable w L T (combine (w := w) dual c c') := by
  obtain ⟨r,s,rfl,rfl,H⟩ := h
  obtain ⟨u,v,rfl,rfl,G⟩ := g
  refine walk gen dual k r s u v ?_ last start
  intro i hi
  obtain ⟨_,_,_,rfl,rfl,rfl,f⟩ := H i hi
  obtain ⟨_,_,_,rfl,rfl,rfl,t⟩ := G i hi
  cases e <;> exact ⟨_,_,combineInst dual f t⟩

theorem midForm {e : Bool} (h : PassN (w := w) L e k l b d a c) (g : FormN w L l c) :
    ∃ n, FormN w L n a := by
  obtain ⟨r,s,rfl,rfl,H⟩ := h
  rcases (w.nn k).eq_or_lt with eq|lt
  · rw [eq]
    exact ⟨_,g⟩
  obtain ⟨_,_,_,rfl,rfl,rfl,f⟩ := H 0 lt
  cases e <;> exact inputForm f

theorem twoPass (gen : Generalization w L T) (dual : Bool)
    (h : SubN (w := w) L k l b d a c) (g : SubN (w := w) L k l b d a z)
    (hc : FormN w L l c) (hz : FormN w L l z)
    (start : Provable w L T (combine (w := w) dual a a)) :
    Provable w L T (combine (w := w) dual c z) := by
  obtain ⟨u,f,t⟩ := h
  obtain ⟨v,j,s⟩ := g
  obtain ⟨n,hn⟩ := midForm t hc
  obtain ⟨m,hm⟩ := midForm s hz
  exact passWalk gen dual t s ⟨l,combineForm dual hc hz⟩
    (passWalk gen dual f j ⟨max n m,combineForm dual (hn.weaken (le_max_left ..))
      (hm.weaken (le_max_right ..))⟩ start)

section Interpretation
variable {r : Env w} {m : Nat} {K J A B' D' C : Tm}

theorem addV (h : Value w r m K k) (g : Value w r m J l) :
    Value w r m (Arithmetic.add K J) (k+l) :=
  fun s e => (D03.ea ..).trans (congrArg₂ (·+·) (h s e) (g s e))

theorem passView (e : Bool) (hk : Value w r m K k) (hl : Value w r m J l)
    (hb : Value w r m B' b) (hd : Value w r m D' d) (ha : Value w r m A a)
    (hc : Value w r m C c) :
    View w r m (pass L e K J B' D' A C) (PassN (w := w) L e k l b d a c) := by
  unfold pass PassN
  apply exV
  intro u
  apply exV
  intro v
  apply andV (readV (Value.var.up v) .var .zero ((ha.up u).up v))
  apply andV (readV (Value.var.up v) .var ((hk.up u).up v) ((hc.up u).up v))
  apply allV
  intro i
  apply impV (ltV .var (((hk.up u).up v).up i))
  apply exV
  intro p
  apply exV
  intro q
  apply exV
  intro x
  have ext := (Extends.up (r := r) (n := m) u).trans
    ((Extends.up v).trans ((Extends.up i).trans ((Extends.up p).trans
      ((Extends.up q).trans (.up x)))))
  apply andV (readV (((((Value.var.up v).up i).up p).up q).up x)
    ((((Value.var.up i).up p).up q).up x) (((Value.var.up p).up q).up x) ((Value.var.up q).up x))
  apply andV (readV (((((Value.var.up v).up i).up p).up q).up x)
    ((((Value.var.up i).up p).up q).up x) (((Value.var.up p).up q).up x).succ (Value.var.up x))
  apply andV (readV (hb.lift ext) (hd.lift ext) (((Value.var.up p).up q).up x) .var)
  cases e
  · exact instV (((Value.var.up p).up q).up x)
      (addV ((addV hk hl).lift ext) (((Value.var.up p).up q).up x)).variableCode
      ((Value.var.up q).up x) (Value.var.up x)
  exact instV (addV ((addV hk hl).lift ext) (((Value.var.up p).up q).up x))
    Value.var.variableCode ((Value.var.up q).up x) (Value.var.up x)

theorem subView (hk : Value w r m K k) (hl : Value w r m J l)
    (hb : Value w r m B' b) (hd : Value w r m D' d) (ha : Value w r m A a)
    (hc : Value w r m C c) :
    View w r m (substP L K J B' D' A C) (SubN (w := w) L k l b d a c) :=
  exV fun u => andV (passView false (hk.up u) (hl.up u) (hb.up u) (hd.up u) (ha.up u) .var)
    (passView true (hk.up u) (hl.up u) (hb.up u) (hd.up u) .var (hc.up u))

def ValidN (L : Nat) (k l b d a : N) := FormN w L k a ∧ ∀ i, i < k → R b d i < l

theorem validView (hk : Value w r m K k) (hl : Value w r m J l)
    (hb : Value w r m B' b) (hd : Value w r m D' d) (ha : Value w r m A a) :
    View w r m (validInput L K J B' D' A) (ValidN (w := w) L k l b d a) := by
  unfold validInput ValidN
  refine andV (formV hk ha) (eachV (Q := fun x => x < l) hk hb hd ?_)
  intro s n e t x g
  exact ltV g (hl.lift e)
end Interpretation

def arity (L : Nat) := (every fun k => every fun l => every fun b => every fun d =>
  every fun a => every fun c => entails (both (validInput L k l b d a)
    (substP L k l b d a c)) (form L l c)) 0

theorem arityFresh (L : Nat) : L+1 ∉ (arity L).fs := by
  have fr (s t i x : Tm) : (RMRecords.read s t i x).fs = ∅ := by
    simp [RMRecords.read,residue,boundedEx,division,Formula.ex,Formula.conj,Formula.fs,
      show ∀ x y, (comparison false x y).fs = ∅ from fun _ _ => rfl,
      show ∀ x y, (TwoSort.le x y).fs = ∅ from fun _ _ => rfl,
      show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]
  simp [arity,validInput,each,substP,pass,form,inst,RMModelData.checked,RMModelData.trace,
    RMModelData.syntaxStep,RMModelData.matchVar,RMModelData.absent,RMModelData.letter,
    RMModelData.anyName,RMModelData.has,RMModelData.below,RMModelData.eq,RMModelData.no,
    RMModelData.either,reads,every,someNum,entails,both,Formula.ex,Formula.conj,Formula.disj,
    Formula.fs,fr,show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]

theorem eliminateGraph {p q : Formula} {u : Nat} (hu : u ∉ q.fs)
    (h : Derives RCA0 (.imp p q)) : Derives RCA0 (.imp (.exSet u p) q) := by
  have k : Derives RCA0 (.imp q.neg (.allSet u p.neg)) :=
    ⟨.mp (.distSet u q.neg p.neg hu) (.genSet u (contraposeD h).some)⟩
  exact mp (a := .imp q.neg (.allSet u p.neg))
    ⟨.taut (n := 2) (.imp (.imp (.neg (.letter 0)) (.letter 1))
      (.imp (.neg (.letter 1)) (.letter 0)))
      ![q,Formula.allSet u p.neg]
      (by intro t; simp only [HilbertSyntax.Pattern.eval]; cases t 0 <;> cases t 1 <;> decide)⟩ k

def ArityN (w : World) (L : Nat) :=
  ∀ i j u v a c, ValidN (w := w) L i j u v a ∧ SubN (w := w) L i j u v a c → FormN w L j c

theorem arityView (env : Env w) (L : Nat) : S w env (arity L) ↔ ArityN w L := by
  unfold arity ArityN
  change View w env 0 _ _
  apply allV
  intro i
  apply allV
  intro j
  apply allV
  intro u
  apply allV
  intro v
  apply allV
  intro a
  apply allV
  intro c
  exact impV (andV
    (validView (((((Value.var.up j).up u).up v).up a).up c) ((((Value.var.up u).up v).up a).up c)
      (((Value.var.up v).up a).up c) ((Value.var.up a).up c) (Value.var.up c))
    (subView (((((Value.var.up j).up u).up v).up a).up c) ((((Value.var.up u).up v).up a).up c)
      (((Value.var.up v).up a).up c) ((Value.var.up a).up c) (Value.var.up c) .var))
    (formV ((((Value.var.up u).up v).up a).up c) .var)

theorem arityD (sub : Subst.Expected.substitution) (L : Nat) :
    Derives RCA0 (.imp (RMModelData.language L) (arity L)) := by
  refine composeD (eliminateGraph (arityFresh L) ?_) (sub L)
  apply prove
  intro W env
  rw [sImp,arityView]
  intro h i j u v a c pair
  have f := (sAll ..).mp h i
  have g := (sAll ..).mp f j
  have t := (sAll ..).mp g u
  have y := (sAll ..).mp t v
  have z := (sAll ..).mp y a
  have vi := Value.var (w := W) (r := env) (n := 0) (x := i)
  have vj := Value.var (w := W) (r := update env 0 i) (n := 1) (x := j)
  have valid := (validView (L := L) ((((vi.up j).up u).up v).up a)
    (((vj.up u).up v).up a) ((Value.var.up v).up a) (Value.var.up a) .var).mpr pair.1
  obtain ⟨x,hx⟩ := (sEx ..).mp ((sImp ..).mp z valid)
  have all := ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp hx).2).2).2
  have output := (subView (L := L) ((((((vi.up j).up u).up v).up a).up x).up c)
    (((((vj.up u).up v).up a).up x).up c) ((((Value.var.up v).up a).up x).up c)
    (((Value.var.up a).up x).up c) ((Value.var.up x).up c) .var).mpr pair.2
  exact (formV (L := L) (((((vj.up u).up v).up a).up x).up c) .var).mp
      ((sImp ..).mp ((sAll ..).mp all c) output)

def LangN (w : World) (L : Nat) :=
  ∀ c, memberN w L c → ∃ t i k, c = pairN w t (pairN w i k) ∧ (t = 0 ∨ t = 1) ∧
    ∀ j, letterN w L t i j → j = k

theorem langView {env : Env w} {n : Nat} :
    View w env n (RMModelData.languageP L) (LangN w L) := by
  unfold RMModelData.languageP LangN
  apply allV
  intro c
  apply impV (memV .var)
  apply exV
  intro t
  apply exV
  intro i
  apply exV
  intro k
  apply andV (eqV (((Value.var.up t).up i).up k)
    (((Value.var.up i).up k).pair ((Value.var.up k).pair .var)))
  apply andV (orV (eqV ((Value.var.up i).up k) .zero) (eqV ((Value.var.up i).up k) .one))
  apply allV
  intro j
  exact impV (letterV (((Value.var.up i).up k).up j) ((Value.var.up k).up j) .var)
    (eqV .var (Value.var.up j))

def TransportN (w : World) (L T : Nat) :=
  ∀ k l b d a c, ValidN (w := w) L k l b d a ∧ SubN (w := w) L k l b d a c →
    (BelongsN w T false k a → BelongsN w T false l c) ∧
    (∀ z, SubN (w := w) L k l b d a z → forces w T l c z)

theorem transportN (t : TheoryN w L T) (arityAll : ArityN w L) : TransportN w L T := by
  intro i j u v a c h
  have gen := t.generalization
  have hc := arityAll i j u v a c h
  constructor
  · intro mem
    exact (gen _ _ hc).mpr (twoPass gen false h.2 h.2 hc hc ((gen _ _ h.1.1).mp mem))
  intro z hz
  have fz := arityAll i j u v a z ⟨h.1,hz⟩
  exact (gen.imp hc fz).mpr (twoPass gen true h.2 hz hc fz (Provable.identity h.1.1.openFormula))

theorem transport_conditional (sub : Subst.Expected.substitution) : Expected.transport := by
  intro L T
  apply prove
  intro W env
  apply (sImp W env _ _).mpr
  intro h
  have t := (theoryV (w := W) (r := env) (n := 0) (L := L) (T := T)).mp h
  have lang : S W env (RMModelData.language L) :=
    (langView (env := env) (n := 1) (L := L)).mpr
      ((langView (env := env) (n := 0) (L := L)).mp t.1)
  have ar := (arityView env L).mp ((sImp ..).mp (RMGraphs.sound W env (arityD sub L)) lang)
  refine discharge (Q := TransportN W L T) ?_ (transportN t.2 ar)
  unfold TransportN
  apply allV
  intro i
  apply allV
  intro j
  apply allV
  intro u
  apply allV
  intro v
  apply allV
  intro a
  apply allV
  intro c
  have vi := Value.var (w := W) (r := env) (n := 0) (x := i)
  have vj := Value.var (w := W) (r := update env 0 i) (n := 1) (x := j)
  have I := ((((vi.up j).up u).up v).up a).up c
  have J := (((vj.up u).up v).up a).up c
  apply impV (andV (validView I J (((Value.var.up v).up a).up c)
    ((Value.var.up a).up c) (Value.var.up c)) (subView I J (((Value.var.up v).up a).up c)
      ((Value.var.up a).up c) (Value.var.up c) .var))
  apply andV (impV (belongsV I (Value.var.up c)) (belongsV J .var))
  apply allV
  intro z
  exact impV (subView (I.up z) (J.up z) ((((Value.var.up v).up a).up c).up z)
    (((Value.var.up a).up c).up z) ((Value.var.up c).up z) .var)
    (impliesV (J.up z) (Value.var.up z) .var)

end
end PC2D1.FND05.RMSyntax.Transport

theorem _root_.«PC2D1».«FND05».«RMSyntax».«Transport».«transport» : _root_.«PC2D1».«FND05».«RMSyntax».«Transport».«Expected».«transport» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«Transport».«transport_conditional» (@_root_.«PC2D1».«FND05».«RMSyntax».«Subst».«substitution»)
