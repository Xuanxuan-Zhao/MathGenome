import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxWitness
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxParsing

namespace PC2D1.FND05.RMSyntax.Witness
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Bridge Bridge.Positive Parsing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {w : World}
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w
local notation "Tg" => tag w

/-- Evaluate the two positive predicates on a bounded table before
inducting on the record, so the implication costs no extra induction. -/
theorem transfer {A B : N → Prop} {F : Rule w} {z : N}
    (a : Unary w A) (b : Unary w B) (h : Recorded w F z)
    (step : ∀ p q, F p q → (∀ x, p x → A x → B x) → A q → B q) : A z → B z := by
  obtain ⟨u,v,l,rfl,H⟩ := h
  obtain ⟨i,c,d,f⟩ := finiteTable a u
  obtain ⟨j,e,g,t⟩ := finiteTable b u
  let Q := fun x => (∀ r, r < i → ∃ y, y = R c d r ∧ x ≠ y) ∨ Before w e g j x
  have pos : Unary w Q := by
    let r : Env w := fun k => match k with
      | 0 => i | 1 => c | 2 => d | 3 => j | 4 => e | _ => g
    have s (k) (hk : k < 6) := param r hk
    refine ⟨r,6,?_⟩
    unfold Q
    apply Def.or
    · apply Def.loop (s 0 (by decide))
      apply Def.ex
      exact Def.and (.read (s 1 (by decide)).up.up (s 2 (by decide)).up.up Term.last.up .last)
        (.ne Term.last.up.up .last)
    exact Def.before (s 4 (by decide)) (s 5 (by decide)) (s 3 (by decide)) .last
  have eqv (k) : Q (R u v k) ↔ (A (R u v k) → B (R u v k)) := by
    rw [f _ (remEntry w u v k).le,t _ (remEntry w u v k).le]
    rw [imp_iff_not_or]
    simp [Q,Before,ne_eq]
  apply (eqv l).mp
  refine throughRecord pos u v (l+1) ?_ l ((w.discrete ..).mp le_rfl)
  intro k hk ih
  apply (eqv k).mpr
  refine step _ _ (H k hk) ?_
  rintro _ ⟨m,hm,rfl⟩
  exact (eqv m).mp (ih m hm)

def side (b : Bool) (i j : N) := if b then j else i
variable (w) in
def Diag (b : Bool) (t c d n : w.Num) :=
  ∀ s, s < n → (s ≠ 0 ∨ R c d s = t) ∧
    ∀ i, i < s+1 → ∀ j, j < s+1 → ∀ r, r < s+1 →
      s ≠ P (P i j) r ∨ R c d s = P (P (side b i j) (side b i j)) (R c d r)

theorem diagonal (b : Bool) (t n : N) : ∃ c d, Diag w b t c d n := by
  have pos : Unary w (fun n => ∃ c d, Diag w b t c d n) := by
    let r : Env w := fun _ => t
    have h := param r (by decide : 0 < 1)
    refine ⟨r,1,?_⟩
    unfold Diag
    iterate 2 apply Def.ex
    apply Def.loop Term.last.up.up
    apply Def.and
    · apply Def.or (Def.ne .last .zero)
      exact (Def.read Term.last.up.up Term.last.up .last h.up.up.up).congr (fun _ => eq_comm)
    apply Def.loop Term.last.succ
    apply Def.loop Term.last.up.succ
    apply Def.loop Term.last.up.up.succ
    apply Def.or (Def.ne Term.last.up.up.up (.pair (.pair Term.last.up.up Term.last.up) .last))
    simp_rw [show ∀ c d s i j r, R c d s = P (P (side b i j) (side b i j)) (R c d r) ↔
      ∃ y, y = R c d r ∧ P (P (side b i j) (side b i j)) y = R c d s from
        fun _ _ _ _ _ _ => by simp [eq_comm]]
    apply Def.ex
    apply Def.and (Def.read Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up .last)
    cases b
    · exact Def.read Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up.up.up.up
        (.pair (.pair Term.last.up.up.up Term.last.up.up.up) .last)
    exact Def.read Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up.up.up.up
      (.pair (.pair Term.last.up.up Term.last.up.up) .last)
  refine Positive.induction pos ⟨0,0,fun s h => ((w.nn s).not_gt h).elim⟩ ?_ n
  rintro s ⟨c,d,H⟩
  have choose : ∃ z, (s = 0 → z = t) ∧ ∀ i j r, s = P (P i j) r →
      z = P (P (side b i j) (side b i j)) (R c d r) := by
    by_cases h : ∃ i j r, s = P (P i j) r
    · obtain ⟨i,j,r,rfl⟩ := h
      refine ⟨P (P (side b i j) (side b i j)) (R c d r),
        fun e => ((lt_of_le_of_lt (w.nn _) (tailSmall ..)).ne' e).elim,?_⟩
      intro x y z e
      obtain ⟨f,rfl⟩ := pInj w e
      obtain ⟨rfl,rfl⟩ := pInj w f
      rfl
    exact ⟨t,fun _ => rfl,fun i j r e => (h ⟨i,j,r,e⟩).elim⟩
  obtain ⟨z,h,f⟩ := choose
  obtain ⟨C,D,e,g⟩ := push w c d s z
  refine ⟨C,D,?_⟩
  intro a ha
  rcases RMGraphs.below w ha with lt|rfl
  · rw [e a lt]
    refine ⟨(H a lt).1,?_⟩
    intro i hi j hj r hr
    rw [e r ((RMTables.ltNext.mp hr).trans_lt lt)]
    exact (H a lt).2 i hi j hj r hr
  rw [g]
  refine ⟨or_iff_not_imp_left.mpr (fun p => h (not_not.mp p)),?_⟩
  intro i _ j _ r _
  by_cases p : a = P (P i j) r
  · subst a
    rw [e r (tailSmall ..)]
    exact .inr (f i j r rfl)
  exact .inl p

variable {M C D Stack X Y Z : World.Num w}
theorem Diag.cons {b t i j r} (h : Diag w b t C D M) (p : P (P i j) r < M) :
    R C D (P (P i j) r) = P (P (side b i j) (side b i j)) (R C D r) := by
  have g := (pBound w (P i j) r)
  exact ((h _ p).2 i (RMTables.ltNext.mpr ((pBound w i j).1.trans g.1))
    j (RMTables.ltNext.mpr ((pBound w i j).2.trans g.1)) r
    (RMTables.ltNext.mpr g.2)).resolve_left (not_not.mpr rfl)

theorem nonemptyStack (i r : N) : P i r ≠ 0 :=
  ((w.nn r).trans_lt (tailSmall ..)).ne'

theorem combine (a : Recorded w (StackStep w false X) Stack)
    (b : Recorded w (StackStep w true Y) Stack) : Recorded w (MatchStep w true X Y) Stack := by
  have p : Unary w (Recorded w (StackStep w true Y)) :=
    ⟨fun _ => Y,1,Def.stack (param (fun _ => Y) (by decide : 0 < 1)) .last⟩
  let r : Env w := fun i => if i = 0 then X else Y
  have q : Unary w (Recorded w (MatchStep w true X Y)) :=
    ⟨r,2,Def.matchStack (param r (by decide : 0 < 2)) (param r (by decide : 1 < 2)) .last⟩
  refine transfer p q a ?_ b
  rintro f z (rfl|⟨i,j,u,rfl,l,t⟩) ih h
  · exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  rcases Recorded.casesLast (stackPersistent _ _) h with e|⟨i',j',u',e,k,g⟩
  · exact (nonemptyStack _ _ e).elim
  obtain ⟨ee,rfl⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w ee
  exact Recorded.one (matchPersistent _ _ _) (ih _ t g) fun _ a =>
    .inr ⟨_,_,_,rfl,.inr ⟨l,k,a⟩⟩

theorem incompatible (a : mat w true Stack X) (b : mat w false Stack X) : False := by
  have p : Unary w (mat w false · X) := by
    let r : Env w := fun _ => X
    have t := param r (by decide : 0 < 1)
    exact ⟨r,1,Def.matchStack t t .last⟩
  have q : Unary w (fun _ => (0:N) ≠ 0) := ⟨fun _ => 0,0,Def.ne .zero .zero⟩
  refine transfer p q a ?_ b rfl
  rintro f z (e|⟨i,j,u,rfl,e|⟨l,_,t⟩⟩) ih h
  · change z = 0 at e
    subst z
    rcases Recorded.casesLast (matchPersistent _ _ _) h with e|⟨i,j,r,e,_⟩
    · exact e
    exact (nonemptyStack _ _ e.symm).elim
  · exact e
  rcases Recorded.casesLast (matchPersistent _ _ _) h with e|⟨i',j',r,e,g⟩
  · exact e
  obtain ⟨ee,rfl⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w ee
  rcases g with g|⟨_,_,g⟩
  · change X = _ ∧ _ at g
    exact (l g.1).elim
  exact ih _ t g

theorem project {b t e} (d : Diag w b t C D M) (hs : Stack < M)
    (a : Recorded w (MatchStep w e X Y) Stack)
    (base : e = true → mat w true t (side b X Y)) :
    mat w e (R C D Stack) (side b X Y) := by
  let z := side b X Y
  let Q := fun s => M ≤ s ∨ ∃ u, u = R C D s ∧ mat w e u z
  have pos : Unary w Q := by
    let r : Env w := fun i => match i with | 0 => M | 1 => C | 2 => D | _ => z
    have h (k) (hk : k < 4) := param r hk
    refine ⟨r,4,?_⟩
    unfold Q
    apply Def.or (Def.le (h 0 (by decide)) .last)
    apply Def.ex
    exact Def.and (.read (h 1 (by decide)).up (h 2 (by decide)).up Term.last.up .last)
      (.matchStack (h 3 (by decide)).up (h 3 (by decide)).up .last)
  suffices Q Stack by
    obtain ⟨_,rfl,g⟩ := this.resolve_left hs.not_ge
    exact g
  refine onTrace pos a ?_
  intro p s h ih
  rcases le_or_gt M s with f|f
  · exact .inl f
  refine .inr ⟨_,rfl,?_⟩
  rcases h with h|⟨i,j,u,rfl,h⟩
  · cases e
    · exact (h rfl).elim
    change s = 0 at h
    subst s
    rw [((d _ f).1.resolve_left (not_not.mpr rfl))]
    exact base rfl
  rw [d.cons f]
  rcases h with h|⟨l,k,g⟩
  · cases e
    · change X = i ∧ Y = j at h
      obtain ⟨rfl,rfl⟩ := h
      exact Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩
    exact (h rfl).elim
  obtain ⟨_,rfl,H⟩ := (ih _ g).resolve_left ((tailSmall ..).trans f).not_ge
  have ne : z ≠ side b i j := by
    cases b
    · exact l
    · exact k
  exact Recorded.one (matchPersistent _ _ _) H fun _ g' => .inr ⟨_,_,_,rfl,.inr ⟨ne,ne,g'⟩⟩

variable {L U : Nat} {K A B E F G H : World.Num w}
variable (w) in
def UniqueArity (L : Nat) := ∀ i j a b, letterN w L i j a → letterN w L i j b → a = b

theorem arity {r : Env w} (h : S w r (RMModelData.languageP L 0)) : UniqueArity w L := by
  have v : View w r 0 (RMModelData.languageP L)
      (∀ c, memberN w L c → ∃ t i k, c = P t (P i k) ∧ (t = 0 ∨ t = 1) ∧
        ∀ j, letterN w L t i j → j = k) := by
    unfold RMModelData.languageP
    apply allV
    intro c
    apply impV (memV .var)
    apply exV
    intro t
    apply exV
    intro i
    apply exV
    intro k
    refine andV (eqV (((Value.var.up t).up i).up k)
      (((Value.var.up i).up k).pair ((Value.var.up k).pair .var)))
      (andV (orV (eqV ((Value.var.up i).up k) .zero) (eqV ((Value.var.up i).up k) .one)) ?_)
    apply allV
    intro j
    exact impV (memV ((((Value.var.up i).up k).up j).pair (((Value.var.up k).up j).pair .var)))
      (eqV .var (Value.var.up j))
  intro i j a b f g
  obtain ⟨t,x,k,e,_,p⟩ := v.mp h _ f
  obtain ⟨rfl,u⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w u
  exact (p _ g).symm

theorem nodeInj {m s a b n i j x y k : N}
    (e : nodeN w m s a b n = nodeN w i j x y k) :
    m = i ∧ s = j ∧ a = x ∧ b = y ∧ n = k := by
  obtain ⟨p,q⟩ := pInj w e
  obtain ⟨u,v⟩ := pInj w p
  obtain ⟨r,t⟩ := pInj w q
  exact ⟨u,v,(pInj w r).1,(pInj w r).2,t⟩

theorem impPair (x y : N) : impN w x y = P (Tg 5) (P x y) := by simp [tag,impN]
theorem diffTag {i j : Nat} {a b : N} (d : i ≠ j) (e : P (Tg i) a = P (Tg j) b) : False :=
  d (tagInj (pInj w e).1)
theorem atomInv {I : N} {n : N} (u : UniqueArity w L) (l : letterN w L 1 I n)
    (h0 : syn w L K 0 Stack (atomN w I A) 0) : syn w L K (Tg 2) Stack A n := by
  rcases (formEq L K _ _).mp h0 with ⟨i,_,a,_,n,_,e,g,t⟩|⟨a,_,b,_,e,t,h⟩|⟨a,_,e,t⟩|⟨a,_,b,_,e,t,h⟩|⟨i,_,a,_,e,t⟩
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    obtain rfl := u _ _ _ _ l g
    exact t
  · exact (diffTag (i := 2) (j := 3) (by decide) e).elim
  · exact (diffTag (i := 2) (j := 4) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 2) (j := 5) (by decide) e).elim
  · exact (diffTag (i := 2) (j := 6) (by decide) e).elim
theorem equalInv 
    (h0 : syn w L K 0 Stack (equalN w A B) 0) : syn w L K 1 Stack A 0 ∧ syn w L K 1 Stack B 0 := by
  rcases (formEq L K _ _).mp h0 with ⟨i,_,a,_,n,_,e,g,t⟩|⟨a,_,b,_,e,t,h⟩|⟨a,_,e,t⟩|⟨a,_,b,_,e,t,h⟩|⟨i,_,a,_,e,t⟩
  · exact (diffTag (i := 3) (j := 2) (by decide) e).elim
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact ⟨t,h⟩
  · exact (diffTag (i := 3) (j := 4) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 3) (j := 5) (by decide) e).elim
  · exact (diffTag (i := 3) (j := 6) (by decide) e).elim
theorem negInv 
    (h0 : syn w L K 0 Stack (negN w A) 0) : syn w L K 0 Stack A 0 := by
  rcases (formEq L K _ _).mp h0 with ⟨i,_,a,_,n,_,e,g,t⟩|⟨a,_,b,_,e,t,h⟩|⟨a,_,e,t⟩|⟨a,_,b,_,e,t,h⟩|⟨i,_,a,_,e,t⟩
  · exact (diffTag (i := 4) (j := 2) (by decide) e).elim
  · exact (diffTag (i := 4) (j := 3) (by decide) e).elim
  · obtain rfl := (pInj w e).2
    exact t
  · rw [impPair] at e
    exact (diffTag (i := 4) (j := 5) (by decide) e).elim
  · exact (diffTag (i := 4) (j := 6) (by decide) e).elim
theorem impInv 
    (h0 : syn w L K 0 Stack (impN w A B) 0) : syn w L K 0 Stack A 0 ∧ syn w L K 0 Stack B 0 := by
  rcases (formEq L K _ _).mp h0 with ⟨i,_,a,_,n,_,e,g,t⟩|⟨a,_,b,_,e,t,h⟩|⟨a,_,e,t⟩|⟨a,_,b,_,e,t,h⟩|⟨i,_,a,_,e,t⟩
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 2) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 3) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 4) (by decide) e).elim
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact ⟨t,h⟩
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 6) (by decide) e).elim
theorem allInv {I : N} 
    (h0 : syn w L K 0 Stack (allN w I A) 0) : syn w L K 0 (P (P I I) Stack) A 0 := by
  rcases (formEq L K _ _).mp h0 with ⟨i,_,a,_,n,_,e,g,t⟩|⟨a,_,b,_,e,t,h⟩|⟨a,_,e,t⟩|⟨a,_,b,_,e,t,h⟩|⟨i,_,a,_,e,t⟩
  · exact (diffTag (i := 6) (j := 2) (by decide) e).elim
  · exact (diffTag (i := 6) (j := 3) (by decide) e).elim
  · exact (diffTag (i := 6) (j := 4) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 6) (j := 5) (by decide) e).elim
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact t

theorem appInv {I n : N} (u : UniqueArity w L) (l : letterN w L 0 I n)
    (h : syn w L K 1 Stack (appN w I A) 0) : syn w L K (Tg 2) Stack A n := by
  rcases (termEq L K _ _).mp h with ⟨_,_,e,_⟩|⟨_,_,_,_,_,_,e,g,t⟩
  · exact (one_ne_zero (pInj w e).1).elim
  obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
  obtain rfl := u _ _ _ _ l g
  exact t

theorem consInv {n : N} (h : syn w L K (Tg 2) Stack (P A B) (n+1)) :
    syn w L K 1 Stack A 0 ∧ syn w L K (Tg 2) Stack B n := by
  rcases (listEq L K _ _ _).mp h with ⟨_,e⟩|⟨_,_,_,_,_,_,f,e,g,t⟩
  · exact (nonemptyStack _ _ e).elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  obtain rfl := add_right_cancel f
  exact ⟨g,t⟩

variable (w)
def Source (L : Nat) (k c d q : N) :=
  ∃ m s a b n, q = nodeN w m s a b n ∧ (m = Tg 2 ∨ n = 0) ∧
    (m = 0 ∨ m = 1 ∨ m = Tg 2) ∧ ∃ z, z = R c d s ∧ syn w L k m z a n

def Joint (L : Nat) (k x e f g h m s a b n : N) :=
  syn w L (k+1) m (R e f s) b n ∧
  Recorded w (SyntaxN w L unrestricted (some (x,varN w x))) (nodeN w m (R g h s) a b n)
def Target (L : Nat) (k x e f g h q : N) :=
  ∃ m s a b n, q = nodeN w m s a b n ∧ Joint w L k x e f g h m s a b n
variable {w}

theorem sourcePos (L : Nat) (k c d : N) : Unary w (Source w L k c d) := by
  let r : Env w := fun i => match i with | 0 => k | 1 => c | _ => d
  have t (i) (hi : i < 3) := param r hi
  refine ⟨r,3,?_⟩
  unfold Source
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.and (Def.or (.eq Term.last.up.up.up.up (.tag 2)) (.eq .last .zero))
  apply Def.and (Def.or (.eq Term.last.up.up.up.up .zero)
    (.or (.eq Term.last.up.up.up.up .one) (.eq Term.last.up.up.up.up (.tag 2))))
  apply Def.ex
  exact Def.and (.read (t 1 (by decide)).up.up.up.up.up.up (t 2 (by decide)).up.up.up.up.up.up
    Term.last.up.up.up.up .last)
    (.syntaxTrace false false (t 0 (by decide)).up.up.up.up.up.up .zero .zero
      (.node Term.last.up.up.up.up.up .last Term.last.up.up.up Term.last.up.up.up Term.last.up))

theorem targetPos (L : Nat) (k x e f g h : N) : Unary w (Target w L k x e f g h) := by
  let r : Env w := fun i => match i with
    | 0 => k | 1 => x | 2 => e | 3 => f | 4 => g | _ => h
  have t (i) (hi : i < 6) := (param r hi).up.up.up.up.up
  refine ⟨r,6,?_⟩
  unfold Target Joint
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  simp_rw [show ∀ m s a b n, syn w L (k+1) m (R e f s) b n ∧
      Recorded w (SyntaxN w L unrestricted (some (x,varN w x))) (nodeN w m (R g h s) a b n) ↔
      (∃ y, y = R e f s ∧ syn w L (k+1) m y b n) ∧
      (∃ y, y = R g h s ∧ Recorded w (SyntaxN w L unrestricted (some (x,varN w x)))
        (nodeN w m y a b n)) from fun _ _ _ _ _ => by simp]
  apply Def.and
  · apply Def.ex
    exact Def.and (.read (t 2 (by decide)).up (t 3 (by decide)).up Term.last.up.up.up.up .last)
      (.syntaxTrace false false (t 0 (by decide)).up.succ .zero .zero
        (.node Term.last.up.up.up.up.up .last Term.last.up.up Term.last.up.up Term.last.up))
  apply Def.ex
  exact Def.and (.read (t 4 (by decide)).up (t 5 (by decide)).up Term.last.up.up.up.up .last)
    (.syntaxTrace true true .zero (t 1 (by decide)).up (.pair .zero (t 1 (by decide)).up)
      (.node Term.last.up.up.up.up.up .last Term.last.up.up.up Term.last.up.up Term.last.up))

theorem Target.get {m s a b n : N}
    (h : Target w L K X E F G H (nodeN w m s a b n)) : Joint w L K X E F G H m s a b n := by
  obtain ⟨_,_,_,_,_,e,p⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
  exact p

abbrev SubRule (w : World) (L : Nat) (x k : w.Num) :=
  SyntaxN w L unrestricted (some (x,varN w k))

theorem capture (p : Recorded w (SubRule w L X K) (nodeN w (Tg 3) Stack (varN w K) (varN w K) 0)) :
    Recorded w (StackStep w true K) Stack := by
  obtain ⟨_,_,_,_,_,e,q⟩ := Recorded.casesLast syntaxPersistent p
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
  rcases q with ⟨e,_⟩|⟨_,q⟩|⟨e|e,_⟩
  · exact (tag_ne 2 e).elim
  · rcases q with ⟨i,f,⟨_,_,h⟩|⟨g,_⟩⟩|⟨_,_,_,_,_,f,_⟩
    · obtain rfl := (pInj w f).2
      exact h
    · exact absurd (tagInj (g.trans tagOne.symm)) (by decide)
    exact (zero_ne_one (pInj w f).1).elim
  · exact absurd (tagInj e) (by decide)
  exact absurd (tagInj e) (by decide)

theorem boundJoint {i j : N} (d : Diag w true 0 E F M)
    (t : SuffixTable w (P (P X K) 0) G H M) (hs : Stack < M)
    (q : Recorded w (MatchStep w false i j) Stack) :
    Joint w L K X E F G H 1 Stack (varN w i) (varN w j) 0 := by
  have a := project d hs q (by simp)
  have b := suffixMatch (f := false) t q hs (by simp) (by simp)
  exact ⟨Recorded.zero syntaxPersistent fun _ =>
    ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨j,rfl,.inr ⟨rfl,.inl ⟨j,rfl,a⟩⟩⟩⟩)⟩,
    Recorded.zero syntaxPersistent fun _ =>
    ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inl ⟨j,rfl,b⟩⟩⟩⟩)⟩⟩

theorem freeTail {i j k : N} (a : i ≠ j) (b : i ≠ k) :
    mat w true (P (P j k) 0) i :=
  Recorded.one (matchPersistent _ _ _) (Recorded.zero (matchPersistent true i i)
    (x := (0:N)) fun _ => .inl rfl) fun _ p => .inr ⟨j,k,0,rfl,.inr ⟨a,b,p⟩⟩

theorem freeJoint {i j : N} (d : Diag w true 0 E F M)
    (t : SuffixTable w (P (P X K) 0) G H M) (hs : Stack < M)
    (q : Recorded w (MatchStep w true i j) Stack)
    (cases : (i = X ∧ j = K) ∨ (i ≠ X ∧ i = j ∧ i < K)) :
    Joint w L K X E F G H 1 Stack (varN w i) (varN w j) 0 := by
  have a := project d hs q (fun _ => Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl)
  have l : j < K+1 := by
    apply RMTables.ltNext.mpr
    rcases cases with ⟨_,rfl⟩|⟨_,rfl,f⟩
    · exact le_rfl
    exact f.le
  refine ⟨Recorded.zero syntaxPersistent fun _ =>
    ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨j,rfl,.inr ⟨rfl,.inr ⟨l,rfl,a⟩⟩⟩⟩)⟩,?_⟩
  rcases cases with ⟨rfl,rfl⟩|⟨ne,rfl,f⟩
  · have b := suffixMatch (f := false) t q hs (fun _ => Recorded.zero
      (matchPersistent _ _ _) fun _ => .inr ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩) (by simp)
    exact Recorded.zero syntaxPersistent fun _ =>
      ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inl ⟨j,rfl,b⟩⟩⟩⟩)⟩
  have b := suffixMatch (f := true) t q hs (fun _ => freeTail ne f.ne) (by simp)
  exact Recorded.zero syntaxPersistent fun _ =>
    ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨ne,rfl,b⟩⟩⟩⟩⟩)⟩

/-- Synchronize a substitution line with the check on its source.
The left diagonal adds the original binder, the right diagonal checks
the output with the fresh slot available, and the suffix pairs the
two outer binders. The latter turns each inserted occurrence into a
bound match. Inner binders keep priority on all three stacks. -/
theorem rebuild (unique : UniqueArity w L)
    (left : Diag w false (P (P X X) 0) C D M)
    (right : Diag w true 0 E F M) (tail : SuffixTable w (P (P X K) 0) G H M)
    {p : N → Prop} {q : N} (rule : SubRule w L X K p q)
    (prior : ∀ y, p y → y < M ∧ Recorded w (SubRule w L X K) y)
    (small : q < M)
    (ih : ∀ y, p y → Source w L K C D y → Target w L K X E F G H y)
    (src : Source w L K C D q) : Target w L K X E F G H q := by
  have rec0 {s a b} (f : p (nodeN w 0 s a b 0)) (h : syn w L K 0 (R C D s) a 0) :=
    (ih _ f ⟨0,s,a,b,0,rfl,.inr rfl,.inl rfl,_,rfl,h⟩).get
  have rec1 {s a b} (f : p (nodeN w 1 s a b 0)) (h : syn w L K 1 (R C D s) a 0) :=
    (ih _ f ⟨1,s,a,b,0,rfl,.inr rfl,.inr (.inl rfl),_,rfl,h⟩).get
  have rec2 {s a b n} (f : p (nodeN w (Tg 2) s a b n))
      (h : syn w L K (Tg 2) (R C D s) a n) :=
    (ih _ f ⟨_,s,a,b,n,rfl,.inl rfl,.inr (.inr rfl),_,rfl,h⟩).get
  obtain ⟨m,s,a,b,n,rfl,h⟩ := rule
  obtain ⟨_,_,_,_,_,eqn,len,mode,_,rfl,src⟩ := src
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj eqn
  have hs := nodeBound.trans_lt small
  refine ⟨_,_,_,_,_,rfl,?_⟩
  rcases h with ⟨rfl,h⟩|⟨m',h⟩|⟨m',h⟩
  · obtain rfl := len.resolve_left (Ne.symm (tag_ne 1))
    rcases h with ⟨i,l,u,v,g,rfl,rfl,r⟩|⟨u,v,c,d,rfl,rfl,r,t⟩|⟨u,v,rfl,rfl,r⟩|
      ⟨u,v,c,d,rfl,rfl,r,t⟩|⟨i,j,u,v,rfl,rfl,r⟩
    · obtain ⟨a,b⟩ := rec2 r (atomInv unique g src)
      exact ⟨Recorded.one syntaxPersistent a fun _ z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inl ⟨i,l,v,v,g,rfl,rfl,z⟩⟩⟩,
        Recorded.one syntaxPersistent b fun _ z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inl ⟨i,l,u,v,g,rfl,rfl,z⟩⟩⟩⟩
    · obtain ⟨a,b⟩ := equalInv src
      obtain ⟨a1,a2⟩ := rec1 r a
      obtain ⟨b1,b2⟩ := rec1 t b
      exact ⟨Recorded.two syntaxPersistent a1 b1 fun _ y z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨c,d,c,d,rfl,rfl,y,z⟩)⟩⟩,
        Recorded.two syntaxPersistent a2 b2 fun _ y z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨u,v,c,d,rfl,rfl,y,z⟩)⟩⟩⟩
    · obtain ⟨a,b⟩ := rec0 r (negInv src)
      exact ⟨Recorded.one syntaxPersistent a fun _ z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨v,v,rfl,rfl,z⟩))⟩⟩,
        Recorded.one syntaxPersistent b fun _ z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨u,v,rfl,rfl,z⟩))⟩⟩⟩
    · obtain ⟨a,b⟩ := impInv src
      obtain ⟨a1,a2⟩ := rec0 r a
      obtain ⟨b1,b2⟩ := rec0 t b
      exact ⟨Recorded.two syntaxPersistent a1 b1 fun _ y z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨c,d,c,d,rfl,rfl,y,z⟩)))⟩⟩,
        Recorded.two syntaxPersistent a2 b2 fun _ y z =>
        ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨u,v,c,d,rfl,rfl,y,z⟩)))⟩⟩⟩
    have ht := nodeBound.trans_lt (prior _ r).1
    have z := allInv src
    have zz : syn w L K 0 (R C D (P (P i j) s)) u 0 := by rw [left.cons ht]; exact z
    obtain ⟨a,b⟩ := rec0 r zz
    rw [right.cons ht] at a
    rw [tail.cons ht] at b
    exact ⟨Recorded.one syntaxPersistent a fun _ y =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨j,j,v,v,rfl,rfl,y⟩)))⟩⟩,
      Recorded.one syntaxPersistent b fun _ y =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨i,j,u,v,rfl,rfl,y⟩)))⟩⟩⟩
  · rcases m' with rfl|rfl
    case inr =>
      rcases mode with g|g|g
      · exact (tag_ne 2 g).elim
      · exact absurd (tagInj (g.trans tagOne.symm)) (by decide)
      exact absurd (tagInj g) (by decide)
    obtain rfl := len.resolve_left (fun g => absurd (tagInj (tagOne.trans g)) (by decide))
    rcases h with ⟨i,rfl,g⟩|⟨i,l,u,v,g,rfl,rfl,r⟩
    · rcases g with ⟨e,_⟩|⟨_,⟨j,rfl,z⟩|⟨_,g⟩⟩
      · exact absurd (tagInj (tagOne.trans e)) (by decide)
      · exact boundJoint right tail hs z
      rcases g with ⟨rfl,z,rfl,f⟩|⟨ne,rfl,z⟩
      · exact freeJoint right tail hs (combine z (capture (prior _ f).2)) (.inl ⟨rfl,rfl⟩)
      have low : i < K := by
        rcases (termEq L K _ _).mp src with ⟨j,_,e,g⟩|⟨_,_,_,_,_,_,e,_⟩
        · obtain rfl := (pInj w e).2
          rcases g with b|g
          · exact (incompatible (project left hs z (fun _ => freeTail ne ne)) b).elim
          exact g.1
        exact (zero_ne_one (pInj w e).1).elim
      exact freeJoint right tail hs z (.inr ⟨ne,rfl,low⟩)
    rw [← tagTwo] at r
    obtain ⟨a,b⟩ := rec2 r (appInv unique g src)
    rw [tagTwo] at a b
    exact ⟨Recorded.one syntaxPersistent a fun _ y =>
      ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨i,l,v,v,g,rfl,rfl,y⟩⟩)⟩,
      Recorded.one syntaxPersistent b fun _ y =>
      ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨i,l,u,v,g,rfl,rfl,y⟩⟩)⟩⟩
  rcases m' with rfl|rfl
  case inr =>
    rcases mode with g|g|g
    · exact (tag_ne 3 g).elim
    · exact absurd (tagInj (g.trans tagOne.symm)) (by decide)
    exact absurd (tagInj g) (by decide)
  rcases h with ⟨rfl,rfl,rfl⟩|⟨l,i,j,u,v,r,e,rfl,rfl,rfl,t,f⟩
  · constructor <;> exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
  have er : r = 1 := add_right_cancel (e.symm.trans tagTwo)
  subst r
  obtain ⟨a,b⟩ := consInv src
  obtain ⟨a1,a2⟩ := rec1 t a
  obtain ⟨b1,b2⟩ := rec2 f b
  exact ⟨Recorded.two syntaxPersistent a1 b1 fun _ y z =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨l,j,j,v,v,1,e,rfl,rfl,rfl,y,z⟩⟩)⟩,
    Recorded.two syntaxPersistent a2 b2 fun _ y z =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨l,i,j,u,v,1,e,rfl,rfl,rfl,y,z⟩⟩)⟩⟩

/-- Rebinding the instance gives an allowed variant of the original
universal negation under identity substitution. This orientation lets
equality replacement transfer a proof back to the original code. -/
theorem freshBody (u : UniqueArity w L)
    (h : FormN w L K (negN w (allN w X (negN w A))))
    (g : InstN w L X (varN w K) A B) :
    FormN w L (K+1) B ∧
    InstN w L X (varN w X) (allN w X (negN w A)) (allN w K (negN w B)) := by
  obtain ⟨b,d,l,last,src⟩ := g
  obtain ⟨c,d',left⟩ := diagonal false (P (P X X) 0) (b+1)
  obtain ⟨e,f,right⟩ := diagonal true (0:N) (b+1)
  obtain ⟨g,h',tail⟩ := suffixTable (P (P X K) 0) (b+1)
  let rule : Rule w := fun p q => SubRule w L X K p q ∧
    (∀ y, p y → y < b+1 ∧ Recorded w (SubRule w L X K) y) ∧ q < b+1
  have bound (i) : R b d i < b+1 := RMTables.ltNext.mpr (remEntry w b d i).le
  have recd : Recorded w rule (nodeN w 0 0 A B 0) := by
    refine ⟨b,d,l,last,?_⟩
    intro i hi
    refine ⟨src i hi,?_,bound i⟩
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨bound j,Record.get src (hj.trans hi)⟩
  have z := RMTables.ltNext.mpr (w.nn b)
  have a : syn w L K 0 (P (P X X) 0) A 0 := negInv (allInv (negInv h))
  have input : Source w L K c d' (nodeN w 0 0 A B 0) :=
    ⟨0,0,A,B,0,rfl,.inr rfl,.inl rfl,_,((left 0 z).1.resolve_left (not_not.mpr rfl)).symm,a⟩
  have out := transfer (sourcePos L K c d') (targetPos L K X e f g h') recd
    (fun _ _ H => rebuild u left right tail H.1 H.2.1 H.2.2) input
  obtain ⟨v,y⟩ := out.get
  rw [(right 0 z).1.resolve_left (not_not.mpr rfl)] at v
  rw [tail.nil z] at y
  have ny : Recorded w (SubRule w L X X)
      (nodeN w 0 (P (P X K) 0) (negN w A) (negN w B) 0) :=
    Recorded.one syntaxPersistent y fun _ p =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨A,B,rfl,rfl,p⟩))⟩⟩
  exact ⟨v,Recorded.one syntaxPersistent ny fun _ p =>
    ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨X,K,_,_,rfl,rfl,p⟩)))⟩⟩⟩

/-- From a refutation of the conjunction, generalize under the old
commitment. Its arity excludes the newly bound free variable. -/
theorem generalizeRefutation (a : FormN w L K A) (b : FormN w L (K+1) B)
    (p : Provable w L U (negN w (andN w A B))) :
    Provable w L U (impN w A (allN w K (negN w B))) := by
  rw [andCode] at p
  have nb : FormN w L (K+1) (negN w B) := CheckN.neg b
  have f : FormN w L (K+1) (impN w A (negN w B)) :=
    CheckN.imp (a.weaken ((w.discrete K (K+1)).mp le_rfl).le) nb
  have line : FromLine w L (negN w (negN w (impN w A (negN w B)))) (impN w A (negN w B)) :=
    FromLine.undn (.inl rfl) f.openFormula
  have g := (line.apply p).gen f.bind.openFormula
  have r := a.openFormula.imp nb.bind.openFormula
  exact Provable.mp (Recorded.zero hilbertPersistent fun _ =>
    ⟨g.checked.imp r,.inr (.inr (.inr (.inl ⟨K,A,negN w B,
      CheckN.mono a (fun _ h => h.ne),rfl⟩)))⟩) g r

def Cons (w : World) (L U : Nat) (k a : w.Num) :=
  FormN w L k a ∧ BelongsN w U true k a

theorem freshConsistent (u : UniqueArity w L) (t : TheoryN w L U)
    (a : Cons w L U K A) (h : FormN w L K (negN w (allN w X (negN w Y))))
    (inst : InstN w L X (varN w K) Y B)
    (p : forces w U K A (negN w (allN w X (negN w Y)))) :
    Cons w L U (K+1) (andN w A B) := by
  obtain ⟨b,alpha⟩ := freshBody u h inst
  have ab : FormN w L (K+1) (andN w A B) :=
    CheckN.conj (a.1.weaken ((w.discrete K (K+1)).mp le_rfl).le) b
  refine ⟨ab,(t.consistency ab).mpr ?_⟩
  intro ref
  have same : OpenFormula w L (equalN w (varN w X) (varN w X)) :=
    Recorded.one syntaxPersistent (variableTerm L X) fun _ z =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,z,z⟩)⟩⟩
  have old := CheckN.negInv h.openFormula
  have nb : FormN w L (K+1) (negN w B) := CheckN.neg b
  have q := Provable.replaceUnder a.1.openFormula same nb.bind.openFormula old alpha
    (CheckN.idInst old X) (Provable.under a.1.openFormula (Provable.refl same))
    (generalizeRefutation a.1 b ref)
  exact (t.consistency a.1).mp a.2 (Provable.refute a.1.openFormula old q
    ((t.generalization.imp a.1 h).mp p))

variable (w) in
def Law (L U : Nat) := ∀ k a, FormN w L k a →
  (Cons w L U k a → Cons w L U (k+1) a) ∧
  ∀ x y, FormN w L k (negN w (allN w x (negN w y))) →
    (∀ t c, CheckN w L unrestricted 1 t ∧ InstN w L x t y c ∧
      FormN w L k c ∧ forces w U k a c → forces w U k a (negN w (allN w x (negN w y)))) ∧
    (∀ c, InstN w L x (varN w k) y c ∧ Cons w L U k a ∧
      forces w U k a (negN w (allN w x (negN w y))) → Cons w L U (k+1) (andN w a c))

theorem law (u : UniqueArity w L) (t : TheoryN w L U) : Law w L U := by
  intro k a f
  constructor
  · intro c
    have b := f.weaken ((w.discrete k (k+1)).mp le_rfl).le
    exact ⟨b,(t.consistency b).mpr ((t.consistency f).mp c.2)⟩
  intro x y h
  constructor
  · rintro z c ⟨g,i,b,p⟩
    exact t.generalization.witness f g i b h p
  rintro c ⟨i,b,p⟩
  exact freshConsistent u t b h i p

theorem consV {r : Env w} {n : Nat} {a b : Tm} (i : Value w r n a K) (j : Value w r n b A) :
    View w r n (RMModelData.consistentP L U a b) (Cons w L U K A) :=
  andV (formV i j) (belongsV i j)

theorem witnesses_conditional : Expected.witnesses := by
  intro L T
  apply prove
  intro W env
  apply (sImp W env _ _).mpr
  intro h
  obtain ⟨lang,t⟩ := (theoryV (w := W) (r := env) (n := 0) (L := L) (T := T)).mp h
  refine discharge (Q := Law W L T) ?_ (law (arity lang) t)
  unfold Law
  apply allV
  intro k
  apply allV
  intro a
  apply impV (formV (Value.var.up a) .var)
  apply andV (impV (consV (Value.var.up a) .var) (consV (Value.var.up a).succ .var))
  apply allV
  intro x
  apply allV
  intro y
  have vk := (((Value.var (w := W) (r := env) (n := 0) (x := k)).up a).up x).up y
  apply impV (formV (((Value.var.up a).up x).up y) ((Value.var.up y).all Value.var.neg).neg)
  apply andV
  · apply allV
    intro z
    apply allV
    intro c
    exact impV (andV (checkedV anyV .one (Value.var.up c))
      (andV (instV (((Value.var.up y).up z).up c) (Value.var.up c) ((Value.var.up z).up c) .var)
        (andV (formV ((vk.up z).up c) .var)
          (impliesV ((vk.up z).up c) ((((Value.var.up x).up y).up z).up c) .var))))
      (impliesV ((vk.up z).up c) ((((Value.var.up x).up y).up z).up c)
        ((((Value.var.up y).up z).up c).all ((Value.var.up z).up c).neg).neg)
  apply allV
  intro c
  exact impV (andV (instV ((Value.var.up y).up c) (vk.up c).variableCode (Value.var.up c) .var)
    (andV (consV (vk.up c) (((Value.var.up x).up y).up c))
      (impliesV (vk.up c) (((Value.var.up x).up y).up c)
        (((Value.var.up y).up c).all (Value.var.up c).neg).neg)))
    (consV (vk.up c).succ (conjV (((Value.var.up x).up y).up c) .var))

end
end PC2D1.FND05.RMSyntax.Witness

theorem _root_.«PC2D1».«FND05».«RMSyntax».«Witness».«witnesses» : _root_.«PC2D1».«FND05».«RMSyntax».«Witness».«Expected».«witnesses» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«Witness».«witnesses_conditional»
