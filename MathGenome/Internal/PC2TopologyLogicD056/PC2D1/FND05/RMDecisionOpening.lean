import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntax
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMDecisionOpening

namespace PC2D1.FND05.RMDecisionOpening
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMSyntax Bridge Bridge.Positive Parsing Witness
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {w : World}
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w
local notation "Tg" => tag w

def key (w : World) (i j k a b : w.Num) :=
  pairN w (pairN w (pairN w i j) a) (pairN w (pairN w j k) b)

theorem parts {i j k a b : N} :
    i ≤ key w i j k a b ∧ j ≤ key w i j k a b ∧ k ≤ key w i j k a b ∧
    a ≤ key w i j k a b ∧ b ≤ key w i j k a b ∧ P a b < key w i j k a b := by
  have l := (pBound w (P (P i j) a) (P (P j k) b)).1
  have r := (pBound w (P (P i j) a) (P (P j k) b)).2
  have u := (pBound ..).1.trans l
  have v := (pBound ..).1.trans r
  have h := tailSmall (P i j) a
  have g := tailSmall (P j k) b
  exact ⟨(pBound ..).1.trans u,(pBound ..).2.trans u,(pBound ..).2.trans v,
    h.le.trans l,g.le.trans r,add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt (mul_le_mul (add_le_add h.le g.le) (add_le_add h.le g.le)
        (w.nn _) (w.nn _)) h) le_rfl⟩

/- The table is indexed by a pair of stacks. It drops the outer binder
pair when the second stack ends, and composes corresponding inner pairs.
Only the entries reachable by link will be used. -/
variable (w) in
def Merge (c d n : w.Num) :=
  ∀ z, z < n → ∃ t, t = R c d z ∧
    (∀ i, i < z+1 → ∀ j, j < z+1 → z ≠ P (P (P i j) 0) 0 ∨ t = 0) ∧
    ∀ i, i < z+1 → ∀ j, j < z+1 → ∀ k, k < z+1 → ∀ a, a < z+1 → ∀ b, b < z+1 →
      z ≠ key w i j k a b ∨ ∃ u, u = R c d (P a b) ∧ t = P (P i k) u

theorem mergeTable (n : N) : ∃ c d, Merge w c d n := by
  have pos : Unary w (fun n => ∃ c d, Merge w c d n) := by
    refine ⟨fun _ => 0,0,?_⟩
    unfold Merge key
    iterate 2 apply Def.ex
    apply Def.loop Term.last.up.up
    apply Def.ex
    apply Def.and (Def.read Term.last.up.up.up Term.last.up.up Term.last.up .last)
    apply Def.and
    · apply Def.loop Term.last.up.succ
      apply Def.loop Term.last.up.up.succ
      exact Def.or (.ne Term.last.up.up.up (.pair (.pair (.pair Term.last.up .last) .zero) .zero))
        (.eq Term.last.up.up .zero)
    apply Def.loop Term.last.up.succ
    apply Def.loop Term.last.up.up.succ
    apply Def.loop Term.last.up.up.up.succ
    apply Def.loop Term.last.up.up.up.up.succ
    apply Def.loop Term.last.up.up.up.up.up.succ
    apply Def.or (Def.ne Term.last.up.up.up.up.up.up
      (.pair (.pair (.pair Term.last.up.up.up.up Term.last.up.up.up) Term.last.up)
        (.pair (.pair Term.last.up.up.up Term.last.up.up) .last)))
    apply Def.ex
    exact Def.and (.read Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up
      (.pair Term.last.up.up Term.last.up) .last)
      (.eq Term.last.up.up.up.up.up.up (.pair (.pair Term.last.up.up.up.up.up Term.last.up.up.up) .last))
  refine Positive.induction pos ⟨0,0,fun z h => ((w.nn z).not_gt h).elim⟩ ?_ n
  rintro z ⟨c,d,H⟩
  have pick : ∃ t, (∀ i j, z = P (P (P i j) 0) 0 → t = 0) ∧
      ∀ i j k a b, z = key w i j k a b → t = P (P i k) (R c d (P a b)) := by
    by_cases h : ∃ i j k a b, z = key w i j k a b
    · obtain ⟨i,j,k,a,b,rfl⟩ := h
      refine ⟨P (P i k) (R c d (P a b)),fun _ _ e => (nonemptyStack _ _ (pInj w e).2).elim,?_⟩
      intro i' j' k' a' b' e
      obtain ⟨l,r⟩ := pInj w e
      obtain ⟨l,rfl⟩ := pInj w l
      obtain ⟨r,rfl⟩ := pInj w r
      exact congrArg (fun x => P x (R c d (P a b))) (congrArg₂ (pairN w) (pInj w (pInj w l).1).1 (pInj w (pInj w r).1).2)
    exact ⟨0,fun _ _ _ => rfl,fun i j k a b e => (h ⟨i,j,k,a,b,e⟩).elim⟩
  obtain ⟨t,f,g⟩ := pick
  obtain ⟨u,v,e,p⟩ := push w c d z t
  refine ⟨u,v,?_⟩
  intro q hq
  rcases RMGraphs.below w hq with h|rfl
  · obtain ⟨r,hr,l,m⟩ := H q h
    refine ⟨r,hr.trans (e q h).symm,l,?_⟩
    intro i hi j hj k hk a ha b hb
    rcases m i hi j hj k hk a ha b hb with ne|⟨s,hs,rfl⟩
    · exact .inl ne
    by_cases eq : q = key w i j k a b
    · subst q
      exact .inr ⟨s,hs.trans (e _ (parts.2.2.2.2.2.trans h)).symm,rfl⟩
    exact .inl eq
  refine ⟨t,p.symm,fun i _ j _ => or_iff_not_imp_left.mpr (fun h => f i j (not_not.mp h)),?_⟩
  intro i _ j _ k _ a _ b _
  by_cases eq : q = key w i j k a b
  · subst q
    exact .inr ⟨_,(e _ parts.2.2.2.2.2).symm,g i j k a b rfl⟩
  exact .inl eq

variable {A B X Y S' M U V I J K : World.Num w} {L : Nat}
theorem Merge.base (h : Merge w U V M) (p : P (P (P X Y) 0) 0 < M) :
    R U V (P (P (P X Y) 0) 0) = 0 := by
  obtain ⟨_,rfl,f,_⟩ := h _ p
  have g := (pBound ..).1.trans (pBound w (P (P X Y) 0) 0).1
  exact (f X (RMTables.ltNext.mpr ((pBound ..).1.trans g)) Y
    (RMTables.ltNext.mpr ((pBound ..).2.trans g))).resolve_left (not_not.mpr rfl)

theorem Merge.cons (h : Merge w U V M) (p : key w I J K A B < M) :
    R U V (key w I J K A B) = P (P I K) (R U V (P A B)) := by
  obtain ⟨_,rfl,_,f⟩ := h _ p
  obtain ⟨i,j,k,a,b,_⟩ := parts (w := w) (i := I) (j := J) (k := K) (a := A) (b := B)
  obtain ⟨_,rfl,g⟩ := (f I (RMTables.ltNext.mpr i) J (RMTables.ltNext.mpr j)
    K (RMTables.ltNext.mpr k) A (RMTables.ltNext.mpr a) B (RMTables.ltNext.mpr b)).resolve_left
      (not_not.mpr rfl)
  exact g

variable (w) in
def link (x y : w.Num) : Rule w := fun p q =>
  q = P (P (P x y) 0) 0 ∨ ∃ i j k a b, q = key w i j k a b ∧ p (P a b)

theorem persistent : Persistent w (link w X Y) := by
  rintro p q f z (e|⟨i,j,k,a,b,e,g⟩)
  · exact .inl e
  exact .inr ⟨i,j,k,a,b,e,f _ g⟩

variable {ι : Type} {Γ : Context w ι} {f g h t u : ι → World.Num w}
theorem linkDef (x : Term Γ f) (y : Term Γ g) (z : Term Γ h) :
    Def Γ (fun i => Recorded w (link w (f i) (g i)) (h i)) := by
  apply Def.recorded z
  unfold link key
  apply Def.or (Def.eq .last (.pair (.pair (.pair x.up.up.up.up.up y.up.up.up.up.up) .zero) .zero))
  iterate 5 apply Def.ex
  exact Def.and (.eq Term.last.up.up.up.up.up
    (.pair (.pair (.pair Term.last.up.up.up.up Term.last.up.up.up) Term.last.up)
      (.pair (.pair Term.last.up.up.up Term.last.up.up) .last)))
    (.before Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up
      Term.last.up.up.up.up.up.up (.pair Term.last.up .last))

variable (w) in
def Var (x s a i j : w.Num) :=
  Recorded w (MatchStep w false i j) a ∨
    ((i = x ∧ j = s) ∨ (i ≠ x ∧ j = i)) ∧ Recorded w (MatchStep w true i j) a

theorem varDef (x : Term Γ f) (s : Term Γ g) (a : Term Γ h) (l : Term Γ t) (r : Term Γ u) :
    Def Γ (fun i => Var w (f i) (g i) (h i) (t i) (u i)) :=
  Def.or (.matchStack l r a) (.and (.or (.and (.eq l x) (.eq r s)) (.and (.ne l x) (.eq r l)))
    (.matchStack l r a))

theorem varCons {i j : N} (h : Var w X S' (P (P i j) A) I J) :
    (I = i ∧ J = j) ∨ (I ≠ i ∧ J ≠ j ∧ Var w X S' A I J) := by
  rcases h with h|⟨g,h⟩
  · rcases Recorded.casesLast (matchPersistent _ _ _) h with e|⟨_,_,_,e,f⟩
    · exact (e rfl).elim
    obtain ⟨ee,rfl⟩ := pInj w e
    obtain ⟨rfl,rfl⟩ := pInj w ee
    rcases f with f|⟨a,b,c⟩
    · exact .inl f
    exact .inr ⟨a,b,.inl c⟩
  rcases Recorded.casesLast (matchPersistent _ _ _) h with e|⟨_,_,_,e,f⟩
  · exact (nonemptyStack _ _ e).elim
  obtain ⟨ee,rfl⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w ee
  rcases f with f|⟨a,b,c⟩
  · exact (f rfl).elim
  exact .inr ⟨a,b,.inr ⟨g,c⟩⟩

theorem varNil (h : Var w X S' 0 I J) :
    (I = X ∧ J = S') ∨ (I ≠ X ∧ J = I) := by
  rcases h with h|h
  · rcases Recorded.casesLast (matchPersistent _ _ _) h with e|⟨_,_,_,e,_⟩
    · exact (e rfl).elim
    exact (nonemptyStack _ _ e.symm).elim
  exact h.1

/-- At a shared inner binder the middle name must match on both sides
or skip on both sides. At the outer pair the second comparison supplies
the capture check for the replacement variable. -/
theorem composeVar (tab : Merge w U V M) (lt : P A B < M)
    (r : Recorded w (link w X Y) (P A B))
    (a : Var w 0 0 A I J) (b : Var w Y S' B J K) :
    Var w X S' (R U V (P A B)) I K := by
  let src := fun z => z < M ∧ ∃ l m, z = P l m ∧ Var w 0 0 l I J ∧ Var w Y S' m J K
  let dst := fun z => ∃ m, m = R U V z ∧ Var w X S' m I K
  have p : Unary w src := by
    let e : Env w := fun i => match i with
      | 0 => M | 1 => I | 2 => J | 3 => K | 4 => Y | _ => S'
    have d i (h : i < 6) := (param e h).up.up
    refine ⟨e,6,?_⟩
    unfold src
    apply Def.and (Def.lt .last (param e (by decide : 0 < 6)))
    iterate 2 apply Def.ex
    exact Def.and (.eq Term.last.up.up (.pair Term.last.up .last))
      (.and (varDef .zero .zero Term.last.up (d 1 (by decide)) (d 2 (by decide)))
        (varDef (d 4 (by decide)) (d 5 (by decide)) .last (d 2 (by decide)) (d 3 (by decide))))
  have q : Unary w dst := by
    let e : Env w := fun i => match i with
      | 0 => U | 1 => V | 2 => X | 3 => S' | 4 => I | _ => K
    have d i (h : i < 6) := (param e h).up
    refine ⟨e,6,?_⟩
    unfold dst
    apply Def.ex
    exact Def.and (.read (d 0 (by decide)) (d 1 (by decide)) Term.last.up .last)
      (varDef (d 2 (by decide)) (d 3 (by decide)) .last (d 4 (by decide)) (d 5 (by decide)))
  suffices dst (P A B) by simpa [dst] using this
  refine transfer p q r ?_ ⟨lt,A,B,rfl,a,b⟩
  rintro f z rule ih ⟨hz,l,m,rfl,g,h⟩
  refine ⟨_,rfl,?_⟩
  rcases rule with e|⟨i,j,k,u,v,e,t⟩
  · obtain ⟨rfl,rfl⟩ := pInj w e
    rw [tab.base hz]
    refine .inr ⟨?_,Recorded.zero (matchPersistent _ _ _) (fun _ => .inl rfl)⟩
    rcases varCons g with ⟨rfl,rfl⟩|⟨ne,nf,f⟩
    · exact .inl ⟨rfl,((varNil h).resolve_right (fun z => z.1 rfl)).2⟩
    have eq : J = I := by
      rcases varNil f with ⟨rfl,rfl⟩|⟨_,e⟩ <;> first | rfl | exact e
    exact .inr ⟨ne,((varNil h).resolve_left (fun z => nf z.1)).2.trans eq⟩
  obtain ⟨rfl,rfl⟩ := pInj w e
  rw [e,tab.cons (show key w i j k u v < M from hz)]
  rcases varCons g with ⟨rfl,rfl⟩|⟨d,e,g⟩
  · obtain ⟨_,rfl⟩ := (varCons h).resolve_right (fun z => z.1 rfl)
    exact .inl (Recorded.zero (matchPersistent _ _ _) fun _ =>
      .inr ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨_,n,h⟩ := (varCons h).resolve_left (fun z => e z.1)
  obtain ⟨_,rfl,recH⟩ := ih _ t ⟨parts.2.2.2.2.2.trans hz,u,v,rfl,g,h⟩
  rcases recH with f|⟨a,f⟩
  · exact .inl (Recorded.one (matchPersistent _ _ _) f fun _ r =>
      .inr ⟨_,_,_,rfl,.inr ⟨d,n,r⟩⟩)
  exact .inr ⟨a,Recorded.one (matchPersistent _ _ _) f fun _ r =>
    .inr ⟨_,_,_,rfl,.inr ⟨d,n,r⟩⟩⟩

/-- Induct over the first beta record with the second record bounded.
Finite tables for both predicates make the implication available to
positive induction even for nonstandard record lengths. -/
theorem paired {F G : Rule w} {a b c d l m : N} {src dst : N → Prop}
    (left : Record w F a b l) (right : Record w G c d m)
    (s : Unary w src) (t : Unary w dst)
    (step : ∀ p q x y, F p x → G q y → x ≤ a → y ≤ c →
      (∀ u, p u → u ≤ a ∧ Recorded w F u) →
      (∀ v, q v → v ≤ c ∧ Recorded w G v) →
      (∀ u v, p u → q v → src (P u v) → dst (P u v)) →
      src (P x y) → dst (P x y)) :
    ∀ i, i < l → ∀ j, j < m → src (P (R a b i) (R c d j)) → dst (P (R a b i) (R c d j)) := by
  obtain ⟨n,e,f,H⟩ := finiteTable s (P a c)
  obtain ⟨o,g,h,T⟩ := finiteTable t (P a c)
  let Q := fun x => ∀ j, j < m → ∃ y, y = R c d j ∧
    ((∀ r, r < n → ∃ z, z = R e f r ∧ P x y ≠ z) ∨ Before w g h o (P x y))
  have pos : Unary w Q := by
    let env : Env w := fun i => match i with
      | 0 => m | 1 => c | 2 => d | 3 => n | 4 => e | 5 => f | 6 => g | 7 => h | _ => o
    have r i (hi : i < 9) := param env hi
    refine ⟨env,9,?_⟩
    unfold Q
    apply Def.loop (r 0 (by decide))
    apply Def.ex
    apply Def.and (Def.read (r 1 (by decide)).up.up (r 2 (by decide)).up.up Term.last.up .last)
    apply Def.or
    · apply Def.loop (r 3 (by decide)).up.up
      apply Def.ex
      exact Def.and (.read (r 4 (by decide)).up.up.up.up (r 5 (by decide)).up.up.up.up Term.last.up .last)
        (.ne (.pair Term.last.up.up.up.up Term.last.up.up) .last)
    exact Def.before (r 6 (by decide)).up.up (r 7 (by decide)).up.up (r 8 (by decide)).up.up
      (.pair Term.last.up.up .last)
  have eqv i : Q (R a b i) ↔ ∀ j, j < m →
      src (P (R a b i) (R c d j)) → dst (P (R a b i) (R c d j)) := by
    unfold Q
    apply forall_congr'
    intro j
    apply forall_congr'
    intro _
    rw [H _ (pairMono (remEntry w a b i).le (remEntry w c d j).le),
        T _ (pairMono (remEntry w a b i).le (remEntry w c d j).le),imp_iff_not_or]
    simp [Before,ne_eq]
  intro i hi
  apply (eqv i).mp
  refine throughRecord pos a b l ?_ i hi
  intro k hk ih
  apply (eqv k).mpr
  intro j hj
  refine step _ _ _ _ (left k hk) (right j hj) (remEntry ..).le (remEntry ..).le ?_ ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨(remEntry ..).le,left.get (hu.trans hk)⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨(remEntry ..).le,right.get (hv.trans hj)⟩
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
  exact (eqv u).mp (ih u hu) v (hv.trans hj)

variable (w)
/-- Keep both list lengths. No hypothesis requires the language oracle
to assign only one arity to each symbol. -/
def packed (m a b i j k n l : N) :=
  P (nodeN w m a i j n) (nodeN w m b j k l)

def mode (m n l : N) := (m = 0 ∨ m = 1) ∧ n = 0 ∧ l = 0 ∨ m = Tg 2

def Input (x y z : N) :=
  ∃ m a b i j k n l, z = packed w m a b i j k n l ∧ mode w m n l ∧
    Recorded w (link w x y) (P a b)

def Output (L : Nat) (x s c d z : N) :=
  ∃ m a b i j k n l, z = packed w m a b i j k n l ∧
    ∃ t, t = R c d (P a b) ∧ Recorded w (SubRule w L x s) (nodeN w m t i k n)
variable {w}

theorem inputPos (x y : N) : Unary w (Input w x y) := by
  let e : Env w := fun i => if i = 0 then x else y
  have r i (hi : i < 2) := (param e hi).up.up.up.up.up.up.up.up
  refine ⟨e,2,?_⟩
  unfold Input packed mode
  iterate 8 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up.up.up.up
    (.pair (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up Term.last.up)
      (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last)))
  exact Def.and (.or (.and (.or (.eq Term.last.up.up.up.up.up.up.up .zero) (.eq Term.last.up.up.up.up.up.up.up .one))
    (.and (.eq Term.last.up .zero) (.eq .last .zero))) (.eq Term.last.up.up.up.up.up.up.up (.tag 2)))
    (linkDef (r 0 (by decide)) (r 1 (by decide)) (.pair Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up))

theorem outputPos (L : Nat) (x s c d : N) : Unary w (Output w L x s c d) := by
  let e : Env w := fun i => match i with | 0 => x | 1 => s | 2 => c | _ => d
  have r i (hi : i < 4) := (param e hi).up.up.up.up.up.up.up.up.up
  refine ⟨e,4,?_⟩
  unfold Output packed
  iterate 8 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up.up.up.up
    (.pair (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up Term.last.up)
      (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last)))
  apply Def.ex
  exact Def.and (.read (r 2 (by decide)) (r 3 (by decide)) (.pair Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up) .last)
    (.syntaxTrace true true .zero (r 0 (by decide)) (.pair .zero (r 1 (by decide)))
      (.node Term.last.up.up.up.up.up.up.up.up .last Term.last.up.up.up.up.up Term.last.up.up.up Term.last.up.up))

theorem Output.get {m n l : N} (h : Output w L X S' U V (packed w m A B I J K n l)) :
    Recorded w (SubRule w L X S') (nodeN w m (R U V (P A B)) I K n) := by
  obtain ⟨_,_,_,_,_,_,_,_,e,_,rfl,g⟩ := h
  obtain ⟨p,q⟩ := pInj w e
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj p
  obtain ⟨_,rfl,_,rfl,rfl⟩ := nodeInj q
  exact g

theorem varNode (h : Var w X S' A I K) :
    Recorded w (SubRule w L X S') (nodeN w 1 A (varN w I) (varN w K) 0) := by
  rcases h with h|⟨(⟨rfl,rfl⟩|⟨ne,rfl⟩),h⟩
  · exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨I,rfl,.inr ⟨rfl,.inl ⟨K,rfl,h⟩⟩⟩⟩)⟩
  · obtain ⟨a,b⟩ := Subst.absentPair h
    have cap : Recorded w (SubRule w L I K) (nodeN w (Tg 3) A (varN w K) (varN w K) 0) :=
      Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨K,rfl,.inl ⟨rfl,rfl,b⟩⟩⟩)⟩
    exact Recorded.one syntaxPersistent cap fun _ z =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨I,rfl,.inr ⟨rfl,.inr ⟨rfl,.inl ⟨rfl,a,rfl,z⟩⟩⟩⟩⟩)⟩
  exact Recorded.zero syntaxPersistent fun _ =>
    ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨K,rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨ne,rfl,h⟩⟩⟩⟩⟩)⟩

variable {p q : World.Num w → Prop}
theorem termStep (h : SubRule w L X S' p (nodeN w 1 A I J 0))
    (prior : ∀ z, p z → Recorded w (SubRule w L X S') z) :
    (∃ i j, I = varN w i ∧ J = varN w j ∧ Var w X S' A i j) ∨
    ∃ f n u v, letterN w L 0 f n ∧ I = appN w f u ∧ J = appN w f v ∧
      p (nodeN w (Tg 2) A u v n) := by
  obtain ⟨_,_,_,_,_,e,g⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
  rcases g with ⟨e,_⟩|⟨_,g⟩|⟨e|e,_⟩
  · exact (one_ne_zero e).elim
  · rcases g with ⟨i,rfl,⟨e,_⟩|⟨_,⟨j,rfl,t⟩|⟨_,u⟩⟩⟩|⟨f,n,u,v,l,rfl,rfl,r⟩
    · exact absurd (tagInj (tagOne.trans e)) (by decide)
    · exact .inl ⟨i,j,rfl,rfl,.inl t⟩
    · rcases u with ⟨rfl,t,rfl,r⟩|⟨ne,rfl,t⟩
      · exact .inl ⟨i,S',rfl,rfl,.inr ⟨.inl ⟨rfl,rfl⟩,Witness.combine t (capture (prior _ r))⟩⟩
      exact .inl ⟨i,i,rfl,rfl,.inr ⟨.inr ⟨ne,rfl⟩,t⟩⟩
    exact .inr ⟨f,n,u,v,l,rfl,rfl,by rw [tagTwo]; exact r⟩
  · exact absurd (tagInj (tagOne.trans e)) (by decide)
  exact absurd (tagInj (tagOne.trans e)) (by decide)

theorem listStep {n : N} (h : SubRule w L X S' p (nodeN w (Tg 2) A I J n)) :
    (n = 0 ∧ I = 0 ∧ J = 0) ∨
    ∃ k i j a b, n = k+1 ∧ I = P i a ∧ J = P j b ∧
      p (nodeN w 1 A i j 0) ∧ p (nodeN w (Tg 2) A a b k) := by
  obtain ⟨_,_,_,_,_,e,g⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
  rcases g with ⟨e,_⟩|⟨e|e,_⟩|⟨_,g⟩
  · exact (tag_ne 1 e).elim
  · exact absurd (tagInj (e.trans tagOne.symm)) (by decide)
  · exact absurd (tagInj e) (by decide)
  rcases g with g|⟨k,i,j,a,b,r,e,t⟩
  · exact .inl g
  have er : r = 1 := add_right_cancel (e.symm.trans tagTwo)
  subst r
  exact .inr ⟨k,i,j,a,b,t⟩

theorem formStep (h : SubRule w L X S' p (nodeN w 0 A I J 0)) :
    (∃ r n u v, letterN w L 1 r n ∧ I = atomN w r u ∧ J = atomN w r v ∧
      p (nodeN w (Tg 2) A u v n)) ∨
    (∃ u v c d, I = equalN w u v ∧ J = equalN w c d ∧
      p (nodeN w 1 A u c 0) ∧ p (nodeN w 1 A v d 0)) ∨
    (∃ u v, I = negN w u ∧ J = negN w v ∧ p (nodeN w 0 A u v 0)) ∨
    (∃ u v c d, I = impN w u v ∧ J = impN w c d ∧
      p (nodeN w 0 A u c 0) ∧ p (nodeN w 0 A v d 0)) ∨
    ∃ x y u v, I = allN w x u ∧ J = allN w y v ∧
      p (nodeN w 0 (P (P x y) A) u v 0) := by
  obtain ⟨_,_,_,_,_,e,g⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
  rcases g with ⟨_,g⟩|⟨e|e,_⟩|⟨e|e,_⟩
  · exact g
  · exact (zero_ne_one e).elim
  · exact (tag_ne 2 e.symm).elim
  · exact (tag_ne 1 e.symm).elim
  exact (tag_ne 3 e.symm).elim

theorem atomRight (h : SubRule w L X S' p (nodeN w 0 A (atomN w I K) J 0)) :
    ∃ n v, J = atomN w I v ∧ p (nodeN w (Tg 2) A K v n) := by
  rcases formStep h with ⟨r,n,u,v,_,e,f,g⟩|⟨u,v,c,d,e,f,g⟩|⟨u,v,e,f,g⟩|
    ⟨u,v,c,d,e,f,g⟩|⟨x,y,u,v,e,f,g⟩
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact ⟨n,v,f,g⟩
  · exact (diffTag (i := 2) (j := 3) (by decide) e).elim
  · exact (diffTag (i := 2) (j := 4) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 2) (j := 5) (by decide) e).elim
  · exact (diffTag (i := 2) (j := 6) (by decide) e).elim

theorem equalRight (h : SubRule w L X S' p (nodeN w 0 A (equalN w I K) J 0)) :
    ∃ c d, J = equalN w c d ∧ p (nodeN w 1 A I c 0) ∧ p (nodeN w 1 A K d 0) := by
  rcases formStep h with ⟨r,n,u,v,_,e,f,g⟩|⟨u,v,c,d,e,f,g⟩|⟨u,v,e,f,g⟩|
    ⟨u,v,c,d,e,f,g⟩|⟨x,y,u,v,e,f,g⟩
  · exact (diffTag (i := 3) (j := 2) (by decide) e).elim
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact ⟨c,d,f,g⟩
  · exact (diffTag (i := 3) (j := 4) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 3) (j := 5) (by decide) e).elim
  · exact (diffTag (i := 3) (j := 6) (by decide) e).elim

theorem negRight (h : SubRule w L X S' p (nodeN w 0 A (negN w I) J 0)) :
    ∃ v, J = negN w v ∧ p (nodeN w 0 A I v 0) := by
  rcases formStep h with ⟨r,n,u,v,_,e,f,g⟩|⟨u,v,c,d,e,f,g⟩|⟨u,v,e,f,g⟩|
    ⟨u,v,c,d,e,f,g⟩|⟨x,y,u,v,e,f,g⟩
  · exact (diffTag (i := 4) (j := 2) (by decide) e).elim
  · exact (diffTag (i := 4) (j := 3) (by decide) e).elim
  · obtain rfl := (pInj w e).2
    exact ⟨v,f,g⟩
  · rw [impPair] at e
    exact (diffTag (i := 4) (j := 5) (by decide) e).elim
  · exact (diffTag (i := 4) (j := 6) (by decide) e).elim

theorem impRight (h : SubRule w L X S' p (nodeN w 0 A (impN w I K) J 0)) :
    ∃ c d, J = impN w c d ∧ p (nodeN w 0 A I c 0) ∧ p (nodeN w 0 A K d 0) := by
  rcases formStep h with ⟨r,n,u,v,_,e,f,g⟩|⟨u,v,c,d,e,f,g⟩|⟨u,v,e,f,g⟩|
    ⟨u,v,c,d,e,f,g⟩|⟨x,y,u,v,e,f,g⟩
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 2) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 3) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 4) (by decide) e).elim
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact ⟨c,d,f,g⟩
  · rw [impPair] at e
    exact (diffTag (i := 5) (j := 6) (by decide) e).elim

theorem allRight (h : SubRule w L X S' p (nodeN w 0 A (allN w I K) J 0)) :
    ∃ y v, J = allN w y v ∧ p (nodeN w 0 (P (P I y) A) K v 0) := by
  rcases formStep h with ⟨r,n,u,v,_,e,f,g⟩|⟨u,v,c,d,e,f,g⟩|⟨u,v,e,f,g⟩|
    ⟨u,v,c,d,e,f,g⟩|⟨x,y,u,v,e,f,g⟩
  · exact (diffTag (i := 6) (j := 2) (by decide) e).elim
  · exact (diffTag (i := 6) (j := 3) (by decide) e).elim
  · exact (diffTag (i := 6) (j := 4) (by decide) e).elim
  · rw [impPair] at e
    exact (diffTag (i := 6) (j := 5) (by decide) e).elim
  · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact ⟨y,v,f,g⟩

theorem stripNeg (h : Recorded w (SubRule w L X S') (nodeN w 0 A (negN w I) (negN w J) 0)) :
    Recorded w (SubRule w L X S') (nodeN w 0 A I J 0) := by
  obtain ⟨v,e,g⟩ := negRight (Recorded.casesLast syntaxPersistent h)
  obtain rfl := (pInj w e).2
  exact g

theorem stripEx (h : InstN w L 0 (varN w 0)
    (negN w (allN w X (negN w I))) (negN w (allN w Y (negN w J)))) :
    Recorded w (SubRule w L 0 0) (nodeN w 0 (P (P X Y) 0) I J 0) := by
  obtain ⟨y,v,e,g⟩ := allRight (Recorded.casesLast syntaxPersistent (stripNeg h))
  obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
  exact stripNeg g

/-- Combine two syntax steps sharing a middle tree. For lists the middle
code forces simultaneous empty or simultaneous cons steps. The result
retains the first record’s arity witness. -/
theorem rebuildPair {D E z t : N} (tab : Merge w U V (P D E + 1))
    (left : SubRule w L 0 0 p z) (right : SubRule w L Y S' q t)
    (lz : z ≤ D) (rt : t ≤ E)
    (lp : ∀ u, p u → u ≤ D ∧ Recorded w (SubRule w L 0 0) u)
    (rq : ∀ v, q v → v ≤ E ∧ Recorded w (SubRule w L Y S') v)
    (ih : ∀ u v, p u → q v → Input w X Y (P u v) → Output w L X S' U V (P u v))
    (src : Input w X Y (P z t)) : Output w L X S' U V (P z t) := by
  obtain ⟨m,a,b,i,j,k,n,l,packedEq,md,r⟩ := src
  obtain ⟨rfl,rfl⟩ := pInj w packedEq
  have recF {u v c} (f : p (nodeN w 0 a u v 0)) (g : q (nodeN w 0 b v c 0)) :=
    Output.get (m := 0) (I := u) (J := v) (K := c) (A := a) (B := b) (n := 0) (l := 0)
      (ih _ _ f g ⟨_,_,_,_,_,_,_,_,rfl,.inl ⟨.inl rfl,rfl,rfl⟩,r⟩)
  have recT {u v c} (f : p (nodeN w 1 a u v 0)) (g : q (nodeN w 1 b v c 0)) :=
    Output.get (m := 1) (I := u) (J := v) (K := c) (A := a) (B := b) (n := 0) (l := 0)
      (ih _ _ f g ⟨_,_,_,_,_,_,_,_,rfl,.inl ⟨.inr rfl,rfl,rfl⟩,r⟩)
  have recL {u v c d e'} (f : p (nodeN w (Tg 2) a u v d)) (g : q (nodeN w (Tg 2) b v c e')) :=
    Output.get (m := Tg 2) (I := u) (J := v) (K := c) (A := a) (B := b) (n := d) (l := e')
      (ih _ _ f g ⟨_,_,_,_,_,_,_,_,rfl,.inr rfl,r⟩)
  refine ⟨m,a,b,i,j,k,n,l,rfl,_,rfl,?_⟩
  rcases md with ⟨(rfl|rfl),rfl,rfl⟩|rfl
  · rcases formStep left with ⟨f,d,u,v,h,rfl,rfl,g⟩|⟨u,v,c,e,rfl,rfl,g,h⟩|
      ⟨u,v,rfl,rfl,g⟩|⟨u,v,c,e,rfl,rfl,g,h⟩|⟨x,y,u,v,rfl,rfl,g⟩
    · obtain ⟨_,s,rfl,f'⟩ := atomRight right
      exact Recorded.one syntaxPersistent (recL g f') fun _ z =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inl ⟨f,d,u,s,h,rfl,rfl,z⟩⟩⟩
    · obtain ⟨s,t,rfl,f',g'⟩ := equalRight right
      exact Recorded.two syntaxPersistent (recT g f') (recT h g') fun _ z y =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inl ⟨u,v,s,t,rfl,rfl,z,y⟩)⟩⟩
    · obtain ⟨s,rfl,f'⟩ := negRight right
      exact Recorded.one syntaxPersistent (recF g f') fun _ z =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨u,s,rfl,rfl,z⟩))⟩⟩
    · obtain ⟨s,t,rfl,f',g'⟩ := impRight right
      exact Recorded.two syntaxPersistent (recF g f') (recF h g') fun _ z y =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨u,v,s,t,rfl,rfl,z,y⟩)))⟩⟩
    obtain ⟨s,t,rfl,f'⟩ := allRight right
    have small : key w x y s a b < P D E + 1 :=
      RMTables.ltNext.mpr (pairMono (nodeBound.trans (lp _ g).1) (nodeBound.trans (rq _ f').1))
    have ext : Recorded w (link w X Y) (key w x y s a b) :=
      Recorded.one persistent r fun _ z => .inr ⟨x,y,s,a,b,rfl,z⟩
    have step := Output.get (m := 0) (I := u) (J := v) (K := t)
      (A := P (P x y) a) (B := P (P y s) b) (n := 0) (l := 0)
      (ih _ _ g f' ⟨_,_,_,_,_,_,_,_,rfl,.inl ⟨.inl rfl,rfl,rfl⟩,ext⟩)
    change Recorded _ _ (nodeN w 0 (R U V (key w x y s a b)) u t 0) at step
    rw [tab.cons small] at step
    exact Recorded.one syntaxPersistent step fun _ z =>
      ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,s,u,t,rfl,rfl,z⟩)))⟩⟩
  · rcases termStep left (fun _ h => (lp _ h).2) with ⟨i,j,rfl,rfl,h⟩|⟨f,d,u,v,h,rfl,rfl,g⟩
    · rcases termStep right (fun _ h => (rq _ h).2) with ⟨j',k,e,rfl,g⟩|⟨_,_,_,_,_,e,_⟩
      · obtain rfl := (pInj w e).2
        exact varNode (composeVar tab (RMTables.ltNext.mpr
          (pairMono (nodeBound.trans lz) (nodeBound.trans rt))) r h g)
      exact (zero_ne_one (pInj w e).1).elim
    rcases termStep right (fun _ h => (rq _ h).2) with ⟨_,_,e,_⟩|⟨_,_,_,s,_,e,rfl,g'⟩
    · exact (one_ne_zero (pInj w e).1).elim
    obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    have step := recL g g'
    rw [tagTwo] at step
    exact Recorded.one syntaxPersistent step fun _ z =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨_,d,u,s,h,rfl,rfl,z⟩⟩)⟩
  rcases listStep left with ⟨rfl,rfl,rfl⟩|⟨d,i,j,u,v,rfl,rfl,rfl,f,g⟩
  · rcases listStep right with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,e,_⟩
    · exact Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
    exact (nonemptyStack _ _ e.symm).elim
  rcases listStep right with ⟨_,e,_⟩|⟨_,_,k,_,s,_,e,rfl,f',g'⟩
  · exact (nonemptyStack _ _ e).elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact Recorded.two syntaxPersistent (recT f f') (recL g g') fun _ z y =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨d,i,k,u,s,1,tagTwo,rfl,rfl,rfl,z,y⟩⟩)⟩

theorem openInstance (L : Nat) (x a y u s c : N)
    (first : InstN w L 0 (varN w 0)
      (negN w (allN w x (negN w a))) (negN w (allN w y (negN w u))))
    (second : InstN w L y (varN w s) u c) : InstN w L x (varN w s) a c := by
  obtain ⟨b,d,i,ei,h⟩ := stripEx first
  obtain ⟨f,g,j,ej,t⟩ := second
  obtain ⟨r,v,tab⟩ := mergeTable (P b f + 1)
  have result := paired h t (inputPos x y) (outputPos L x s r v)
    (fun _ _ _ _ => rebuildPair tab) i ((w.discrete ..).mp le_rfl) j ((w.discrete ..).mp le_rfl)
  rw [← ei,← ej] at result
  have small : P (P (P x y) 0) 0 < P b f + 1 :=
    RMTables.ltNext.mpr (pairMono (nodeBound.trans (ei.le.trans (remEntry ..).le)) (w.nn _))
  have out := Output.get (A := P (P x y) 0) (B := 0) (m := 0) (n := 0) (l := 0)
    (I := a) (J := u) (K := c) (result ⟨_,_,_,_,_,_,_,_,rfl,.inl ⟨.inl rfl,rfl,rfl⟩,
      Recorded.zero persistent (fun _ => .inl rfl)⟩)
  rw [tab.base small] at out
  exact out

theorem opening : Expected.opening := by
  intro L
  apply prove
  intro W env
  unfold RMModelData.exCode
  refine discharge ?_ (openInstance (w := W) L)
  apply allV
  intro x
  apply allV
  intro a
  apply allV
  intro y
  apply allV
  intro u
  apply allV
  intro s
  apply allV
  intro c
  exact impV (instV .zero (.variableCode .zero)
    (.neg (.all (((((Value.var.up a).up y).up u).up s).up c)
      (.neg ((((Value.var.up y).up u).up s).up c))))
    (.neg (.all (((Value.var.up u).up s).up c) (.neg ((Value.var.up s).up c)))))
    (impV (instV (((Value.var.up u).up s).up c) (.variableCode (Value.var.up c))
      ((Value.var.up s).up c) .var)
      (instV (((((Value.var.up a).up y).up u).up s).up c) (.variableCode (Value.var.up c))
        ((((Value.var.up y).up u).up s).up c) .var))

end
end PC2D1.FND05.RMDecisionOpening
