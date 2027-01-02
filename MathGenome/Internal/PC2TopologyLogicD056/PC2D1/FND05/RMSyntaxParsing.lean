import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxParsing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxCore

namespace PC2D1.FND05.RMSyntax.Parsing
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function Bridge Bridge.Positive
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {w : World}
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w
local notation "T" => tag w

theorem firstSmall (i j : N) : i < P i j :=
  D03.ltNext w |>.mpr (le_add_of_nonneg_left (w.nn _))

theorem pairMono {a b c d : N} (e : a ≤ c) (f : b ≤ d) : P a b ≤ P c d := by
  have h := add_le_add e f
  exact add_le_add (add_le_add (mul_le_mul h h (w.nn _) (w.nn _)) e) le_rfl

variable (w) (L : Nat)
def syn (K m s a n : N) :=
  Recorded w (SyntaxN w L (fun x => x < K) none) (nodeN w m s a a n)
def mat (e : Bool) (s x : N) := Recorded w (MatchStep w e x x) s
variable {w L} {K s a n : World.Num w}

theorem listBound (h : syn w L K (T 2) s a n) : n ≤ a := by
  let Q := fun z => ∃ m t u v k, z = nodeN w m t u v k ∧ (m ≠ T 2 ∨ k ≤ u)
  have pos : Unary w Q := by
    refine ⟨fun _ => 0,0,?_⟩
    unfold Q
    apply Def.ex
    apply Def.ex
    apply Def.ex
    apply Def.ex
    apply Def.ex
    exact Def.and (.eq Term.last.up.up.up.up.up (.node Term.last.up.up.up.up
      Term.last.up.up.up Term.last.up.up Term.last.up .last))
      (.or (.ne Term.last.up.up.up.up (.tag 2)) (.le .last Term.last.up.up))
  have get {b c d e} (g : Q (nodeN w (T 2) b c d e)) : e ≤ c := by
    obtain ⟨m,t,u,v,k,h,f⟩ := g
    obtain ⟨p,q⟩ := pInj w h
    obtain ⟨rfl,rfl⟩ := pInj w p
    obtain ⟨p,rfl⟩ := pInj w q
    obtain ⟨rfl,rfl⟩ := pInj w p
    exact f.resolve_left (not_not.mpr rfl)
  apply get (b := s) (d := a)
  refine onTrace pos h ?_
  rintro p z ⟨m,t,u,v,k,rfl,H⟩ ih
  refine ⟨m,t,u,v,k,rfl,or_iff_not_imp_left.mpr ?_⟩
  intro e
  obtain rfl := not_not.mp e
  rcases H with ⟨e,_⟩|⟨e|e,_⟩|⟨_,h⟩
  · exact (tag_ne 1 e).elim
  · exact (absurd (tagInj (e.trans tagOne.symm)) (by decide))
  · exact (absurd (tagInj e) (by decide))
  rcases h with ⟨rfl,_,_⟩|⟨j,i,y,b,c,r,_,rfl,rfl,_,_,g⟩
  · exact w.nn _
  exact (w.discrete ..).mpr ((get (ih _ g)).trans_lt (tailSmall ..))

abbrev Rel (w : World) := Nat → w.Num → w.Num → w.Num → Prop
variable (w L)
def actual (K : N) : Rel w := fun m s a n =>
  match m with
  | 0 => syn w L K 0 s a n
  | 1 => syn w L K 1 s a n
  | 2 => syn w L K (T 2) s a n
  | 3 => mat w false s a
  | _ => mat w true s a

def scopeStep (H : Rel w) (e : Bool) (s x : N) :=
  (if e then s = 0 else ¬ (0:N) = 0) ∨
  ∃ i ≤ s, ∃ j ≤ s, ∃ u ≤ s, s = P (P i j) u ∧
    ((if e then ¬ (0:N) = 0 else x = i ∧ x = j) ∨
      (x ≠ i ∧ x ≠ j ∧ H (if e then 4 else 3) u x 0))

def formStep (H : Rel w) (s a : N) :=
  (∃ r ≤ a, ∃ u ≤ a, ∃ n ≤ u, a = atomN w r u ∧ letterN w L 1 r n ∧ H 2 s u n) ∨
  (∃ u ≤ a, ∃ v ≤ a, a = equalN w u v ∧ H 1 s u 0 ∧ H 1 s v 0) ∨
  (∃ u ≤ a, a = negN w u ∧ H 0 s u 0) ∨
  (∃ u ≤ a, ∃ v ≤ a, a = impN w u v ∧ H 0 s u 0 ∧ H 0 s v 0) ∨
  (∃ x ≤ a, ∃ u ≤ a, a = allN w x u ∧ H 0 (P (P x x) s) u 0)

def termStep (K : N) (H : Rel w) (s a : N) :=
  (∃ x ≤ a, a = varN w x ∧ (H 3 s x 0 ∨ (x < K ∧ H 4 s x 0))) ∨
  (∃ r ≤ a, ∃ u ≤ a, ∃ n ≤ u, a = appN w r u ∧ letterN w L 0 r n ∧ H 2 s u n)

def listStep (H : Rel w) (s a n : N) :=
  (n = 0 ∧ a = 0) ∨ (∃ i ≤ a, ∃ u ≤ a, ∃ k ≤ u,
    n = k+1 ∧ a = P i u ∧ H 1 s i 0 ∧ H 2 s u k)

variable {w L}
theorem deep (x y z : N) : x < P z (P x y) ∧ y < P z (P x y) :=
  ⟨(firstSmall ..).trans (tailSmall ..),(tailSmall ..).trans (tailSmall ..)⟩

theorem scopeEq (L : Nat) (K s x : N) (e : Bool) :
    actual w L K (if e then 4 else 3) s x 0 ↔ scopeStep w (actual w L K) e s x := by
  have f (u : N) : actual w L K (if e then 4 else 3) u x 0 = mat w e u x := by cases e <;> rfl
  unfold scopeStep
  simp only [f, -eq_self]
  constructor
  · intro h
    rcases Recorded.casesLast (matchPersistent _ _ _) h with g|⟨i,j,u,rfl,t⟩
    · exact .inl g
    exact .inr ⟨i,(pBound w i j).1.trans (pBound w _ _).1,j,
      (pBound w i j).2.trans (pBound w _ _).1,u,(pBound w _ _).2,rfl,t⟩
  rintro (g|⟨i,_,j,_,u,_,rfl,t|⟨l,k,h⟩⟩)
  · exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl g
  · exact Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨i,j,u,rfl,.inl t⟩
  exact Recorded.one (matchPersistent _ _ _) h fun _ c => .inr ⟨i,j,u,rfl,.inr ⟨l,k,c⟩⟩

theorem formEq (L : Nat) (K s a : N) :
    actual w L K 0 s a 0 ↔ formStep w L (actual w L K) s a := by
  constructor
  · intro h
    obtain ⟨m,t,b,c,k,e,H⟩ := Recorded.casesLast syntaxPersistent h
    obtain ⟨p,q⟩ := pInj w e
    obtain ⟨rfl,rfl⟩ := pInj w p
    obtain ⟨p,rfl⟩ := pInj w q
    obtain ⟨rfl,rfl⟩ := pInj w p
    rcases H with ⟨_,H⟩|⟨h|h,_⟩|⟨h|h,_⟩
    · rcases H with ⟨r,n,u,v,g,rfl,e,t⟩|⟨u,v,c,d,rfl,e,t,l⟩|⟨u,v,rfl,e,t⟩|
        ⟨u,v,c,d,rfl,e,t,l⟩|⟨x,y,u,v,rfl,e,t⟩
      · obtain rfl := (pInj w (pInj w e).2).2
        exact .inl ⟨r,(deep r u _).1.le,u,(deep r u _).2.le,n,listBound t,rfl,g,t⟩
      · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
        exact .inr (.inl ⟨u,(deep u v _).1.le,v,(deep u v _).2.le,rfl,t,l⟩)
      · obtain rfl := (pInj w e).2
        exact .inr (.inr (.inl ⟨u,(tailSmall ..).le,rfl,t⟩))
      · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
        exact .inr (.inr (.inr (.inl ⟨u,(deep u v _).1.le,v,(deep u v _).2.le,rfl,t,l⟩)))
      obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
      exact .inr (.inr (.inr (.inr ⟨x,(deep x u _).1.le,u,(deep x u _).2.le,rfl,t⟩)))
    · exact (zero_ne_one h).elim
    · exact (tag_ne 2 h.symm).elim
    · exact (tag_ne 1 h.symm).elim
    exact (tag_ne 3 h.symm).elim
  rintro (⟨r,_,u,_,n,_,rfl,g,t⟩|⟨u,_,v,_,rfl,t,l⟩|⟨u,_,rfl,t⟩|
    ⟨u,_,v,_,rfl,t,l⟩|⟨x,_,u,_,rfl,t⟩)
  · exact Recorded.one syntaxPersistent t fun _ i =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inl ⟨r,n,u,u,g,rfl,rfl,i⟩⟩⟩
  · exact Recorded.two syntaxPersistent t l fun _ i j =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨u,v,u,v,rfl,rfl,i,j⟩)⟩⟩
  · exact Recorded.one syntaxPersistent t fun _ i =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨u,u,rfl,rfl,i⟩))⟩⟩
  · exact Recorded.two syntaxPersistent t l fun _ i j =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨u,v,u,v,rfl,rfl,i,j⟩)))⟩⟩
  exact Recorded.one syntaxPersistent t fun _ i =>
    ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,x,u,u,rfl,rfl,i⟩)))⟩⟩

theorem termEq (L : Nat) (K s a : N) :
    actual w L K 1 s a 0 ↔ termStep w L K (actual w L K) s a := by
  constructor
  · intro h
    obtain ⟨m,t,b,c,k,e,H⟩ := Recorded.casesLast syntaxPersistent h
    obtain ⟨p,q⟩ := pInj w e
    obtain ⟨rfl,rfl⟩ := pInj w p
    obtain ⟨p,rfl⟩ := pInj w q
    obtain ⟨rfl,rfl⟩ := pInj w p
    rcases H with ⟨h,_⟩|⟨_,H⟩|⟨h|h,_⟩
    · exact (one_ne_zero h).elim
    · rcases H with ⟨x,rfl,⟨e,_⟩|⟨_,g⟩⟩|⟨r,n,u,v,g,rfl,e,t⟩
      · exact absurd (tagInj (tagOne.trans e)) (by decide)
      · refine .inl ⟨x,(tailSmall ..).le,rfl,?_⟩
        rcases g with ⟨y,e,h⟩|⟨l,_,h⟩
        · obtain rfl := (pInj w e).2
          exact .inl h
        exact .inr ⟨l,h⟩
      obtain rfl := (pInj w (pInj w e).2).2
      rw [← tagTwo] at t
      exact .inr ⟨r,(deep r u _).1.le,u,(deep r u _).2.le,n,listBound t,rfl,g,t⟩
    · exact absurd (tagInj (tagOne.trans h)) (by decide)
    exact absurd (tagInj (tagOne.trans h)) (by decide)
  rintro (⟨x,_,rfl,g⟩|⟨r,_,u,_,n,_,rfl,g,t⟩)
  · refine Recorded.zero syntaxPersistent fun _ =>
      ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,?_⟩⟩⟩)⟩
    exact g.imp (fun h => ⟨x,rfl,h⟩) fun h => ⟨h.1,rfl,h.2⟩
  change syn w L K (T 2) s u n at t
  rw [tagTwo] at t
  exact Recorded.one syntaxPersistent t fun _ i =>
    ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,n,u,u,g,rfl,rfl,i⟩⟩)⟩

theorem listEq (L : Nat) (K s a n : N) :
    actual w L K 2 s a n ↔ listStep w (actual w L K) s a n := by
  constructor
  · intro h
    obtain ⟨m,t,b,c,k,e,H⟩ := Recorded.casesLast syntaxPersistent h
    obtain ⟨p,q⟩ := pInj w e
    obtain ⟨rfl,rfl⟩ := pInj w p
    obtain ⟨p,rfl⟩ := pInj w q
    obtain ⟨rfl,rfl⟩ := pInj w p
    rcases H with ⟨h,_⟩|⟨h|h,_⟩|⟨_,H⟩
    · exact (tag_ne 1 h).elim
    · exact absurd (tagInj (h.trans tagOne.symm)) (by decide)
    · exact absurd (tagInj h) (by decide)
    rcases H with ⟨rfl,rfl,_⟩|⟨k,i,j,u,v,r,f,rfl,rfl,e,t,l⟩
    · exact .inl ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    have er : r = 1 := add_right_cancel (f.symm.trans tagTwo)
    subst r
    exact .inr ⟨i,(pBound ..).1,u,(pBound ..).2,k,listBound l,rfl,rfl,t,l⟩
  rintro (⟨rfl,rfl⟩|⟨i,_,u,_,k,_,rfl,rfl,t,l⟩)
  · exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
  exact Recorded.two syntaxPersistent t l fun _ i' j' =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨k,i,i,u,u,1,tagTwo,rfl,rfl,rfl,i',j'⟩⟩)⟩

theorem finiteTable {Q : N → Prop} (p : Unary w Q) (m : N) :
    ∃ l b d, ∀ x ≤ m, Q x ↔ Before w b d l x := by
  obtain ⟨r,i,a,ha,s⟩ := p
  obtain ⟨c,⟨xs,z,dz,rfl⟩,e⟩ := normal a ha
  let u := insert i (xs.toFinset ∪ z.fv)
  let j := fresh u
  have h : RMTables.Fresh j i xs z := by
    exact ⟨freshGt u _ (by simp [u]),fun x hx => freshGt u _ (by simp [u,hx]),
      fun x hx => freshGt u _ (by simp [u,hx])⟩
  have ij := h.1
  have t := sound w (update r j (m+1)) (RMTables.tables j i xs z h dz)
  simp only [RMTables.table,sEx,sAnd,sLoop _ _ i j _ ij.ne] at t
  obtain ⟨y,l,b,d,_,_,g⟩ := t
  let σ := update (update (update (update (update r j (m+1)) (j+1) y) (j+2) l) (j+3) b) (j+4) d
  refine ⟨l,b,d,fun x hx => ?_⟩
  have hj : σ j = m+1 := by simp [σ]
  have a' := (sIff ..).mp (g x (hj ▸ D03.ltNext w |>.mpr hx)).1
  rw [normS _ _ e] at a'
  have eq : S w (update σ i x) a ↔ Q x := by
    apply s ((),x)
    intro k hk
    change k < i+1 at hk
    change _ = update r i x k
    by_cases f : k = i
    · simp [f]
    simp (disch := omega) [σ,update_of_ne]
  rw [eq] at a'
  refine a'.trans ?_
  unfold RMTables.hit boundedEx
  change S w (update σ i x) (.ex _ (.conj (lt _ _) _)) ↔ _
  simp only [sEx,sAnd,sLt,varE,ev,sRead,Before]
  simp (disch := omega) [σ,update_of_ne]

def key (m : Nat) (s a n : N) := P (T m) (P s (P a n))
def lookup (l b d : N) : Rel w := fun m s a n => Before w b d l (key m s a n)

variable (w)
def query (L : Nat) (K z : N) :=
  ∃ s a n, (z = key 0 s a n ∧ syn w L K 0 s a n) ∨
    (z = key 1 s a n ∧ syn w L K 1 s a n) ∨
    (z = key 2 s a n ∧ syn w L K (T 2) s a n) ∨
    (z = key 3 s a n ∧ mat w false s a) ∨
    (z = key 4 s a n ∧ mat w true s a)

variable {w}
theorem queryPos (L : Nat) (K : N) : Unary w (query w L K) := by
  have k := param (fun _ => K) (by decide : 0 < 1)
  refine ⟨fun _ => K,1,?_⟩
  unfold query
  apply Def.ex
  apply Def.ex
  apply Def.ex
  have f (m) := Def.eq (Γ := (fixed (w := w) (fun _ => K) 1).push.push.push.push)
    Term.last.up.up.up (.pair (.tag m) (.pair Term.last.up.up (.pair Term.last.up .last)))
  refine Def.or (.and (f 0) ?_) (.or (.and (f 1) ?_) (.or (.and (f 2) ?_)
    (.or (.and (f 3) (.matchStack Term.last.up Term.last.up Term.last.up.up))
      (.and (f 4) (.matchStack Term.last.up Term.last.up Term.last.up.up)))))
  · exact Def.syntaxTrace false false k.up.up.up .zero .zero
      (.node .zero Term.last.up.up Term.last.up Term.last.up .last)
  · exact Def.syntaxTrace false false k.up.up.up .zero .zero
      (.node .one Term.last.up.up Term.last.up Term.last.up .last)
  exact Def.syntaxTrace false false k.up.up.up .zero .zero
    (.node (.tag 2) Term.last.up.up Term.last.up Term.last.up .last)

theorem keyEq {m j : Nat} {u v b : N} :
    key m s a n = key j u v b ↔ m = j ∧ s = u ∧ a = v ∧ n = b := by
  constructor
  · intro e
    obtain ⟨f,g⟩ := pInj w e
    obtain ⟨h,i⟩ := pInj w g
    exact ⟨tagInj f,h,pInj w i⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  rfl

theorem truth (L : Nat) (K A B : N) :
    ∃ l b d, ∀ m ≤ 4, ∀ s ≤ B, ∀ a ≤ A, ∀ n ≤ A,
      lookup l b d m s a n ↔ actual w L K m s a n := by
  obtain ⟨l,b,d,g⟩ := finiteTable (queryPos L K) (key 4 B A A)
  refine ⟨l,b,d,fun m hm s hs a ha n hn => ?_⟩
  have e : T m ≤ T 4 := hm.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (tag_lt h).le
  refine (g (key m s a n) (pairMono e (pairMono hs (pairMono ha hn)))).symm.trans ?_
  have j : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases j with rfl|rfl|rfl|rfl|rfl <;> simp [query,keyEq,actual,and_assoc]

def grows (A B D : N) := ∀ t < A, R B D (t+1) = P (P A A) (R B D t)

theorem growth (A : N) : ∃ B D, grows A B D := by
  let Q := fun a : N => ∃ b d, ∀ i < a, ∃ x, x = R b d i ∧ P (P A A) x = R b d (i+1)
  have pos : Unary w Q := by
    have k := param (fun _ => A) (by decide : 0 < 1)
    refine ⟨fun _ => A,1,?_⟩
    unfold Q
    apply Def.ex
    apply Def.ex
    apply Def.loop Term.last.up.up
    apply Def.ex
    exact Def.and (.read Term.last.up.up.up Term.last.up.up Term.last.up .last)
      (.read Term.last.up.up.up Term.last.up.up Term.last.up.succ
        (.pair (.pair k.up.up.up.up k.up.up.up.up) .last))
  suffices Q A by simpa [Q,grows,eq_comm] using this
  refine Positive.induction pos ⟨0,0,fun i hi => ((w.nn _).not_gt hi).elim⟩ ?_ A
  rintro j ⟨b,d,h⟩
  obtain ⟨B,D,f,g⟩ := push w b d (j+1) (P (P A A) (R b d j))
  refine ⟨B,D,fun i hi => ⟨_,rfl,?_⟩⟩
  rw [f i hi]
  rcases below w hi with e|rfl
  · rw [f _ (add_lt_add_left e _)]
    obtain ⟨_,rfl,t⟩ := h i e
    exact t
  exact g.symm

variable (w L)
def stackRules (A B : N) (H : Rel w) :=
  ∀ s ≤ B, ∀ x ≤ A,
    (H 3 s x 0 ↔ scopeStep w H false s x) ∧
    (H 4 s x 0 ↔ scopeStep w H true s x)

def rules (K A B D : N) (H : Rel w) :=
  ∀ a ≤ A, ∀ t ≤ A, t+a ≤ A → ∀ y ≤ B, y = R B D t → ∀ s ≤ y,
    (H 0 s a 0 ↔ formStep w L H s a) ∧
    (H 1 s a 0 ↔ termStep w L K H s a) ∧
    (∀ n ≤ a, H 2 s a n ↔ listStep w H s a n)
variable {w L}

theorem scopeCong {H G : Rel w} {x : N} (e : Bool)
    (h : ∀ u < s, H (if e then 4 else 3) u x 0 ↔ G (if e then 4 else 3) u x 0) :
    scopeStep w H e s x ↔ scopeStep w G e s x := by
  unfold scopeStep
  refine or_congr Iff.rfl <| exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun j => and_congr_right fun _ => exists_congr fun u =>
    and_congr_right fun _ => and_congr_right fun f => or_congr Iff.rfl <|
    and_congr_right fun _ => and_congr_right fun _ => h u ?_
  rw [f]
  exact tailSmall ..

def AgreeAt (H G : Rel w) (s a : N) :=
  (H 0 s a 0 ↔ G 0 s a 0) ∧ (H 1 s a 0 ↔ G 1 s a 0) ∧
    ∀ n ≤ a, H 2 s a n ↔ G 2 s a n

theorem stepsCong {H G : Rel w} (L : Nat) (K : N)
    (h : ∀ u < a, AgreeAt H G s u)
    (b : ∀ x u, a = allN w x u → AgreeAt H G (P (P x x) s) u)
    (f : ∀ x ≤ a, (H 3 s x 0 ↔ G 3 s x 0) ∧ (H 4 s x 0 ↔ G 4 s x 0)) :
    (formStep w L H s a ↔ formStep w L G s a) ∧
    (termStep w L K H s a ↔ termStep w L K G s a) ∧
    ∀ n ≤ a, listStep w H s a n ↔ listStep w G s a n := by
  have bin (z x y) (e : a = P z (P x y)) := And.intro
    (h x ((deep x y z).1.trans_eq e.symm)) (h y ((deep x y z).2.trans_eq e.symm))
  refine ⟨?_,?_,?_⟩
  · unfold formStep
    refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
    · exact exists_congr fun r => and_congr_right fun _ => exists_congr fun u =>
        and_congr_right fun _ => exists_congr fun n => and_congr_right fun hn =>
        and_congr_right fun e => and_congr_right fun _ => (bin _ _ _ e).2.2.2 n hn
    · exact exists_congr fun u => and_congr_right fun _ => exists_congr fun v =>
        and_congr_right fun _ => and_congr_right fun e =>
        and_congr (bin _ _ _ e).1.2.1 (bin _ _ _ e).2.2.1
    · exact exists_congr fun u => and_congr_right fun _ => and_congr_right fun e =>
        (h u ((tailSmall _ _).trans_eq e.symm)).1
    · exact exists_congr fun u => and_congr_right fun _ => exists_congr fun v =>
        and_congr_right fun _ => and_congr_right fun e =>
        and_congr (bin _ _ _ e).1.1 (bin _ _ _ e).2.1
    exact exists_congr fun x => and_congr_right fun _ => exists_congr fun u =>
      and_congr_right fun _ => and_congr_right fun e => (b x u e).1
  · unfold termStep
    refine or_congr ?_ ?_
    · exact exists_congr fun x => and_congr_right fun hx => and_congr_right fun _ =>
        or_congr (f x hx).1 (and_congr Iff.rfl (f x hx).2)
    exact exists_congr fun r => and_congr_right fun _ => exists_congr fun u =>
      and_congr_right fun _ => exists_congr fun n => and_congr_right fun hn =>
      and_congr_right fun e => and_congr_right fun _ => (bin _ _ _ e).2.2.2 n hn
  intro n _
  unfold listStep
  exact or_congr Iff.rfl (exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun u => and_congr_right fun _ => exists_congr fun k =>
    and_congr_right fun hk => and_congr_right fun _ => and_congr_right fun e =>
    and_congr (h i ((firstSmall ..).trans_eq e.symm)).2.1
      ((h u ((tailSmall ..).trans_eq e.symm)).2.2 k hk))

variable {A B D : World.Num w}
def ScopeAgree (H G : Rel w) (A B i : N) :=
  ∀ s < i, s ≤ B → ∀ x ≤ A,
    (H 3 s x 0 ↔ G 3 s x 0) ∧ (H 4 s x 0 ↔ G 4 s x 0)
def Agree (H G : Rel w) (A B D i : N) :=
  ∀ a < i, a ≤ A → ∀ t ≤ A, t+a ≤ A → ∀ y ≤ B, y = R B D t →
    ∀ s ≤ y, AgreeAt H G s a

theorem children {H G : Rel w} (L : Nat) (K : N)
    (g : grows A B D) (p : ScopeAgree H G A B (B+1)) (q : Agree H G A B D a)
    {t : N} (ta : t+a ≤ A) (hs : s ≤ R B D t) :
    (formStep w L H s a ↔ formStep w L G s a) ∧
    (termStep w L K H s a ↔ termStep w L K G s a) ∧
    ∀ n ≤ a, listStep w H s a n ↔ listStep w G s a n := by
  have ha := (le_add_of_nonneg_left (w.nn t)).trans ta
  have ht := (le_add_of_nonneg_right (w.nn a)).trans ta
  have hb := (remEntry w B D t).le
  apply stepsCong
  · exact fun u hu => q u hu (hu.le.trans ha) t ht
      ((add_le_add le_rfl hu.le).trans ta) _ hb rfl s hs
  · rintro x u rfl
    obtain ⟨hx,hu⟩ := deep x u (T 6)
    have e : t+1+u ≤ A := by
      rw [add_assoc,add_comm (1:N)]
      exact (add_le_add le_rfl ((w.discrete ..).mpr hu)).trans ta
    have f := (le_add_of_nonneg_right (w.nn u)).trans e
    refine q u hu (hu.le.trans ha) (t+1) f e _ (remEntry ..).le rfl _ ?_
    rw [g _ ((w.discrete ..).mp f)]
    exact pairMono (pairMono (hx.le.trans ha) (hx.le.trans ha)) hs
  exact fun x h => p s ((D03.ltNext w).mpr (hs.trans hb)) (hs.trans hb) x (h.trans ha)

theorem correctTable (L : Nat) (K : N) (g : grows A B D) :
    ∃ l b d, stackRules w A B (lookup l b d) ∧ rules w L K A B D (lookup l b d) ∧
      (lookup l b d 0 0 A 0 ↔ FormN w L K A) := by
  obtain ⟨l,b,d,h⟩ := truth L K A B
  have p (i) : ScopeAgree (lookup l b d) (actual w L K) A B i :=
    fun s _ hs x hx => ⟨h 3 (by decide) _ hs _ hx _ (w.nn _),h 4 (by decide) _ hs _ hx _ (w.nn _)⟩
  have q (i) : Agree (lookup l b d) (actual w L K) A B D i :=
    fun a _ ha _ _ _ y hy _ s hs =>
      ⟨h 0 (by decide) _ (hs.trans hy) _ ha _ (w.nn _),
       h 1 (by decide) _ (hs.trans hy) _ ha _ (w.nn _),
       fun n hn => h 2 (by decide) _ (hs.trans hy) _ ha _ (hn.trans ha)⟩
  refine ⟨l,b,d,?_,?_,h 0 (by decide) _ (w.nn _) _ le_rfl _ (w.nn _)⟩
  · intro s hs x hx
    have j := p (s+1) s ((D03.ltNext w).mpr le_rfl) hs x hx
    exact ⟨j.1.trans ((scopeEq L K s x false).trans (scopeCong false
      (fun u hu => (p s u hu (hu.le.trans hs) x hx).1)).symm),
      j.2.trans ((scopeEq L K s x true).trans (scopeCong true
      (fun u hu => (p s u hu (hu.le.trans hs) x hx).2)).symm)⟩
  rintro a ha t ht e _ hy rfl s hs
  have j := q (a+1) a ((D03.ltNext w).mpr le_rfl) ha t ht e _ hy rfl s hs
  have c := children L K g (p _) (q _) e hs
  exact ⟨j.1.trans ((formEq ..).trans c.1.symm),j.2.1.trans ((termEq ..).trans c.2.1.symm),
    fun n hn => (j.2.2 n hn).trans ((listEq ..).trans (c.2.2 n hn).symm)⟩

/- Uniform bounded formulas. The forbidden set index is tracked even
under number binders, so the resulting matrices can be used directly
in comprehension. -/
namespace Uniform
structure Ctx where
  U : Nat
  n : Nat
  I : World → Type
  env : ∀ w, I w → Env w
def Ctx.push (c : Ctx) : Ctx :=
  ⟨c.U,c.n+1,fun w => c.I w × w.Num,fun w i => update (c.env w i.1) c.n i.2⟩
abbrev Fn (c : Ctx) := ∀ w, c.I w → w.Num
abbrev Pr (c : Ctx) := ∀ w, c.I w → Prop
def Arg (c : Ctx) (f : Fn c) := ∃ j < c.n, ∀ w i, c.env w i j = f w i
def Expr (c : Ctx) (f : Fn c) := ∃ t, ∀ w i, Value w (c.env w i) c.n t (f w i)
def Rep (c : Ctx) (C : Formula → Prop) (p : Pr c) :=
  ∃ a, C a ∧ c.U ∉ a.fs ∧ ∀ w i r, (∀ j < c.n, r j = c.env w i j) → (S w r a ↔ p w i)
abbrev Bd (c : Ctx) := Rep c Delta0
abbrev Sig (c : Ctx) := Rep c Sigma1
variable {c : Ctx} {f g h k : Fn c} {p q : Pr c}
theorem Arg.last : Arg c.push (fun _ i => i.2) :=
  ⟨c.n,Nat.lt_succ_self _,fun _ _ => update_self ..⟩
theorem Arg.up (a : Arg c f) : Arg c.push (fun w i => f w i.1) := by
  obtain ⟨j,h,e⟩ := a
  exact ⟨j,Nat.lt_succ_of_lt h,fun w i => (update_of_ne h.ne _ _).trans (e w i.1)⟩
theorem Arg.val (a : Arg c f) : Expr c f := by
  obtain ⟨j,h,e⟩ := a
  exact ⟨v j,fun w i r hr => (ev ..).trans ((hr j h).trans (e w i))⟩
theorem Expr.up (a : Expr c f) : Expr c.push (fun w i => f w i.1) := by
  obtain ⟨t,e⟩ := a
  exact ⟨t,fun w i => (e w i.1).up i.2⟩
theorem Expr.zero : Expr c (fun _ _ => 0) := ⟨Arithmetic.zero,fun _ _ => .zero⟩
theorem Expr.one : Expr c (fun _ _ => 1) := ⟨TwoSort.one,fun _ _ => .one⟩
theorem Expr.tag (m) : Expr c (fun w _ => Bridge.tag w m) :=
  ⟨Arithmetic.numeral m,fun _ _ => .tag _⟩
theorem Expr.pair (a : Expr c f) (b : Expr c g) :
    Expr c (fun w i => pairN w (f w i) (g w i)) := by
  obtain ⟨t,e⟩ := a
  obtain ⟨u,l⟩ := b
  exact ⟨RM.pair t u,fun w i => (e w i).pair (l w i)⟩
theorem Expr.succ (a : Expr c f) : Expr c (fun w i => f w i + 1) := by
  obtain ⟨t,e⟩ := a
  exact ⟨Arithmetic.succ t,fun w i => (e w i).succ⟩
theorem Expr.add (a : Expr c f) (b : Expr c g) :
    Expr c (fun w i => f w i + g w i) := by
  obtain ⟨t,e⟩ := a
  obtain ⟨u,l⟩ := b
  exact ⟨Arithmetic.add t u,fun w i r h =>
    (D03.ea ..).trans (congrArg₂ (·+·) (e w i r h) (l w i r h))⟩

theorem Bd.eq (a : Expr c f) (b : Expr c g) : Bd c (fun w i => f w i = g w i) := by
  obtain ⟨t,e⟩ := a
  obtain ⟨u,l⟩ := b
  exact ⟨.equal t u,.equal ..,by simp [Formula.fs],fun w i r h =>
    (sEq ..).trans (by rw [e w i r h,l w i r h])⟩
theorem fsCmp (e : Bool) (a b : Tm) : (comparison e a b).fs = ∅ := by
  cases e <;> rfl
theorem Bd.le (a : Expr c f) (b : Expr c g) : Bd c (fun w i => f w i ≤ g w i) := by
  obtain ⟨t,e⟩ := a
  obtain ⟨u,l⟩ := b
  exact ⟨comparison false t u,.cmp ..,by simp [fsCmp],fun w i r h =>
    (sLe w r t u).trans (by rw [e w i r h,l w i r h])⟩
theorem Bd.lt (a : Expr c f) (b : Expr c g) : Bd c (fun w i => f w i < g w i) := by
  obtain ⟨t,e⟩ := a
  obtain ⟨u,l⟩ := b
  exact ⟨comparison true t u,.cmp ..,by simp [fsCmp],fun w i r h =>
    (sLt w r t u).trans (by rw [e w i r h,l w i r h])⟩
theorem Bd.mem {L} (a : Expr c f) (h : c.U ≠ L) :
    Bd c (fun w i => memberN w L (f w i)) := by
  obtain ⟨t,e⟩ := a
  exact ⟨.mem t L,.mem ..,by simp [Formula.fs,h],fun w i r hr =>
    (sMember ..).trans (by rw [e w i r hr])⟩
theorem Bd.read (a : Expr c f) (b : Expr c g) (d : Expr c h) (z : Expr c k) :
    Bd c (fun w i => k w i = entry w (f w i) (g w i) (h w i)) := by
  obtain ⟨t,e⟩ := a
  obtain ⟨u,l⟩ := b
  obtain ⟨v',j⟩ := d
  obtain ⟨y,o⟩ := z
  have fs : (RMRecords.read t u v' y).fs = ∅ := by
    simp [RMRecords.read,residue,boundedEx,division,Formula.ex,Formula.conj,Formula.fs,fsCmp,
      show ∀ x y, (TwoSort.le x y).fs = ∅ from fun _ _ => rfl,
      show ∀ x y, (TwoSort.lt x y).fs = ∅ from fun _ _ => rfl]
  exact ⟨RMRecords.read t u v' y,readD ..,by simp [fs],fun w i r hr =>
    (sRead ..).trans (by rw [e w i r hr,l w i r hr,j w i r hr,o w i r hr])⟩
theorem Bd.neg (a : Bd c p) : Bd c (fun w i => ¬p w i) := by
  obtain ⟨t,d,h,e⟩ := a
  exact ⟨.neg t,.neg d,h,fun w i r hr => (sNeg ..).trans (not_congr (e w i r hr))⟩
theorem Bd.and (a : Bd c p) (b : Bd c q) : Bd c (fun w i => p w i ∧ q w i) := by
  obtain ⟨t,d,h,e⟩ := a
  obtain ⟨v',D,H,E⟩ := b
  exact ⟨.conj t v',dc d D,by simp [Formula.conj,Formula.fs,h,H],
    fun w i r hr => (sAnd ..).trans (and_congr (e w i r hr) (E w i r hr))⟩
theorem Bd.or (a : Bd c p) (b : Bd c q) : Bd c (fun w i => p w i ∨ q w i) := by
  obtain ⟨t,d,h,e⟩ := a
  obtain ⟨v',D,H,E⟩ := b
  exact ⟨.disj t v',.imp (.neg d) D,by simp [Formula.disj,Formula.fs,h,H],
    fun w i r hr => (sOr ..).trans (or_congr (e w i r hr) (E w i r hr))⟩
theorem Bd.imp (a : Bd c p) (b : Bd c q) : Bd c (fun w i => p w i → q w i) := by
  obtain ⟨t,d,h,e⟩ := a
  obtain ⟨v',D,H,E⟩ := b
  exact ⟨.imp t v',.imp d D,by simp [Formula.fs,h,H],
    fun w i r hr => (sImp ..).trans (imp_congr (e w i r hr) (E w i r hr))⟩
theorem Bd.iff (a : Bd c p) (b : Bd c q) : Bd c (fun w i => p w i ↔ q w i) := by
  obtain ⟨t,d,h,e⟩ := a
  obtain ⟨v',D,H,E⟩ := b
  exact ⟨.iff t v',dc (.imp d D) (.imp D d),by simp [Formula.iff,Formula.conj,Formula.fs,h,H],
    fun w i r hr => (sIff ..).trans (iff_congr (e w i r hr) (E w i r hr))⟩

variable {F : ∀ w, c.I w → w.Num → Prop}
theorem pushEq {W : World} {i : c.I W} {r : Env W}
    (hr : ∀ j < c.n, r j = c.env W i j) (x : W.Num) :
    ∀ j < c.push.n, update r c.n x j = c.push.env W (i,x) j := by
  intro j h
  change j < c.n+1 at h
  change _ = update (c.env W i) c.n x j
  rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl|e
  · simp
  simp [e.ne,hr _ e]

theorem Bd.ex (a : Arg c f) (b : Bd c.push (fun w i => F w i.1 i.2)) :
    Bd c (fun w i => ∃ x ≤ f w i, F w i x) := by
  obtain ⟨j,h,e⟩ := a
  obtain ⟨t,d,g,l⟩ := b
  refine ⟨boundedEx false c.n (v j) t,.ex _ _ _ (by simp [v,FirstOrder.Language.Term.varFinset,h.ne']) d,
    by simp [boundedEx,Formula.ex,Formula.conj,Formula.fs,fsCmp]; exact g,fun w i r hr => ?_⟩
  rw [boundedEx,sEx]
  apply exists_congr
  intro x
  rw [sAnd]
  refine and_congr ?_ (l w (i,x) _ (pushEq hr x))
  exact (sLe w _ (v c.n) (v j)).trans (by rw [ev,ev,update_self,update_of_ne h.ne,hr j h,e])
theorem Bd.all (a : Arg c f) (b : Bd c.push (fun w i => F w i.1 i.2)) :
    Bd c (fun w i => ∀ x ≤ f w i, F w i x) := by
  obtain ⟨j,h,e⟩ := a
  obtain ⟨t,d,g,l⟩ := b
  refine ⟨boundedAll false c.n (v j) t,.all _ _ _ (by simp [v,FirstOrder.Language.Term.varFinset,h.ne']) d,
    by simp [boundedAll,Formula.fs,fsCmp]; exact g,fun w i r hr => ?_⟩
  rw [boundedAll,sAll]
  apply forall_congr'
  intro x
  rw [sImp]
  refine imp_congr ?_ (l w (i,x) _ (pushEq hr x))
  exact (sLe w _ (v c.n) (v j)).trans (by rw [ev,ev,update_self,update_of_ne h.ne,hr j h,e])
theorem Bd.strict (a : Arg c f) (b : Bd c.push (fun w i => F w i.1 i.2)) :
    Bd c (fun w i => ∀ x < f w i, F w i x) := by
  obtain ⟨j,h,e⟩ := a
  obtain ⟨t,d,g,l⟩ := b
  refine ⟨boundedAll true c.n (v j) t,.all _ _ _ (by simp [v,FirstOrder.Language.Term.varFinset,h.ne']) d,
    by simp [boundedAll,Formula.fs,fsCmp]; exact g,fun w i r hr => ?_⟩
  rw [boundedAll,sAll]
  apply forall_congr'
  intro x
  rw [sImp]
  refine imp_congr ?_ (l w (i,x) _ (pushEq hr x))
  exact (sLt w _ (v c.n) (v j)).trans (by rw [ev,ev,update_self,update_of_ne h.ne,hr j h,e])
theorem Bd.someLt (a : Arg c f) (b : Bd c.push (fun w i => F w i.1 i.2)) :
    Bd c (fun w i => ∃ x < f w i, F w i x) := by
  obtain ⟨j,h,e⟩ := a
  obtain ⟨t,d,g,l⟩ := b
  refine ⟨boundedEx true c.n (v j) t,.ex _ _ _ (by simp [v,FirstOrder.Language.Term.varFinset,h.ne']) d,
    by simp [boundedEx,Formula.ex,Formula.conj,Formula.fs,fsCmp]; exact g,fun w i r hr => ?_⟩
  rw [boundedEx,sEx]
  apply exists_congr
  intro x
  rw [sAnd]
  refine and_congr ?_ (l w (i,x) _ (pushEq hr x))
  exact (sLt w _ (v c.n) (v j)).trans (by rw [ev,ev,update_self,update_of_ne h.ne,hr j h,e])

theorem Sig.ex (b : Sig c.push (fun w i => F w i.1 i.2)) :
    Sig c (fun w i => ∃ x, F w i x) := by
  obtain ⟨t,d,g,l⟩ := b
  exact ⟨.ex c.n t,sx _ d,g,fun w i r hr => (sEx ..).trans
    (exists_congr fun x => l w (i,x) _ (pushEq hr x))⟩
theorem Bd.sig (a : Bd c p) : Sig c p := by
  obtain ⟨t,d,g,l⟩ := a
  exact ⟨t,sd d,g,l⟩
theorem Bd.hit {u v' : Fn c} (m : Nat) (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (s : Expr c k) (a : Expr c u) (n : Expr c v') :
    Bd c (fun w i => lookup (f w i) (g w i) (h w i) m (k w i) (u w i) (v' w i)) := by
  unfold lookup Before key
  apply Bd.someLt l
  exact Bd.read b.up.val d.up.val Arg.last.val
    (.pair (.tag m) (.pair s.up (.pair a.up n.up)))

variable {u z y o j M : Fn c}
theorem Bd.scope (e : Bool) (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (s : Arg c k) (x : Arg c u) :
    Bd c (fun w i => scopeStep w (lookup (f w i) (g w i) (h w i)) e (k w i) (u w i)) := by
  unfold scopeStep
  apply Bd.or
  · cases e
    · exact Bd.neg (.eq .zero .zero)
    exact Bd.eq s.val .zero
  apply Bd.ex s
  apply Bd.ex s.up
  apply Bd.ex s.up.up
  apply Bd.and (Bd.eq s.up.up.up.val (.pair (.pair Arg.last.up.up.val Arg.last.up.val) Arg.last.val))
  apply Bd.or
  · cases e
    · exact Bd.and (.eq x.up.up.up.val Arg.last.up.up.val) (.eq x.up.up.up.val Arg.last.up.val)
    exact Bd.neg (.eq .zero .zero)
  exact Bd.and (.neg (.eq x.up.up.up.val Arg.last.up.up.val))
    (.and (.neg (.eq x.up.up.up.val Arg.last.up.val))
    (.hit (if e then 4 else 3) l.up.up.up b.up.up.up d.up.up.up Arg.last.val x.up.up.up.val .zero))

theorem Bd.form (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (s : Arg c k) (a : Arg c u) (e : c.U ≠ L) :
    Bd c (fun w i => formStep w L (lookup (f w i) (g w i) (h w i)) (k w i) (u w i)) := by
  unfold formStep
  apply Bd.or
  · apply Bd.ex a
    apply Bd.ex a.up
    apply Bd.ex Arg.last
    exact Bd.and (.eq a.up.up.up.val (.pair (.tag 2) (.pair Arg.last.up.up.val Arg.last.up.val)))
      (.and (.mem (.pair .one (.pair Arg.last.up.up.val Arg.last.val)) e)
      (.hit 2 l.up.up.up b.up.up.up d.up.up.up s.up.up.up.val Arg.last.up.val Arg.last.val))
  apply Bd.or
  · apply Bd.ex a
    apply Bd.ex a.up
    exact Bd.and (.eq a.up.up.val (.pair (.tag 3) (.pair Arg.last.up.val Arg.last.val)))
      (.and (.hit 1 l.up.up b.up.up d.up.up s.up.up.val Arg.last.up.val .zero)
        (.hit 1 l.up.up b.up.up d.up.up s.up.up.val Arg.last.val .zero))
  apply Bd.or
  · apply Bd.ex a
    exact Bd.and (.eq a.up.val (.pair (.tag 4) Arg.last.val))
      (.hit 0 l.up b.up d.up s.up.val Arg.last.val .zero)
  apply Bd.or
  · apply Bd.ex a
    apply Bd.ex a.up
    have r : Expr c.push.push (fun _ _ => 1+1+1+1+1) := Expr.one.succ.succ.succ.succ
    exact Bd.and (.eq a.up.up.val (.pair r (.pair Arg.last.up.val Arg.last.val)))
      (.and (.hit 0 l.up.up b.up.up d.up.up s.up.up.val Arg.last.up.val .zero)
        (.hit 0 l.up.up b.up.up d.up.up s.up.up.val Arg.last.val .zero))
  apply Bd.ex a
  apply Bd.ex a.up
  exact Bd.and (.eq a.up.up.val (.pair (.tag 6) (.pair Arg.last.up.val Arg.last.val)))
    (.hit 0 l.up.up b.up.up d.up.up
      (.pair (.pair Arg.last.up.val Arg.last.up.val) s.up.up.val) Arg.last.val .zero)

theorem Bd.term (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (s : Arg c k) (a : Arg c u) (K : Arg c z) (e : c.U ≠ L) :
    Bd c (fun w i => termStep w L (z w i) (lookup (f w i) (g w i) (h w i)) (k w i) (u w i)) := by
  unfold termStep
  apply Bd.or
  · apply Bd.ex a
    exact Bd.and (.eq a.up.val (.pair .zero Arg.last.val))
      (.or (.hit 3 l.up b.up d.up s.up.val Arg.last.val .zero)
        (.and (.lt Arg.last.val K.up.val) (.hit 4 l.up b.up d.up s.up.val Arg.last.val .zero)))
  apply Bd.ex a
  apply Bd.ex a.up
  apply Bd.ex Arg.last
  exact Bd.and (.eq a.up.up.up.val (.pair .one (.pair Arg.last.up.up.val Arg.last.up.val)))
    (.and (.mem (.pair .zero (.pair Arg.last.up.up.val Arg.last.val)) e)
    (.hit 2 l.up.up.up b.up.up.up d.up.up.up s.up.up.up.val Arg.last.up.val Arg.last.val))

theorem Bd.list (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (s : Arg c k) (a : Arg c u) (n : Arg c z) :
    Bd c (fun w i => listStep w (lookup (f w i) (g w i) (h w i)) (k w i) (u w i) (z w i)) := by
  unfold listStep
  apply Bd.or (Bd.and (.eq n.val .zero) (.eq a.val .zero))
  apply Bd.ex a
  apply Bd.ex a.up
  apply Bd.ex Arg.last
  exact Bd.and (.eq n.up.up.up.val Arg.last.val.succ)
    (.and (.eq a.up.up.up.val (.pair Arg.last.up.up.val Arg.last.up.val))
    (.and (.hit 1 l.up.up.up b.up.up.up d.up.up.up s.up.up.up.val Arg.last.up.up.val .zero)
      (.hit 2 l.up.up.up b.up.up.up d.up.up.up s.up.up.up.val Arg.last.up.val Arg.last.val)))

theorem Bd.stack (l : Arg c f) (b : Arg c g) (d : Arg c h) (a : Arg c k) (B : Arg c u) :
    Bd c (fun w i => stackRules w (k w i) (u w i) (lookup (f w i) (g w i) (h w i))) := by
  unfold stackRules
  apply Bd.all B
  apply Bd.all a.up
  exact Bd.and
    (.iff (.hit 3 l.up.up b.up.up d.up.up Arg.last.up.val Arg.last.val .zero)
      (.scope false l.up.up b.up.up d.up.up Arg.last.up .last))
    (.iff (.hit 4 l.up.up b.up.up d.up.up Arg.last.up.val Arg.last.val .zero)
      (.scope true l.up.up b.up.up d.up.up Arg.last.up .last))

theorem Bd.rules (l : Arg c f) (b : Arg c g) (d : Arg c h) (a : Arg c k) (B : Arg c u)
    (D : Arg c z) (K : Arg c y) (e : c.U ≠ L) :
    Bd c (fun w i => Parsing.rules w L (y w i) (k w i) (u w i) (z w i)
      (lookup (f w i) (g w i) (h w i))) := by
  unfold Parsing.rules
  apply Bd.all a
  apply Bd.all a.up
  apply Bd.imp (Bd.le (.add Arg.last.val Arg.last.up.val) a.up.up.val)
  apply Bd.all B.up.up
  apply Bd.imp (Bd.read B.up.up.up.val D.up.up.up.val Arg.last.up.val Arg.last.val)
  apply Bd.all Arg.last
  have p := l.up.up.up.up
  have q := b.up.up.up.up
  have r := d.up.up.up.up
  apply Bd.and (Bd.iff (.hit 0 p q r Arg.last.val Arg.last.up.up.up.val .zero)
    (.form p q r .last Arg.last.up.up.up e))
  apply Bd.and (Bd.iff (.hit 1 p q r Arg.last.val Arg.last.up.up.up.val .zero)
    (.term p q r .last Arg.last.up.up.up K.up.up.up.up e))
  apply Bd.all Arg.last.up.up.up
  exact Bd.iff (.hit 2 p.up q.up r.up Arg.last.up.val Arg.last.up.up.up.up.val Arg.last.val)
    (.list p.up q.up r.up Arg.last.up Arg.last.up.up.up.up .last)

theorem Bd.growth (a : Arg c f) (B : Arg c g) (D : Arg c h) :
    Bd c (fun w i => grows (f w i) (g w i) (h w i)) := by
  let p := fun (w : World) (i : c.I w) => ∀ t < f w i, ∃ x ≤ g w i,
    x = entry w (g w i) (h w i) t ∧ pairN w (pairN w (f w i) (f w i)) x =
      entry w (g w i) (h w i) (t+1)
  have E : p = (fun w i => grows (f w i) (g w i) (h w i)) := by
    funext w i
    apply propext
    simp [p,grows,(remEntry ..).le,eq_comm]
  rw [← E]
  unfold p
  apply Bd.strict a
  apply Bd.ex B.up
  exact Bd.and (.read B.up.up.val D.up.up.val Arg.last.up.val Arg.last.val)
    (.read B.up.up.val D.up.up.val Arg.last.up.val.succ
      (.pair (.pair a.up.up.val a.up.up.val) Arg.last.val))

variable {f' g' h' : Fn c}
theorem Bd.same (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (l' : Arg c f') (b' : Arg c g') (d' : Arg c h') (m : Nat)
    (s : Expr c k) (a : Expr c u) (n : Expr c z) :
    Bd c (fun w i => lookup (f w i) (g w i) (h w i) m (k w i) (u w i) (z w i) ↔
      lookup (f' w i) (g' w i) (h' w i) m (k w i) (u w i) (z w i)) :=
  Bd.iff (.hit m l b d s a n) (.hit m l' b' d' s a n)

theorem Bd.sameStack (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (l' : Arg c f') (b' : Arg c g') (d' : Arg c h') (a : Arg c k) (B : Arg c u) (i : Arg c z) :
    Bd c (fun w j => ScopeAgree (lookup (f w j) (g w j) (h w j))
      (lookup (f' w j) (g' w j) (h' w j)) (k w j) (u w j) (z w j)) := by
  unfold ScopeAgree
  apply Bd.strict i
  apply Bd.imp (Bd.le Arg.last.val B.up.val)
  apply Bd.all a.up
  exact Bd.and (.same l.up.up b.up.up d.up.up l'.up.up b'.up.up d'.up.up 3
    Arg.last.up.val Arg.last.val .zero)
    (.same l.up.up b.up.up d.up.up l'.up.up b'.up.up d'.up.up 4 Arg.last.up.val Arg.last.val .zero)

theorem Bd.agree (l : Arg c f) (b : Arg c g) (d : Arg c h)
    (l' : Arg c f') (b' : Arg c g') (d' : Arg c h') (a : Arg c k) (B : Arg c u)
    (D : Arg c y) (i : Arg c z) :
    Bd c (fun w j => Agree (lookup (f w j) (g w j) (h w j))
      (lookup (f' w j) (g' w j) (h' w j)) (k w j) (u w j) (y w j) (z w j)) := by
  unfold Agree AgreeAt
  apply Bd.strict i
  apply Bd.imp (Bd.le Arg.last.val a.up.val)
  apply Bd.all a.up
  apply Bd.imp (Bd.le (.add Arg.last.val Arg.last.up.val) a.up.up.val)
  apply Bd.all B.up.up
  apply Bd.imp (Bd.read B.up.up.up.val D.up.up.up.val Arg.last.up.val Arg.last.val)
  apply Bd.all Arg.last
  have p := l.up.up.up.up
  have q := b.up.up.up.up
  have r := d.up.up.up.up
  have x := l'.up.up.up.up
  have v := b'.up.up.up.up
  have t := d'.up.up.up.up
  apply Bd.and (Bd.same p q r x v t 0 Arg.last.val Arg.last.up.up.up.val .zero)
  apply Bd.and (Bd.same p q r x v t 1 Arg.last.val Arg.last.up.up.up.val .zero)
  apply Bd.all Arg.last.up.up.up
  exact Bd.same p.up q.up r.up x.up v.up t.up 2 Arg.last.up.val Arg.last.up.up.up.up.val Arg.last.val

def start (U n : Nat) : Ctx := ⟨U,n,Env,fun _ r => r⟩
theorem slotArg {n U i} (h : i < n) : Arg (start U n) (fun _ r => r i) :=
  ⟨i,h,fun _ _ => rfl⟩

theorem unary {n U} {p : Pr (start U n).push} (a : Bd (start U n).push p) (r : Env w) :
    Unary w (fun x => p w (r,x)) := by
  obtain ⟨t,d,_,e⟩ := a
  exact ⟨r,n,t,.basic d,fun i => e w (r,i.2)⟩
end Uniform
open Uniform

theorem compare {l b d l' b' d' : N} (g : grows A B D)
    (p : stackRules w A B (lookup l b d)) (q : rules w L K A B D (lookup l b d))
    (p' : stackRules w A B (lookup l' b' d')) (q' : rules w L K A B D (lookup l' b' d')) :
    lookup l b d 0 0 A 0 ↔ lookup l' b' d' 0 0 A 0 := by
  let r : Env w := fun i => match i with
    | 0 => l | 1 => b | 2 => d | 3 => l' | 4 => b' | 5 => d' | 6 => A | 7 => B | _ => D
  let H : Rel w := lookup l b d
  let G : Rel w := lookup l' b' d'
  have u : Unary w (ScopeAgree H G A B) :=
    unary (Bd.sameStack (slotArg (U := 0) (by decide : 0 < 9)).up
      (slotArg (U := 0) (by decide : 1 < 9)).up
      (slotArg (U := 0) (by decide : 2 < 9)).up
      (slotArg (U := 0) (by decide : 3 < 9)).up
      (slotArg (U := 0) (by decide : 4 < 9)).up
      (slotArg (U := 0) (by decide : 5 < 9)).up
      (slotArg (U := 0) (by decide : 6 < 9)).up
      (slotArg (U := 0) (by decide : 7 < 9)).up .last) r
  have v' : Unary w (Agree H G A B D) :=
    unary (Bd.agree (slotArg (U := 0) (by decide : 0 < 9)).up
      (slotArg (U := 0) (by decide : 1 < 9)).up
      (slotArg (U := 0) (by decide : 2 < 9)).up
      (slotArg (U := 0) (by decide : 3 < 9)).up
      (slotArg (U := 0) (by decide : 4 < 9)).up
      (slotArg (U := 0) (by decide : 5 < 9)).up
      (slotArg (U := 0) (by decide : 6 < 9)).up
      (slotArg (U := 0) (by decide : 7 < 9)).up
      (slotArg (U := 0) (by decide : 8 < 9)).up .last) r
  have st : ScopeAgree H G A B (B+1) := by
    refine Positive.induction u (fun s hs => ((w.nn s).not_gt hs).elim) ?_ _
    intro i ih s hs h x hx
    rcases below w hs with e|rfl
    · exact ih _ e h x hx
    have j := p s h x hx
    have k := p' s h x hx
    exact ⟨j.1.trans ((scopeCong false
      (fun t ht => (ih t ht (ht.le.trans h) x hx).1)).trans k.1.symm),
      j.2.trans ((scopeCong true
      (fun t ht => (ih t ht (ht.le.trans h) x hx).2)).trans k.2.symm)⟩
  have ag : Agree H G A B D (A+1) := by
    refine Positive.induction v' (fun a ha => ((w.nn a).not_gt ha).elim) ?_ _
    intro i ih a ha h t ht e y hy ey s hs
    rcases below w ha with j|rfl
    · exact ih _ j h t ht e y hy ey s hs
    have j := q a h t ht e y hy ey s hs
    have k := q' a h t ht e y hy ey s hs
    have c := children L K g st ih e (hs.trans_eq ey)
    exact ⟨j.1.trans (c.1.trans k.1.symm),j.2.1.trans (c.2.1.trans k.2.1.symm),
      fun n hn => (j.2.2 n hn).trans ((c.2.2 n hn).trans (k.2.2 n hn).symm)⟩
  exact (ag A ((D03.ltNext w).mpr le_rfl) le_rfl 0 (w.nn _) (zero_add A).le
    _ (remEntry ..).le rfl 0 (w.nn _)).1

variable (w L)
def off (x : N) := ¬ ∃ i ≤ x, ∃ j ≤ x, x = P i j
def test (yes : Bool) (x : N) :=
  ∃ K A B D l b d,
    (if yes then ¬ (0:N) = 0 else off w x) ∨
    (x = P K A ∧ grows A B D ∧ stackRules w A B (lookup l b d) ∧
      rules w L K A B D (lookup l b d) ∧
      (if yes then lookup l b d 0 0 A 0 else ¬ lookup l b d 0 0 A 0))
variable {w L}

theorem pairTest (L : Nat) (yes : Bool) (K A : N) :
    test w L yes (P K A) ↔ if yes then FormN w L K A else ¬ FormN w L K A := by
  constructor
  · rintro ⟨k,a,B,D,l,b,d,h|⟨e,g,p,q,j⟩⟩
    · cases yes
      · exact (h ⟨K,(pBound ..).1,A,(pBound ..).2,rfl⟩).elim
      exact (h rfl).elim
    obtain ⟨rfl,rfl⟩ := pInj w e
    obtain ⟨l',b',d',p',q',h⟩ := correctTable L K g
    rw [← h,← compare g p q p' q']
    exact j
  intro h
  obtain ⟨B,D,g⟩ := growth A
  obtain ⟨l,b,d,p,q,j⟩ := correctTable L K g
  rw [← j] at h
  exact ⟨K,A,B,D,l,b,d,.inr ⟨rfl,g,p,q,h⟩⟩

theorem complementary (L : Nat) (x : N) : test w L true x ↔ ¬ test w L false x := by
  by_cases h : off w x
  · have f : test w L false x := ⟨0,0,0,0,0,0,0,.inl h⟩
    refine ⟨?_,fun g => (g f).elim⟩
    rintro ⟨k,a,B,D,l,b,d,g|⟨rfl,_⟩⟩
    · exact (g rfl).elim
    exact (h ⟨k,(pBound ..).1,a,(pBound ..).2,rfl⟩).elim
  unfold off at h
  obtain ⟨i,_,j,_,rfl⟩ := not_not.mp h
  simp [pairTest]

theorem represent (L : Nat) (yes : Bool) :
    Sig (start (L+1) 1) (fun w r => test w L yes (r 0)) := by
  have x := slotArg (U := L+1) (by decide : 0 < 1)
  unfold test
  apply Sig.ex
  apply Sig.ex
  apply Sig.ex
  apply Sig.ex
  apply Sig.ex
  apply Sig.ex
  apply Sig.ex
  apply Bd.sig
  apply Bd.or
  · cases yes
    · unfold off
      apply Bd.neg
      apply Bd.ex x.up.up.up.up.up.up.up
      apply Bd.ex x.up.up.up.up.up.up.up.up
      exact Bd.eq x.up.up.up.up.up.up.up.up.up.val (.pair Arg.last.up.val Arg.last.val)
    exact Bd.neg (.eq .zero .zero)
  apply Bd.and (Bd.eq x.up.up.up.up.up.up.up.val
    (.pair Arg.last.up.up.up.up.up.up.val Arg.last.up.up.up.up.up.val))
  apply Bd.and (Bd.growth Arg.last.up.up.up.up.up Arg.last.up.up.up.up Arg.last.up.up.up)
  apply Bd.and (Bd.stack Arg.last.up.up Arg.last.up .last Arg.last.up.up.up.up.up Arg.last.up.up.up.up)
  refine Bd.and (Bd.rules Arg.last.up.up Arg.last.up .last Arg.last.up.up.up.up.up Arg.last.up.up.up.up
    Arg.last.up.up.up Arg.last.up.up.up.up.up.up ?_) ?_
  · exact Nat.succ_ne_self L
  cases yes
  · exact Bd.neg (.hit 0 Arg.last.up.up Arg.last.up .last .zero Arg.last.up.up.up.up.up.val .zero)
  exact Bd.hit 0 Arg.last.up.up Arg.last.up .last .zero Arg.last.up.up.up.up.up.val .zero

open RMLogic.Derivation
open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation

theorem liftSetExists {p q : Formula} (u : Nat) (h : Derives RCA0 (.imp p q)) :
    Derives RCA0 (.imp (.exSet u p) (.exSet u q)) := by
  have inst : Derives RCA0 (.imp (.allSet u q.neg) q.neg) :=
    ⟨.instSet u q.neg u q.neg (by
      have e : update id u u = (id : Nat → Nat) := by
        funext z
        by_cases g : z = u <;> simp [g]
      simp [Formula.instSet,e,unchanged,Formula.Alpha])⟩
  have g := composeD (contraposeD h) inst
  apply contraposeD
  exact ⟨.mp (.distSet u _ _ (by simp [Formula.fs])) (.genSet u g.some)⟩

theorem parsing : Expected.parsing := by
  intro L
  obtain ⟨p,hp,fp,sp⟩ := represent L true
  obtain ⟨q,hq,fq,sq⟩ := represent L false
  have pos (w : World) (r : Env w) : S w r p ↔ test w L true (r 0) :=
    sp w r r fun _ _ => rfl
  have neg (w : World) (r : Env w) : S w r q ↔ test w L false (r 0) :=
    sq w r r fun _ _ => rfl
  have dec : Derives RCA0 (.all 0 (.iff p q.neg)) := by
    apply prove
    intro W r
    rw [sAll]
    intro x
    rw [sIff,sNeg,pos,neg]
    exact complementary L _
  have ax : deltaInstance 0 (L+1) p q ∈ RCA0 :=
    Or.inr ⟨0,L+1,p,q,hp,hq,fp,fq,rfl⟩
  have existsSet := mp (RMLogic.specializeClosure ⟨.premise _ ax⟩) dec
  apply liftD
  refine mp (liftSetExists (L+1) ?_) existsSet
  apply prove
  intro W r
  rw [sImp]
  intro h
  have H := (sAll ..).mp h
  apply discharge
    (allV (fun k => allV fun a =>
      iffV (memV ((Value.var.up a).pair .var)) (formV (Value.var.up a) .var)))
  intro k a
  have f := (sIff ..).mp (H (pairN W k a))
  rw [sMember,varE,pos,update_self,pairTest] at f
  exact f

end
end PC2D1.FND05.RMSyntax.Parsing
