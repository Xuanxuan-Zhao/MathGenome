import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruthBinder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMTruthBinder
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMSyntax Bridge Bridge.Positive
open Parsing RMTruthRename
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {w : World}
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w
local notation "T" => tag w

variable (w) in
def ren (L : Nat) (f : N → N → Prop) : Rule w := fun p q =>
  SyntaxN w L (fun _ => (0:N) ≠ 0) none p q ∨
  ∃ s x y n, q = nodeN w 1 s (varN w x) (varN w y) n ∧
    f x y ∧ Recorded w (MatchStep w true x y) s

variable {L : Nat} {f : World.Num w → World.Num w → Prop}
theorem persistent : Persistent w (ren w L f) := by
  intro p q h z a
  exact a.imp (syntaxPersistent h z) id

variable {ι : Type} {Γ : Context w ι} {a b c d i j : ι → World.Num w}
theorem stepDef (u : Term Γ a) (v : Term Γ b) (l : Term Γ c) (q : Term Γ d) :
    Def Γ (fun t => SyntaxN w L (fun _ => (0:N) ≠ 0) none
      (Before w (a t) (b t) (c t)) (d t)) := by
  unfold SyntaxN
  iterate 5 apply Def.ex
  apply Def.and (Def.eq q.up.up.up.up.up (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  exact (Def.or (.and (.eq Term.last.up.up.up.up .zero)
    (.or (.ex (.ex (.ex (.ex (.and (.mem (.pair .one (.pair Term.last.up.up.up Term.last.up.up)))
    (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 2) (.pair Term.last.up.up.up Term.last.up)))
    (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 2) (.pair Term.last.up.up.up Term.last)))
    (.before u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up (.node (.tag 2) Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up)))))))))
    (.or (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 3) (.pair Term.last.up.up.up Term.last.up.up)))
    (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 3) (.pair Term.last.up Term.last)))
    (.and (.before u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up (.node .one Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up .zero))
    (.before u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up (.node .one Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last .zero)))))))))
    (.or (.ex (.ex (.and (.eq Term.last.up.up.up.up (.pair (.tag 4) Term.last.up))
    (.and (.eq Term.last.up.up.up (.pair (.tag 4) Term.last))
    (.before u.up.up.up.up.up.up.up v.up.up.up.up.up.up.up l.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up Term.last.up Term.last .zero))))))
    (.or (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up.up (.imp Term.last.up.up.up Term.last.up.up))
    (.and (.eq Term.last.up.up.up.up.up (.imp Term.last.up Term.last))
    (.and (.before u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up .zero))
    (.before u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last .zero)))))))))
    (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 6) (.pair Term.last.up.up.up Term.last.up)))
    (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 6) (.pair Term.last.up.up Term.last)))
    (.before u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up (.node .zero (.pair (.pair Term.last.up.up.up Term.last.up.up) Term.last.up.up.up.up.up.up.up) Term.last.up Term.last .zero)))))))))))))
    (.or (.and (.or (.eq Term.last.up.up.up.up .one)
    (.eq Term.last.up.up.up.up (.tag 3)))
    (.or (.ex (.and (.eq Term.last.up.up.up (.pair .zero Term.last))
    (.or (.and (.eq Term.last.up.up.up.up.up (.tag 3))
    (.and (.eq Term.last.up.up.up Term.last.up.up)
    (.stack Term.last Term.last.up.up.up.up)))
    (.and (.eq Term.last.up.up.up.up.up .one)
    (.or (.ex (.and (.eq Term.last.up.up.up (.pair .zero Term.last))
    (.matchStack Term.last.up Term.last Term.last.up.up.up.up.up)))
    (.and (.ne .zero .zero)
    (.and (.eq Term.last.up.up.up Term.last.up.up)
    (.matchStack Term.last Term.last Term.last.up.up.up.up))))))))
    (.ex (.ex (.ex (.ex (.and (.mem (.pair .zero (.pair Term.last.up.up.up Term.last.up.up)))
    (.and (.eq Term.last.up.up.up.up.up.up (.pair .one (.pair Term.last.up.up.up Term.last.up)))
    (.and (.eq Term.last.up.up.up.up.up (.pair .one (.pair Term.last.up.up.up Term.last)))
    (.before u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up (.node (Term.last.up.up.up.up.up.up.up.up).succ Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up)))))))))))
    (.and (.or (.eq Term.last.up.up.up.up (.tag 2))
    (.eq Term.last.up.up.up.up (.tag 4)))
    (.or (.and (.eq Term.last .zero)
    (.and (.eq Term.last.up.up .zero)
    (.eq Term.last.up .zero)))
    (.ex (.ex (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up.up.up.up.up.up (Term.last).succ)
    (.and (.eq Term.last.up.up.up.up.up.up (Term.last.up.up.up.up.up).succ)
    (.and (.eq Term.last.up.up.up.up.up.up.up.up (.pair Term.last.up.up.up.up Term.last.up.up))
    (.and (.eq Term.last.up.up.up.up.up.up.up (.pair Term.last.up.up.up Term.last.up))
    (.and (.before u.up.up.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up.up.up (.node Term.last Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up .zero))
    (.before u.up.up.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up.up.up l.up.up.up.up.up.up.up.up.up.up.up (.node Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up Term.last.up Term.last.up.up.up.up.up)))))))))))))))))

/-- Project the source names onto both sides, stopping at the specified
singleton stack. A repeated binder above it is retained. -/
def Cut (t c d m : N) :=
  ∀ s, s < m → ∃ z, z = R c d s ∧ (s ≠ 0 ∨ z = 0) ∧ (s ≠ t ∨ z = 0) ∧
    ∀ i, i < s+1 → ∀ j, j < s+1 → ∀ r, r < s+1 →
      s = t ∨ s ≠ P (P i j) r ∨ ∃ y, y = R c d r ∧ z = P (P i i) y

theorem cutExists (t m : N) : ∃ c d, Cut t c d m := by
  have pos : Unary w (fun n => ∃ c d, Cut t c d n) := by
    let env : Env w := fun _ => t
    have a := param env (by decide : 0 < 1)
    refine ⟨env,1,?_⟩
    unfold Cut
    iterate 2 apply Def.ex
    apply Def.loop Term.last.up.up
    apply Def.ex
    apply Def.and (Def.read Term.last.up.up.up Term.last.up.up Term.last.up .last)
    apply Def.and (Def.or (.ne Term.last.up .zero) (.eq .last .zero))
    apply Def.and (Def.or (.ne Term.last.up a.up.up.up.up) (.eq .last .zero))
    apply Def.loop Term.last.up.succ
    apply Def.loop Term.last.up.up.succ
    apply Def.loop Term.last.up.up.up.succ
    apply Def.or (Def.eq Term.last.up.up.up.up a.up.up.up.up.up.up.up)
    apply Def.or (Def.ne Term.last.up.up.up.up (.pair (.pair Term.last.up.up Term.last.up) .last))
    apply Def.ex
    exact Def.and (.read Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up Term.last.up .last)
      (.eq Term.last.up.up.up.up (.pair (.pair Term.last.up.up.up Term.last.up.up.up) .last))
  refine Positive.induction pos ⟨0,0,fun s h => ((w.nn _).not_gt h).elim⟩ ?_ m
  rintro n ⟨c,d,h⟩
  have pick : ∃ z, (n ≠ 0 ∨ z = 0) ∧ (n ≠ t ∨ z = 0) ∧
      ∀ i j r, n ≠ t → n = P (P i j) r → z = P (P i i) (R c d r) := by
    by_cases e : n = t
    · exact ⟨0,.inr rfl,.inr rfl,fun _ _ _ ne => (ne e).elim⟩
    by_cases g : ∃ i j r, n = P (P i j) r
    · obtain ⟨i,j,r,rfl⟩ := g
      refine ⟨P (P i i) (R c d r),.inl (Witness.nonemptyStack _ _),.inl e,?_⟩
      intro x y u _ eq
      obtain ⟨p,rfl⟩ := pInj w eq
      rw [(pInj w p).1]
    exact ⟨0,.inr rfl,.inr rfl,fun i j r _ eq => (g ⟨i,j,r,eq⟩).elim⟩
  obtain ⟨z,h0,ht,g⟩ := pick
  obtain ⟨C,D,u,v⟩ := push w c d n z
  refine ⟨C,D,?_⟩
  intro s hs
  rcases RMGraphs.below w hs with l|rfl
  · obtain ⟨a,b,f,k,q⟩ := h s l
    refine ⟨a,b.trans (u s l).symm,f,k,?_⟩
    intro i hi j hj r hr
    rw [u r ((RMTables.ltNext.mp hr).trans_lt l)]
    exact q i hi j hj r hr
  refine ⟨z,v.symm,h0,ht,?_⟩
  intro i _ j _ r _
  by_cases e : s = t
  · exact .inl e
  by_cases p : s = P (P i j) r
  · exact .inr (.inr ⟨_,(u r ((tailSmall ..).trans_eq p.symm)).symm,g i j r e p⟩)
  exact .inr (.inl p)

variable {C D M I K X Y S A B E F G H : World.Num w}
local notation "bottom" => P (P I I) 0

theorem Cut.stop (h : Cut bottom C D M) (e : bottom < M) : R C D bottom = 0 := by
  obtain ⟨_,rfl,_,g,_⟩ := h _ e
  exact g.resolve_left (not_not.mpr rfl)

theorem Cut.cons (h : Cut bottom C D M) (e : P (P X Y) S < M)
    (ne : P (P X Y) S ≠ bottom) :
    R C D (P (P X Y) S) = P (P X X) (R C D S) := by
  obtain ⟨_,rfl,_,_,g⟩ := h _ e
  obtain ⟨p,q⟩ := pBound w (P X Y) S
  obtain ⟨a,b⟩ := pBound w X Y
  obtain ⟨_,rfl,k⟩ := ((g X (RMTables.ltNext.mpr (a.trans p)) Y (RMTables.ltNext.mpr
    (b.trans p)) S (RMTables.ltNext.mpr q)).resolve_left ne).resolve_left (not_not.mpr rfl)
  exact k

theorem cutMatch {e : Bool} (tab : Cut bottom C D M)
    (a : Recorded w (MatchStep w e X Y) S) (hs : S < M) (ok : e = true → X < K) :
    mat w false (R C D S) X ∨ (X = I ∨ X < K) ∧ mat w true (R C D S) X := by
  let Q := fun s => M ≤ s ∨ ∃ u, u = R C D s ∧
    (mat w false u X ∨ (X = I ∨ X < K) ∧ mat w true u X)
  have pos : Unary w Q := by
    let r : Env w := fun j => match j with
      | 0 => M | 1 => C | 2 => D | 3 => X | 4 => I | _ => K
    have t (j) (hj : j < 6) := (param r hj).up
    refine ⟨r,6,Def.or (.le (param r (by decide : 0 < 6)) .last) ?_⟩
    apply Def.ex
    have x := t 3 (by decide)
    exact Def.and (.read (t 1 (by decide)) (t 2 (by decide)) Term.last.up .last)
      (.or (.matchStack x x .last)
        (.and (.or (.eq x (t 4 (by decide))) (.lt x (t 5 (by decide)))) (.matchStack x x .last)))
  suffices Q S by simpa using this.resolve_left hs.not_ge
  have nil : mat w true 0 X := Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  have zero (l : (0:N) < M) : R C D 0 = 0 := by
    obtain ⟨_,rfl,g,_⟩ := tab _ l
    exact g.resolve_left (not_not.mpr rfl)
  refine onTrace pos a ?_
  intro p s h ih
  rcases le_or_gt M s with l|l
  · exact .inl l
  refine .inr ⟨_,rfl,?_⟩
  rcases h with h|⟨i,j,u,rfl,h⟩
  · cases e
    · exact (h rfl).elim
    change s = 0 at h
    subst s
    rw [zero l]
    exact .inr ⟨.inr (ok rfl),nil⟩
  rcases h with hit|⟨ne,_,g⟩
  · cases e
    case true => exact (hit rfl).elim
    change X = i ∧ Y = j at hit
    by_cases eq : P (P i j) u = bottom
    · rw [eq] at l ⊢
      rw [tab.stop l]
      exact .inr ⟨.inl (hit.1.trans (pInj w (pInj w eq).1).1),nil⟩
    rw [tab.cons l eq]
    exact .inl (Recorded.zero (matchPersistent _ _ _) fun _ =>
      .inr ⟨_,_,_,rfl,.inl ⟨hit.1,hit.1⟩⟩)
  have lu := (tailSmall ..).trans l
  obtain ⟨_,rfl,z⟩ := (ih _ g).resolve_left lu.not_ge
  by_cases eq : P (P i j) u = bottom
  · rw [eq] at l ⊢
    rw [tab.stop l]
    obtain rfl := (pInj w eq).2
    rw [zero lu] at z
    exact .inr ⟨(z.resolve_left (Witness.incompatible nil)).1,nil⟩
  rw [tab.cons l eq]
  have lift {b : Bool} (k : mat w b (R C D u) X) : mat w b (P (P i i) (R C D u)) X :=
    Recorded.one (matchPersistent _ _ _) k fun _ v => .inr ⟨_,_,_,rfl,.inr ⟨ne,ne,v⟩⟩
  exact z.imp lift (fun h => ⟨h.1,lift h.2⟩)

def names (op : Bool) (k i b d x y : N) : Prop :=
  let old := x < k ∧ y = R b d x
  if op then (x = i ∧ y = b+1) ∨ (x ≠ i ∧ old) else old

theorem renDef (op : Bool) (k : Term Γ a) (x : Term Γ i) (u : Term Γ b) (v : Term Γ d)
    (q : Term Γ c) :
    Def Γ (fun t => Recorded w (ren w L (names op (a t) (i t) (b t) (d t))) (c t)) := by
  apply Def.recorded q
  unfold ren
  apply Def.or (stepDef Term.last.up.up.up.up Term.last.up.up.up Term.last.up .last)
  iterate 4 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up
    (.node .one Term.last.up.up.up (.pair .zero Term.last.up.up) (.pair .zero Term.last.up) .last))
  apply Def.and _ (Def.matchStack Term.last.up.up Term.last.up Term.last.up.up.up)
  have old := Def.and (Def.lt Term.last.up.up k.up.up.up.up.up.up.up.up.up)
    (Def.read u.up.up.up.up.up.up.up.up.up v.up.up.up.up.up.up.up.up.up Term.last.up.up Term.last.up)
  cases op
  · exact old
  exact Def.or (.and (.eq Term.last.up.up x.up.up.up.up.up.up.up.up.up)
    (.eq Term.last.up u.up.up.up.up.up.up.up.up.up.succ))
    (.and (.ne Term.last.up.up x.up.up.up.up.up.up.up.up.up) old)

def Joint (L : Nat) (k i b d m E F s t r j a n z : N) :=
  syn w L m j s a n ∧ syn w L (b+1+1) j r z n ∧
  Recorded w (ren w L (names true k i b d)) (nodeN w j t a z n) ∧
  Recorded w (ren w L (names false k i b d)) (nodeN w j (R E F t) a z n)

variable {U V W Z J O : World.Num w}

def Goal (L : Nat) (k i b d m c h u v g l e f q : N) :=
  ∃ j s a y n, q = nodeN w j s a y n ∧
    (s = 0 ∨ j = T 3 ∨ j = T 4 ∨
    ∃ x t r z, x = R c h s ∧ t = R u v x ∧ r = R g l x ∧
      Joint L k i b d m e f x t r j a n z)

theorem jointDef {k i b d m e f s t r j a n z : ι → World.Num w}
    (hk : Term Γ k) (hi : Term Γ i) (hb : Term Γ b) (hd : Term Γ d)
    (hm : Term Γ m) (he : Term Γ e) (hf : Term Γ f) (hs : Term Γ s) (ht : Term Γ t)
    (hr : Term Γ r) (hj : Term Γ j) (ha : Term Γ a) (hn : Term Γ n) (hz : Term Γ z) :
    Def Γ (fun p => Joint L (k p) (i p) (b p) (d p) (m p) (e p) (f p)
      (s p) (t p) (r p) (j p) (a p) (n p) (z p)) := by
  unfold Joint
  apply Def.and (Def.syntaxTrace false false hm .zero .zero (.node hj hs ha ha hn))
  apply Def.and (Def.syntaxTrace false false hb.succ.succ .zero .zero (.node hj hr hz hz hn))
  apply Def.and (renDef true hk hi hb hd (.node hj ht ha hz hn))
  exact Def.readAt (F := fun p y => Recorded w (ren w L (names false (k p) (i p) (b p) (d p)))
    (nodeN w (j p) y (a p) (z p) (n p))) he hf ht
    (renDef false hk.up hi.up hb.up hd.up (.node hj.up .last ha.up hz.up hn.up))

theorem goalPos (L : Nat) (k i b d m c h u v g l e f : N) :
    Unary w (Goal L k i b d m c h u v g l e f) := by
  let env : Env w := fun p => match p with
    | 0 => k | 1 => i | 2 => b | 3 => d | 4 => m | 5 => c | 6 => h
    | 7 => u | 8 => v | 9 => g | 10 => l | 11 => e | _ => f
  have t (j) (hj : j < 13) := (param env hj).up.up.up.up.up.up.up.up.up
  refine ⟨env,13,?_⟩
  unfold Goal
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.or (Def.eq Term.last.up.up.up .zero)
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
  iterate 4 apply Def.ex
  apply Def.and (Def.read (t 5 (by decide)) (t 6 (by decide)) Term.last.up.up.up.up.up.up.up Term.last.up.up.up)
  apply Def.and (Def.read (t 7 (by decide)) (t 8 (by decide)) Term.last.up.up.up Term.last.up.up)
  apply Def.and (Def.read (t 9 (by decide)) (t 10 (by decide)) Term.last.up.up.up Term.last.up)
  exact jointDef (t 0 (by decide)) (t 1 (by decide)) (t 2 (by decide)) (t 3 (by decide))
    (t 4 (by decide)) (t 11 (by decide)) (t 12 (by decide))
    Term.last.up.up.up Term.last.up.up Term.last.up Term.last.up.up.up.up.up.up.up.up
    Term.last.up.up.up.up.up.up Term.last.up.up.up.up .last

theorem Goal.get {j s a y n : N}
    (h : Goal L K I B D M C H U V G J E F (nodeN w j s a y n)) (ne : s ≠ 0)
    {l : Nat} (hl : l ≤ 2) (eq : j = T l) :
    ∃ z, Joint L K I B D M E F (R C H s) (R U V (R C H s)) (R G J (R C H s)) j a n z := by
  obtain ⟨_,_,_,_,_,p,g⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Witness.nodeInj p
  rcases g.resolve_left ne with g|g|⟨_,_,_,z,rfl,rfl,rfl,hz⟩
  · have := tagInj (eq.symm.trans g)
    omega
  · have := tagInj (eq.symm.trans g)
    omega
  exact ⟨z,hz⟩

theorem boundVar {s x y n : N} (h : Recorded w (MatchStep w false x y) s) :
    Recorded w (ren w L f) (nodeN w 1 s (varN w x) (varN w y) n) :=
  Recorded.zero persistent fun _ => .inl
    ⟨1,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨y,rfl,h⟩⟩⟩⟩)⟩

theorem checkVar {s x n : N} (h : mat w false s x ∨ x < K ∧ mat w true s x) :
    syn w L K 1 s (varN w x) n := by
  refine Recorded.zero syntaxPersistent fun _ =>
    ⟨1,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,?_⟩⟩⟩)⟩
  exact h.imp (fun a => ⟨x,rfl,a⟩) (fun a => ⟨a.1,rfl,a.2⟩)

theorem freeVar {s x y n : N} (h : Recorded w (MatchStep w true x y) s) (g : f x y) :
    Recorded w (ren w L f) (nodeN w 1 s (varN w x) (varN w y) n) :=
  Recorded.zero persistent fun _ => .inr ⟨s,x,y,n,rfl,g,h⟩

theorem buildVar {s x n : N}
    (low : I < M) (wide : K ≤ M)
    (left : Subst.Mapped false false (B+1+1) U V O)
    (right : Subst.Mapped false true (B+1+1) G J O)
    (tail : SuffixTable w (P (P I (B+1)) 0) E F W)
    (l : s < O) (t : R U V s < W)
    (a : mat w false s x ∨ (x = I ∨ x < K) ∧ mat w true s x) :
    ∃ z, Joint L K I B D M E F s (R U V s) (R G J s) 1 (varN w x) n z := by
  rcases a with a|⟨ok,a⟩
  · let y := B+1+1+x
    have p := Subst.mappedMatch left a l x y (fun _ => ⟨rfl,rfl⟩) (by simp)
    have q := Subst.mappedMatch right a l y y (fun _ => ⟨rfl,rfl⟩) (by simp)
    exact ⟨varN w y,checkVar (.inl a),checkVar (.inl q),boundVar p,
      boundVar (suffixMatch tail p t (by simp) (by simp))⟩
  have old := checkVar (L := L) (n := n) (K := M)
    (.inr ⟨ok.elim (fun h => h.symm ▸ low) (fun h => h.trans_le wide),a⟩)
  by_cases eq : x = I
  · subst x
    have l' : B+1 < B+1+1 := RMTables.ltNext.mpr le_rfl
    have p := Subst.mappedMatch left a l I (B+1) (by simp) (fun _ => ⟨rfl,l'⟩)
    have q := Subst.mappedMatch right a l (B+1) (B+1) (by simp) (fun _ => ⟨rfl,l'⟩)
    exact ⟨varN w (B+1),old,checkVar (.inr ⟨l',q⟩),freeVar p (.inl ⟨rfl,rfl⟩),
      boundVar (suffixMatch tail p t (fun _ => Recorded.zero (matchPersistent _ _ _) fun _ =>
        .inr ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩) (by simp))⟩
  have lt : R B D x < B+1 := RMTables.ltNext.mpr (remEntry w B D x).le
  have l' := RMTables.ltNext.mpr lt.le
  have p := Subst.mappedMatch left a l x (R B D x) (by simp) (fun _ => ⟨rfl,l'⟩)
  have q := Subst.mappedMatch right a l (R B D x) (R B D x) (by simp) (fun _ => ⟨rfl,l'⟩)
  have base : Recorded w (MatchStep w true x (R B D x)) (P (P I (B+1)) 0) :=
    Recorded.one (matchPersistent _ _ _) (Recorded.zero (matchPersistent true x (R B D x))
      (x := (0:N)) fun _ => .inl rfl) fun _ h => .inr ⟨_,_,_,rfl,.inr ⟨eq,lt.ne,h⟩⟩
  have g : names false K I B D x (R B D x) := ⟨ok.resolve_left eq,rfl⟩
  exact ⟨varN w (R B D x),old,checkVar (.inr ⟨l',q⟩),freeVar p (.inr ⟨eq,g⟩),
    freeVar (suffixMatch tail p t (fun _ => base) (by simp)) g⟩

/-- Four certificates are constructed together. Their stacks respectively
check the opened input, check the output, compare the bodies, and compare
them under the outer pair. -/
theorem build {p : N → Prop} {q : N}
    (low : I < M) (wide : K ≤ M) (cut : Cut bottom C H Z)
    (left : Subst.Mapped false false (B+1+1) U V (C+1))
    (right : Subst.Mapped false true (B+1+1) G J (C+1))
    (tail : SuffixTable w (P (P I (B+1)) 0) E F (U+1))
    (a : SyntaxN w L (fun x => x < K) none p q)
    (l : q < Z) (small : ∀ z, p z → z < Z)
    (ih : ∀ z, p z → Goal L K I B D M C H U V G J E F z) :
    Goal L K I B D M C H U V G J E F q := by
  obtain ⟨m,s,a,y,n,rfl,h⟩ := a
  refine ⟨m,s,a,y,n,rfl,?_⟩
  by_cases ne : s = 0
  · exact .inl ne
  right
  have bound (b d i : N) : R b d i < b+1 := RMTables.ltNext.mpr (remEntry w b d i).le
  rcases h with ⟨rfl,h⟩|⟨mode,h⟩|⟨mode,h⟩
  · right; right
    rcases h with ⟨r,k,i,j,g,rfl,_,t⟩|⟨i,j,c,d,rfl,_,t,u⟩|⟨i,j,rfl,_,t⟩|
      ⟨i,j,c,d,rfl,_,t,u⟩|⟨x,y,i,j,rfl,_,t⟩
    · obtain ⟨z,srcT,bt,ct,dt⟩ := (ih _ t).get ne (l := 2) le_rfl rfl
      exact ⟨_,_,_,atomN w r z,rfl,rfl,rfl,
        (Recorded.one syntaxPersistent srcT fun _ h₁ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inl ⟨r,k,i,i,g,rfl,rfl,h₁⟩)⟩⟩),
        (Recorded.one syntaxPersistent bt fun _ h₁ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inl ⟨r,k,z,z,g,rfl,rfl,h₁⟩)⟩⟩),
        (Recorded.one persistent ct fun _ h₁ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inl ⟨r,k,i,z,g,rfl,rfl,h₁⟩)⟩⟩),
        (Recorded.one persistent dt fun _ h₁ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inl ⟨r,k,i,z,g,rfl,rfl,h₁⟩)⟩⟩)⟩
    · obtain ⟨z,srcT,bt,ct,dt⟩ := (ih _ t).get ne (l := 1) (by decide) tagOne.symm
      obtain ⟨v,au,bu,cu,du⟩ := (ih _ u).get ne (l := 1) (by decide) tagOne.symm
      exact ⟨_,_,_,equalN w z v,rfl,rfl,rfl,
        (Recorded.two syntaxPersistent srcT au fun _ h₁ h₂ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inl ⟨i,j,i,j,rfl,rfl,h₁,h₂⟩))⟩⟩),
        (Recorded.two syntaxPersistent bt bu fun _ h₁ h₂ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inl ⟨z,v,z,v,rfl,rfl,h₁,h₂⟩))⟩⟩),
        (Recorded.two persistent ct cu fun _ h₁ h₂ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inl ⟨i,j,z,v,rfl,rfl,h₁,h₂⟩))⟩⟩),
        (Recorded.two persistent dt du fun _ h₁ h₂ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inl ⟨i,j,z,v,rfl,rfl,h₁,h₂⟩))⟩⟩)⟩
    · obtain ⟨z,srcT,bt,ct,dt⟩ := (ih _ t).get ne (l := 0) (by decide) rfl
      exact ⟨_,_,_,negN w z,rfl,rfl,rfl,
        (Recorded.one syntaxPersistent srcT fun _ h₁ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inl ⟨i,i,rfl,rfl,h₁⟩)))⟩⟩),
        (Recorded.one syntaxPersistent bt fun _ h₁ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inl ⟨z,z,rfl,rfl,h₁⟩)))⟩⟩),
        (Recorded.one persistent ct fun _ h₁ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inl ⟨i,z,rfl,rfl,h₁⟩)))⟩⟩),
        (Recorded.one persistent dt fun _ h₁ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inl ⟨i,z,rfl,rfl,h₁⟩)))⟩⟩)⟩
    · obtain ⟨z,srcT,bt,ct,dt⟩ := (ih _ t).get ne (l := 0) (by decide) rfl
      obtain ⟨v,au,bu,cu,du⟩ := (ih _ u).get ne (l := 0) (by decide) rfl
      exact ⟨_,_,_,impN w z v,rfl,rfl,rfl,
        (Recorded.two syntaxPersistent srcT au fun _ h₁ h₂ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inl ⟨i,j,i,j,rfl,rfl,h₁,h₂⟩))))⟩⟩),
        (Recorded.two syntaxPersistent bt bu fun _ h₁ h₂ =>
          ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inl ⟨z,v,z,v,rfl,rfl,h₁,h₂⟩))))⟩⟩),
        (Recorded.two persistent ct cu fun _ h₁ h₂ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inl ⟨i,j,z,v,rfl,rfl,h₁,h₂⟩))))⟩⟩),
        (Recorded.two persistent dt du fun _ h₁ h₂ =>
          .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inl ⟨i,j,z,v,rfl,rfl,h₁,h₂⟩))))⟩⟩)⟩
    obtain ⟨z,srcT,bt,ct,dt⟩ := (ih _ t).get  (Witness.nonemptyStack _ _) (l := 0) (by decide) rfl
    have hs := nodeBound.trans_lt (small _ t)
    have diff : P (P x y) s ≠ bottom := fun eq => ne (pInj w eq).2
    rw [cut.cons hs diff] at srcT bt ct dt
    have ht : P (P x x) (R C H s) < C+1 := by rw [← cut.cons hs diff]; exact bound _ _ _
    rw [right.cons ht] at bt
    rw [left.cons ht] at ct dt
    rw [tail.cons (by rw [← left.cons ht]; exact bound _ _ _)] at dt
    exact ⟨_,_,_,allN w (B+1+1+x) z,rfl,rfl,rfl,
      (Recorded.one syntaxPersistent srcT fun _ h₁ =>
        ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inr ⟨x,x,i,i,rfl,rfl,h₁⟩))))⟩⟩),
      (Recorded.one syntaxPersistent bt fun _ h₁ =>
        ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inr ⟨B+1+1+x,B+1+1+x,z,z,rfl,rfl,h₁⟩))))⟩⟩),
      (Recorded.one persistent ct fun _ h₁ =>
        .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inr ⟨x,B+1+1+x,i,z,rfl,rfl,h₁⟩))))⟩⟩),
      (Recorded.one persistent dt fun _ h₁ =>
        .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inr ⟨x,B+1+1+x,i,z,rfl,rfl,h₁⟩))))⟩⟩)⟩
  · rcases mode with rfl|e
    case inr => exact .inl e
    right; right
    rcases h with ⟨x,rfl,⟨e,_⟩|⟨_,g⟩⟩|⟨r,k,i,j,g,rfl,_,t⟩
    · exact absurd (tagInj (tagOne.trans e)) (by decide)
    · have hs := nodeBound.trans_lt l
      have h : mat w false (R C H s) x ∨ (x = I ∨ x < K) ∧ mat w true (R C H s) x := by
        rcases g with ⟨j,_,g⟩|⟨hx,_,g⟩
        · exact cutMatch cut g hs (by simp)
        exact cutMatch cut g hs (fun _ => hx)
      obtain ⟨z,hz⟩ := buildVar (L := L) (n := n) (D := D) low wide left right tail
        (bound _ _ _) (bound _ _ _) h
      exact ⟨_,_,_,z,rfl,rfl,rfl,hz⟩
    obtain ⟨z,srcT,bt,ct,dt⟩ := (ih _ t).get ne (l := 2) le_rfl tagTwo.symm
    exact ⟨_,_,_,appN w r z,rfl,rfl,rfl,
      (Recorded.one syntaxPersistent srcT fun _ h₁ =>
        ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,(.inr ⟨r,k,i,i,g,rfl,rfl,h₁⟩)⟩)⟩),
      (Recorded.one syntaxPersistent bt fun _ h₁ =>
        ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,(.inr ⟨r,k,z,z,g,rfl,rfl,h₁⟩)⟩)⟩),
      (Recorded.one persistent ct fun _ h₁ =>
        .inl ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,(.inr ⟨r,k,i,z,g,rfl,rfl,h₁⟩)⟩)⟩),
      (Recorded.one persistent dt fun _ h₁ =>
        .inl ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,(.inr ⟨r,k,i,z,g,rfl,rfl,h₁⟩)⟩)⟩)⟩
  rcases mode with rfl|e
  case inr => exact .inr (.inl e)
  right; right
  rcases h with ⟨rfl,rfl,_⟩|⟨k,i,j,a,c,m,g,rfl,rfl,_,t,u⟩
  · exact ⟨_,_,_,0,rfl,rfl,rfl,
      (Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inl ⟨rfl,rfl,rfl⟩)⟩)⟩),
      (Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inl ⟨rfl,rfl,rfl⟩)⟩)⟩),
      (Recorded.zero persistent fun _ =>
        .inl ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inl ⟨rfl,rfl,rfl⟩)⟩)⟩),
      (Recorded.zero persistent fun _ =>
        .inl ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inl ⟨rfl,rfl,rfl⟩)⟩)⟩)⟩
  have em : m = T 1 := add_right_cancel g.symm
  obtain ⟨z,srcT,bt,ct,dt⟩ := (ih _ t).get ne (l := 1) (by decide) em
  obtain ⟨v,au,bu,cu,du⟩ := (ih _ u).get ne (l := 2) le_rfl rfl
  exact ⟨_,_,_,P z v,rfl,rfl,rfl,
    (Recorded.two syntaxPersistent srcT au fun _ h₁ h₂ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inr ⟨k,i,i,a,a,m,g,rfl,rfl,rfl,h₁,h₂⟩)⟩)⟩),
    (Recorded.two syntaxPersistent bt bu fun _ h₁ h₂ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inr ⟨k,z,z,v,v,m,g,rfl,rfl,rfl,h₁,h₂⟩)⟩)⟩),
    (Recorded.two persistent ct cu fun _ h₁ h₂ =>
      .inl ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inr ⟨k,i,z,a,v,m,g,rfl,rfl,rfl,h₁,h₂⟩)⟩)⟩),
    (Recorded.two persistent dt du fun _ h₁ h₂ =>
      .inl ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,(.inr ⟨k,i,z,a,v,m,g,rfl,rfl,rfl,h₁,h₂⟩)⟩)⟩)⟩

def openedN (k i b d s x y : N) :=
  (x = i ∧ y = s) ∨ (x ≠ i ∧ x < k ∧ y = R b d x)

def result (L : Nat) (k i a b d m : N) :=
  FormN w L m a ∧ ∃ s z, b < s ∧ FormN w L (s+1) z ∧
    Recorded w (ren w L (names false k i b d)) (nodeN w 0 0 (allN w i a) (allN w s z) 0) ∧
    Recorded w (ren w L (openedN k i b d s)) (nodeN w 0 0 a z 0)

theorem construct (low : I < M) (wide : K ≤ M)
    (a : FormN w L K (allN w I A)) (b d : N) : result L K I A b d M := by
  obtain ⟨p,q,n,eq,h⟩ := Witness.allInv a
  obtain ⟨c,e,cut⟩ := cutExists bottom (p+1)
  obtain ⟨u,v,left⟩ := Subst.mappedExists false false (b+1+1) (c+1)
  obtain ⟨g,j,right⟩ := Subst.mappedExists false true (b+1+1) (c+1)
  obtain ⟨r,t,tail⟩ := suffixTable (P (P I (b+1)) 0) (u+1)
  have bound (x y l : N) : R x y l < x+1 := RMTables.ltNext.mpr (remEntry w x y l).le
  have out := throughRecord (goalPos L K I b d M c e u v g j r t) p q (n+1) (step := by
    intro i hi ih
    refine build low wide cut left right tail (h i hi) (bound _ _ _) ?_ ?_
    · rintro _ ⟨k,_,rfl⟩
      exact bound _ _ _
    rintro _ ⟨k,hk,rfl⟩
    exact ih k hk) n ((w.discrete ..).mp le_rfl)
  have lt := bound p q n
  rw [← eq] at out lt
  obtain ⟨z,h₁,h₂,h₃,h₄⟩ := out.get (Witness.nonemptyStack _ _) (l := 0) (by decide) rfl
  have nil (x : N) : (0:N) < x+1 := RMTables.ltNext.mpr (w.nn x)
  rw [cut.stop (nodeBound.trans_lt lt)] at h₁ h₂ h₃ h₄
  rw [left.nil (nil c)] at h₃ h₄
  rw [right.nil (nil c)] at h₂
  rw [tail.nil (nil u)] at h₄
  exact ⟨h₁,b+1,z,RMTables.ltNext.mpr le_rfl,h₂,Recorded.one persistent h₄ fun _ v' =>
    .inl ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨I,b+1,A,z,rfl,rfl,v'⟩)))⟩⟩,h₃⟩

variable {ρ : Env w} {n : Nat}
theorem renV {p : Tm → Tm → RMModelData.Pred} {x y : Tm}
    (h : ∀ {σ m}, Extends w ρ n σ m → ∀ {u v i j}, Value w σ m u i →
      Value w σ m v j → View w σ m (p u v) (f i j))
    (a : Value w ρ n x X) (b : Value w ρ n y Y) :
    View w ρ n (renameP L p x y) (Recorded w (ren w L f) (nodeN w 0 0 X Y 0)) := by
  unfold renameP
  refine traceV ?_ (.node .zero .zero a b .zero)
  intro σ m e prev Q pr t k hd
  unfold ren
  apply orV
  · refine syntaxV (σ := none) (sub := none) ?_ trivial Extends.refl pr hd
    intro s l _ c i d
    exact negV (eqV .zero .zero)
  apply exV
  intro s
  apply exV
  intro i
  apply exV
  intro j
  apply exV
  intro l
  apply andV (eqV ((((hd.up s).up i).up j).up l)
    (.node .one (((Value.var.up i).up j).up l)
      ((Value.var.up j).up l).variableCode (Value.var.up l).variableCode .var))
  exact andV (h ((((e.trans (.up s)).trans (.up i)).trans (.up j)).trans (.up l))
    ((Value.var.up j).up l) (Value.var.up l))
    (matchV true (((Value.var.up i).up j).up l) ((Value.var.up j).up l) (Value.var.up l))

set_option maxHeartbeats 400000
theorem slotsV {k b d x y : Tm}
    (hk : Value w ρ n k K) (hb : Value w ρ n b B) (hd : Value w ρ n d D)
    (hx : Value w ρ n x X) (hy : Value w ρ n y Y) :
    View w ρ n (renameP L (slots k b d) x y)
      (Recorded w (ren w L (names false K I B D)) (nodeN w 0 0 X Y 0)) := by
  refine renV ?_ hx hy
  intro σ l e u v a c ha hc
  exact andV (ltV ha (hk.lift e)) (readV (hb.lift e) (hd.lift e) ha hc)

theorem openedV {k i b d s x y : Tm}
    (hk : Value w ρ n k K) (hi : Value w ρ n i I) (hb : Value w ρ n b B)
    (hd : Value w ρ n d D) (hs : Value w ρ n s S)
    (hx : Value w ρ n x X) (hy : Value w ρ n y Y) :
    View w ρ n (renameP L (opened k i b d s) x y)
      (Recorded w (ren w L (openedN K I B D S)) (nodeN w 0 0 X Y 0)) := by
  refine renV ?_ hx hy
  intro σ l e u v a c ha hc
  exact orV (andV (eqV ha (hi.lift e)) (eqV hc (hs.lift e)))
    (andV (negV (eqV ha (hi.lift e)))
      (andV (ltV ha (hk.lift e)) (readV (hb.lift e) (hd.lift e) ha hc)))

theorem openingV {k i a b d m : Tm}
    (hk : Value w ρ n k K) (hi : Value w ρ n i I) (ha : Value w ρ n a A)
    (hb : Value w ρ n b B) (hd : Value w ρ n d D) (hm : Value w ρ n m M) :
    View w ρ n (opening L k i a b d m) (result L K I A B D M) := by
  unfold opening result
  exact andV (formV hm ha) (exV fun s => exV fun z =>
    andV (ltV ((hb.up s).up z) (Value.var.up z))
    (andV (formV (Value.var.up z).succ .var)
    (andV (slotsV (I := I) ((hk.up s).up z) ((hb.up s).up z) ((hd.up s).up z)
      (((hi.up s).up z).all ((ha.up s).up z)) ((Value.var.up z).all .var))
      (openedV ((hk.up s).up z) ((hi.up s).up z) ((hb.up s).up z) ((hd.up s).up z)
        (Value.var.up z) ((ha.up s).up z) .var))))

theorem openRename_conditional : Expected.openRename := by
  intro L
  apply prove
  intro W env
  apply (sImp W env _ _).mpr
  intro _
  refine discharge (Q := ∀ k i a b d : W.Num, FormN W L k (allN W i a) →
    (i < k → result L k i a b d k) ∧ (¬i < k → result L k i a b d (i+1))) ?_ ?_
  · apply allV
    intro k
    apply allV
    intro i
    apply allV
    intro a
    apply allV
    intro b
    apply allV
    intro d
    have hk := ((((Value.var (w := W) (r := env) (n := 0) (x := k)).up i).up a).up b).up d
    apply impV (formV hk ((((Value.var.up a).up b).up d).all ((Value.var.up b).up d)))
    apply andV
    · exact impV (ltV (((Value.var.up a).up b).up d) hk)
        (openingV hk (((Value.var.up a).up b).up d) ((Value.var.up b).up d) (Value.var.up d) .var hk)
    exact impV (negV (ltV (((Value.var.up a).up b).up d) hk))
      (openingV hk (((Value.var.up a).up b).up d) ((Value.var.up b).up d)
        (Value.var.up d) .var (((Value.var.up a).up b).up d).succ)
  intro k i a b d h
  have l : i < i+1 := RMTables.ltNext.mpr le_rfl
  exact ⟨fun lt => construct lt le_rfl h b d,
    fun ne => construct l ((le_of_not_gt ne).trans l.le) h b d⟩

end
end PC2D1.FND05.RMTruthBinder

theorem _root_.«PC2D1».«FND05».«RMTruthBinder».«openRename» : _root_.«PC2D1».«FND05».«RMTruthBinder».«Expected».«openRename» :=
  @_root_.«PC2D1».«FND05».«RMTruthBinder».«openRename_conditional»
