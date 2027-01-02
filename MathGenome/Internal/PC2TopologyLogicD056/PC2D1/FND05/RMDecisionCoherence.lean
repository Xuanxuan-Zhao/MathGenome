import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMDecisionCoherence
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMDecisionCoherence
open Function
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMSyntax
open RMSyntax.Bridge RMSyntax.Bridge.Positive RMSyntax.Transport RMSyntax.Parsing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {w : World} {L : Nat}
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w
local notation "T" => tag w

def Coherent (w : World) (L : Nat) :=
  ∀ k s t b d a c e : w.Num,
    ValidN (w := w) L k s b d a ∧ ValidN (w := w) L k t b d a ∧
    (SubN (w := w) L k s b d a c ∨ (a = c ∧ ∀ i, i < k → i = entry w b d i)) ∧
    SubN (w := w) L k t b d a e → InstN w L 0 (varN w 0) c e

theorem derive (h : ∀ W L, Coherent W L) : Expected.coherence := by
  intro L
  apply RMGraphs.prove
  intro w r
  refine discharge (Q := Coherent w L) ?_ (h w L)
  unfold Coherent
  apply allV
  intro k
  have rk := Value.var (w := w) (r := r) (n := 0) (x := k)
  apply allV
  intro s
  have rs := Value.var (w := w) (r := (update r 0 k)) (n := 1) (x := s)
  apply allV
  intro t
  have rt := Value.var (w := w) (r := (update (update r 0 k) 1 s)) (n := 2) (x := t)
  apply allV
  intro b
  have rb := Value.var (w := w) (r := (update (update (update r 0 k) 1 s) 2 t)) (n := 3) (x := b)
  apply allV
  intro d
  have rd := Value.var (w := w) (r := (update (update (update (update r 0 k) 1 s) 2 t) 3 b)) (n := 4) (x := d)
  apply allV
  intro a
  have ra := Value.var (w := w) (r := (update (update (update (update (update r 0 k) 1 s) 2 t) 3 b) 4 d)) (n := 5) (x := a)
  apply allV
  intro c
  have rc := Value.var (w := w) (r := (update (update (update (update (update (update r 0 k) 1 s) 2 t) 3 b) 4 d) 5 a)) (n := 6) (x := c)
  apply allV
  intro e
  have re := Value.var (w := w) (r := (update (update (update (update (update (update (update r 0 k) 1 s) 2 t) 3 b) 4 d) 5 a) 6 c)) (n := 7) (x := e)
  have vk := (((((((rk.up s).up t).up b).up d).up a).up c).up e)
  have vs := ((((((rs.up t).up b).up d).up a).up c).up e)
  have vt := (((((rt.up b).up d).up a).up c).up e)
  have vb := ((((rb.up d).up a).up c).up e)
  have vd := (((rd.up a).up c).up e)
  have va := ((ra.up c).up e)
  have vc := (rc.up e)
  have ve := re
  refine impV (andV (validView vk vs vb vd va) (andV (validView vk vt vb vd va)
    (andV (orV (subView vk vs vb vd va vc) (andV (eqV va vc) ?_))
      (subView vk vt vb vd va ve)))) (instV .zero (Value.variableCode .zero) vc ve)
  apply allV
  intro i
  exact impV (ltV .var (vk.up i)) (readV (vb.up i) (vd.up i) .var .var)

/-- A synchronous history of the binder stacks on the three edges of a triangle. -/
def triangle : Rule w := fun p q =>
  q = P 0 (P 0 0) ∨ ∃ x y z s t u,
    q = P (P (P x y) s) (P (P (P x z) t) (P (P y z) u)) ∧ p (P s (P t u))

def Zip (s t u : N) := Recorded w triangle (P s (P t u))

theorem triMono : Persistent w triangle := by
  rintro p q h _ (e|⟨x,y,z,s,t,u,e,g⟩)
  · exact .inl e
  exact .inr ⟨x,y,z,s,t,u,e,h _ g⟩

variable {s t u x y z : World.Num w}
theorem Zip.empty : Zip (w := w) 0 0 0 :=
  Recorded.zero triMono fun _ => .inl rfl

theorem Zip.cons (a : Zip (w := w) s t u) (x y z : N) :
    Zip (w := w) (P (P x y) s) (P (P x z) t) (P (P y z) u) :=
  Recorded.one triMono a fun _ h => .inr ⟨x,y,z,s,t,u,rfl,h⟩

variable {ι : Type} {Γ : Context w ι} {f g j : ι → World.Num w}
theorem zipDef (a : Term Γ f) (b : Term Γ g) (c : Term Γ j) :
    Def Γ (fun i => Zip (w := w) (f i) (g i) (j i)) := by
  unfold Zip
  apply Def.recorded (a.pair (b.pair c))
  unfold triangle
  apply Def.or (Def.eq .last (.pair .zero (.pair .zero .zero)))
  iterate 6 apply Def.ex
  refine Def.and (.eq Term.last.up.up.up.up.up.up
    (.pair (.pair (.pair Term.last.up.up.up.up.up Term.last.up.up.up.up) Term.last.up.up)
      (.pair (.pair (.pair Term.last.up.up.up.up.up Term.last.up.up.up) Term.last.up)
        (.pair (.pair Term.last.up.up.up.up Term.last.up.up.up) .last)))) ?_
  exact Def.before Term.last.up.up.up.up.up.up.up.up.up.up
    Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up
    (.pair Term.last.up.up (.pair Term.last.up .last))

def Seen (e : Bool) (x y s : N) :=
  if e then Recorded w (StackStep w false x) s ∧ Recorded w (StackStep w true y) s
  else Recorded w (MatchStep w false x y) s

theorem seenDef (e : Bool) (a : Term Γ f) (b : Term Γ g) (c : Term Γ j) :
    Def Γ (fun i => Seen (w := w) e (f i) (g i) (j i)) := by
  cases e
  · exact Def.matchStack a b c
  exact Def.and (.stack a c) (.stack b c)

theorem nonzero (a b : N) : P a b ≠ 0 := ((w.nn b).trans_lt (tailSmall a b)).ne'

theorem seenZero {e} (h : Seen (w := w) e x y 0) : e = true := by
  cases e
  · rcases Recorded.casesLast (matchPersistent false x y) h with g|⟨a,b,c,g,_⟩
    · exact (g rfl).elim
    exact (nonzero _ _ g.symm).elim
  rfl

theorem popStack {e : Bool} {i j : World.Num w}
    (h : Recorded w (StackStep w e x) (P (P i j) s)) :
    x ≠ (if e then j else i) ∧ Recorded w (StackStep w e x) s := by
  rcases Recorded.casesLast (stackPersistent _ _) h with g|⟨a,b,c,g,r⟩
  · exact (nonzero _ _ g).elim
  obtain ⟨p,rfl⟩ := pInj w g
  obtain ⟨rfl,rfl⟩ := pInj w p
  exact r

theorem popSeen {e} {i j : World.Num w}
    (h : Seen (w := w) e x y (P (P i j) s)) :
    (e = false ∧ x = i ∧ y = j) ∨ (x ≠ i ∧ y ≠ j ∧ Seen (w := w) e x y s) := by
  cases e
  · rcases Recorded.casesLast (matchPersistent false x y) h with g|⟨a,b,c,g,r⟩
    · exact (g rfl).elim
    obtain ⟨p,rfl⟩ := pInj w g
    obtain ⟨rfl,rfl⟩ := pInj w p
    exact r.imp (fun a => ⟨rfl,a⟩) id
  change _ ∧ _ at h
  obtain ⟨l,a⟩ := popStack h.1
  obtain ⟨r,b⟩ := popStack h.2
  exact .inr ⟨l,r,a,b⟩

def Trip (Q : N → N → N → Prop) (q : N) :=
  ∃ s t u, q = P s (P t u) ∧ Q s t u

theorem unpack {Q : N → N → N → Prop}
    (h : Trip (w := w) Q (P s (P t u))) : Q s t u := by
  obtain ⟨a,b,c,h,q⟩ := h
  obtain ⟨rfl,g⟩ := pInj w h
  obtain ⟨rfl,rfl⟩ := pInj w g
  exact q

theorem Zip.matching {e f : Bool} (a : Zip (w := w) s t u)
    (b : Seen (w := w) e x y s) (c : Seen (w := w) f x z t) :
    e = f ∧ Recorded w (MatchStep w e y z) u := by
  let U := Trip (w := w) fun s t _ => Seen (w := w) e x y s ∧ Seen (w := w) f x z t
  let V := Trip (w := w) fun _ _ u => e = f ∧ Recorded w (MatchStep w e y z) u
  let r : Env w := fun i => match i with | 0 => x | 1 => y | _ => z
  have A := (param r (by decide : 0 < 3)).up.up.up
  have B := (param r (by decide : 1 < 3)).up.up.up
  have C := (param r (by decide : 2 < 3)).up.up.up
  have du : Unary w U := by
    refine ⟨r,3,?_⟩
    unfold U Trip
    iterate 3 apply Def.ex
    exact Def.and (.eq Term.last.up.up.up (.pair Term.last.up.up (.pair Term.last.up .last)))
      (.and (seenDef e A B Term.last.up.up) (seenDef f A C Term.last.up))
  have dv : Unary w V := by
    refine ⟨r,3,?_⟩
    unfold V Trip
    iterate 3 apply Def.ex
    refine Def.and (.eq Term.last.up.up.up (.pair Term.last.up.up (.pair Term.last.up .last)))
      (.and ?_ (.matchStack B C .last))
    by_cases h : e = f
    · exact (Def.eq .zero .zero).congr (by simp [h])
    exact (Def.ne .zero .zero).congr (by simp [h])
  obtain ⟨d,g,l,h,rec⟩ := a
  have step : ∀ i, i < l+1 → (∀ j, j < i → U (R d g j) → V (R d g j)) →
      U (R d g i) → V (R d g i) := by
    intro i hi ih
    rcases rec i hi with q|⟨a,b,c,s,t,u,q,j,hj,hq⟩
    · rw [q]
      intro k
      obtain ⟨p,q⟩ := unpack k
      obtain rfl := seenZero p
      obtain rfl := seenZero q
      exact ⟨_,_,_,rfl,rfl,Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl⟩
    rw [q]
    intro k
    obtain ⟨p,qq⟩ := unpack k
    refine ⟨_,_,_,rfl,?_⟩
    rcases popSeen p with ⟨rfl,rfl,rfl⟩|⟨ne,ny,p'⟩ <;>
      rcases popSeen qq with ⟨rfl,hx,rfl⟩|⟨nx,nz,q'⟩
    · exact ⟨rfl,Recorded.zero (matchPersistent _ _ _) fun _ =>
        .inr ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩⟩
    · exact (nx rfl).elim
    · exact (ne hx).elim
    have v := ih j hj ⟨s,t,u,hq.symm,p',q'⟩
    rw [← hq] at v
    obtain ⟨ef,m⟩ := unpack v
    exact ⟨ef,Recorded.one (matchPersistent _ _ _) m fun _ g =>
      .inr ⟨_,_,_,rfl,.inr ⟨ny,nz,g⟩⟩⟩
  have v := Subst.throughImp du dv d g (l+1) step l ((w.discrete ..).mp le_rfl)
    ⟨s,t,u,h.symm,b,c⟩
  rw [← h] at v
  exact unpack v

/-- The free-name graph after i steps of pass one and j steps of pass two. -/
def MapAt (k o b d i j x y : N) :=
  x < k ∧ ((x < j ∧ y = R b d x) ∨ (j ≤ x ∧ x < i ∧ y = o+x) ∨ (i ≤ x ∧ y = x))

abbrev RelN (w : World) := w.Num → w.Num → Prop

def body (L : Nat) (F : RelN w) (p : N → Prop) (m s a b k : N) :=
  (m = 0 ∧ (
    (∃ r n u v, letterN w L 1 r n ∧ a = atomN w r u ∧ b = atomN w r v ∧ p (nodeN w (T 2) s u v n)) ∨
    (∃ i j u v, a = equalN w i j ∧ b = equalN w u v ∧ p (nodeN w 1 s i u 0) ∧ p (nodeN w 1 s j v 0)) ∨
    (∃ i u, a = negN w i ∧ b = negN w u ∧ p (nodeN w 0 s i u 0)) ∨
    (∃ i j u v, a = impN w i j ∧ b = impN w u v ∧ p (nodeN w 0 s i u 0) ∧ p (nodeN w 0 s j v 0)) ∨
    (∃ x y i u, a = allN w x i ∧ b = allN w y u ∧ p (nodeN w 0 (P (P x y) s) i u 0)))) ∨
  (m = 1 ∧ (
    (∃ x y, a = varN w x ∧ b = varN w y ∧
      (Recorded w (MatchStep w false x y) s ∨ (F x y ∧ Seen (w := w) true x y s))) ∨
    (∃ r n u v, letterN w L 0 r n ∧ a = appN w r u ∧ b = appN w r v ∧ p (nodeN w (T 2) s u v n)))) ∨
  (m = T 2 ∧ ((k = 0 ∧ a = 0 ∧ b = 0) ∨
    ∃ n i j u v, k = n+1 ∧ a = P i u ∧ b = P j v ∧ p (nodeN w 1 s i j 0) ∧ p (nodeN w (T 2) s u v n)))

def rule (L : Nat) (F : RelN w) : Rule w := fun p q =>
  ∃ m s a b k, q = nodeN w m s a b k ∧ body L F p m s a b k

def Ren (L : Nat) (F : RelN w) (a b : N) := Recorded w (rule L F) (nodeN w 0 0 a b 0)

variable {F G H : RelN w}
theorem bodyMono {p q : N → Prop} (h : ∀ i, p i → q i) {m s a b k : N}
    (g : body L F p m s a b k) : body L F q m s a b k := by
  rcases g with ⟨e,g⟩|⟨e,g⟩|⟨e,g⟩
  · refine .inl ⟨e,?_⟩
    rcases g with ⟨r,n,i,j,l,a,b,t⟩|⟨i,j,u,v,a,b,t,f⟩|⟨i,u,a,b,t⟩|⟨i,j,u,v,a,b,t,f⟩|⟨x,y,i,u,a,b,t⟩
    · exact .inl ⟨r,n,i,j,l,a,b,h _ t⟩
    · exact .inr (.inl ⟨i,j,u,v,a,b,h _ t,h _ f⟩)
    · exact .inr (.inr (.inl ⟨i,u,a,b,h _ t⟩))
    · exact .inr (.inr (.inr (.inl ⟨i,j,u,v,a,b,h _ t,h _ f⟩)))
    exact .inr (.inr (.inr (.inr ⟨x,y,i,u,a,b,h _ t⟩)))
  · refine .inr (.inl ⟨e,g.imp_right ?_⟩)
    rintro ⟨r,n,u,v,l,a,b,t⟩
    exact ⟨r,n,u,v,l,a,b,h _ t⟩
  refine .inr (.inr ⟨e,g.imp_right ?_⟩)
  rintro ⟨n,i,j,u,v,k,a,b,t,f⟩
  exact ⟨n,i,j,u,v,k,a,b,h _ t,h _ f⟩

theorem monoRule : Persistent w (rule L F) := by
  rintro p q h z ⟨m,s,a,b,k,e,f⟩
  exact ⟨m,s,a,b,k,e,bodyMono h f⟩

theorem nodeInj {m s a b k i t c d n : N}
    (e : nodeN w m s a b k = nodeN w i t c d n) :
    m = i ∧ s = t ∧ a = c ∧ b = d ∧ k = n := by
  obtain ⟨p,q⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨p,rfl⟩ := pInj w q
  obtain ⟨rfl,rfl⟩ := pInj w p
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem ruleDef {A : ι → RelN w} (a : Term Γ f)
    (hf : Def Γ.push.push.push.push.push.push.push.push.push.push.push.push (fun i => A i.1.1.1.1.1.1.1.1.1.1.1.1 i.1.2 i.2)) :
    Def Γ (fun i => Recorded w (rule L (A i)) (f i)) := by
  apply Def.recorded a
  unfold rule body
  iterate 5 apply Def.ex
  exact Def.and (.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
    (.or (.and (.eq Term.last.up.up.up.up .zero)
      (.or (.ex (.ex (.ex (.ex (.and (.mem (.pair .one (.pair Term.last.up.up.up Term.last.up.up)))
      (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 2) (.pair Term.last.up.up.up Term.last.up)))
      (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 2) (.pair Term.last.up.up.up Term.last)))
      (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node (.tag 2) Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up)))))))))
    (.or (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 3) (.pair Term.last.up.up.up Term.last.up.up)))
      (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 3) (.pair Term.last.up Term.last)))
      (.and (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .one Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up .zero))
      (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .one Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last .zero)))))))))
    (.or (.ex (.ex (.and (.eq Term.last.up.up.up.up (.neg Term.last.up))
      (.and (.eq Term.last.up.up.up (.neg Term.last))
      (.before Term.last.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up Term.last.up Term.last .zero))))))
    (.or (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up.up (.imp Term.last.up.up.up Term.last.up.up))
      (.and (.eq Term.last.up.up.up.up.up (.imp Term.last.up Term.last))
      (.and (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up .zero))
      (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last .zero)))))))))
    (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up.up (.all Term.last.up.up.up Term.last.up))
      (.and (.eq Term.last.up.up.up.up.up (.all Term.last.up.up Term.last))
      (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .zero (.pair (.pair Term.last.up.up.up Term.last.up.up) Term.last.up.up.up.up.up.up.up) Term.last.up Term.last .zero)))))))))))))
    (.or (.and (.eq Term.last.up.up.up.up .one)
      (.or (.ex (.ex (.and (.eq Term.last.up.up.up.up (.pair .zero Term.last.up))
      (.and (.eq Term.last.up.up.up (.pair .zero Term.last))
      (.or (.matchStack Term.last.up Term.last Term.last.up.up.up.up.up)
    (.and hf
      (seenDef true Term.last.up Term.last Term.last.up.up.up.up.up)))))))
    (.ex (.ex (.ex (.ex (.and (.mem (.pair .zero (.pair Term.last.up.up.up Term.last.up.up)))
      (.and (.eq Term.last.up.up.up.up.up.up (.pair .one (.pair Term.last.up.up.up Term.last.up)))
      (.and (.eq Term.last.up.up.up.up.up (.pair .one (.pair Term.last.up.up.up Term.last)))
      (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node (.tag 2) Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up)))))))))))
    (.and (.eq Term.last.up.up.up.up (.tag 2))
      (.or (.and (.eq Term.last .zero)
      (.and (.eq Term.last.up.up .zero)
      (.eq Term.last.up .zero)))
    (.ex (.ex (.ex (.ex (.ex (.and (.eq Term.last.up.up.up.up.up Term.last.up.up.up.up.succ)
      (.and (.eq Term.last.up.up.up.up.up.up.up (.pair Term.last.up.up.up Term.last.up))
      (.and (.eq Term.last.up.up.up.up.up.up (.pair Term.last.up.up Term.last))
      (.and (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up (.node .one Term.last.up.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up.up .zero))
      (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up (.node (.tag 2) Term.last.up.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up.up.up)))))))))))))))

theorem mapDef {k o b d i : ι → N} (K : Term Γ k) (O : Term Γ o)
    (B : Term Γ b) (D : Term Γ d) (I : Term Γ i) (J : Term Γ j)
    (X : Term Γ f) (Y : Term Γ g) :
    Def Γ (fun r => MapAt (w := w) (k r) (o r) (b r) (d r) (i r) (j r) (f r) (g r)) :=
  Def.and (.lt X K) (.or (.and (.lt X J) (.read B D X Y))
    (.or (.and (.le J X) (.and (.lt X I) (.eq Y (O.add X)))) (.and (.le I X) (.eq Y X))))

theorem mapTrace {k o b d i : ι → N} (rev : Bool) (K : Term Γ k) (O : Term Γ o)
    (B : Term Γ b) (D : Term Γ d) (I : Term Γ i) (J : Term Γ j) (a : Term Γ f) :
    Def Γ (fun r => Recorded w (rule L (fun x y =>
      MapAt (w := w) (k r) (o r) (b r) (d r) (i r) (j r)
        (if rev then y else x) (if rev then x else y))) (f r)) := by
  apply ruleDef a
  cases rev
  · exact mapDef K.up.up.up.up.up.up.up.up.up.up.up.up
      O.up.up.up.up.up.up.up.up.up.up.up.up
      B.up.up.up.up.up.up.up.up.up.up.up.up
      D.up.up.up.up.up.up.up.up.up.up.up.up
      I.up.up.up.up.up.up.up.up.up.up.up.up
      J.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up .last
  · exact mapDef K.up.up.up.up.up.up.up.up.up.up.up.up
      O.up.up.up.up.up.up.up.up.up.up.up.up
      B.up.up.up.up.up.up.up.up.up.up.up.up
      D.up.up.up.up.up.up.up.up.up.up.up.up
      I.up.up.up.up.up.up.up.up.up.up.up.up
      J.up.up.up.up.up.up.up.up.up.up.up.up .last Term.last.up

theorem missingDef {l : ι → N} (a : Term Γ f) (b : Term Γ g) (c : Term Γ j) (d : Term Γ l) :
    Def Γ (fun i => ¬Before w (f i) (g i) (j i) (l i)) := by
  simp only [Before,not_exists,not_and]
  apply Def.loop c
  exact Def.readAt (F := fun i z => l i.1 ≠ z) a.up b.up .last (.ne d.up.up .last)

theorem descent {Q : N → Prop} (d : Unary w Q)
    (step : ∀ a, (∀ i, i < a → ¬Q i) → ¬Q a) (x : N) : ¬Q x := by
  obtain ⟨l,b,c,h⟩ := finiteTable d x
  let A := fun a => ∀ i, i < a → ¬Before w b c l i
  have pos : Unary w (fun i => x < i ∨ A i) := by
    let r : Env w := fun i => match i with | 0 => x | 1 => b | 2 => c | _ => l
    have t (i) (hi : i < 4) := param r hi
    refine ⟨r,4,.or (.lt (t 0 (by decide)) .last) ?_⟩
    unfold A
    apply Def.loop .last
    exact missingDef (t 1 (by decide)).up (t 2 (by decide)).up (t 3 (by decide)).up .last
  have next (a) (ha : a < x) (ih : A a) : A (a+1) := by
    intro j hj
    rcases RMGraphs.below w hj with v|rfl
    · exact ih _ v
    exact mt (h _ ha.le).mpr (step _ fun i hi => mt (h _ (hi.trans ha).le).mp (ih _ hi))
  have last := interval (Q := A) pos (fun i hi => ((w.nn i).not_gt hi).elim) next x le_rfl
  exact step x fun i hi => mt (h _ hi.le).mp (last _ hi)

def Normal (m : N) := m = 0 ∨ m = 1 ∨ m = T 2
def Supports (L : Nat) (F : RelN w) (p : N → Prop) :=
  ∀ {m s a b k}, Normal (w := w) m → p (nodeN w m s a b k) → body L F p m s a b k

def Height (A B D a u : N) := ∃ i h, i+a ≤ A ∧ h = R B D i ∧ u ≤ h

def Bad (b d l c e n A B D r v h a : N) :=
  ∃ m s t u x y k j, Normal (w := w) m ∧
    Before w b d l (nodeN w m s a x k) ∧ Before w c e n (nodeN w m t a y j) ∧
    Zip (w := w) s t u ∧ Height (w := w) A B D a u ∧
    ¬Before w r v h (nodeN w m u x y k)

theorem badPos (b d l c e n A B D r v h : N) :
    Unary w (Bad (w := w) b d l c e n A B D r v h) := by
  let env : Env w := fun i => match i with
    | 0 => b | 1 => d | 2 => l | 3 => c | 4 => e | 5 => n
    | 6 => A | 7 => B | 8 => D | 9 => r | 10 => v | _ => h
  have t (i) (hi : i < 12) := (param env hi).up.up.up.up.up.up.up.up
  refine ⟨env,12,?_⟩
  unfold Bad
  iterate 8 apply Def.ex
  refine Def.and (.or (.eq Term.last.up.up.up.up.up.up.up .zero)
    (.or (.eq Term.last.up.up.up.up.up.up.up .one) (.eq Term.last.up.up.up.up.up.up.up (.tag 2))))
    (.and (.before (t 0 (by decide)) (t 1 (by decide)) (t 2 (by decide))
      (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up
        Term.last.up.up.up Term.last.up))
    (.and (.before (t 3 (by decide)) (t 4 (by decide)) (t 5 (by decide))
      (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up
        Term.last.up.up .last))
    (.and (zipDef Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up.up.up.up)
    (.and ?_ (missingDef (t 9 (by decide)) (t 10 (by decide)) (t 11 (by decide))
      (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up
        Term.last.up.up Term.last.up))))))
  unfold Height
  apply Def.ex
  apply Def.ex
  exact Def.and (.le (Term.last.up.add Term.last.up.up.up.up.up.up.up.up.up.up) (t 6 (by decide)).up.up)
    (.and (.read (t 7 (by decide)).up.up (t 8 (by decide)).up.up Term.last.up .last)
      (.le Term.last.up.up.up.up.up.up .last))

theorem Height.down {A B D a i : N} (h : Height (w := w) A B D a u)
    (l : i < a) : Height (w := w) A B D i u := by
  obtain ⟨j,y,g,r,t⟩ := h
  exact ⟨j,y,(add_le_add le_rfl l.le).trans g,r,t⟩

theorem Height.push {A B D a i : N} (h : Height (w := w) A B D a u)
    (g : grows (w := w) A B D) (l : i < a) (hy : y ≤ A) (hz : z ≤ A) :
    Height (w := w) A B D i (P (P y z) u) := by
  obtain ⟨j,_,h,rfl,t⟩ := h
  have hj : j < A := (lt_add_of_pos_right _ ((w.nn i).trans_lt l)).trans_le h
  refine ⟨j+1,_,?_,rfl,?_⟩
  · rw [add_assoc,add_comm (1:N)]
    exact (add_le_add le_rfl ((w.discrete ..).mpr l)).trans h
  rw [g _ hj]
  exact pairMono (pairMono hy hz) t

def Fork (F G H : RelN w) := ∀ x y z, F x y → G x z → H y z

theorem forkVar (join : Fork F G H) (zip : Zip (w := w) s t u)
    (a : Recorded w (MatchStep w false x y) s ∨ F x y ∧ Seen (w := w) true x y s)
    (b : Recorded w (MatchStep w false x z) t ∨ G x z ∧ Seen (w := w) true x z t) :
    Recorded w (MatchStep w false y z) u ∨ H y z ∧ Seen (w := w) true y z u := by
  rcases a with a|⟨f,a⟩ <;> rcases b with b|⟨g,b⟩
  · exact .inl (zip.matching (e := false) (f := false) (x := x) (y := y) (z := z) a b).2
  · exact Bool.false_ne_true (zip.matching (e := false) (y := y) a b).1 |>.elim
  · exact Bool.false_ne_true (zip.matching (f := false) (z := z) a b).1.symm |>.elim
  exact .inr ⟨join _ _ _ f g,Subst.absentPair (zip.matching a b).2⟩

theorem nodeBounds (m s a b k : N) : m ≤ nodeN w m s a b k ∧
    a ≤ nodeN w m s a b k ∧ b ≤ nodeN w m s a b k ∧ k ≤ nodeN w m s a b k := by
  have l := pBound w (P m s) (P (P a b) k)
  have h := pBound w (P a b) k
  exact ⟨(pBound ..).1.trans l.1,(pBound ..).1.trans (h.1.trans l.2),
    (pBound ..).2.trans (h.1.trans l.2),h.2.trans l.2⟩

def Joined (L : Nat) (H : RelN w) (p q : N → Prop) (A B D a : N) :=
  ∀ {m s t u b c k j}, Normal (w := w) m → p (nodeN w m s a b k) → q (nodeN w m t a c j) →
    Zip (w := w) s t u → Height (w := w) A B D a u → Recorded w (rule L H) (nodeN w m u b c k)

theorem forkStep {p q : N → Prop} {A B D a : N}
    (join : Fork F G H) (left : Supports L F p) (right : Supports L G q)
    (bl : ∀ z, p z → z ≤ A) (br : ∀ z, q z → z ≤ A) (growth : grows (w := w) A B D)
    (ih : ∀ i, i < a → Joined L H p q A B D i) : Joined L H p q A B D a := by
  intro m s t u b c k j mode hp hq zip ht
  have lb := (nodeBounds ..).2.2.1.trans (bl _ hp)
  have rb := (nodeBounds ..).2.2.1.trans (br _ hq)
  have l := left mode hp
  have r := right mode hq
  have recD {i m b c k j} (hi : i < a) (hm : Normal (w := w) m)
      (x : p (nodeN w m s i b k)) (y : q (nodeN w m t i c j)) :=
    ih _ hi hm x y zip (ht.down hi)
  have neq : T 2 ≠ 1 := fun h => absurd (tagInj (h.trans tagOne.symm)) (by decide)
  rcases l with ⟨rfl,l⟩|⟨rfl,l⟩|⟨rfl,l⟩
  · rcases r with ⟨_,r⟩|⟨e,_⟩|⟨e,_⟩
    case inr.inl => exact (zero_ne_one e).elim
    case inr.inr => exact (tag_ne 1 e.symm).elim
    rcases l with ⟨f,n,i,v,letter,rfl,rfl,h⟩|⟨i,j,v,d,rfl,rfl,h,g⟩|⟨i,v,rfl,rfl,h⟩|⟨i,j,v,d,rfl,rfl,h,g⟩|⟨x,y,i,v,rfl,rfl,h⟩
    · rcases r with ⟨f₁,n₁,i₁,v₁,_,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨i₁,v₁,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨x₁,y₁,i₁,v₁,e,rfl,h₁⟩
      · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
        exact Recorded.one monoRule (recD (deep ..).2 (.inr (.inr rfl)) h h₁) fun _ a1 =>
          ⟨_,_,_,_,_,rfl,.inl ⟨rfl,(.inl ⟨_,_,_,_,letter,rfl,rfl,a1⟩)⟩⟩
      · have bad : T 2 = T 3 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 2 = T 4 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 2 = T 5 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 2 = T 6 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
    · rcases r with ⟨f₁,n₁,i₁,v₁,_,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨i₁,v₁,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨x₁,y₁,i₁,v₁,e,rfl,h₁⟩
      · have bad : T 3 = T 2 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
        exact Recorded.two monoRule (recD (deep ..).1 (.inr (.inl rfl)) h h₁)
          (recD (deep ..).2 (.inr (.inl rfl)) g g₁) fun _ a1 a2 =>
          ⟨_,_,_,_,_,rfl,.inl ⟨rfl,(.inr (.inl ⟨_,_,_,_,rfl,rfl,a1,a2⟩))⟩⟩
      · have bad : T 3 = T 4 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 3 = T 5 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 3 = T 6 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
    · rcases r with ⟨f₁,n₁,i₁,v₁,_,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨i₁,v₁,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨x₁,y₁,i₁,v₁,e,rfl,h₁⟩
      · have bad : T 4 = T 2 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 4 = T 3 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · obtain rfl := (pInj w e).2
        exact Recorded.one monoRule (recD (tailSmall ..) (.inl rfl) h h₁) fun _ a1 =>
          ⟨_,_,_,_,_,rfl,.inl ⟨rfl,(.inr (.inr (.inl ⟨_,_,rfl,rfl,a1⟩)))⟩⟩
      · have bad : T 4 = T 5 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 4 = T 6 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
    · rcases r with ⟨f₁,n₁,i₁,v₁,_,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨i₁,v₁,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨x₁,y₁,i₁,v₁,e,rfl,h₁⟩
      · have bad : T 5 = T 2 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 5 = T 3 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 5 = T 4 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
        exact Recorded.two monoRule (recD (deep ..).1 (.inl rfl) h h₁)
          (recD (deep ..).2 (.inl rfl) g g₁) fun _ a1 a2 =>
          ⟨_,_,_,_,_,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,rfl,a1,a2⟩))))⟩⟩
      · have bad : T 5 = T 6 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
    · rcases r with ⟨f₁,n₁,i₁,v₁,_,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨i₁,v₁,e,rfl,h₁⟩|⟨i₁,j₁,v₁,d₁,e,rfl,h₁,g₁⟩|⟨x₁,y₁,i₁,v₁,e,rfl,h₁⟩
      · have bad : T 6 = T 2 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 6 = T 3 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 6 = T 4 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · have bad : T 6 = T 5 := by simpa [tag] using (pInj w e).1
        exact absurd (tagInj bad) (by decide)
      · obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
        exact Recorded.one monoRule (ih _ (deep ..).2 (.inl rfl) h h₁ (zip.cons _ _ _)
          (ht.push growth (deep ..).2 ((deep ..).1.le.trans lb) ((deep ..).1.le.trans rb))) fun _ a1 =>
          ⟨_,_,_,_,_,rfl,.inl ⟨rfl,(.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,rfl,a1⟩))))⟩⟩
  · rcases r with ⟨e,_⟩|⟨_,r⟩|⟨e,_⟩
    · exact (one_ne_zero e).elim
    case inr.inr => exact (neq e.symm).elim
    rcases l with ⟨x,y,rfl,rfl,h⟩|⟨f,n,i,v,letter,rfl,rfl,h⟩ <;>
      rcases r with ⟨x',z,e,rfl,g⟩|⟨f',n',i',v',_,e,rfl,g⟩
    · obtain rfl := (pInj w e).2
      exact Recorded.zero monoRule fun _ => ⟨_,_,_,_,_,rfl,
        .inr (.inl ⟨rfl,.inl ⟨_,_,rfl,rfl,forkVar join zip h g⟩⟩)⟩
    · exact (zero_ne_one (pInj w e).1).elim
    · exact (one_ne_zero (pInj w e).1).elim
    obtain ⟨rfl,rfl⟩ := pInj w (pInj w e).2
    exact Recorded.one monoRule (recD (deep ..).2 (.inr (.inr rfl)) h g) fun _ a1 =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨rfl,.inr ⟨_,_,_,_,letter,rfl,rfl,a1⟩⟩)⟩
  rcases r with ⟨e,_⟩|⟨e,_⟩|⟨_,r⟩
  · exact (tag_ne 1 e).elim
  · exact (neq e).elim
  rcases l with ⟨rfl,rfl,rfl⟩|⟨n,i,j,v,d,rfl,rfl,rfl,h,g⟩ <;>
    rcases r with ⟨_,e,rfl⟩|⟨n',i',j',v',d',_,e,rfl,h',g'⟩
  · exact Recorded.zero monoRule fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
  · exact (nonzero _ _ e.symm).elim
  · exact (nonzero _ _ e).elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact Recorded.two monoRule (recD (firstSmall ..) (.inr (.inl rfl)) h h')
    (recD (tailSmall ..) (.inr (.inr rfl)) g g') fun _ a1 a2 =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨rfl,.inr ⟨_,_,_,_,_,rfl,rfl,rfl,a1,a2⟩⟩)⟩

def HasTrace (L : Nat) (F : RelN w) (a b : N) :=
  ∃ r s n, Supports L F (Before w r s n) ∧ Before w r s n (nodeN w 0 0 a b 0)

theorem Ren.trace {a b : N} (h : Ren L F a b) : HasTrace L F a b := by
  obtain ⟨r,s,l,e,g⟩ := h
  refine ⟨r,s,l+1,?_,l,(w.discrete ..).mp le_rfl,e⟩
  rintro m t x y k _ ⟨i,hi,h⟩
  obtain ⟨_,_,_,_,_,j,p⟩ := g i hi
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj (h.trans j)
  exact bodyMono (fun _ ⟨z,hz,q⟩ => ⟨z,hz.trans hi,q⟩) p

theorem fork {a x y : N} (join : Fork F G H)
    (pos : Unary w (Recorded w (rule L H))) (lhs : HasTrace L F a x)
    (rhs : HasTrace L G a y) : Ren L H x y := by
  obtain ⟨b,d,l,left,hx⟩ := lhs
  obtain ⟨c,e,n,right,hy⟩ := rhs
  let A := max b c
  have bl : ∀ z, Before w b d l z → z ≤ A := by
    rintro _ ⟨i,_,rfl⟩
    exact (remEntry w b d i).le.trans (le_max_left ..)
  have br : ∀ z, Before w c e n z → z ≤ A := by
    rintro _ ⟨i,_,rfl⟩
    exact (remEntry w c e i).le.trans (le_max_right ..)
  obtain ⟨B,D,g⟩ := growth (w := w) A
  obtain ⟨h,r,v,table⟩ := finiteTable pos (nodeN w A B A A A)
  have lookup {m s t u a x y k j} (p : Before w b d l (nodeN w m s a x k))
      (q : Before w c e n (nodeN w m t a y j)) (ht : Height (w := w) A B D a u) :
      Recorded w (rule L H) (nodeN w m u x y k) ↔ Before w r v h (nodeN w m u x y k) := by
    obtain ⟨i,_,_,rfl,hu⟩ := ht
    have f := bl _ p
    have z := br _ q
    apply table
    exact pairMono (pairMono ((nodeBounds ..).1.trans f) (hu.trans (remEntry w B D i).le))
      (pairMono (pairMono ((nodeBounds ..).2.2.1.trans f) ((nodeBounds ..).2.2.1.trans z))
        ((nodeBounds ..).2.2.2.trans f))
  have good (i) (hi : ¬ Bad (w := w) b d l c e n A B D r v h i) :
      Joined L H (Before w b d l) (Before w c e n) A B D i := by
    intro m s t u x y k j hm p q zip ht
    exact (lookup p q ht).mpr (Classical.byContradiction fun f =>
      hi ⟨m,s,t,u,x,y,k,j,hm,p,q,zip,ht,f⟩)
  have ok := descent (badPos (w := w) b d l c e n A B D r v h) (by
    rintro i ih ⟨m,s,t,u,x,y,k,j,hm,p,q,zip,ht,f⟩
    have result := forkStep join left right bl br g (a := i) (fun j hj => good j (ih j hj)) hm p q zip ht
    exact f ((lookup p q ht).mp result)) a
  exact good a ok (.inl rfl) hx hy Zip.empty
    ⟨0,_,by rw [zero_add]; exact (nodeBounds ..).2.1.trans (bl _ hx),rfl,w.nn _⟩

theorem syntaxTrace {U : N → Prop} {σ : Option (N × N)} {a b : N}
    (h : Recorded w (SyntaxN w L U σ) (nodeN w 0 0 a b 0))
    (free : ∀ s x c, U x → subN w σ (Recorded w (SyntaxN w L U σ)) s x (varN w x) c →
      ∃ y, c = varN w y ∧ F x y ∧ Seen (w := w) true x y s) :
    HasTrace L F a b := by
  obtain ⟨r,d,l,e,g⟩ := h
  refine ⟨r,d,l+1,?_,l,(w.discrete ..).mp le_rfl,e⟩
  rintro m s x y k hm ⟨i,hi,h⟩
  have sub : ∀ z, Before w r d i z → Before w r d (l+1) z := by
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj.trans hi,rfl⟩
  have checked : ∀ z, Before w r d i z → Recorded w (SyntaxN w L U σ) z := by
    rintro _ ⟨j,hj,rfl⟩
    exact g.get (hj.trans hi)
  obtain ⟨_,_,_,_,_,j,p⟩ := g i hi
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj (h.trans j)
  have small : m < T 3 := by
    rcases hm with rfl|rfl|rfl
    · exact tag_lt (m := 0) (by decide)
    · rw [← tagOne]
      exact tag_lt (by decide)
    exact tag_lt (by decide)
  apply bodyMono sub
  rcases p with a|⟨f,h⟩|⟨f,h⟩
  · exact .inl a
  · obtain rfl := f.resolve_right small.ne
    refine .inr (.inl ⟨rfl,?_⟩)
    rcases h with ⟨x,rfl,⟨e,_⟩|⟨_,⟨y,t,m⟩|⟨u,c⟩⟩⟩|⟨f,n,i,j,g,a,b,t⟩
    · exact (small.ne e).elim
    · exact .inl ⟨_,_,rfl,t,.inl m⟩
    · have sc : subN w σ (Recorded w (SyntaxN w L U σ)) s x (varN w x) y := by
        cases σ with
        | none => exact c
        | some p =>
          rcases c with ⟨a,b,d,e⟩|h
          · exact .inl ⟨a,b,d,checked _ e⟩
          exact .inr h
      obtain ⟨z,t,v⟩ := free _ _ _ u sc
      exact .inl ⟨_,z,rfl,t,.inr v⟩
    rw [← tagTwo] at t
    exact .inr ⟨_,_,_,_,g,a,b,t⟩
  obtain rfl := f.resolve_right (small.trans (tag_lt (n := 4) (by decide))).ne
  refine .inr (.inr ⟨rfl,h.imp_right ?_⟩)
  rintro ⟨n,i,j,u,v,t,et,ek,ex,ey,a,b⟩
  have eq : t = 1 := add_right_cancel (et.symm.trans tagTwo)
  subst t
  exact ⟨n,i,j,u,v,ek,ex,ey,a,b⟩

def Single (x y i j : N) := (i = x ∧ j = y) ∨ (i ≠ x ∧ j = i)

theorem oneTrace {a b : N} (h : InstN w L x (varN w y) a b) :
    HasTrace L (Single (w := w) x y) a b := by
  refine syntaxTrace h ?_
  rintro s i c _ (⟨rfl,f,rfl,g⟩|⟨ne,rfl,g⟩)
  · exact ⟨_,rfl,.inl ⟨rfl,rfl⟩,f,Subst.captureTest g⟩
  exact ⟨_,rfl,.inr ⟨ne,rfl⟩,Subst.absentPair g⟩

theorem formTrace {a k : N} (h : FormN w L k a) (refl : ∀ x, x < k → F x x) :
    HasTrace L F a a := by
  refine syntaxTrace h ?_
  rintro s i c hi ⟨rfl,g⟩
  exact ⟨_,rfl,refl _ hi,Subst.absentPair g⟩

theorem seenFree (h : Seen (w := w) true x y s) :
    Recorded w (MatchStep w true x y) s := by
  let r : Env w := fun i => if i = 0 then x else y
  have A := param r (by decide : 0 < 2)
  have B := param r (by decide : 1 < 2)
  have left : Unary w (Recorded w (StackStep w true y)) :=
    ⟨r,2,.stack B .last⟩
  have right : Unary w (Recorded w (MatchStep w true x y)) :=
    ⟨r,2,.matchStack A B .last⟩
  change _ ∧ _ at h
  obtain ⟨⟨b,d,l,rfl,g⟩,hs⟩ := h
  refine Subst.throughImp left right b d (l+1) ?_ l ((w.discrete ..).mp le_rfl) hs
  intro i hi ih a
  rcases g i hi with e|⟨j,k,t,e,nx,v,hv,rfl⟩
  · exact Recorded.zero (matchPersistent _ _ _) fun _ => .inl e
  rw [e] at a
  obtain ⟨ny,p⟩ := popStack a
  exact Recorded.one (matchPersistent _ _ _) (ih _ hv p) fun _ u =>
    .inr ⟨_,_,_,e,.inr ⟨nx,ny,u⟩⟩

def IdRule (w : World) (L : Nat) := SyntaxN w L unrestricted (some (0,varN w 0))

theorem idVariable {s x k : N} (h : Seen (w := w) true x x s) :
    Recorded w (IdRule w L) (nodeN w 1 s (varN w x) (varN w x) k) := by
  by_cases e : x = 0
  · subst x
    have cap : Recorded w (IdRule w L) (nodeN w (T 3) s (varN w 0) (varN w 0) 0) :=
      Recorded.zero syntaxPersistent fun _ => ⟨_,_,_,_,_,rfl,
        .inr (.inl ⟨.inr rfl,.inl ⟨_,rfl,.inl ⟨rfl,rfl,h.2⟩⟩⟩)⟩
    exact Recorded.one syntaxPersistent cap fun _ p => ⟨_,_,_,_,_,rfl,
      .inr (.inl ⟨.inl rfl,.inl ⟨_,rfl,.inr ⟨rfl,.inr ⟨rfl,.inl ⟨rfl,h.1,rfl,p⟩⟩⟩⟩⟩)⟩
  exact Recorded.zero syntaxPersistent fun _ => ⟨_,_,_,_,_,rfl,
    .inr (.inl ⟨.inl rfl,.inl ⟨_,rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨e,rfl,seenFree h⟩⟩⟩⟩⟩)⟩

theorem identity {a b : N} (h : Ren (w := w) L Eq a b) :
    InstN w L 0 (varN w 0) a b := by
  have pos : Unary w (Recorded w (IdRule w L)) :=
    ⟨fun _ => 0,0,Def.syntaxTrace true true .zero .zero (.pair .zero .zero) .last⟩
  refine onTrace pos h ?_
  rintro p q ⟨m,s,a,b,k,rfl,raw⟩ ih
  rcases bodyMono ih raw with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩
  · rcases g with ⟨r,n,i,j,l,rfl,rfl,t⟩|⟨i,j,u,v,rfl,rfl,t,f⟩|⟨i,u,rfl,rfl,t⟩|⟨i,j,u,v,rfl,rfl,t,f⟩|⟨x,y,i,u,rfl,rfl,t⟩
    · exact Recorded.one syntaxPersistent t fun _ h =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inl ⟨_,_,_,_,l,rfl,rfl,h⟩⟩⟩
    · exact Recorded.two syntaxPersistent t f fun _ h g =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,h,g⟩)⟩⟩
    · exact Recorded.one syntaxPersistent t fun _ h =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨_,_,rfl,rfl,h⟩))⟩⟩
    · exact Recorded.two syntaxPersistent t f fun _ h g =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,rfl,h,g⟩)))⟩⟩
    exact Recorded.one syntaxPersistent t fun _ h =>
      ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,rfl,h⟩)))⟩⟩
  · rcases g with ⟨x,y,rfl,rfl,t|⟨rfl,t⟩⟩|⟨f,n,u,v,l,rfl,rfl,t⟩
    · exact Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨_,rfl,.inr ⟨rfl,.inl ⟨_,rfl,t⟩⟩⟩⟩)⟩
    · exact idVariable t
    rw [tagTwo] at t
    exact Recorded.one syntaxPersistent t fun _ h =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨_,_,_,_,l,rfl,rfl,h⟩⟩)⟩
  rcases g with ⟨rfl,rfl,rfl⟩|⟨n,i,j,u,v,rfl,rfl,rfl,t,f⟩
  · exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
  exact Recorded.two syntaxPersistent t f fun _ h g =>
    ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨_,_,_,_,_,1,tagTwo,rfl,rfl,rfl,h,g⟩⟩)⟩

variable {k o b d i j a c e l : World.Num w}

theorem mapPos (rev : Bool) (L : Nat) (k o b d i j : N) :
    Unary w (Recorded w (rule L (fun x y => MapAt (w := w) k o b d i j
      (if rev then y else x) (if rev then x else y)))) := by
  let r : Env w := fun n => match n with
    | 0 => k | 1 => o | 2 => b | 3 => d | 4 => i | _ => j
  have t (n) (hn : n < 6) := param r hn
  exact ⟨r,6,mapTrace rev (t 0 (by decide)) (t 1 (by decide)) (t 2 (by decide))
    (t 3 (by decide)) (t 4 (by decide)) (t 5 (by decide)) .last⟩

theorem idPos (w : World) (L : Nat) : Unary w (Recorded w (rule L Eq)) := by
  refine ⟨fun _ => 0,0,?_⟩
  apply ruleDef .last
  exact Def.eq Term.last.up .last

def Fixed (k x y : N) := x < k ∧ x = y

theorem start (fa : FormN w L k a) (h : ∀ x, x < k → F x x)
    (pos : Unary w (Recorded w (rule L F))) : Ren L F a a := by
  have t := formTrace (F := Fixed (w := w) k) fa (fun _ hx => ⟨hx,rfl⟩)
  refine fork ?_ pos t t
  rintro x _ _ ⟨hx,rfl⟩ ⟨_,rfl⟩
  exact h _ hx

theorem advance {i' j' : N} (fa : FormN w L k a)
    (cur : Ren L (MapAt (w := w) k o b d i j) a c)
    (step : InstN w L x (varN w y) c e)
    (move : ∀ u v z, MapAt (w := w) k o b d i j u v → Single (w := w) x y v z →
      MapAt (w := w) k o b d i' j' u z) : Ren L (MapAt (w := w) k o b d i' j') a e := by
  have back : Ren L (fun u v => MapAt (w := w) k o b d i j v u) c a := by
    refine fork ?_ (mapPos true L k o b d i j) cur.trace
      (formTrace (F := Fixed (w := w) k) fa (fun _ hx => ⟨hx,rfl⟩))
    rintro u v z h ⟨_,rfl⟩
    exact h
  exact fork (fun v u z => move u v z) (mapPos false L k o b d i' j') back.trace (oneTrace step)

theorem firstMove (hi : i < k) (ho : k ≤ o) (u v z : N)
    (cur : MapAt (w := w) k o b d i 0 u v) (step : Single (w := w) i (o+i) v z) :
    MapAt (w := w) k o b d (i+1) 0 u z := by
  obtain ⟨hk,g⟩ := cur
  refine ⟨hk,?_⟩
  rcases g with ⟨h,_⟩|⟨h,lt,rfl⟩|⟨h,rfl⟩
  · exact ((w.nn _).not_gt h).elim
  · have f := hi.trans_le (ho.trans (le_add_of_nonneg_right (w.nn u)))
    exact .inr (.inl ⟨h,lt.trans ((w.discrete ..).mp le_rfl),(step.resolve_left (fun e => f.ne' e.1)).2⟩)
  rcases step with ⟨rfl,rfl⟩|⟨ne,rfl⟩
  · exact .inr (.inl ⟨w.nn _,(w.discrete ..).mp le_rfl,rfl⟩)
  exact .inr (.inr ⟨(w.discrete ..).mpr (h.lt_of_ne ne.symm),rfl⟩)

theorem secondMove (bound : ∀ x, x < k → R b d x < o) (u v z : N)
    (cur : MapAt (w := w) k o b d k i u v) (step : Single (w := w) (o+i) (R b d i) v z) :
    MapAt (w := w) k o b d k (i+1) u z := by
  obtain ⟨hk,g⟩ := cur
  refine ⟨hk,?_⟩
  rcases g with ⟨h,rfl⟩|⟨h,_,rfl⟩|⟨h,_⟩
  · have f := (bound u hk).trans_le (le_add_of_nonneg_right (w.nn i))
    exact .inl ⟨h.trans ((w.discrete ..).mp le_rfl),(step.resolve_left (fun e => f.ne e.1)).2⟩
  · rcases step with ⟨eq,rfl⟩|⟨ne,rfl⟩
    · obtain rfl := add_left_cancel eq
      exact .inl ⟨(w.discrete ..).mp le_rfl,rfl⟩
    have lt := h.lt_of_ne (fun e => ne (congrArg (o+·) e.symm))
    exact .inr (.inl ⟨(w.discrete ..).mpr lt,hk,rfl⟩)
  exact (hk.not_ge h).elim

def Phase (second : Bool) (k o b d i : N) :=
  MapAt (w := w) k o b d (if second then k else i) (if second then i else 0)

theorem phasePos (second : Bool) (L : Nat) (k o b d a r s : N) :
    Unary w (fun i => k < i ∨ Ren L (Phase (w := w) second k o b d i) a (R r s i)) := by
  let env : Env w := fun n => match n with
    | 0 => k | 1 => o | 2 => b | 3 => d | 4 => a | 5 => r | _ => s
  have t (n) (hn : n < 7) := param env hn
  refine ⟨env,7,.or (.lt (t 0 (by decide)) .last) ?_⟩
  apply Def.readAt (F := fun i z => Ren L (Phase (w := w) second k o b d i.2) a z)
    (t 5 (by decide)) (t 6 (by decide)) .last
  cases second
  · exact mapTrace false (t 0 (by decide)).up (t 1 (by decide)).up
      (t 2 (by decide)).up (t 3 (by decide)).up Term.last.up .zero
      (.node .zero .zero (t 4 (by decide)).up .last .zero)
  exact mapTrace false (t 0 (by decide)).up (t 1 (by decide)).up
    (t 2 (by decide)).up (t 3 (by decide)).up (t 0 (by decide)).up Term.last.up
    (.node .zero .zero (t 4 (by decide)).up .last .zero)

theorem walk {second : Bool} (v : ValidN (w := w) L k l b d a)
    (hist : PassN (w := w) L second k l b d c e)
    (base : Ren L (Phase (w := w) second k (k+l) b d 0) a c) :
    Ren L (Phase (w := w) second k (k+l) b d k) a e := by
  obtain ⟨r,s,rfl,rfl,g⟩ := hist
  refine interval (Q := fun i => Ren L (Phase (w := w) second k (k+l) b d i) a (R r s i))
    (phasePos second L k (k+l) b d a r s) base ?_ k le_rfl
  intro i hi cur
  obtain ⟨_,_,_,rfl,rfl,rfl,step⟩ := g i hi
  cases second
  · exact advance v.1 cur step (firstMove hi (le_add_of_nonneg_right (w.nn l)))
  exact advance v.1 cur step (secondMove (fun x hx =>
    (v.2 x hx).trans_le (le_add_of_nonneg_left (w.nn k))))

theorem simultaneous (v : ValidN (w := w) L k l b d a) (h : SubN (w := w) L k l b d a c) :
    Ren L (MapAt (w := w) k (k+l) b d k k) a c := by
  obtain ⟨mid,first,second⟩ := h
  exact walk v second (walk v first (start v.1
    (fun x hx => ⟨hx,.inr (.inr ⟨w.nn x,rfl⟩)⟩) (mapPos false L k (k+l) b d 0 0)))

theorem finalName (h : MapAt (w := w) k o b d k k x y) : y = R b d x := by
  rcases h with ⟨hk,⟨_,e⟩|⟨bad,_⟩|⟨bad,_⟩⟩
  · exact e
  · exact (hk.not_ge bad).elim
  exact (hk.not_ge bad).elim

theorem coherent (w : World) (L : Nat) : Coherent w L := by
  rintro k s t b d a c e ⟨vs,vt,route,sub⟩
  have first : HasTrace L (MapAt (w := w) k (k+s) b d k k) a c := by
    rcases route with h|⟨rfl,idn⟩
    · exact (simultaneous vs h).trace
    exact formTrace vs.1 (fun x hx => ⟨hx,.inl ⟨hx,idn x hx⟩⟩)
  exact identity (fork (fun _ _ _ h g => (finalName h).trans (finalName g).symm)
    (idPos w L) first (simultaneous vt sub).trace)

theorem coherence : Expected.coherence := derive coherent

end
end PC2D1.FND05.RMDecisionCoherence
