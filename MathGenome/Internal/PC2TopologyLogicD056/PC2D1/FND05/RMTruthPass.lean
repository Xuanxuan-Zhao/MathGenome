import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruthPass
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxSubst

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTruthRename
namespace PC2D1.FND05.RMTruthPass
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open RMSyntax Bridge Bridge.Positive RMSyntax.Subst RMTruthRename
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w

def stepN (L : Nat) (k b d : N) : Rule w := fun prev q =>
  SyntaxN w L (fun _ => (0:N) ≠ 0) none prev q ∨
    ∃ s x y n, q = nodeN w 1 s (varN w x) (varN w y) n ∧
      (x < k ∧ y = R b d x) ∧ Recorded w (MatchStep w true x y) s

def Ren (L : Nat) (k b d a u : N) :=
  Recorded w (stepN w L k b d) (nodeN w 0 0 a u 0)

variable {w} {L : Nat} {K B D A U X Y : World.Num w}
  {r : Env w} {n : Nat} {k b d a u : Tm}

theorem persistent : Persistent w (stepN w L K B D) := by
  intro p q h z g
  exact g.imp (syntaxPersistent h z) id

theorem renV (hk : Value w r n k K) (hb : Value w r n b B)
    (hd : Value w r n d D) (ha : Value w r n a A) (hu : Value w r n u U) :
    View w r n (renameP L (RMTruthRename.slots k b d) a u) (Ren w L K B D A U) := by
  unfold Ren renameP
  refine traceV ?_ (.node .zero .zero ha hu .zero)
  intro env idx e prev Q pr t z h
  apply orV
  · exact syntaxV (allowedV := @fun _ _ _ _ _ _ => negV (eqV .zero .zero))
      (sub := none) (σ := none) trivial e pr h
  apply exV
  intro s
  apply exV
  intro x
  apply exV
  intro y
  apply exV
  intro j
  have f := (((e.trans (.up s)).trans (.up x)).trans (.up y)).trans (.up j)
  exact andV (eqV (h.lift (((Extends.up s).trans (.up x) |>.trans (.up y)).trans (.up j)))
    (.node .one (((Value.var.up x).up y).up j) ((Value.var.up y).up j).variableCode
      (Value.var.up j).variableCode .var))
    (andV (andV (ltV ((Value.var.up y).up j) (hk.lift f))
      (readV (hb.lift f) (hd.lift f) ((Value.var.up y).up j) (Value.var.up j)))
      (matchV true (((Value.var.up x).up y).up j) ((Value.var.up y).up j) (Value.var.up j)))

section
variable {ι : Type} {Γ : Context w ι} {f g h t : ι → World.Num w}

theorem traceDef (hk : Term Γ f) (hb : Term Γ g) (hd : Term Γ h) (a : Term Γ t) :
    Def Γ (fun i => Recorded w (stepN w L (f i) (g i) (h i)) (t i)) := by
  apply Def.recorded a
  unfold stepN
  apply Def.or
  · unfold SyntaxN
    iterate 5 apply Def.ex
    apply Def.and (Def.eq Term.last.up.up.up.up.up
      (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
    refine Def.or (.and (.eq Term.last.up.up.up.up .zero) ?_)
      (.or (.and (.or (.eq Term.last.up.up.up.up .one) (.eq Term.last.up.up.up.up (.tag 3))) ?_)
        (.and (.or (.eq Term.last.up.up.up.up (.tag 2)) (.eq Term.last.up.up.up.up (.tag 4))) ?_))
    · exact (Def.or 
        (.ex 
        (.ex 
        (.ex 
        (.ex (.and (.mem (.pair .one (.pair Term.last.up.up.up Term.last.up.up))) (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 2) (.pair Term.last.up.up.up Term.last.up))) (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 2) (.pair Term.last.up.up.up Term.last))) 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node (.tag 2) Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up))))))))) (.or 
        (.ex 
        (.ex 
        (.ex 
        (.ex (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 3) (.pair Term.last.up.up.up Term.last.up.up))) (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 3) (.pair Term.last.up Term.last))) (.and 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .one Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up .zero)) 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .one Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last .zero))))))))) (.or 
        (.ex 
        (.ex (.and (.eq Term.last.up.up.up.up (.pair (.tag 4) Term.last.up)) (.and (.eq Term.last.up.up.up (.pair (.tag 4) Term.last)) 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up Term.last.up Term.last .zero)))))) (.or 
        (.ex 
        (.ex 
        (.ex 
        (.ex (.and (.eq Term.last.up.up.up.up.up.up (.pair Term.one.succ.succ.succ.succ (.pair Term.last.up.up.up Term.last.up.up))) (.and (.eq Term.last.up.up.up.up.up (.pair Term.one.succ.succ.succ.succ (.pair Term.last.up Term.last))) (.and 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up.up.up Term.last.up.up.up Term.last.up .zero)) 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .zero Term.last.up.up.up.up.up.up.up Term.last.up.up Term.last .zero))))))))) 
        (.ex 
        (.ex 
        (.ex 
        (.ex (.and (.eq Term.last.up.up.up.up.up.up (.pair (.tag 6) (.pair Term.last.up.up.up Term.last.up))) (.and (.eq Term.last.up.up.up.up.up (.pair (.tag 6) (.pair Term.last.up.up Term.last))) 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node .zero (.pair (.pair Term.last.up.up.up Term.last.up.up) Term.last.up.up.up.up.up.up.up) Term.last.up Term.last .zero))))))))))))
    · exact (Def.or 
        (.ex (.and (.eq Term.last.up.up.up (.pair .zero Term.last)) (.or (.and (.eq Term.last.up.up.up.up.up (.tag 3)) (.and (.eq Term.last.up.up.up Term.last.up.up) (.stack Term.last Term.last.up.up.up.up))) (.and (.eq Term.last.up.up.up.up.up .one) (.or 
        (.ex (.and (.eq Term.last.up.up.up (.pair .zero Term.last)) (.matchStack Term.last.up Term.last Term.last.up.up.up.up.up))) (.and (.ne .zero .zero) (.and (.eq Term.last.up.up.up Term.last.up.up) (.matchStack Term.last Term.last Term.last.up.up.up.up)))))))) 
        (.ex 
        (.ex 
        (.ex 
        (.ex (.and (.mem (.pair .zero (.pair Term.last.up.up.up Term.last.up.up))) (.and (.eq Term.last.up.up.up.up.up.up (.pair .one (.pair Term.last.up.up.up Term.last.up))) (.and (.eq Term.last.up.up.up.up.up (.pair .one (.pair Term.last.up.up.up Term.last))) 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (.node (.succ Term.last.up.up.up.up.up.up.up.up) Term.last.up.up.up.up.up.up.up Term.last.up Term.last Term.last.up.up))))))))))
    · exact (Def.or (.and (.eq Term.last .zero) (.and (.eq Term.last.up.up .zero) (.eq Term.last.up .zero))) 
        (.ex 
        (.ex 
        (.ex 
        (.ex 
        (.ex 
        (.ex (.and (.eq Term.last.up.up.up.up.up.up.up.up.up.up (.succ Term.last)) (.and (.eq Term.last.up.up.up.up.up.up (.succ Term.last.up.up.up.up.up)) (.and (.eq Term.last.up.up.up.up.up.up.up.up (.pair Term.last.up.up.up.up Term.last.up.up)) (.and (.eq Term.last.up.up.up.up.up.up.up (.pair Term.last.up.up.up Term.last.up)) (.and 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up (.node Term.last Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up.up .zero)) 
        (.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up (.node Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up Term.last.up Term.last.up.up.up.up.up))))))))))))))
  iterate 4 apply Def.ex
  exact Def.and (.eq Term.last.up.up.up.up (.node .one Term.last.up.up.up
    (.pair .zero Term.last.up.up) (.pair .zero Term.last.up) .last))
    (.and (.and (.lt Term.last.up.up hk.up.up.up.up.up.up.up.up.up)
      (.read hb.up.up.up.up.up.up.up.up.up hd.up.up.up.up.up.up.up.up.up Term.last.up.up Term.last.up))
      (.matchStack Term.last.up.up Term.last.up Term.last.up.up.up))
end

def Compare (W : World) (L : Nat) :=
  ∀ k b d c e x y a u z : W.Num,
    Ren W L k b d a u → Ren W L k c e a z →
    (∀ i, i < k → (entry W b d i = x ∧ entry W c e i = y) ∨
      (entry W b d i ≠ x ∧ entry W c e i = entry W b d i)) →
    InstN W L x (varN W y) u z

theorem compareAt {m c e x y z : Tm} {C E' Z : N}
    (hk : Value w r n k K) (hb : Value w r n b B) (hd : Value w r n d D)
    (hm : Value w r n m K) (hc : Value w r n c C) (he : Value w r n e E') (hx : Value w r n x X)
    (hy : Value w r n y Y) (ha : Value w r n a A) (hu : Value w r n u U)
    (hz : Value w r n z Z)
    (h : S w r (comparison L (RMTruthRename.slots k b d) (RMTruthRename.slots m c e)
      x y a u z n)) (p : Ren w L K B D A U) (q : Ren w L K C E' A Z)
    (t : ∀ i, i < K → (R B D i = X ∧ R C E' i = Y) ∨
      (R B D i ≠ X ∧ R C E' i = R B D i)) : InstN w L X (varN w Y) U Z := by
  apply (instV hx hy.variableCode hu hz).mp
  apply (sImp ..).mp h
  apply (sAnd ..).mpr
  refine ⟨(renV hk hb hd ha hu).mpr p,(sAnd ..).mpr ⟨(renV hm hc he ha hz).mpr q,?_⟩⟩
  refine discharge (Q := ∀ i j l, (i < K ∧ j = R B D i) ∧ (i < K ∧ l = R C E' i) →
    (j = X ∧ l = Y) ∨ (j ≠ X ∧ l = j)) ?_ ?_
  · apply allV
    intro i
    apply allV
    intro j
    apply allV
    intro l
    have f := ((Extends.up (r := r) (n := n) i).trans (.up j)).trans (.up l)
    have a' := ltV ((Value.var.up j).up l) (hk.lift f)
    have b' := eqV (Value.var.up l) (hx.lift f)
    exact impV (andV (andV a' (readV (hb.lift f) (hd.lift f) ((Value.var.up j).up l) (Value.var.up l)))
      (andV (ltV ((Value.var.up j).up l) (hm.lift f)) (readV (hc.lift f) (he.lift f) ((Value.var.up j).up l) .var)))
      (orV (andV b' (eqV .var (hy.lift f))) (andV (negV b') (eqV .var (Value.var.up l))))
  rintro i _ _ ⟨⟨hi,rfl⟩,_,rfl⟩
  exact t i hi

theorem compareOf (prem : RMTruthRename.Expected.compareRename)
    (lang : S w r (RMModelData.languageP L 0)) : Compare w L := by
  intro k b d c e x y a u z
  have h := (sImp ..).mp (RMGraphs.sound w r (prem L)) lang
  have h := (sAll ..).mp h k
  have h := (sAll ..).mp h b
  have h := (sAll ..).mp h d
  have h := (sAll ..).mp h k
  have h := (sAll ..).mp h c
  have h := (sAll ..).mp h e
  have h := (sAll ..).mp h x
  have h := (sAll ..).mp h y
  have h := (sAll ..).mp h a
  have h := (sAll ..).mp h u
  have h := (sAll ..).mp h z
  have h := ((sAnd ..).mp h).1
  exact compareAt
    ((((((((((Value.var.up b).up d).up k).up c).up e).up x).up y).up a).up u).up z)
    (((((((((Value.var.up d).up k).up c).up e).up x).up y).up a).up u).up z)
    ((((((((Value.var.up k).up c).up e).up x).up y).up a).up u).up z)
    (((((((Value.var.up c).up e).up x).up y).up a).up u).up z)
    ((((((Value.var.up e).up x).up y).up a).up u).up z)
    (((((Value.var.up x).up y).up a).up u).up z)
    ((((Value.var.up y).up a).up u).up z)
    (((Value.var.up a).up u).up z)
    ((Value.var.up u).up z)
    (Value.var.up z)
    Value.var
    h

theorem identityRen (a : FormN w L K A) (idb : ∀ i, i < K → R B D i = i) :
    Ren w L K B D A A := by
  obtain ⟨b,d,l,g,h⟩ := a
  refine ⟨b,d,l,g,?_⟩
  intro j hj
  obtain ⟨m,s,t,u,n,e,f⟩ := h j hj
  rcases f with f|⟨r,f⟩|f
  · exact .inl ⟨_,_,_,_,_,e,.inl f⟩
  · rcases f with ⟨i,rfl,f⟩|f
    · rcases f with f|⟨v,f|⟨hi,g⟩⟩
      · exact .inl ⟨_,_,_,_,_,e,.inr (.inl ⟨r,.inl ⟨_,rfl,.inl f⟩⟩)⟩
      · exact .inl ⟨_,_,_,_,_,e,.inr (.inl ⟨r,.inl ⟨_,rfl,.inr ⟨v,.inl f⟩⟩⟩)⟩
      change varN w i = u ∧ _ at g
      rw [v,← g.1] at e
      exact .inr ⟨_,_,_,_,e,⟨hi,(idb i hi).symm⟩,g.2⟩
    exact .inl ⟨_,_,_,_,_,e,.inr (.inl ⟨r,.inr f⟩)⟩
  exact .inl ⟨_,_,_,_,_,e,.inr (.inr f)⟩

theorem transfer {C E' : N} (h : Ren w L K B D A U)
    (eqn : ∀ i, i < K → R B D i = R C E' i) : Ren w L K C E' A U := by
  obtain ⟨b,d,l,g,h⟩ := h
  refine ⟨b,d,l,g,?_⟩
  intro j hj
  rcases h j hj with t|⟨s,x,y,n,e,⟨lt,f⟩,m⟩
  · exact .inl t
  exact .inr ⟨s,x,y,n,e,⟨lt,f.trans (eqn x lt)⟩,m⟩


variable (w)
def ImageNode (L : Nat) (k b d f g q : N) :=
  ∃ m s a u n, q = nodeN w m s a u n ∧
    (m = tag w 3 ∨ m = tag w 4 ∨ ∃ t z, t = R f g s ∧
      Recorded w (stepN w L k b d) (nodeN w m t a z n))
variable {w} {F G O M : World.Num w}

theorem imagePos (L : Nat) (k b d f g : N) : Unary w (ImageNode w L k b d f g) := by
  let r : Env w := fun i => match i with
    | 0 => k | 1 => b | 2 => d | 3 => f | _ => g
  have p (i) (hi : i < 5) := param r hi
  refine ⟨r,5,?_⟩
  unfold ImageNode
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
  apply Def.ex
  apply Def.ex
  exact Def.and (.read (p 3 (by decide)).up.up.up.up.up.up.up
    (p 4 (by decide)).up.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up)
    (traceDef (p 0 (by decide)).up.up.up.up.up.up.up (p 1 (by decide)).up.up.up.up.up.up.up
      (p 2 (by decide)).up.up.up.up.up.up.up
      (.node Term.last.up.up.up.up.up.up Term.last.up Term.last.up.up.up.up .last Term.last.up.up))

theorem ImageNode.output {m s a u n : N}
    (h : ImageNode w L K B D F G (nodeN w m s a u n))
    {i : Nat} (e : m = tag w i) (hi : i ≤ 2) :
    ∃ z, Recorded w (stepN w L K B D) (nodeN w m (R F G s) a z n) := by
  obtain ⟨_,_,_,_,_,q,t⟩ := h
  obtain ⟨p,r⟩ := pInj w q
  obtain ⟨rfl,rfl⟩ := pInj w p
  obtain ⟨p,rfl⟩ := pInj w r
  obtain ⟨rfl,rfl⟩ := pInj w p
  rcases t with t|t|⟨_,z,rfl,hz⟩
  · have := tagInj (e.symm.trans t)
    omega
  · have := tagInj (e.symm.trans t)
    omega
  exact ⟨z,hz⟩

theorem imageStep {p : N → Prop} {q : N} (tab : Mapped false false O F G M)
    (bound : B < O) (h : SyntaxN w L (fun x => x < K) none p q)
    (lt : q < M) (small : ∀ z, p z → z < M)
    (ih : ∀ z, p z → ImageNode w L K B D F G z) :
    ImageNode w L K B D F G q := by
  obtain ⟨m,s,a,u,n,rfl,h⟩ := h
  refine ⟨m,s,a,u,n,rfl,?_⟩
  rcases h with ⟨rfl,h⟩|⟨e,h⟩|⟨e,h⟩
  · right; right
    rcases h with ⟨r,j,i,_,g,rfl,_,t⟩|⟨i,j,_,_,rfl,_,t,l⟩|⟨i,_,rfl,_,t⟩|
      ⟨i,j,_,_,rfl,_,t,l⟩|⟨x,y,i,_,rfl,_,t⟩
    · obtain ⟨z,f⟩ := (ih _ t).output (i := 2) rfl le_rfl
      exact ⟨_,atomN w r z,rfl,Recorded.one persistent f fun _ v =>
        .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inl ⟨r,j,i,z,g,rfl,rfl,v⟩⟩⟩⟩
    · obtain ⟨z,f⟩ := (ih _ t).output (i := 1) tagOne.symm (by decide)
      obtain ⟨v,g⟩ := (ih _ l).output (i := 1) tagOne.symm (by decide)
      exact ⟨_,equalN w z v,rfl,Recorded.two persistent f g fun _ a b =>
        .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inl ⟨i,j,z,v,rfl,rfl,a,b⟩)⟩⟩⟩
    · obtain ⟨z,f⟩ := (ih _ t).output (i := 0) rfl (by decide)
      exact ⟨_,negN w z,rfl,Recorded.one persistent f fun _ v =>
        .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨i,z,rfl,rfl,v⟩))⟩⟩⟩
    · obtain ⟨z,f⟩ := (ih _ t).output (i := 0) rfl (by decide)
      obtain ⟨v,g⟩ := (ih _ l).output (i := 0) rfl (by decide)
      exact ⟨_,impN w z v,rfl,Recorded.two persistent f g fun _ a b =>
        .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨i,j,z,v,rfl,rfl,a,b⟩)))⟩⟩⟩
    obtain ⟨z,f⟩ := (ih _ t).output (i := 0) rfl (by decide)
    rw [tab.cons (nodeBound.trans_lt (small _ t))] at f
    exact ⟨_,allN w (O+x) z,rfl,Recorded.one persistent f fun _ v =>
      .inl ⟨0,_,_,_,n,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,O+x,i,z,rfl,rfl,v⟩)))⟩⟩⟩
  · rcases e with rfl|e
    case inr => exact .inl e
    right; right
    rcases h with ⟨x,rfl,⟨e,_⟩|⟨_,⟨y,_,g⟩|⟨hx,g⟩⟩⟩|⟨r,j,i,_,g,rfl,_,t⟩
    · exact ((by decide : (1:Nat) ≠ 3) (tagInj (tagOne.trans e))).elim
    · have m := mappedMatch tab g (nodeBound.trans_lt lt) x (O+x) (by simp) (by simp)
      exact ⟨_,varN w (O+x),rfl,Recorded.zero persistent fun _ =>
        .inl ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨_,rfl,m⟩⟩⟩⟩)⟩⟩
    · have m := mappedMatch tab g.2 (nodeBound.trans_lt lt) x (R B D x) (by simp)
        (fun _ => ⟨rfl,(remEntry w B D x).le.trans_lt bound⟩)
      exact ⟨_,varN w (R B D x),rfl,Recorded.zero persistent fun _ =>
        .inr ⟨R F G s, x,_,n,rfl,⟨hx,rfl⟩,m⟩⟩
    obtain ⟨z,f⟩ := (ih _ t).output (i := 2) tagTwo.symm le_rfl
    exact ⟨_,appN w r z,rfl,Recorded.one persistent f fun _ v =>
      .inl ⟨1,_,_,_,n,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,j,i,z,g,rfl,rfl,v⟩⟩)⟩⟩
  rcases e with rfl|e
  case inr => exact .inr (.inl e)
  right; right
  rcases h with ⟨rfl,rfl,_⟩|⟨j,i,_,a,_,m,h,rfl,rfl,_,t,l⟩
  · exact ⟨_,0,rfl,Recorded.zero persistent fun _ =>
      .inl ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩⟩
  have em : m = tag w 1 := add_right_cancel h.symm
  obtain ⟨z,f⟩ := (ih _ t).output em (by decide)
  obtain ⟨v,g⟩ := (ih _ l).output (i := 2) rfl le_rfl
  exact ⟨_,P z v,rfl,Recorded.two persistent f g fun _ b c =>
    .inl ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨j,i,z,a,v,m,h,rfl,rfl,rfl,b,c⟩⟩)⟩⟩

theorem renExists (a : FormN w L K A) (b d : N) : ∃ z, Ren w L K b d A z := by
  obtain ⟨u,v,l,e,h⟩ := a
  obtain ⟨f,g,tab⟩ := mappedExists false false (b+1) (u+1)
  have small (i) : R u v i < u+1 := RMTables.ltNext.mpr (remEntry w u v i).le
  have p := throughRecord (imagePos L K b d f g) u v (l+1) (step := by
    intro i hi ih
    refine imageStep tab (RMTables.ltNext.mpr le_rfl) (h _ hi) (small _) ?_ ?_
    · rintro _ ⟨j,_,rfl⟩
      exact small j
    rintro _ ⟨j,hj,rfl⟩
    exact ih j hj) l ((w.discrete ..).mp le_rfl)
  rw [← e] at p
  obtain ⟨z,r⟩ := p.output (i := 0) rfl (by decide)
  rw [tab.nil (RMTables.ltNext.mpr (w.nn _))] at r
  exact ⟨z,r⟩

variable (w)
def old (second : Bool) (o i : N) := if second then o+i else i
def newName (second : Bool) (o b d i : N) := if second then R b d i else o+i

/-- At cut r, precisely the slots below r have their new names. -/
def Table (second : Bool) (o b d r f g n : N) :=
  ∀ i, i < n → ∃ y, y = R f g i ∧
    ((i < r ∧ y = newName w second o b d i) ∨ (r ≤ i ∧ y = old w second o i))

variable {w} {E : Bool} {I J : World.Num w}

theorem Table.before (t : Table w E O B D I F G K) {i : N} (h : i < K) (l : i < I) :
    R F G i = newName w E O B D i := by
  obtain ⟨_,rfl,p⟩ := t i h
  exact (p.resolve_right fun g => l.not_ge g.1).2

theorem Table.after (t : Table w E O B D I F G K) {i : N} (h : i < K) (l : I ≤ i) :
    R F G i = old w E O i := by
  obtain ⟨_,rfl,p⟩ := t i h
  exact (p.resolve_left fun g => l.not_gt g.1).2

theorem tableDef {ι : Type} {Γ : Context w ι} {o b d r f g n : ι → World.Num w}
    (e : Bool) (ho : Term Γ o) (hb : Term Γ b) (hd : Term Γ d) (hr : Term Γ r)
    (hf : Term Γ f) (hg : Term Γ g) (hn : Term Γ n) :
    Def Γ (fun j => Table w e (o j) (b j) (d j) (r j) (f j) (g j) (n j)) := by
  unfold Table
  apply Def.loop hn
  apply Def.ex
  apply Def.and (Def.read hf.up.up hg.up.up Term.last.up .last)
  refine Def.or (.and (.lt Term.last.up hr.up.up) ?_) (.and (.le hr.up.up Term.last.up) ?_)
  · cases e
    · exact Def.eq .last (ho.up.up.add Term.last.up)
    exact Def.read hb.up.up hd.up.up Term.last.up .last
  cases e
  · exact Def.eq .last Term.last.up
  exact Def.eq .last (ho.up.up.add Term.last.up)

theorem tableExists (e : Bool) (o b d r n : N) : ∃ f g, Table w e o b d r f g n := by
  have pos : Unary w (fun m => ∃ f g, Table w e o b d r f g m) := by
    let env : Env w := fun i => match i with | 0 => o | 1 => b | 2 => d | _ => r
    have p (i) (hi : i < 4) := param env hi
    refine ⟨env,4,?_⟩
    apply Def.ex
    apply Def.ex
    exact tableDef e (p 0 (by decide)).up.up (p 1 (by decide)).up.up
      (p 2 (by decide)).up.up (p 3 (by decide)).up.up Term.last.up .last Term.last.up.up
  refine Positive.induction pos ⟨0,0,fun i h => ((w.nn i).not_gt h).elim⟩ ?_ n
  rintro m ⟨f,g,t⟩
  have pick : ∃ y, (m < r ∧ y = newName w e o b d m) ∨ (r ≤ m ∧ y = old w e o m) := by
    rcases lt_or_ge m r with h|h
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    exact ⟨_,.inr ⟨h,rfl⟩⟩
  obtain ⟨y,hy⟩ := pick
  obtain ⟨u,v,hp,hq⟩ := push w f g m y
  refine ⟨u,v,?_⟩
  intro i hi
  rcases RMGraphs.below w hi with l|rfl
  · rw [hp i l]
    exact t i l
  exact ⟨y,hq.symm,hy⟩

theorem changeAt {C H Z : N} (cmp : Compare w L) (val : Valid w L K J B D A)
    (hi : I < K) (t : Table w E (K+J) B D I F G K)
    (t' : Table w E (K+J) B D (I+1) C H K)
    (p : Ren w L K F G A U) (q : Ren w L K C H A Z) :
    Change w L E (K+J) I (R B D I) U Z := by
  suffices InstN w L (old w E (K+J) I) (varN w (newName w E (K+J) B D I)) U Z by
    cases E <;> exact this
  apply cmp K F G C H _ _ A U Z p q
  intro i h
  rcases lt_trichotomy i I with lt|rfl|gt
  · have h' := lt.trans_le (le_add_of_nonneg_right (w.nn 1))
    rw [t.before h lt,t'.before h h']
    refine .inr ⟨?_,rfl⟩
    cases E
    · exact (hi.trans_le ((le_add_of_nonneg_right (w.nn J)).trans
        (le_add_of_nonneg_right (w.nn i)))).ne'
    exact ((val.2 i h).trans_le ((le_add_of_nonneg_left (w.nn K)).trans
      (le_add_of_nonneg_right (w.nn I)))).ne
  · exact .inl ⟨t.after h le_rfl,t'.before h ((w.discrete ..).mp le_rfl)⟩
  rw [t.after h gt.le,t'.after h ((w.discrete ..).mpr gt)]
  refine .inr ⟨?_,rfl⟩
  cases E
  · exact gt.ne'
  exact fun eq => gt.ne' (add_left_cancel eq)


/-- The output of each prefix is a renaming of the original formula.
All three witnesses are internal numbers, even for nonstandard cuts. -/
theorem runPass (cmp : Compare w L) (val : Valid w L K J B D A)
    (t : Table w E (K+J) B D 0 F G K) (p : Ren w L K F G A U) :
    ∃ z f g, Prefix w L E (K+J) B D U K z ∧
      Table w E (K+J) B D K f g K ∧ Ren w L K f g A z := by
  let Q := fun i => K < i ∨ ∃ z f g, Prefix w L E (K+J) B D U i z ∧
    Table w E (K+J) B D i f g K ∧ Ren w L K f g A z
  have pos : Unary w Q := by
    let env : Env w := fun i => match i with
      | 0 => K | 1 => K+J | 2 => B | 3 => D | 4 => U | _ => A
    have v' (i) (hi : i < 6) := param env hi
    have k := v' 0 (by decide)
    have o := v' 1 (by decide)
    have b := v' 2 (by decide)
    have d := v' 3 (by decide)
    have u := v' 4 (by decide)
    have a := v' 5 (by decide)
    refine ⟨env,6,?_⟩
    unfold Q
    apply Def.or (Def.lt k .last)
    iterate 3 apply Def.ex
    exact Def.and (prefixDef E o.up.up.up b.up.up.up d.up.up.up u.up.up.up
      Term.last.up.up.up Term.last.up.up)
      (.and (tableDef E o.up.up.up b.up.up.up d.up.up.up Term.last.up.up.up
        Term.last.up .last k.up.up.up)
        (traceDef k.up.up.up Term.last.up .last
          (.node .zero .zero a.up.up.up Term.last.up.up .zero)))
  obtain ⟨r,s,_,z⟩ := push w 0 0 0 U
  have base : Q 0 := .inr ⟨U,F,G,⟨r,s,z.symm,z.symm,fun i hi =>
    ((w.nn i).not_gt hi).elim⟩,t,p⟩
  suffices Q K from this.resolve_left (lt_irrefl _)
  refine Positive.induction pos base ?_ K
  intro i ih
  rcases lt_or_ge i K with hi|hi
  · obtain ⟨u,f,g,l,cur,ren⟩ := ih.resolve_left hi.asymm
    obtain ⟨c,h,next⟩ := tableExists E (K+J) B D (i+1) K
    obtain ⟨v,q⟩ := renExists val.1 c h
    exact .inr ⟨v,c,h,l.extend (changeAt cmp val hi cur next ren q),next,q⟩
  exact .inl (RMTables.ltNext.mpr hi)

theorem common (cmp : Compare w L) (val : Valid w L K J B D A) :
    ∃ z, SubstN w L K J B D A z ∧ Ren w L K B D A z := by
  obtain ⟨f,g,t⟩ := tableExists false (K+J) B D 0 K
  have start : Ren w L K f g A A :=
    identityRen val.1 fun i h => t.after h (w.nn i)
  obtain ⟨u,r,s,p,m,mid⟩ := runPass cmp val t start
  have temp : Table w true (K+J) B D 0 r s K :=
    fun i hi => ⟨_,rfl,.inr ⟨w.nn i,m.before hi hi⟩⟩
  obtain ⟨z,c,e,q,n,last⟩ := runPass cmp val temp mid
  exact ⟨z,⟨u,p,q⟩,transfer last fun i hi => n.before hi hi⟩

theorem passRename_conditional :
    RMTruthRename.Expected.compareRename → Expected.passRename := by
  intro prem L
  apply prove
  intro W env
  apply (sImp ..).mpr
  intro lang
  have cmp := compareOf (L := L) prem lang
  refine discharge (Q := ∀ k l b d a, Valid W L k l b d a →
    ∃ z, SubstN W L k l b d a z ∧ Ren W L k b d a z) ?_
    (fun _ _ _ _ _ val => common cmp val)
  apply allV
  intro k
  apply allV
  intro l
  apply allV
  intro b
  apply allV
  intro d
  apply allV
  intro a
  have vk := Value.var (w := W) (r := env) (n := 0) (x := k)
  have vl := Value.var (w := W) (r := update env 0 k) (n := 1) (x := l)
  have vb := Value.var (w := W) (r := update (update env 0 k) 1 l) (n := 2) (x := b)
  have K' := (((vk.up l).up b).up d).up a
  have J' := ((vl.up b).up d).up a
  have B' := (vb.up d).up a
  apply impV (validV K' J' B' (Value.var.up a) .var)
  apply exV
  intro z
  exact andV (substV (K'.up z) (J'.up z) (B'.up z) ((Value.var.up a).up z) (Value.var.up z) .var)
    (renV (K'.up z) (B'.up z) ((Value.var.up a).up z) (Value.var.up z) .var)

end
end PC2D1.FND05.RMTruthPass

theorem _root_.«PC2D1».«FND05».«RMTruthPass».«passRename» : _root_.«PC2D1».«FND05».«RMTruthPass».«Expected».«passRename» :=
  @_root_.«PC2D1».«FND05».«RMTruthPass».«passRename_conditional» (@_root_.«PC2D1».«FND05».«RMTruthRename».«compareRename»)
