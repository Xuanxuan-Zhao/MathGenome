import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruthRename
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMTruthRename
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMSyntax
open Bridge Bridge.Positive Parsing Witness
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {w : World}
local notation "N" => World.Num w
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w
local notation "Tg" => tag w

variable (w) in
def RenameStep (L : Nat) (F : N → N → Prop) : Rule w := fun p q =>
  SyntaxN w L (fun _ => ¬ (0:N) = 0) none p q ∨
  ∃ s x y n, q = nodeN w 1 s (varN w x) (varN w y) n ∧
    F x y ∧ Recorded w (MatchStep w true x y) s

variable (w) in
def RenameN (L : Nat) (F : N → N → Prop) (a u : N) :=
  Recorded w (RenameStep w L F) (nodeN w 0 0 a u 0)

variable (w) in
def MapView (r : Env w) (n : Nat) (f : Tm → Tm → RMModelData.Pred) (F : N → N → Prop) :=
  ∀ {s m}, Extends w r n s m → ∀ {a b x y}, Value w s m a x → Value w s m b y →
    View w s m (f a b) (F x y)

variable {L : Nat} {F G : World.Num w → World.Num w → Prop} {r : Env w} {n : Nat}
  {f g : Tm → Tm → RMModelData.Pred} {a b : Tm} {A B : World.Num w}

theorem renameV (h : MapView w r n f F) (u : Value w r n a A) (v : Value w r n b B) :
    View w r n (renameP L f a b) (RenameN w L F A B) := by
  unfold renameP RenameN
  refine traceV ?_ (Value.node .zero .zero u v .zero)
  intro s m e p Q pr t x ht
  unfold RenameStep
  apply orV
  · refine syntaxV ?_ (sub := none) (σ := none) trivial e pr ht
    intro _ _ _ _ _ _
    exact negV (eqV .zero .zero)
  iterate 4 (apply exV; intro)
  rename_i stack i j k
  exact andV (eqV ((((ht.up stack).up i).up j).up k)
    (.node .one (((Value.var.up i).up j).up k) (.variableCode ((Value.var.up j).up k))
      (.variableCode (Value.var.up k)) .var))
    (andV (h ((((e.trans (.up stack)).trans (.up i)).trans (.up j)).trans (.up k))
      ((Value.var.up j).up k) (Value.var.up k))
      (matchV true (((Value.var.up i).up j).up k) ((Value.var.up j).up k) (Value.var.up k)))

/-- Compare every first-record line to every second-record line. Both sides
of the implication are tabulated on the bounded set of possible pair codes. -/
theorem sync {U V : N → Prop} {H J : Rule w}
    (u : Unary w U) (v : Unary w V) (h : Recorded w H A) (j : Recorded w J B)
    (step : ∀ p q x y, H p x → J q y →
      (∀ i, p i → ∀ k, q k → U (P i k) → V (P i k)) → U (P x y) → V (P x y)) :
    U (P A B) → V (P A B) := by
  obtain ⟨b,d,l,rfl,hb⟩ := h
  obtain ⟨c,e,m,rfl,hc⟩ := j
  obtain ⟨i,s,t,hu⟩ := finiteTable u (P b c)
  obtain ⟨k,f',g',hv⟩ := finiteTable v (P b c)
  let Q := fun x => ∀ a, a < m+1 → ∃ y, y = R c e a ∧
    ((∀ z, z < i → ∃ o, o = R s t z ∧ P x y ≠ o) ∨ Before w f' g' k (P x y))
  have pos : Unary w Q := by
    let env : Env w := fun a => match a with
      | 0 => m | 1 => c | 2 => e | 3 => i | 4 => s | 5 => t | 6 => f' | 7 => g' | _ => k
    have z (a) (ha : a < 9) := param env ha
    refine ⟨env,9,?_⟩
    unfold Q
    apply Def.loop (z 0 (by decide)).succ
    apply Def.ex
    apply Def.and (Def.read (z 1 (by decide)).up.up (z 2 (by decide)).up.up Term.last.up .last)
    apply Def.or
    · apply Def.loop (z 3 (by decide)).up.up
      apply Def.ex
      exact Def.and (.read (z 4 (by decide)).up.up.up.up (z 5 (by decide)).up.up.up.up Term.last.up .last)
        (.ne (.pair Term.last.up.up.up.up Term.last.up.up) .last)
    exact Def.before (z 6 (by decide)).up.up (z 7 (by decide)).up.up (z 8 (by decide)).up.up
      (.pair Term.last.up.up .last)
  have eqv (a) : Q (R b d a) ↔ ∀ z, z < m+1 →
      U (P (R b d a) (R c e z)) → V (P (R b d a) (R c e z)) := by
    unfold Q
    apply forall_congr'
    intro z
    have sm := pairMono (remEntry w b d a).le (remEntry w c e z).le
    rw [hu _ sm,hv _ sm]
    apply imp_congr_right
    intro _
    rw [imp_iff_not_or]
    simp [Before,ne_eq]
  have res : ∀ a, a < l+1 → Q (R b d a) := by
    apply throughRecord pos
    intro a ha ih
    apply (eqv a).mpr
    intro z hz
    refine step _ _ _ _ (hb a ha) (hc z hz) ?_
    rintro _ ⟨o,ho,rfl⟩ _ ⟨p,hp,rfl⟩
    exact (eqv o).mp (ih o ho) p (hp.trans hz)
  exact (eqv l).mp (res l ((w.discrete ..).mp le_rfl)) m ((w.discrete ..).mp le_rfl)

variable (w) in
def ZipStep : Rule w := fun p a =>
  a = P (P 0 0) 0 ∨ ∃ i j k s t z,
    a = P (P (P (P i j) s) (P (P i k) t)) (P (P j k) z) ∧ p (P (P s t) z)

def Zip (s t z : N) := Recorded w (ZipStep w) (P (P s t) z)

theorem zipPersistent : Persistent w (ZipStep w) := by
  rintro p q h a (e|⟨i,j,k,s,t,z,e,g⟩)
  · exact .inl e
  exact .inr ⟨i,j,k,s,t,z,e,h _ g⟩

theorem zipNil : Zip (w := w) 0 0 0 := Recorded.zero zipPersistent fun _ => .inl rfl

variable {s t z i j k x y u v : World.Num w}
theorem Zip.cons (h : Zip s t z) (i j k : N) :
    Zip (P (P i j) s) (P (P i k) t) (P (P j k) z) :=
  Recorded.one zipPersistent h fun _ g => .inr ⟨i,j,k,s,t,z,rfl,g⟩

theorem zipDef {ι : Type} {Γ : Context w ι} {a b c : ι → N}
    (h : Term Γ a) (g : Term Γ b) (l : Term Γ c) :
    Def Γ (fun r => Zip (a r) (b r) (c r)) := by
  unfold Zip
  apply Def.recorded ((h.pair g).pair l)
  unfold ZipStep
  apply Def.or (Def.eq .last (.pair (.pair .zero .zero) .zero))
  iterate 6 apply Def.ex
  exact Def.and (.eq Term.last.up.up.up.up.up.up
    (.pair (.pair (.pair (.pair Term.last.up.up.up.up.up Term.last.up.up.up.up) Term.last.up.up)
      (.pair (.pair Term.last.up.up.up.up.up Term.last.up.up.up) Term.last.up))
      (.pair (.pair Term.last.up.up.up.up Term.last.up.up.up) .last)))
    (.before Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up
      Term.last.up.up.up.up.up.up.up (.pair (.pair Term.last.up.up Term.last.up) .last))

theorem Zip.unique (h : Zip s t z) (g : Zip s t u) : z = u := by
  let U := fun a => ∃ b c d, a = P (P b c) (P b d)
  let V := fun a => ∃ b, a = P b b
  have hu : Unary w U := by
    refine ⟨fun _ => 0,0,?_⟩
    unfold U
    iterate 3 apply Def.ex
    exact Def.eq Term.last.up.up.up (.pair (.pair Term.last.up.up Term.last.up) (.pair Term.last.up.up .last))
  have hv : Unary w V := ⟨fun _ => 0,0,Def.ex (Def.eq Term.last.up (.pair .last .last))⟩
  suffices V (P (P (P s t) z) (P (P s t) u)) by
    obtain ⟨b,e⟩ := this
    obtain ⟨a,c⟩ := pInj w e
    exact (pInj w (a.trans c.symm)).2
  refine sync hu hv h g ?_ ⟨_,_,_,rfl⟩
  rintro p q a b ha hb ih ⟨c,d,e,eqn⟩
  obtain ⟨rfl,rfl⟩ := pInj w eqn
  rcases ha with h1|⟨i,j,k,s,t,z,h1,hp⟩ <;>
    rcases hb with h2|⟨I,J,K,S,T,Z,h2,hq⟩
  · rw [h1,h2]; exact ⟨_,rfl⟩
  · exact (nonemptyStack _ _ (pInj w ((pInj w h2).1.symm.trans (pInj w h1).1)).1).elim
  · exact (nonemptyStack _ _ (pInj w ((pInj w h1).1.symm.trans (pInj w h2).1)).1).elim
  obtain ⟨a,b⟩ := pInj w ((pInj w h1).1.symm.trans (pInj w h2).1)
  obtain ⟨aa,rfl⟩ := pInj w a
  obtain ⟨rfl,rfl⟩ := pInj w aa
  obtain ⟨bb,rfl⟩ := pInj w b
  obtain rfl := (pInj w bb).2
  obtain ⟨_,E⟩ := ih _ hp _ hq ⟨_,_,_,rfl⟩
  obtain ⟨a,b⟩ := pInj w E
  obtain rfl := (pInj w (a.trans b.symm)).2
  rw [h1,h2]
  exact ⟨_,rfl⟩

abbrev Matches (e : Bool) (x y s : N) := Recorded w (MatchStep w e x y) s

theorem matchNil {e} (h : Matches (w := w) e x y 0) : e = true := by
  rcases h.casesLast (matchPersistent _ _ _) with g|⟨i,j,u,g,_⟩
  · cases e
    · exact (g rfl).elim
    rfl
  exact (nonemptyStack _ _ g.symm).elim

theorem matchCons {e} (h : Matches e x y (P (P i j) s)) :
    (e = false ∧ x = i ∧ y = j) ∨ (x ≠ i ∧ y ≠ j ∧ Matches e x y s) := by
  rcases h.casesLast (matchPersistent _ _ _) with g|⟨a,b,c,g,f'⟩
  · cases e
    · exact (g rfl).elim
    exact (nonemptyStack _ _ g).elim
  obtain ⟨E,rfl⟩ := pInj w g
  obtain ⟨rfl,rfl⟩ := pInj w E
  rcases f' with l|l
  · cases e
    · exact .inl ⟨rfl,l⟩
    exact (l rfl).elim
  exact .inr l

theorem Zip.matches {e d : Bool} (h : Zip s t z) (a : Matches e x y s) (b : Matches d x i t) :
    e = d ∧ Matches e y i z := by
  let U := fun q => ∃ s t z, q = P (P s t) z ∧ Matches e x y s ∧ Matches d x i t
  let V := fun q => ∃ r z, q = P r z ∧ e = d ∧ Matches e y i z
  let env : Env w := fun j => match j with | 0 => x | 1 => y | _ => i
  have l (j) (hj : j < 3) := param env hj
  have hu : Unary w U := by
    refine ⟨env,3,?_⟩
    unfold U
    iterate 3 apply Def.ex
    exact Def.and (.eq Term.last.up.up.up (.pair (.pair Term.last.up.up Term.last.up) .last))
      (.and (.matchStack (l 0 (by decide)).up.up.up (l 1 (by decide)).up.up.up Term.last.up.up)
        (.matchStack (l 0 (by decide)).up.up.up (l 2 (by decide)).up.up.up Term.last.up))
  have hv : Unary w V := by
    refine ⟨env,3,?_⟩
    unfold V
    iterate 2 apply Def.ex
    apply Def.and (.eq Term.last.up.up (.pair Term.last.up .last))
    refine Def.and ?_ (.matchStack (l 1 (by decide)).up.up (l 2 (by decide)).up.up .last)
    by_cases he : e = d
    · exact (Def.eq Term.zero Term.zero).congr (by simp [he])
    exact (Def.ne Term.zero Term.zero).congr (by simp [he])
  have get {r z} (g : V (P r z)) : e = d ∧ Matches e y i z := by
    obtain ⟨_,_,E,g⟩ := g
    obtain ⟨rfl,rfl⟩ := pInj w E
    exact g
  apply get (r := P s t)
  refine transfer hu hv h ?_ ⟨_,_,_,rfl,a,b⟩
  rintro p q rule ih ⟨s,t,z,rfl,ma,mb⟩
  refine ⟨_,_,rfl,?_⟩
  rcases rule with g|⟨I,J,K,S,T,Z,g,f'⟩
  · obtain ⟨E,rfl⟩ := pInj w g
    obtain ⟨rfl,rfl⟩ := pInj w E
    obtain rfl := matchNil ma
    obtain rfl := matchNil mb
    exact ⟨rfl,Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl⟩
  obtain ⟨E,rfl⟩ := pInj w g
  obtain ⟨rfl,rfl⟩ := pInj w E
  rcases matchCons ma with ⟨rfl,rfl,rfl⟩|⟨ne,ny,la⟩
  · rcases matchCons mb with ⟨rfl,_,rfl⟩|⟨ne,_⟩
    · exact ⟨rfl,Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩⟩
    exact (ne rfl).elim
  rcases matchCons mb with ⟨_,eqn,_⟩|⟨_,ni,lb⟩
  · exact (ne eqn).elim
  obtain ⟨ed,rec'⟩ := get (ih _ f' ⟨_,_,_,rfl,la,lb⟩)
  exact ⟨ed,Recorded.one (matchPersistent _ _ _) rec' fun _ r =>
    .inr ⟨_,_,_,rfl,.inr ⟨ny,ni,r⟩⟩⟩

variable {X Y m a' b' c' : World.Num w} {p q : World.Num w → Prop}

def Agreement (F G : N → N → Prop) (X Y : N) :=
  ∀ x y i, F x y ∧ G x i → (y = X ∧ i = Y) ∨ (y ≠ X ∧ i = y)

def Output (L : Nat) (X Y m z a b n : N) :=
  Recorded w (SubRule w L X Y) (nodeN w m z a b n)

def Paired (L : Nat) (X Y : N) (out : Bool) (l : N) :=
  ∃ m s t a b c n z, l = P (nodeN w m s a b n) (nodeN w m t a c n) ∧
    (m = 0 ∨ m = 1 ∨ m = Tg 2) ∧ Zip s t z ∧
    (if out then Output L X Y m z b c n else (0:N) = 0)

theorem pairedPos (L : Nat) (X Y : N) (out : Bool) : Unary w (Paired L X Y out) := by
  let env : Env w := fun j => if j = 0 then X else Y
  have h := param env (by decide : 0 < 2)
  have g := param env (by decide : 1 < 2)
  refine ⟨env,2,?_⟩
  unfold Paired
  iterate 8 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up.up.up.up
    (.pair (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up
      Term.last.up.up.up.up Term.last.up.up.up Term.last.up)
      (.node Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up
      Term.last.up.up.up.up Term.last.up.up Term.last.up)))
  apply Def.and (Def.or (.eq Term.last.up.up.up.up.up.up.up .zero)
    (.or (.eq Term.last.up.up.up.up.up.up.up .one) (.eq Term.last.up.up.up.up.up.up.up (.tag 2))))
  apply Def.and (zipDef Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up .last)
  cases out
  · exact Def.eq .zero .zero
  exact Def.syntaxTrace (L := L) true true .zero h.up.up.up.up.up.up.up.up
    (.pair .zero g.up.up.up.up.up.up.up.up)
    (.node Term.last.up.up.up.up.up.up.up .last Term.last.up.up.up Term.last.up.up Term.last.up)

def Children (L : Nat) (X Y : N) (p q : N → Prop) :=
  ∀ {m s t a b c n z}, p (nodeN w m s a b n) → q (nodeN w m t a c n) →
    (m = 0 ∨ m = 1 ∨ m = Tg 2) → Zip s t z → Output L X Y m z b c n

theorem childrenOf (ih : ∀ i, p i → ∀ j, q j → Paired L X Y false (P i j) →
    Paired L X Y true (P i j)) : Children L X Y p q := by
  intro m s t a b c n z hp hq mode zip
  obtain ⟨_,_,_,_,_,_,_,_,eqn,_,zip',out⟩ :=
    ih _ hp _ hq ⟨_,_,_,_,_,_,_,_,rfl,mode,zip,rfl⟩
  obtain ⟨l,r⟩ := pInj w eqn
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj l
  obtain ⟨_,rfl,_,rfl,_⟩ := nodeInj r
  obtain rfl := zip.unique zip'
  exact out

theorem variableOutput (agr : Agreement F G X Y) (zip : Zip s t z)
    (left : Matches false x y s ∨ (F x y ∧ Matches true x y s))
    (right : Matches false x i t ∨ (G x i ∧ Matches true x i t)) (n : N) :
    Output L X Y 1 z (varN w y) (varN w i) n := by
  rcases left with l|⟨f',l⟩ <;> rcases right with r|⟨g',r⟩
  · exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨y,rfl,.inr
        ⟨rfl,.inl ⟨i,rfl,(zip.matches l r).2⟩⟩⟩⟩)⟩
  · exact Bool.false_ne_true (zip.matches l r).1 |>.elim
  · exact Bool.false_ne_true (zip.matches l r).1.symm |>.elim
  have free := (zip.matches l r).2
  rcases agr x y i ⟨f',g'⟩ with ⟨rfl,rfl⟩|⟨ne,rfl⟩
  · obtain ⟨a,b⟩ := Subst.absentPair free
    have cap : Output L y i (Tg 3) z (varN w i) (varN w i) 0 :=
      Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨i,rfl,.inl ⟨rfl,rfl,b⟩⟩⟩)⟩
    exact Recorded.one syntaxPersistent cap fun _ h =>
      ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨y,rfl,.inr
        ⟨rfl,.inr ⟨rfl,.inl ⟨rfl,a,rfl,h⟩⟩⟩⟩⟩)⟩
  exact Recorded.zero syntaxPersistent fun _ =>
    ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr
      ⟨rfl,.inr ⟨rfl,.inr ⟨ne,rfl,free⟩⟩⟩⟩⟩)⟩

theorem formLine (h : RenameStep w L F p (nodeN w 0 s a' b' k)) :
    (∃ i n u v, letterN w L 1 i n ∧ a' = atomN w i u ∧ b' = atomN w i v ∧
      p (nodeN w (Tg 2) s u v n)) ∨
    (∃ u v c d, a' = equalN w u v ∧ b' = equalN w c d ∧
      p (nodeN w 1 s u c 0) ∧ p (nodeN w 1 s v d 0)) ∨
    (∃ u v, a' = negN w u ∧ b' = negN w v ∧ p (nodeN w 0 s u v 0)) ∨
    (∃ u v c d, a' = impN w u v ∧ b' = impN w c d ∧
      p (nodeN w 0 s u c 0) ∧ p (nodeN w 0 s v d 0)) ∨
    (∃ i j u v, a' = allN w i u ∧ b' = allN w j v ∧
      p (nodeN w 0 (P (P i j) s) u v 0)) := by
  rcases h with ⟨_,_,_,_,_,e,g⟩|⟨_,_,_,_,e,_⟩
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
    rcases g with ⟨_,a⟩|⟨a|a,_⟩|⟨a|a,_⟩
    · exact a
    · exact (zero_ne_one a).elim
    · exact (tag_ne 2 a.symm).elim
    · exact (tag_ne 1 a.symm).elim
    exact (tag_ne 3 a.symm).elim
  exact (zero_ne_one (nodeInj e).1).elim

theorem termLine (h : RenameStep w L F p (nodeN w 1 s a' b' k)) :
    (∃ x y, a' = varN w x ∧ b' = varN w y ∧
      (Matches false x y s ∨ (F x y ∧ Matches true x y s))) ∨
    (∃ i n u v, letterN w L 0 i n ∧ a' = appN w i u ∧ b' = appN w i v ∧
      p (nodeN w (Tg 2) s u v n)) := by
  rcases h with ⟨_,_,_,_,_,e,g⟩|⟨_,x,y,_,e,f',ma⟩
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
    rcases g with ⟨a,_⟩|⟨_,a⟩|⟨a|a,_⟩
    · exact (one_ne_zero a).elim
    · rcases a with ⟨x,rfl,⟨e,_⟩|⟨_,⟨y,rfl,h⟩|⟨e,_⟩⟩⟩|a
      · exact absurd (tagInj (tagOne.trans e)) (by decide)
      · exact .inl ⟨x,y,rfl,rfl,.inl h⟩
      · exact (e rfl).elim
      rw [tagTwo]
      exact .inr a
    · exact absurd (tagInj (tagOne.trans a)) (by decide)
    exact absurd (tagInj (tagOne.trans a)) (by decide)
  obtain ⟨_,rfl,rfl,rfl,rfl⟩ := nodeInj e
  exact .inl ⟨x,y,rfl,rfl,.inr ⟨f',ma⟩⟩

theorem listLine (h : RenameStep w L F p (nodeN w (Tg 2) s a' b' k)) :
    (k = 0 ∧ a' = 0 ∧ b' = 0) ∨
    ∃ n i j u v, k = n+1 ∧ a' = P i u ∧ b' = P j v ∧
      p (nodeN w 1 s i j 0) ∧ p (nodeN w (Tg 2) s u v n) := by
  rcases h with ⟨_,_,_,_,_,e,g⟩|⟨_,_,_,_,e,_⟩
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj e
    rcases g with ⟨a,_⟩|⟨a|a,_⟩|⟨_,a⟩
    · exact (tag_ne 1 a).elim
    · exact absurd (tagInj (a.trans tagOne.symm)) (by decide)
    · exact absurd (tagInj a) (by decide)
    rcases a with a|⟨n,i,j,u,v,m,e,h⟩
    · exact .inl a
    have hm : m = 1 := add_right_cancel (e.symm.trans tagTwo)
    subst m
    exact .inr ⟨n,i,j,u,v,h⟩
  exact absurd (tagInj ((nodeInj e).1.trans tagOne.symm)) (by decide)

theorem formOutput (un : UniqueArity w L) (zip : Zip s t z) (ih : Children L X Y p q)
    (h : RenameStep w L F p (nodeN w 0 s a' b' k))
    (g : RenameStep w L G q (nodeN w 0 t a' c' k)) : Output L X Y 0 z b' c' k := by
  rcases formLine h with ⟨i,n,u,v,le,rfl,rfl,l⟩|⟨u,v,c,d,rfl,rfl,l,r⟩|
    ⟨u,v,rfl,rfl,l⟩|⟨u,v,c,d,rfl,rfl,l,r⟩|⟨i,j,u,v,rfl,rfl,l⟩
  · rcases formLine g with ⟨I,M,U,V,lt,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|
      ⟨U,V,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|⟨I,J,U,V,E,rfl,Lt⟩
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w E).2
      obtain rfl := un _ _ _ _ le lt
      exact Recorded.one syntaxPersistent (ih l Lt (.inr (.inr rfl)) zip) fun _ o =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inl ⟨i,n,v,V,le,rfl,rfl,o⟩⟩⟩
    · exact (diffTag (i := 2) (j := 3) (by decide) E).elim
    · exact (diffTag (i := 2) (j := 4) (by decide) E).elim
    · rw [impPair] at E
      exact (diffTag (i := 2) (j := 5) (by decide) E).elim
    · exact (diffTag (i := 2) (j := 6) (by decide) E).elim
  · rcases formLine g with ⟨I,M,U,V,lt,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|
      ⟨U,V,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|⟨I,J,U,V,E,rfl,Lt⟩
    · exact (diffTag (i := 3) (j := 2) (by decide) E).elim
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w E).2
      exact Recorded.two syntaxPersistent (ih l Lt (.inr (.inl rfl)) zip) (ih r Rt (.inr (.inl rfl)) zip) fun _ o b =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inl ⟨c,d,C,D,rfl,rfl,o,b⟩)⟩⟩
    · exact (diffTag (i := 3) (j := 4) (by decide) E).elim
    · rw [impPair] at E
      exact (diffTag (i := 3) (j := 5) (by decide) E).elim
    · exact (diffTag (i := 3) (j := 6) (by decide) E).elim
  · rcases formLine g with ⟨I,M,U,V,lt,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|
      ⟨U,V,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|⟨I,J,U,V,E,rfl,Lt⟩
    · exact (diffTag (i := 4) (j := 2) (by decide) E).elim
    · exact (diffTag (i := 4) (j := 3) (by decide) E).elim
    · obtain rfl := (pInj w E).2
      exact Recorded.one syntaxPersistent (ih l Lt (.inl rfl) zip) fun _ o =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨v,V,rfl,rfl,o⟩))⟩⟩
    · rw [impPair] at E
      exact (diffTag (i := 4) (j := 5) (by decide) E).elim
    · exact (diffTag (i := 4) (j := 6) (by decide) E).elim
  · rcases formLine g with ⟨I,M,U,V,lt,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|
      ⟨U,V,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|⟨I,J,U,V,E,rfl,Lt⟩
    · rw [impPair] at E
      exact (diffTag (i := 5) (j := 2) (by decide) E).elim
    · rw [impPair] at E
      exact (diffTag (i := 5) (j := 3) (by decide) E).elim
    · rw [impPair] at E
      exact (diffTag (i := 5) (j := 4) (by decide) E).elim
    · rw [impPair,impPair] at E
      obtain ⟨rfl,rfl⟩ := pInj w (pInj w E).2
      exact Recorded.two syntaxPersistent (ih l Lt (.inl rfl) zip) (ih r Rt (.inl rfl) zip) fun _ o b =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨c,d,C,D,rfl,rfl,o,b⟩)))⟩⟩
    · rw [impPair] at E
      exact (diffTag (i := 5) (j := 6) (by decide) E).elim
  · rcases formLine g with ⟨I,M,U,V,lt,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|
      ⟨U,V,E,rfl,Lt⟩|⟨U,V,C,D,E,rfl,Lt,Rt⟩|⟨I,J,U,V,E,rfl,Lt⟩
    · exact (diffTag (i := 6) (j := 2) (by decide) E).elim
    · exact (diffTag (i := 6) (j := 3) (by decide) E).elim
    · exact (diffTag (i := 6) (j := 4) (by decide) E).elim
    · rw [impPair] at E
      exact (diffTag (i := 6) (j := 5) (by decide) E).elim
    · obtain ⟨rfl,rfl⟩ := pInj w (pInj w E).2
      exact Recorded.one syntaxPersistent (ih l Lt (.inl rfl) (zip.cons i j J)) fun _ o =>
        ⟨_,_,_,_,_,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr (⟨j,J,v,V,rfl,rfl,o⟩))))⟩⟩

theorem termOutput (un : UniqueArity w L) (agr : Agreement F G X Y)
    (zip : Zip s t z) (ih : Children L X Y p q)
    (h : RenameStep w L F p (nodeN w 1 s a' b' k))
    (g : RenameStep w L G q (nodeN w 1 t a' c' k)) : Output L X Y 1 z b' c' k := by
  rcases termLine h with ⟨x,y,rfl,rfl,l⟩|⟨i,n,u,v,le,rfl,rfl,l⟩ <;>
    rcases termLine g with ⟨a,b,E,rfl,r⟩|⟨I,M,U,V,lt,E,rfl,r⟩
  · obtain rfl := (pInj w E).2
    exact variableOutput agr zip l r k
  · exact (zero_ne_one (pInj w E).1).elim
  · exact (one_ne_zero (pInj w E).1).elim
  obtain ⟨rfl,rfl⟩ := pInj w (pInj w E).2
  obtain rfl := un _ _ _ _ le lt
  have out := ih l r (.inr (.inr rfl)) zip
  rw [tagTwo] at out
  exact Recorded.one syntaxPersistent out fun _ o =>
    ⟨_,_,_,_,_,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨i,n,v,V,le,rfl,rfl,o⟩⟩)⟩

theorem listOutput (zip : Zip s t z) (ih : Children L X Y p q)
    (h : RenameStep w L F p (nodeN w (Tg 2) s a' b' k))
    (g : RenameStep w L G q (nodeN w (Tg 2) t a' c' k)) : Output L X Y (Tg 2) z b' c' k := by
  rcases listLine h with ⟨rfl,rfl,rfl⟩|⟨n,i,j,u,v,rfl,rfl,rfl,l,r⟩ <;>
    rcases listLine g with ⟨_,E,rfl⟩|⟨M,I,J,U,V,H,E,rfl,Lt,Rt⟩
  · exact Recorded.zero syntaxPersistent fun _ =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
  · exact (nonemptyStack _ _ E.symm).elim
  · exact (nonemptyStack _ _ E).elim
  obtain ⟨rfl,rfl⟩ := pInj w E
  obtain rfl := add_right_cancel H
  exact Recorded.two syntaxPersistent (ih l Lt (.inr (.inl rfl)) zip)
    (ih r Rt (.inr (.inr rfl)) zip) fun _ a b =>
      ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨n,j,J,v,V,1,tagTwo,rfl,rfl,rfl,a,b⟩⟩)⟩

theorem compareN (un : UniqueArity w L) (a : RenameN w L F A B)
    (b : RenameN w L G A z) (agr : Agreement F G X Y) :
    InstN w L X (varN w Y) B z := by
  have step : ∀ p q x y, RenameStep w L F p x → RenameStep w L G q y →
      (∀ i, p i → ∀ j, q j → Paired L X Y false (P i j) → Paired L X Y true (P i j)) →
      Paired L X Y false (P x y) → Paired L X Y true (P x y) := by
    rintro p q x y h g ih ⟨m,s,t,a,b,c,n,u,e,mode,zip,_⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    refine ⟨_,_,_,_,_,_,_,_,rfl,mode,zip,?_⟩
    rcases mode with rfl|rfl|rfl
    · exact formOutput un zip (childrenOf ih) h g
    · exact termOutput un agr zip (childrenOf ih) h g
    exact listOutput zip (childrenOf ih) h g
  obtain ⟨_,_,_,_,_,_,_,_,e,_,zip,out⟩ :=
    sync (pairedPos L X Y false) (pairedPos L X Y true) a b step
      ⟨_,_,_,_,_,_,_,_,rfl,.inl rfl,zipNil,rfl⟩
  obtain ⟨l,r⟩ := pInj w e
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := nodeInj l
  obtain ⟨_,rfl,_,rfl,_⟩ := nodeInj r
  obtain rfl := zip.unique zipNil
  exact out

def SlotsN (k b d x y : N) := x < k ∧ y = R b d x
def OpenedN (k i b d s x y : N) :=
  (x = i ∧ y = s) ∨ (x ≠ i ∧ SlotsN k b d x y)

theorem slotsV {c : Tm} (h : Value w r n a A) (l : Value w r n b B) (d : Value w r n c z) :
    MapView w r n (slots a b c) (SlotsN A B z) := by
  intro _ _ e _ _ _ _ hx hy
  exact andV (ltV hx (h.lift e)) (readV (l.lift e) (d.lift e) hx hy)

theorem openedV {c d e : Tm} (h : Value w r n a A) (l : Value w r n b B)
    (u : Value w r n c x) (v : Value w r n d y) (g : Value w r n e z) :
    MapView w r n (opened a b c d e) (OpenedN A B x y z) := by
  intro _ _ ext _ _ _ _ hx hy
  exact orV (andV (eqV hx (l.lift ext)) (eqV hy (g.lift ext)))
    (andV (negV (eqV hx (l.lift ext))) (slotsV h u v ext hx hy))

theorem compatibleV {c d : Tm} (h : MapView w r n f F) (j : MapView w r n g G)
    (l : Value w r n c X) (o : Value w r n d Y) :
    View w r n (compatible f g c d) (Agreement F G X Y) := by
  unfold Agreement compatible
  iterate 3 (apply allV; intro)
  rename_i x p q
  have ext : Extends w r n _ _ := ((Extends.up x).trans (.up p)).trans (.up q)
  exact impV (andV (h ext ((Value.var.up p).up q) (Value.var.up q))
    (j ext ((Value.var.up p).up q) .var))
    (orV (andV (eqV (Value.var.up q) (l.lift ext)) (eqV .var (o.lift ext)))
      (andV (negV (eqV (Value.var.up q) (l.lift ext))) (eqV .var (Value.var.up q))))

theorem comparisonS {c d e : Tm} (un : UniqueArity w L)
    (h : MapView w r n f F) (j : MapView w r n g G)
    (l : Value w r n c X) (o : Value w r n d Y)
    (ha : Value w r n a A) (hb : Value w r n b B) (he : Value w r n e z) :
    S w r (comparison L f g c d a b e n) := by
  unfold comparison
  refine discharge (impV (andV (renameV h ha hb) (andV (renameV j ha he)
    (compatibleV h j l o))) (instV l o.variableCode hb he)) ?_
  exact fun h => compareN un h.1 h.2.1 h.2.2

theorem everyS {p : Tm → RMModelData.Pred}
    (h : ∀ x, S w (Function.update r n x) (p (.var n) (n+1))) :
    S w r (RMModelData.every p n) := (sAll ..).mpr h

theorem compareRename : Expected.compareRename := by
  intro L
  apply prove
  intro W env
  apply (sImp ..).mpr
  intro lang
  have un := Witness.arity (L := L) lang
  apply everyS
  intro k
  apply everyS
  intro b
  apply everyS
  intro d
  apply everyS
  intro m
  apply everyS
  intro c
  apply everyS
  intro e
  apply everyS
  intro X
  apply everyS
  intro Y
  apply everyS
  intro a
  apply everyS
  intro u
  apply everyS
  intro z
  apply (sAnd ..).mpr
  constructor
  · exact comparisonS un (slotsV ((((((((((Value.var.up b).up d).up m).up c).up e).up X).up Y).up a).up u).up z)
      (((((((((Value.var.up d).up m).up c).up e).up X).up Y).up a).up u).up z)
      ((((((((Value.var.up m).up c).up e).up X).up Y).up a).up u).up z))
      (slotsV (((((((Value.var.up c).up e).up X).up Y).up a).up u).up z)
      ((((((Value.var.up e).up X).up Y).up a).up u).up z)
      (((((Value.var.up X).up Y).up a).up u).up z))
      ((((Value.var.up Y).up a).up u).up z)
      (((Value.var.up a).up u).up z)
      ((Value.var.up u).up z)
      (Value.var.up z)
      Value.var
  apply everyS
  intro i
  apply everyS
  intro s
  exact comparisonS un (openedV ((((((((((((Value.var.up b).up d).up m).up c).up e).up X).up Y).up a).up u).up z).up i).up s)
      (Value.var.up s)
      (((((((((((Value.var.up d).up m).up c).up e).up X).up Y).up a).up u).up z).up i).up s)
      ((((((((((Value.var.up m).up c).up e).up X).up Y).up a).up u).up z).up i).up s)
      Value.var)
      (slotsV (((((((((Value.var.up c).up e).up X).up Y).up a).up u).up z).up i).up s)
      ((((((((Value.var.up e).up X).up Y).up a).up u).up z).up i).up s)
      (((((((Value.var.up X).up Y).up a).up u).up z).up i).up s))
      ((((((Value.var.up Y).up a).up u).up z).up i).up s)
      (((((Value.var.up a).up u).up z).up i).up s)
      ((((Value.var.up u).up z).up i).up s)
      (((Value.var.up z).up i).up s)
      ((Value.var.up i).up s)

end
end PC2D1.FND05.RMTruthRename
