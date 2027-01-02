import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
import Mathlib.Logic.Equiv.List

namespace PC2D1.FND06.C06_01
open GameRules
open PC2D1.FND05.SequenceTrees (Word Baire body initial length_initial cylinder_initial cylinder)
open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree, Stream → Run
open scoped List
universe u
variable {M : Type u}

@[simp] theorem ini_zero (x : Run M) : initial x 0 = [] := by simp [initial]
theorem snoc (x : Run M) (n : ℕ) : initial x (n+1) = initial x n ++ [x n] := by
  unfold initial
  rw [List.ofFn_succ_last]
  rfl

theorem extend {T : PlayTree M} (h : Pruned T) {s : Word M} (hs : s ∈ T.val) :
    ∃ x ∈ body T, initial x s.length = s := by
  classical
  let next (t : T.val) := (h t.val t.property).choose
  let step (t : T.val) : T.val := ⟨t.val ++ [next t], (h t.val t.property).choose_spec⟩
  let path (n : ℕ) : T.val := Nat.rec ⟨s,hs⟩ (fun _ t => step t) n
  let x : Run M := fun i => if hi : i < s.length then s[i] else next (path (i-s.length))
  have base : initial x s.length = s := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [initial,x]
  have he (n : ℕ) : initial x (s.length+n) = (path n).val := by
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [← Nat.add_assoc, snoc, ih]
      change _ = (path n).val ++ [next (path n)]
      simp [x]
  refine ⟨x, ?_, base⟩
  intro n
  rcases le_total s.length n with hn | hn
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [he]
    exact (path k).property
  · apply T.property _ hs
    rw [← base]
    apply List.prefix_iff_getElem.mpr
    exact ⟨by simpa using hn, by intros; simp [initial]⟩

theorem interaction (G : Game M) (S T : PlayTree M)
    (hS : Strategy G .I S) (hT : Strategy G .II T) :
    ∃! x, x ∈ body S ∩ body T := by
  obtain ⟨r,l,h,o,u⟩ := (strategy_iff ..).mp hS
  obtain ⟨r',l',h',o',u'⟩ := (strategy_iff ..).mp hT
  let U : PlayTree M := ⟨S.val ∩ T.val, fun _ _ a b =>
    ⟨S.property a b.1,T.property a b.2⟩⟩
  have hp : Pruned U := by
    rintro s ⟨a,b⟩
    by_cases e : turn s = .I
    · obtain ⟨m,hm⟩ := h s a
      exact ⟨m,hm,o' s b (by simp [e]) m (l hm)⟩
    · obtain ⟨m,hm⟩ := h' s b
      exact ⟨m,o s a e m (l' hm),hm⟩
  obtain ⟨x,hx,_⟩ := extend hp (s := []) ⟨r,r'⟩
  refine ⟨x, ⟨fun n => (hx n).1,fun n => (hx n).2⟩, ?_⟩
  rintro y ⟨hy,hy'⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq : initial y n = initial x n := by
      unfold initial
      exact congrArg List.ofFn (funext fun i => ih i.val i.isLt)
    have a := hx (n+1)
    have b := hy (n+1)
    have c := hy' (n+1)
    rw [snoc] at a
    rw [snoc,eq] at b c
    cases e : turn (initial x n) with
    | I => exact (u _ (hx n).1 e).unique b a.1
    | II => exact (u' _ (hx n).2 e).unique c a.2

theorem exclusive (G : Game M) : ¬ (HasWin G .I ∧ HasWin G .II) := by
  rintro ⟨⟨S,h,w⟩,T,k,v⟩
  obtain ⟨x,⟨a,b⟩,_⟩ := interaction G S T h k
  exact v x b (w x a)

theorem restriction (G : Game M) (p : Player) (S : PlayTree M) (h : Strategy G p S)
    (m : ℕ) (s : Word M) : (s ∈ (through S m).val ↔
      s.length ≤ m ∧ ∃ x ∈ body S, initial x s.length = s) ∧
      (s.length < m → ∀ a, s ++ [a] ∈ (through S m).val ↔ s ++ [a] ∈ S.val) := by
  refine ⟨⟨fun a => ⟨a.2,extend h.1.2.2.1 a.1⟩,?_⟩,?_⟩
  · rintro ⟨l,x,hx,e⟩
    exact ⟨e ▸ hx s.length,l⟩
  · intro l a
    exact ⟨fun b => b.1,fun b => ⟨b,by simpa using l⟩⟩

theorem realCodes {M : Type u} [Countable M] : Nonempty (Run M ↪ Baire) ∧
    Nonempty ((Player × PlayTree M) ↪ Baire) := by
  classical
  obtain ⟨e,h⟩ := Countable.exists_injective_nat M
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat (List M)
  let f (a : Player × PlayTree M) : Baire
    | 0 => if a.1 = .I then 0 else 1
    | n+1 => if n ∈ i '' a.2.val then 1 else 0
  refine ⟨⟨⟨fun x => e ∘ x,fun _ _ eq => funext fun n => h (congrFun eq n)⟩⟩,⟨⟨f,?_⟩⟩⟩
  rintro ⟨p,S⟩ ⟨q,T⟩ eq
  have a := congrFun eq 0
  have b : p = q := by cases p <;> cases q <;> simp_all [f]
  refine Prod.ext b (Subtype.ext ?_)
  change S.val = T.val
  ext s
  have c := congrFun eq (i s + 1)
  simp [f,Set.mem_image,hi.eq_iff] at c
  split at c <;> split at c <;> simp_all

variable (G : Game M) (e : M ↪ ℕ)

theorem legal_tree : FND05.SequenceTrees.IsTree (legalWords G e) := by
  rintro s _ h ⟨t,ht,rfl⟩
  exact ⟨_,G.tree.property (List.take_prefix s.length t) ht,
    List.map_take.trans (List.prefix_iff_eq_take.mp h).symm⟩

theorem ini_map {N : Type*} (f : M → N) (x : Run M) (n : ℕ) :
    initial (f ∘ x) n = (initial x n).map f := by
  unfold initial
  rw [List.map_ofFn]
  rfl

theorem legal_image : legalRuns G e = (fun x => e ∘ x) '' body G.tree := by
  obtain ⟨a,_⟩ := G.pruned [] G.root
  let : Nonempty M := ⟨a⟩
  let f := Function.invFun e
  have hf : f ∘ e = id := Function.invFun_comp e.injective
  ext y
  constructor
  · intro h
    have he (n : ℕ) : initial (f ∘ y) n ∈ G.tree.val ∧
        initial (e ∘ (f ∘ y)) n = initial y n := by
      obtain ⟨s,hs,eq⟩ := h n
      rw [ini_map e,ini_map f,← eq,List.map_map,hf,List.map_id]
      exact ⟨hs,rfl⟩
    refine ⟨f ∘ y,fun n => (he n).1,funext fun n => ?_⟩
    have a' := (he (n+1)).2
    rw [snoc,snoc,(he n).2] at a'
    simpa using a'
  · rintro ⟨x,hx,rfl⟩ n
    exact ⟨_,hx n,(ini_map e x n).symm⟩

private theorem open_by_initial (A : Set Baire)
    (h : ∀ x ∈ A, ∃ n, ∀ y, initial y n = initial x n → y ∈ A) : IsOpen A := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  refine ⟨cylinder (initial x n),?_,?_,?_⟩
  · intro y hy
    exact hn y (by simpa [cylinder] using hy)
  · rw [cylinder_initial]
    exact PiNat.isOpen_cylinder _ _ _
  · simp [cylinder]

theorem codingTopology : legalRuns G e = (fun x => e ∘ x) '' body G.tree ∧
    IsClosed (legalRuns G e) ∧ IsOpen (errorsII G e) := by
  refine ⟨legal_image G e,isOpen_compl_iff.mp (open_by_initial _ ?_),open_by_initial _ ?_⟩
  · intro x hx
    change ¬ ∀ n, initial x n ∈ legalWords G e at hx
    obtain ⟨n,hn⟩ := not_forall.mp hx
    exact ⟨n,fun y eq hy => hn (eq ▸ hy n)⟩
  · rintro x ⟨n,⟨h,k⟩,p⟩
    refine ⟨n+1,fun y eq => ⟨n,⟨?_,eq.symm ▸ k⟩,p⟩⟩
    rw [snoc,snoc] at eq
    rwa [(List.append_inj eq (by simp)).1]

theorem error_loss {y : Baire} {n : ℕ} (h : firstError G e y n) :
    ¬ Wins (full (coded G e)) (turn (initial y n)) y := by
  have hn : y ∉ (fun x => e ∘ x) '' G.payoff := by
    rintro ⟨x,hx,rfl⟩
    exact h.2 ⟨_,G.legal hx _,(ini_map e x _).symm⟩
  have lt {i j : ℕ} (a : firstError G e y i) (b : firstError G e y j) : j ≤ i := by
    by_contra! l
    apply a.2
    apply legal_tree G e _ b.1
    exact List.prefix_iff_getElem.mpr ⟨by simp; omega,by intros; simp only [initial,List.getElem_ofFn]⟩
  simp only [turn,length_initial]
  split
  · rintro (a | ⟨j,b,c⟩)
    · exact hn a
    · have := lt h b
      have := lt b h
      omega
  · exact fun a => a (Or.inr ⟨n,h,by omega⟩)

theorem reachable (p : Player) (S : PlayTree ℕ)
    (w : Winning (full (coded G e)) p S)
    (s : Word ℕ) (_hs : s ∈ S.val) (hl : s ∈ legalWords G e) (hp : turn s = p)
    (a : ℕ) (ha : s ++ [a] ∈ S.val) : s ++ [a] ∈ legalWords G e := by
  obtain ⟨x,hx,eq⟩ := extend w.1.1.2.2.1 ha
  simp only [List.length_append,List.length_singleton] at eq
  have eq' := eq
  rw [snoc] at eq'
  have b := (List.append_inj eq' (by simp)).1
  by_contra bad
  have loss := error_loss G e (y := x) (n := s.length) ⟨b.symm ▸ hl,by rwa [eq]⟩
  rw [b,hp] at loss
  exact loss (w.2 x hx)

theorem legal_child {s : Word M} {a : ℕ} (h : s.map e ++ [a] ∈ legalWords G e) :
    ∃ b, s ++ [b] ∈ G.tree.val ∧ e b = a := by
  obtain ⟨t,ht,eq⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp at eq
  | append_singleton t b _ =>
    simp only [List.map_append,List.map_singleton] at eq
    have l := congrArg List.length eq
    simp at l
    obtain ⟨h₁,h₂⟩ := List.append_inj eq (by simpa using l)
    have : t = s := (List.map_inj_right (f := ⇑e) (fun _ _ hEq => e.injective hEq)).mp h₁
    exact ⟨b,this ▸ ht,by simpa using h₂⟩

theorem wins_map (p : Player) (x : Run M) (hx : x ∈ body G.tree) :
    Wins (full (coded G e)) p (e ∘ x) ↔ Wins G p x := by
  have a : e ∘ x ∈ coded G e ↔ x ∈ G.payoff := by
    constructor
    · rintro (⟨y,hy,eq⟩ | ⟨n,h,_⟩)
      · have : y = x := funext fun i => e.injective (congrFun eq i)
        exact this ▸ hy
      · exact (h.2 ⟨_,hx _,(ini_map e x _).symm⟩).elim
    · exact fun h => Or.inl ⟨x,h,rfl⟩
  cases p
  · exact a
  · exact not_congr a

theorem pull_win (p : Player) (w : HasWin (full (coded G e)) p) : HasWin G p := by
  obtain ⟨S,h,w⟩ := w
  obtain ⟨r,_,pr,o,u⟩ := (strategy_iff ..).mp h
  let T : PlayTree M := ⟨{s | s ∈ G.tree.val ∧ s.map e ∈ S.val},
    fun _ _ k a => ⟨G.tree.property k a.1,S.property (k.map e) a.2⟩⟩
  have mt (s : Word M) : turn (s.map e) = turn s := by simp [turn]
  have own (s : Word M) (hs : s ∈ T.val) (hp : turn s = p) :
      ∃! a, s ++ [a] ∈ T.val := by
    obtain ⟨a,ha,ua⟩ := u _ hs.2 ((mt s).trans hp)
    obtain ⟨b,hb,rfl⟩ := legal_child G e (s := s)
      (reachable G e p S ⟨h,w⟩ _ hs.2 ⟨_,hs.1,rfl⟩ ((mt s).trans hp) a ha)
    refine ⟨b,⟨hb,by simpa using ha⟩,fun c hc => e.injective (ua _ ?_)⟩
    simpa using hc.2
  have opp (s : Word M) (hs : s ∈ T.val) (hp : turn s ≠ p) (a : M)
      (ha : s ++ [a] ∈ G.tree.val) : s ++ [a] ∈ T.val :=
    ⟨ha,by simpa using o _ hs.2 (by rwa [mt]) (e a) trivial⟩
  refine ⟨T,(strategy_iff ..).mpr ⟨⟨G.root,r⟩,fun _ a => a.1,?_,opp,own⟩,?_⟩
  · intro s hs
    by_cases hp : turn s = p
    · exact (own s hs hp).exists
    obtain ⟨a,ha⟩ := G.pruned s hs.1
    exact ⟨a,opp s hs hp a ha⟩
  · intro x hx
    apply (wins_map G e p x (fun n => (hx n).1)).mp
    exact w _ (fun n => by rw [ini_map]; exact (hx n).2)

def follows (p : Player) (f : Word ℕ → ℕ) : PlayTree ℕ :=
  ⟨{t | ∀ s a, s ++ [a] <+: t → turn s = p → a = f s},
    fun _ _ k h s a l => h s a (l.trans k)⟩

theorem follows_strategy (A : Set Baire) (p : Player) (f : Word ℕ → ℕ) :
    Strategy (full A) p (follows p f) := by
  have add (t : Word ℕ) (ht : t ∈ (follows p f).val) (b : ℕ)
      (hb : turn t = p → b = f t) : t ++ [b] ∈ (follows p f).val := by
    intro s a k hp
    by_cases g : (s ++ [a]).length ≤ t.length
    · exact ht s a (List.prefix_of_prefix_length_le k (List.prefix_append t [b]) g) hp
    have h := k.length_le
    simp at h g
    have eq := k.eq_of_length (by simp; omega)
    obtain ⟨rfl,ab⟩ := List.append_inj eq (by omega)
    exact (List.singleton_inj.mp ab).trans (hb hp)
  refine (strategy_iff ..).mpr ⟨?_,fun _ _ => trivial,fun t h =>
    ⟨_,add t h (f t) (fun _ => rfl)⟩,fun t h hp b _ =>
    add t h b (fun e => (hp e).elim),fun t h hp =>
    ⟨_,add t h (f t) (fun _ => rfl),fun b k => k t b (List.prefix_refl _) hp⟩⟩
  intro s a k
  simp at k

theorem push_win (p : Player) (w : HasWin G p) : HasWin (full (coded G e)) p := by
  classical
  obtain ⟨S,h,w⟩ := w
  obtain ⟨r,l,pr,o,_⟩ := (strategy_iff ..).mp h
  have choice (t : Word ℕ) : ∃ a : ℕ, ∀ s ∈ S.val, s.map e = t →
      ∃ b, s ++ [b] ∈ S.val ∧ e b = a := by
    by_cases h' : t ∈ List.map e '' S.val
    · obtain ⟨s,hs,rfl⟩ := h'
      obtain ⟨b,hb⟩ := pr s hs
      refine ⟨e b,fun t _ eq => ⟨b,?_,rfl⟩⟩
      rwa [(List.map_inj_right (f := ⇑e) (fun _ _ hEq => e.injective hEq)).mp eq]
    · exact ⟨0,fun s hs eq => (h' ⟨s,hs,eq⟩).elim⟩
  let f := fun t => (choice t).choose
  refine ⟨follows p f,follows_strategy _ _ _,?_⟩
  intro y hy
  have step (n : ℕ) (s : Word M) (hs : s ∈ S.val) (eq : s.map e = initial y n)
      (hp : turn (initial y n) = p) : initial y (n+1) ∈ List.map e '' S.val := by
    have a := hy (n+1)
    rw [snoc] at a
    have b := a _ _ (List.prefix_refl _) hp
    obtain ⟨c,hc,hc'⟩ := (choice _).choose_spec s hs eq
    refine ⟨_,hc,?_⟩
    rw [snoc,List.map_append,List.map_singleton,eq,hc',b]
  have inv (n : ℕ) : initial y n ∈ legalWords G e → initial y n ∈ List.map e '' S.val := by
    induction n with
    | zero => exact fun _ => ⟨[],r,by simp⟩
    | succ n ih =>
      intro a
      rw [snoc] at a
      obtain ⟨s,hs,eq⟩ := ih (legal_tree G e (List.prefix_append _ _) a)
      by_cases hp : turn (initial y n) = p
      · exact step n s hs eq hp
      rw [← eq] at a hp
      obtain ⟨b,hb,hb'⟩ := legal_child G e a
      refine ⟨_,o s hs (by simpa [turn] using hp) b hb,?_⟩
      rw [snoc,List.map_append,List.map_singleton,eq,hb']
  by_cases legal : y ∈ legalRuns G e
  · rw [legal_image] at legal
    obtain ⟨x,hx,rfl⟩ := legal
    apply (wins_map G e p x hx).mpr
    apply w
    intro n
    obtain ⟨s,hs,eq⟩ := inv n ⟨_,hx n,(ini_map e x n).symm⟩
    rw [ini_map] at eq
    rwa [← (List.map_inj_right (f := ⇑e) (fun _ _ hEq => e.injective hEq)).mp eq]
  have err : ∃ n, firstError G e y n := by
    by_contra no
    apply legal
    intro n
    induction n with
    | zero => exact ⟨[],G.root,by simp⟩
    | succ n ih => exact by_contra fun bad => no ⟨n,ih,bad⟩
  obtain ⟨n,hn⟩ := err
  have ne : turn (initial y n) ≠ p := by
    intro hp
    obtain ⟨s,hs,eq⟩ := inv n hn.1
    obtain ⟨t,ht,he⟩ := step n s hs eq hp
    exact hn.2 ⟨_,l ht,he⟩
  have loss := error_loss G e hn
  cases p <;> cases ht : turn (initial y n) <;> simp [ht,Wins] at ne loss ⊢
  all_goals exact loss

theorem transfer (p : Player) : HasWin (full (coded G e)) p ↔ HasWin G p :=
  ⟨pull_win G e p,push_win G e p⟩

theorem reduction [Countable M] (G : Game M) (Γ : Set (Set Baire))
    (d : ∀ A ∈ Γ, Determined (full A)) (h : ∀ e : M ↪ ℕ, coded G e ∈ Γ) :
    Determined G := by
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat M
  obtain ⟨p,w⟩ := d _ (h ⟨i,hi⟩)
  exact ⟨p,pull_win G ⟨i,hi⟩ p w⟩

variable (d : M)

@[simp] theorem cons_mem (T : PlayTree M) (a : M) (s : Word M) :
    a :: s ∈ (prepend d T).val ↔ a = d ∧ s ∈ T.val := by
  simp [prepend,and_comm]

@[simp] theorem cons_dummy (a : M) (s : Word M) :
    a :: s ∈ (dummy G d).tree.val ↔ a = d ∧ s ∈ G.tree.val :=
  cons_mem d G.tree a s

theorem cons_turn (s : Word M) (p : Player) :
    turn (d :: s) = other p ↔ turn s = p := by
  cases p <;> simp [turn,other] <;> omega

theorem cons_body (T : PlayTree M) (x : Run M) :
    x ∈ body (prepend d T) ↔ x 0 = d ∧ (fun n => x (n+1)) ∈ body T := by
  have eq (n : ℕ) : initial x (n+1) = x 0 :: initial (fun i => x (i+1)) n := by
    unfold initial
    rw [List.ofFn_succ]
    rfl
  constructor
  · intro h
    have k (n : ℕ) := (cons_mem d T _ _).mp (eq n ▸ h (n+1) :
      x 0 :: initial (fun i => x (i+1)) n ∈ (prepend d T).val)
    exact ⟨(k 0).1,fun n => (k n).2⟩
  · rintro ⟨a,b⟩ (_ | n)
    · exact Or.inl (ini_zero _)
    · rw [eq,cons_mem]
      exact ⟨a,b n⟩

theorem dummy_wins (p : Player) (x : Run M) (hx : x ∈ body (dummy G d).tree) :
    Wins (dummy G d) (other p) x ↔ Wins G p (fun n => x (n+1)) := by
  change x ∈ body (prepend d G.tree) at hx
  cases p <;> simp [other,Wins,dummy,hx]

theorem lift_dummy (p : Player) (h : HasWin G p) : HasWin (dummy G d) (other p) := by
  obtain ⟨S,k,w⟩ := h
  obtain ⟨r,l,pr,o,u⟩ := (strategy_iff ..).mp k
  have sub : (prepend d S).val ⊆ (dummy G d).tree.val := by
    rintro _ (rfl | ⟨s,hs,rfl⟩)
    · exact (dummy G d).root
    · exact (cons_dummy G d _ _).mpr ⟨rfl,l hs⟩
  refine ⟨prepend d S,(strategy_iff ..).mpr ⟨Or.inl rfl,sub,?_,?_,?_⟩,?_⟩
  · rintro _ (rfl | ⟨s,hs,rfl⟩)
    · exact ⟨d,Or.inr ⟨[],r,rfl⟩⟩
    obtain ⟨a,ha⟩ := pr s hs
    exact ⟨a,Or.inr ⟨_,ha,rfl⟩⟩
  · rintro _ (rfl | ⟨s,hs,rfl⟩) hp a ha
    · have eq := ((cons_dummy G d a []).mp ha).1
      exact (cons_mem d S a []).mpr ⟨eq,r⟩
    · exact (cons_mem d S d _).mpr ⟨rfl,o s hs (mt (cons_turn d s p).mpr hp)
        a ((cons_dummy G d d _).mp ha).2⟩
  · rintro _ (rfl | ⟨s,hs,rfl⟩) hp
    · exact ⟨d,Or.inr ⟨[],r,rfl⟩,fun a ha => ((cons_mem d S a []).mp ha).1⟩
    · simpa using u s hs ((cons_turn d s p).mp hp)
  · intro x hx
    exact (dummy_wins G d p x (fun n => sub (hx n))).mpr
      (w _ ((cons_body d S x).mp hx).2)

theorem drop_dummy (p : Player) (h : HasWin (dummy G d) (other p)) : HasWin G p := by
  obtain ⟨T,k,w⟩ := h
  obtain ⟨r,l,pr,o,u⟩ := (strategy_iff ..).mp k
  let S : PlayTree M := ⟨{s | d :: s ∈ T.val},fun _ _ a b =>
    T.property (List.cons_prefix_cons.mpr ⟨rfl,a⟩) b⟩
  obtain ⟨a,ha⟩ := pr [] r
  have eq := ((cons_dummy G d a []).mp (l ha)).1
  subst a
  refine ⟨S,(strategy_iff ..).mpr ⟨ha,fun s hs => ((cons_dummy G d d s).mp (l hs)).2,
    fun s hs => pr (d :: s) hs,?_,?_⟩,?_⟩
  · intro s hs hp b hb
    exact o (d :: s) hs (mt (cons_turn d s p).mp hp) b
      ((cons_dummy G d d _).mpr ⟨rfl,hb⟩)
  · intro s hs hp
    exact u (d :: s) hs ((cons_turn d s p).mpr hp)
  · intro x hx
    let y : Run M := fun n => Nat.casesOn (motive := fun _ => M) n d x
    have hy : y ∈ body T := by
      intro n
      cases n with
      | zero => simpa using r
      | succ n =>
        unfold initial
        rw [List.ofFn_succ]
        exact hx n
    exact (dummy_wins G d p y (fun n => l (hy n))).mp (w y hy)

theorem interchange (G : Game M) (d : M) :
    (∀ p, HasWin (dummy G d) (other p) ↔ HasWin G p) ∧
    (Determined (dummy G d) ↔ Determined G) := by
  refine ⟨fun p => ⟨drop_dummy G d p,lift_dummy G d p⟩,?_,?_⟩
  · rintro ⟨p,w⟩
    exact ⟨other p,drop_dummy G d _ (by cases p <;> exact w)⟩
  · rintro ⟨p,w⟩
    exact ⟨other p,lift_dummy G d _ w⟩

end PC2D1.FND06.C06_01
