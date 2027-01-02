import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TransferI
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.TransferI
open GameRules Cover ClosedGameCover
open PC2D1.FND05.SequenceTrees (initial length_initial body cylinder)
open PC2D1.FND05.SequenceTrees renaming Tree → PT, Stream → Run
open C06_01 (snoc extend ini_map)
open scoped List
open private initial_prefix from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
universe u
variable {M : Type u} {G : Game M} {F : Set (Run M)} {k : ℕ} {S : Game (Move M)}
variable (L : S.tree.val = {s | Legal G F k s})
private abbrev pre (s : List M) (a : M) (P : PT M) :=
  s.map plain ++ [(a,Tag.offer P)]
private abbrev pos (s : List M) (a b : M) (P : PT M) (r : Tag M) (v : List M) :=
  s.map plain ++ [(a,Tag.offer P),(b,r)] ++ v.map plain
private theorem pos_add (s : List M) (a b : M) (P : PT M) (r : Tag M) (v w : List M) :
    pos s a b P r (v ++ w) = pos s a b P r v ++ w.map plain := by simp [pos]
private theorem proj_plain (s : List M) : (s.map plain).map Prod.fst = s := by
  simp [List.map_map, show Prod.fst ∘ (plain (M := M)) = id from rfl]
private theorem proj_pos (s : List M) (a b : M) (P : PT M) (r : Tag M) (v : List M) :
    (pos s a b P r v).map Prod.fst = s ++ [a,b] ++ v := by
  simp only [pos,List.map_append,proj_plain]; rfl
private theorem inj : Function.Injective (List.map (plain (M := M))) :=
  List.map_injective_iff.mpr fun _ _ h => congrArg Prod.fst h

variable {s v : List M} {a b : M} {P : PT M} {r : Tag M}
private theorem parse (len : s.length = 2*k) (d : Move M)
    (h : Legal G F k (pos s a b P r v ++ [d])) :
    ∃ c, d = plain c ∧ Follows (s ++ [a,b]) (v ++ [c]) r := by
  generalize he : pos s a b P r v ++ [d] = l at h
  have hl := congrArg List.length he
  cases h with
  | early | offered => simp [pos] at hl; omega
  | later t x y D z w ht ok rep mem play =>
    unfold pos at he
    rw [List.append_assoc (bs := v.map plain)] at he
    obtain ⟨e,f⟩ := List.append_inj he (by simp [len,ht])
    obtain ⟨e,g⟩ := List.append_inj e (by simp [len,ht])
    have := inj e
    subst t
    simp at g
    rcases g with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    induction w using List.reverseRecOn with
    | nil => simp at f
    | append_singleton w c _ =>
      rw [List.map_append] at f
      obtain ⟨e,g⟩ := List.append_inj' f (by simp)
      have := inj e
      subst w
      exact ⟨c,by simpa using g,play⟩

private theorem subsetP (o : Offer G (s ++ [a]) P) : P.val ⊆ G.tree.val := by
  obtain ⟨_,h⟩ := o
  exact fun _ e => (h.2.1 e).1

private theorem turn_pre (len : s.length = 2*k) (a : M) (P : PT M) :
    turn (pre s a P) ≠ .I := by simp [turn,pre,len,Nat.add_mod]
include L in
private theorem reply_mem (A : Strategies S .I) (len : s.length = 2*k)
    (o : Offer G (s ++ [a]) P) (h : pre s a P ∈ A.val.val)
    (rep : Reply F P (s ++ [a,b]) r) : pos s a b P r [] ∈ A.val.val := by
  have hr : s ++ [a,b] ∈ P.val ∧ Follows (s ++ [a,b]) [] r := by
    cases rep with
    | exit w _ m _ => exact ⟨P.property (List.prefix_append ..) m, .inl List.nil_prefix⟩
    | safe Q m sub => exact ⟨sub m, by simpa [Follows]⟩
  have e := Legal.later s a b P r [] len o rep (by simpa using subsetP o hr.1) hr.2
  rw [show pos s a b P r [] = pre s a P ++ [(b,r)] by simp [pos,pre]]
  apply A.property.1.2.2.2 _ h List.nil_prefix (turn_pre len a P) (b,r)
  rw [L]; change Legal G F k _; simpa [pre] using e

theorem reconstruct_conditional : Expected.reconstruct.{u} := by
  intro M G F k S L A s a b P v w len o h rep
  have root := reply_mem L A len o h rep
  generalize v ++ w = u at *
  suffices ∀ z, z <+: u → pos s a b P (.exit u) z ∈ A.val.val from
    this u (List.prefix_refl _)
  intro z
  induction z using List.reverseRecOn with
  | nil => exact fun _ => root
  | append_singleton z c ih =>
    intro hz
    obtain ⟨d,hd⟩ := A.property.1.2.2.1 _ (ih ((List.prefix_append ..).trans hz))
    have l := (A.property.1.2.1 hd).1
    rw [L] at l
    obtain ⟨x,rfl,hx⟩ := parse len d l
    change z ++ [x] <+: u ∨ u <+: z ++ [x] at hx
    have e : z ++ [x] = z ++ [c] := by
      rcases hx with e|e
      · exact (List.prefix_of_prefix_length_le e hz (by simp)).eq_of_length (by simp)
      · exact ((hz.trans e).eq_of_length (by simp)).symm
    rw [← e,pos_add]; exact hd

private def hit (F : Set (Run M)) (x : Run M) :=
  ∃ n, n % 2 = 0 ∧ ¬ R F (initial x n)
private def test (F : Set (Run M)) (P : PT M) (p : Pruned P) (root : [] ∈ P.val) :
    Game M := ⟨P,root,p,{x | x ∈ body P ∧ hit F x}, fun _ h => h.1⟩

private theorem opened (p : Pruned P) (root : [] ∈ P.val) :
    OpenGame.OpenFor (test F P p root) .I := by
  rintro x _ ⟨_,n,e,h⟩
  refine ⟨initial x n,by simp [cylinder],?_⟩
  intro y hy he
  change initial y (initial x n).length = initial x n at he
  rw [length_initial] at he
  exact ⟨hy,n,e,by rwa [he]⟩

private theorem inside {Q : PT M} (p : Pruned Q) (safe : ∀ x ∈ body Q, ¬ hit F x) :
    ∀ t ∈ Q.val, R F t := by
  intro t ht
  obtain ⟨x,hx,e⟩ := extend p ht
  have r : R F (initial x (2*t.length)) := by
    by_contra h
    exact safe x hx ⟨2*t.length,by omega,h⟩
  obtain ⟨y,hy,eq⟩ := r
  rw [length_initial] at eq
  refine ⟨y,hy,?_⟩
  have g := initial_prefix y (show t.length ≤ 2*t.length by omega)
  rw [eq] at g
  exact ((List.prefix_of_prefix_length_le g (initial_prefix x (show t.length ≤ 2*t.length by omega)) (by simp)).eq_of_length
    (by simp)).trans e

private def Attack (F : Set (Run M)) (P : PT M) (t : List M) (W : PT M) :=
  ∃ (p : Pruned P) (r : [] ∈ P.val) (z : Subgame (test F P p r)),
    z.val <+: t ∧ t ∈ W.val ∧ WinningAt (test F P p r) z .I W
private def Full (F : Set (Run M)) (P Q : PT M) (t : List M) :=
  ∀ u ∈ Q.val, t <+: u → ∀ c, u ++ [c] ∈ P.val → u ++ [c] ∉ Q.val →
    ∃ W, Attack F P (u ++ [c]) W

private theorem solve {t : List M} (p : Pruned P) (ht : t ∈ P.val) :
    (∃ W, Attack F P t W) ∨ ∃ Q, Reply F P t (.safe Q) ∧ Full F P Q t := by
  have r := P.property List.nil_prefix ht
  let D := test F P p r
  let z : Subgame D := ⟨t,ht⟩
  rcases OpenGame.dichotomy D .I (opened p r) z with ⟨W,h⟩|⟨Q,_,hq,_,_,win,full⟩
  · exact .inl ⟨W,p,r,z,List.prefix_refl _,h.1.1.1,h⟩
  right
  have sub : Q.val ⊆ P.val := fun _ h => (hq.2.1 h).1
  have sf : ∀ x ∈ body Q, ¬ hit F x := fun x hx he =>
    win x hx ⟨fun n => sub (hx n),he⟩
  refine ⟨Q,.safe Q hq.1 sub (fun _ h => (hq.2.1 h).2) hq.2.2.1
    (inside hq.2.2.1 sf) (fun u hu l e => hq.2.2.2 u hu l (by rw [e]; decide)),?_⟩
  intro u hu l c hc no
  obtain ⟨W,h⟩ := Classical.byContradiction fun h => no ((full u hu l c hc).mpr h)
  exact ⟨W,p,r,⟨_,hc⟩,List.prefix_refl _,h.1.1.1,h⟩

private structure State (M : Type u) where
  rank : ℕ
  hist : List (Move M)
  tree : PT M
private def sim (n : ℕ) (l : List (Move M)) : State M :=
  ⟨n,l,⟨∅,fun _ _ _ h => h.elim⟩⟩
private def atk (W : PT M) : State M := ⟨2,[],W⟩
private def Progress (q d : State M) :=
  q.rank < d.rank ∨ (q.rank = d.rank ∧ q.hist <+: d.hist ∧ q.tree = d.tree)

private inductive Valid (G : Game M) (F : Set (Run M)) (k : ℕ) (A : PT (Move M)) :
    List M → State M → Prop
  | early (s : List M) (len : s.length ≤ 2*k) (h : s.map plain ∈ A.val) :
      Valid G F k A s (sim 0 (s.map plain))
  | offer (s : List M) (a : M) (P : PT M) (len : s.length = 2*k)
      (o : Offer G (s ++ [a]) P) (h : pre s a P ∈ A.val) :
      Valid G F k A (s ++ [a]) (sim 0 (pre s a P))
  | safe (s : List M) (a b : M) (P Q : PT M) (v : List M) (len : s.length = 2*k)
      (o : Offer G (s ++ [a]) P) (rep : Reply F P (s ++ [a,b]) (.safe Q))
      (full : Full F P Q (s ++ [a,b])) (mem : s ++ [a,b] ++ v ∈ Q.val)
      (h : pos s a b P (.safe Q) v ∈ A.val) :
      Valid G F k A (s ++ [a,b] ++ v) (sim 1 (pos s a b P (.safe Q) v))
  | force (s : List M) (a b : M) (P W : PT M) (v : List M) (len : s.length = 2*k)
      (o : Offer G (s ++ [a]) P) (h : pre s a P ∈ A.val)
      (win : Attack F P (s ++ [a,b] ++ v) W)
      (no : (s ++ [a,b] ++ v).length % 2 = 0 → R F (s ++ [a,b] ++ v)) :
      Valid G F k A (s ++ [a,b] ++ v) (atk W)
  | resume (s : List M) (a b : M) (P : PT M) (u v : List M) (len : s.length = 2*k)
      (o : Offer G (s ++ [a]) P) (rep : Reply F P (s ++ [a,b]) (.exit u))
      (l : u <+: v) (h : pos s a b P (.exit u) v ∈ A.val) :
      Valid G F k A (s ++ [a,b] ++ v) (sim 3 (pos s a b P (.exit u) v))

variable {q : State M} (A : Strategies S .I)
private theorem Valid.copy {B C : PT (Move M)} (h : Valid G F k B s q)
    (sub : ∀ l ∈ B.val, l.length ≤ s.length → l ∈ C.val) : Valid G F k C s q := by
  cases h with
  | early _ e m => exact .early _ e (sub _ m (by simp))
  | offer _ _ _ e o m => exact .offer _ _ _ e o (sub _ m (by simp [pre]))
  | safe _ _ _ _ _ _ e o rep f mem m =>
    exact .safe _ _ _ _ _ _ e o rep f mem (sub _ m (by simp [pos]))
  | force _ _ _ _ _ _ e o m w n =>
    exact .force _ _ _ _ _ _ e o (sub _ m (by simp [pre])) w n
  | resume _ _ _ _ _ _ e o rep l m =>
    exact .resume _ _ _ _ _ _ e o rep l (sub _ m (by simp [pos]))

include L in
private theorem startForce (len : s.length = 2*k) (o : Offer G (s ++ [a]) P)
    (h : pre s a P ∈ A.val.val) {W : PT M} (w : Attack F P (s ++ [a,b] ++ v) W) :
    ∃ d, Valid G F k A.val (s ++ [a,b] ++ v) d ∧ (d = atk W ∨ d.rank = 3) := by
  by_cases n : (s ++ [a,b] ++ v).length % 2 = 0 → R F (s ++ [a,b] ++ v)
  · exact ⟨_,.force _ _ _ _ _ _ len o h w n,.inl rfl⟩
  push Not at n
  obtain ⟨p,r,z,_,m,win⟩ := w
  have e : v.length % 2 = 0 := by simp at n; omega
  have rep : Reply F P (s ++ [a,b]) (.exit v) := .exit _ e (win.1.1.2.1 m).1 n.2
  refine ⟨_,.resume _ _ _ _ _ _ len o rep (List.prefix_refl _) ?_,.inr rfl⟩
  exact reconstruct_conditional G F k S L A s a b P [] v len o h rep

private theorem kept (o : Offer G (s ++ [a]) P) {t : List M} (m : t ∈ P.val)
    (l : s ++ [a] <+: t) (e : turn t ≠ .I) (c : M) (hc : t ++ [c] ∈ G.tree.val) :
    t ++ [c] ∈ P.val := by
  obtain ⟨_,h⟩ := o
  exact h.2.2.2 _ m l e c hc

private theorem chooseMove {t : List (Move M)} (h : t ∈ A.val.val)
    {d : Move M} (ok : turn t ≠ .I → t ++ [d] ∈ S.tree.val) :
    ∃ x, t ++ [x] ∈ A.val.val ∧ (turn t ≠ .I → x = d) := by
  by_cases e : turn t ≠ .I
  · exact ⟨d,A.property.1.2.2.2 _ h List.nil_prefix e d (ok e),fun _ => rfl⟩
  obtain ⟨x,m⟩ := A.property.1.2.2.1 _ h
  exact ⟨x,m,fun i => (e i).elim⟩

private theorem turn_pos (s : List M) (a b : M) (P : PT M) (r : Tag M) (v : List M) :
    turn (pos s a b P r v) = turn (s ++ [a,b] ++ v) := by simp [turn,pos]

include L in
private theorem early_next (len : s.length ≤ 2*k) (h : s.map plain ∈ A.val.val)
    (c : M) (hc : s ++ [c] ∈ G.tree.val) :
    ∃ x d, (turn s ≠ .I → x = c) ∧ Valid G F k A.val (s ++ [x]) d ∧
      Progress (sim 0 (s.map plain)) d := by
  obtain ⟨y,m,eq⟩ := chooseMove A h (d := plain c) (by
    intro e
    rw [L]
    have lt : s.length < 2*k := by
      by_contra! hn
      exact e (by simp [turn,le_antisymm len hn])
    simpa using Legal.early (s ++ [c]) hc (by simp; omega) (F := F))
  have l := (A.property.1.2.1 m).1
  rw [L] at l
  change Legal G F k _ at l
  generalize he : s.map plain ++ [y] = t at l
  have hl := congrArg List.length he
  have g : turn s ≠ .I → y = plain c := by simpa [turn] using eq
  cases l with
  | early t mem lt =>
    induction t using List.reverseRecOn with
    | nil => simp at he
    | append_singleton t x _ =>
      rw [List.map_append] at he
      obtain ⟨e,f⟩ := List.append_inj' he (by simp)
      have := inj e
      subst t
      have fy : y = plain x := by simpa using f
      subst y
      refine ⟨x,_,fun n => congrArg Prod.fst (g n),.early _ lt (by simpa using m),?_⟩
      exact .inr ⟨rfl,by simp only [sim,List.map_append]; exact List.prefix_append ..,rfl⟩
  | offered t x D lt o =>
    obtain ⟨e,f⟩ := List.append_inj' he rfl
    have := inj e
    subst t
    have fy : y = (x,.offer D) := by simpa using f
    subst y
    exact ⟨x,_,fun n => congrArg Prod.fst (g n),.offer _ _ _ lt o m,
      .inr ⟨rfl,List.prefix_append ..,rfl⟩⟩
  | later => simp at hl; omega

include L in
private theorem advance (h : Valid G F k A.val s q) (c : M) (hc : s ++ [c] ∈ G.tree.val) :
    ∃ x d, (turn s ≠ .I → x = c) ∧ Valid G F k A.val (s ++ [x]) d ∧ Progress q d := by
  cases h with
  | early s len h => exact early_next L A len h c hc
  | offer s a P len o h =>
    obtain ⟨m,p⟩ := o
    have hc' : s ++ [a,c] ∈ P.val := by
      simpa using kept ⟨m,p⟩ p.1 (List.prefix_refl _) (by simp [turn,len,Nat.add_mod]) c hc
    refine ⟨c,?_⟩
    rw [List.append_assoc]
    change ∃ d, _ ∧ Valid G F k A.val (s ++ [a,c]) d ∧ _
    rcases solve (F := F) p.2.2.1 hc' with ⟨W,w⟩|⟨Q,rep,f⟩
    · obtain ⟨d,m',e⟩ := startForce L A (v := []) len ⟨m,p⟩ h (by simpa using w) (b := c) (W := W)
      refine ⟨d,fun _ => rfl,by simpa using m',.inl ?_⟩
      rcases e with rfl|e
      · exact Nat.zero_lt_succ _
      · rw [e]; exact Nat.zero_lt_succ _
    · have root : s ++ [a,c] ∈ Q.val := by cases rep; assumption
      have z := Valid.safe s a c P Q [] len ⟨m,p⟩ rep f (by simpa using root) (reply_mem L A len ⟨m,p⟩ h rep)
      exact ⟨sim 1 (pos s a c P (.safe Q) []),fun _ => rfl,by simpa using z,.inl (Nat.zero_lt_succ _)⟩
  | safe s a b P Q v len o rep f m h =>
    have grow (x : M) (eq : turn (s ++ [a,b] ++ v) ≠ .I → x = c)
        (mx : s ++ [a,b] ++ (v ++ [x]) ∈ Q.val)
        (hx : pos s a b P (.safe Q) v ++ [plain x] ∈ A.val.val) :
        ∃ d, (turn (s ++ [a,b] ++ v) ≠ .I → x = c) ∧
          Valid G F k A.val (s ++ [a,b] ++ v ++ [x]) d ∧
          Progress (sim 1 (pos s a b P (.safe Q) v)) d := by
      rw [List.append_assoc (bs := v)]
      refine ⟨_,eq,.safe _ _ _ _ _ _ len o rep f mx (by rw [pos_add]; exact hx),
        .inr ⟨rfl,?_,rfl⟩⟩
      simp only [sim,pos_add]; exact List.prefix_append ..
    by_cases e : turn (s ++ [a,b] ++ v) ≠ .I
    · have sub : Q.val ⊆ P.val := by cases rep; assumption
      have pc := kept o (sub m) (by exact ⟨b :: v,by simp⟩) e c hc
      by_cases mc : s ++ [a,b] ++ v ++ [c] ∈ Q.val
      · refine ⟨c,grow c (fun _ => rfl) (by rwa [← List.append_assoc]) ?_⟩
        apply A.property.1.2.2.2 _ h List.nil_prefix (by rwa [turn_pos])
        rw [L,← show (List.map plain [c]) = [plain c] from rfl,← pos_add]
        exact .later _ _ _ _ _ _ len o rep (by rwa [← List.append_assoc]) (by
          change _ ++ (v ++ [c]) ∈ Q.val; rwa [← List.append_assoc])
      obtain ⟨W,w⟩ := f _ m (List.prefix_append ..) c pc mc
      rw [List.append_assoc (bs := v)] at w
      have hp : pre s a P ∈ A.val.val :=
        A.val.property ⟨(b,Tag.safe Q) :: v.map plain,by simp [pre,pos]⟩ h
      obtain ⟨d,z,g⟩ := startForce L A len o hp w
      refine ⟨c,d,fun _ => rfl,by rwa [List.append_assoc (bs := v)],.inl ?_⟩
      rcases g with rfl|g
      · exact Nat.lt_succ_self _
      · rw [g]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    · obtain ⟨d,hd⟩ := A.property.1.2.2.1 _ h
      have l := (A.property.1.2.1 hd).1
      rw [L] at l
      obtain ⟨x,rfl,mx⟩ := parse len d l
      exact ⟨x,grow x (fun n => (e n).elim) mx hd⟩
  | force s a b P W v len o h w no =>
    obtain ⟨p,r,z,l,m,win⟩ := w
    have next : ∃ x, s ++ [a,b] ++ v ++ [x] ∈ W.val ∧
        (turn (s ++ [a,b] ++ v) ≠ .I → x = c) := by
      by_cases e : turn (s ++ [a,b] ++ v) ≠ .I
      · have pc := kept o (win.1.1.2.1 m).1 ⟨b :: v,by simp⟩ e c hc
        exact ⟨c,win.1.1.2.2.2 _ m l e c pc,fun _ => rfl⟩
      obtain ⟨x,hx⟩ := win.1.1.2.2.1 _ m
      exact ⟨x,hx,fun n => (e n).elim⟩
    obtain ⟨x,mx,eq⟩ := next
    have w' : Attack F P (s ++ [a,b] ++ (v ++ [x])) W := by
      rw [← List.append_assoc]
      exact ⟨p,r,z,l.trans (List.prefix_append ..),mx,win⟩
    obtain ⟨d,z',g⟩ := startForce L A len o h w'
    refine ⟨x,d,eq,by rwa [List.append_assoc (bs := v)],?_⟩
    rcases g with rfl|g
    · exact .inr ⟨rfl,List.prefix_refl _,rfl⟩
    · exact .inl (by rw [g]; exact Nat.lt_succ_self _)
  | resume s a b P u v len o rep l h =>
    obtain ⟨d,hd,eq⟩ := chooseMove A h (d := plain c) (by
      intro _
      rw [L,← show (List.map plain [c]) = [plain c] from rfl,← pos_add]
      exact .later _ _ _ _ _ _ len o rep (by rwa [← List.append_assoc])
        (.inr (l.trans (List.prefix_append ..))))
    have le := (A.property.1.2.1 hd).1
    rw [L] at le
    obtain ⟨x,rfl,_⟩ := parse len d le
    rw [turn_pos] at eq
    refine ⟨x,sim 3 (pos s a b P (.exit u) (v ++ [x])),fun n => congrArg Prod.fst (eq n),?_,?_⟩
    · rw [List.append_assoc (bs := v)]
      exact .resume _ _ _ _ _ _ len o rep (l.trans (List.prefix_append ..)) (by rw [pos_add]; exact hd)
    · exact .inr ⟨rfl,by simp only [sim,pos_add]; exact List.prefix_append ..,rfl⟩

private theorem Valid.info {B : PT (Move M)} (h : Valid G F k B s q) :
    q.rank ≤ 3 ∧
    (q.rank = 2 → s ∈ q.tree.val ∧ (s.length % 2 = 0 → R F s) ∧
      ∀ x ∈ body q.tree, hit F x) ∧
    (q.rank ≠ 2 → q.hist ∈ B.val ∧ q.hist.map Prod.fst = s) ∧
    (s.length ≤ 2*k → s.map plain ∈ B.val) := by
  cases h with
  | early s len m => simp [sim,m,show Prod.fst ∘ (plain (M := M)) = id from rfl]
  | offer s a P len o m =>
    simp only [sim,pre] at *
    simp [m,show Prod.fst ∘ (plain (M := M)) = id from rfl,len]
  | safe s a b P Q v len o rep f mem m =>
    exact ⟨by change 1 ≤ 3; decide,by simp [sim],fun _ => ⟨m,proj_pos ..⟩,fun e => by simp at e; omega⟩
  | resume s a b P u v len o rep l m =>
    exact ⟨le_rfl,by simp [sim],fun _ => ⟨m,proj_pos ..⟩,fun e => by simp at e; omega⟩
  | force s a b P W v len o m w no =>
    obtain ⟨p,r,z,_,mem,win⟩ := w
    exact ⟨by change 2 ≤ 3; decide,fun _ => ⟨mem,no,fun x hx => (win.2 x hx).2⟩,
      fun n => (n rfl).elim,fun e => by simp at e; omega⟩

private theorem Valid.legal (π : Projection k S G)
    (proj : ∀ s, (π.project s).val = s.val.map Prod.fst)
    (h : Valid G F k A.val s q) : s ∈ G.tree.val := by
  by_cases e : q.rank = 2
  · cases h with
    | force _ _ _ _ _ _ _ o _ w =>
      obtain ⟨_,_,_,_,m,win⟩ := w
      exact subsetP o (win.1.1.2.1 m).1
    | _ => simp [sim] at e
  obtain ⟨m,rfl⟩ := h.info.2.2.1 e
  let t : Subgame S := ⟨_,(A.property.1.2.1 m).1⟩
  exact (proj t) ▸ (π.project t).property

private def Select {X : Type u} (p : X → Prop) (x : X) := ∃ h : ∃ y, p y, h.choose = x

private def options (G : Game M) (F : Set (Run M)) (k : ℕ) (B : PT (Move M))
    (s : List M) (q : State M) (c : M) (y : M × State M) :=
  (turn s ≠ .I → y.1 = c) ∧ Valid G F k B (s ++ [y.1]) y.2 ∧ Progress q y.2

private def reach (G : Game M) (F : Set (Run M)) (k : ℕ) (B : PT (Move M))
    (s : List M) : State M → Prop :=
  List.reverseRec (motive := fun _ => State M → Prop) (fun d => d = sim 0 [])
    (fun t c prev d => ∃ q, prev q ∧
      Select (options G F k (through B (t.length+1)) t q c) (c,d)) s

private theorem child {B : PT (Move M)} {c : M} {d : State M} :
    reach G F k B (s ++ [c]) d ↔ ∃ q, reach G F k B s q ∧
      Select (options G F k (through B (s.length+1)) s q c) (c,d) := by
  simp [reach]

private theorem unique {B : PT (Move M)} {d : State M}
    (h : reach G F k B s q) (g : reach G F k B s d) : q = d := by
  induction s using List.reverseRecOn generalizing q d with
  | nil => simp [reach] at h g; exact h.trans g.symm
  | append_singleton s c ih =>
    obtain ⟨x,hx,p,e⟩ := child.mp h
    obtain ⟨y,hy,p',e'⟩ := child.mp g
    obtain rfl := ih hx hy
    exact congrArg Prod.snd (e.symm.trans e')

private theorem selected {B : PT (Move M)} {c : M} {d : State M}
    (h : Select (options G F k (through B (s.length+1)) s q c) (c,d)) :
    Valid G F k B (s ++ [c]) d ∧ Progress q d := by
  obtain ⟨p,e⟩ := h
  have m := p.choose_spec
  rw [e] at m
  exact ⟨m.2.1.copy (fun _ h _ => h.1),m.2.2⟩

private theorem valid (h : reach G F k A.val s q) : Valid G F k A.val s q := by
  induction s using List.reverseRecOn with
  | nil =>
    simp [reach] at h
    subst q
    exact .early [] (Nat.zero_le _) A.property.1.1
  | append_singleton s c _ =>
    obtain ⟨_,_,m⟩ := child.mp h
    exact (selected m).1

private def tree (G : Game M) (F : Set (Run M)) (k : ℕ) (B : PT (Move M)) : PT M :=
  ⟨{s | ∃ q, reach G F k B s q}, by
    rintro s _ ⟨v,rfl⟩
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v c ih =>
      rw [← List.append_assoc]
      rintro ⟨d,h⟩
      obtain ⟨q,m,_⟩ := child.mp h
      exact ih ⟨q,m⟩⟩

private theorem sameOptions {x c : M} {B : PT (Move M)}
    (eq : turn s ≠ .I → x = c) :
    options G F k B s q x = options G F k B s q c := by
  by_cases e : turn s ≠ .I
  · rw [eq e]
  · funext y; simp [options,not_not.mp e]

include L in
private theorem next (m : s ∈ (tree G F k A.val).val) (c : M) (hc : s ++ [c] ∈ G.tree.val) :
    ∃ x, s ++ [x] ∈ (tree G F k A.val).val ∧ (turn s ≠ .I → x = c) := by
  obtain ⟨q,h⟩ := m
  obtain ⟨x,d,eq,v,g⟩ := advance L A (valid A h) c hc
  have p : ∃ y, options G F k (through A.val (s.length+1)) s q c y :=
    ⟨(x,d),eq,v.copy (fun _ m e => ⟨m,by simpa using e⟩),g⟩
  have he := p.choose_spec.1
  refine ⟨p.choose.1,⟨p.choose.2,child.mpr ⟨q,h,?_⟩⟩,he⟩
  rw [sameOptions he]
  exact ⟨p,rfl⟩

variable (π : Projection k S G) (proj : ∀ s, (π.project s).val = s.val.map Prod.fst)
include L π proj in
private theorem strategy : Strategy G .I (tree G F k A.val) := by
  have sub : (tree G F k A.val).val ⊆ G.tree.val := by
    rintro s ⟨q,h⟩
    exact Valid.legal A π proj (valid A h)
  have pr : Pruned (tree G F k A.val) := by
    intro s hs
    obtain ⟨c,hc⟩ := G.pruned _ (sub hs)
    obtain ⟨x,hx,_⟩ := next L A hs c hc
    exact ⟨x,hx⟩
  apply (strategy_iff ..).mpr
  refine ⟨⟨sim 0 [],by simp [reach]⟩,sub,pr,?_,?_⟩
  · intro s hs n c hc
    obtain ⟨x,hx,e⟩ := next L A hs c hc
    rwa [← e n]
  intro s hs e
  obtain ⟨c,hc⟩ := pr _ hs
  refine ⟨c,hc,?_⟩
  rintro x ⟨d,hd⟩
  obtain ⟨b,hb⟩ := hc
  obtain ⟨q,hq,sel⟩ := child.mp hd
  obtain ⟨r,hr,p,g⟩ := child.mp hb
  obtain rfl := unique hq hr
  rw [sameOptions (x := x) (c := c) (s := s) (fun n => (n e).elim)] at sel
  obtain ⟨p',g'⟩ := sel
  exact congrArg Prod.fst (g'.symm.trans g)

private theorem finite {B C : PT (Move M)} {m : ℕ} (h : through B m = through C m) :
    through (tree G F k B) m = through (tree G F k C) m := by
  have cut (n : ℕ) (le : n ≤ m) : through B n = through C n := by
    have aux (D : PT (Move M)) : through (through D m) n = through D n := by
      apply Subtype.ext
      ext t
      exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.trans le⟩,e.2⟩⟩
    rw [← aux B,h,aux]
  have eq (t : List M) (ht : t.length ≤ m) : reach G F k B t = reach G F k C t := by
    induction t using List.reverseRecOn with
    | nil => simp [reach]
    | append_singleton t c ih =>
      simp at ht
      funext d
      exact propext (by rw [child,child,ih (by omega),cut _ ht])
  apply Subtype.ext
  ext t
  change ((∃ d, reach G F k B t d) ∧ t.length ≤ m) ↔ ((∃ d, reach G F k C t d) ∧ t.length ≤ m)
  by_cases ht : t.length ≤ m
  · rw [eq t ht]
  · simp [ht]

include L π proj in
private theorem early (t : Subgame S) (len : t.val.length ≤ 2*k) :
    (π.project t).val ∈ (tree G F k A.val).val ↔ t.val ∈ A.val.val := by
  have eq : (π.project t).val.map plain = t.val := by
    rw [proj]
    obtain ⟨l,hl⟩ := t
    rw [L] at hl
    change Legal G F k l at hl
    change l.length ≤ _ at len
    change (l.map Prod.fst).map plain = l
    cases hl with
    | early => rw [proj_plain]
    | offered | later => simp at len; omega
  rw [← π.length_eq] at len
  rw [← eq]
  generalize (π.project t).val = s at *
  constructor
  · rintro ⟨d,h⟩
    exact (valid A h).info.2.2.2 len
  clear eq
  have H := (strategy_iff ..).mp (strategy L A π proj)
  induction s using List.reverseRecOn with
  | nil => exact fun _ => H.1
  | append_singleton s c ih =>
    rw [List.map_append]
    intro hc
    simp at len
    have hs := A.val.property (List.prefix_append ..) hc
    have m := ih (by omega) hs
    by_cases e : turn s = .I
    · obtain ⟨x,hx⟩ := H.2.2.1 _ m
      obtain ⟨d,g⟩ := hx
      have hy := (valid A g).info.2.2.2 (by simpa using len)
      rw [List.map_append] at hy
      obtain ⟨y,_,u⟩ := A.property.2 _ hs List.nil_prefix (by simpa [turn] using e)
      have he : x = c := congrArg Prod.fst ((u (plain x) hy).trans (u (plain c) hc).symm)
      exact he ▸ (show s ++ [x] ∈ (tree G F k A.val).val from ⟨d,g⟩)
    · apply H.2.2.2.1 _ m e
      let z : Subgame S := ⟨(s ++ [c]).map plain,(A.property.1.2.1 (by rwa [List.map_append])).1⟩
      have hz := proj z
      change _ = ((s ++ [c]).map plain).map Prod.fst at hz
      rw [proj_plain] at hz
      exact hz ▸ (π.project z).property

private theorem persist {y : Run M} {i j : ℕ} (ij : i ≤ j)
    (h : R F (initial y j)) : R F (initial y i) := by
  obtain ⟨z,hz,e⟩ := h
  rw [length_initial] at e
  refine ⟨z,hz,?_⟩
  rw [length_initial]
  have l := initial_prefix z ij
  rw [e] at l
  exact (List.prefix_of_prefix_length_le l (initial_prefix y ij) (by simp)).eq_of_length (by simp)

private theorem stable (d : ℕ → State M) (bd : ∀ n, (d n).rank ≤ 3)
    (step : ∀ n, Progress (d n) (d (n+1))) :
    ∃ N, ∀ i j, N ≤ i → i ≤ j → (d i).rank = (d j).rank ∧
      (d i).hist <+: (d j).hist ∧ (d i).tree = (d j).tree := by
  classical
  let P (r : ℕ) := ∃ n, (d n).rank = r
  obtain ⟨N,hN⟩ := Nat.findGreatest_spec (P := P) (bd 0) (show P (d 0).rank from ⟨0,rfl⟩)
  have high (n : ℕ) : (d n).rank ≤ (d N).rank := by
    rw [hN]
    exact le_of_not_gt fun e => Nat.findGreatest_is_greatest e (bd n) ⟨n,rfl⟩
  have mono : Monotone (fun n => (d n).rank) :=
    monotone_nat_of_le_succ fun n => (step n).elim (fun h => h.le) (fun h => h.1.le)
  refine ⟨N,?_⟩
  intro i j ni ij
  induction j,ij using Nat.le_induction with
  | base => exact ⟨rfl,List.prefix_refl _,rfl⟩
  | succ j ij ih =>
    rcases step j with e|⟨e,l,h⟩
    · exact (not_lt_of_ge ((high _).trans (mono (ni.trans ij))) e).elim
    · exact ⟨ih.1.trans e,ih.2.1.trans l,ih.2.2.trans h⟩

private theorem liftPath (y : Run M) (hy : y ∈ body (tree G F k A.val)) :
    ∃ x ∈ body A.val, ∀ i, (initial x i).map Prod.fst = initial y i := by
  classical
  have path (n : ℕ) : ∃ d, reach G F k A.val (initial y n) d := hy n
  choose d hd using path
  have info (n : ℕ) := (valid A (hd n)).info
  have step (n : ℕ) : Progress (d n) (d (n+1)) := by
    have m := hd (n+1)
    rw [snoc] at m
    obtain ⟨q,hq,h⟩ := child.mp m
    rw [unique (hd n) hq]
    exact (selected h).2
  obtain ⟨N,st⟩ := stable d (fun n => (info n).1) step
  have fixN (j : ℕ) (nj : N ≤ j) := st N j le_rfl nj
  have notAtk : (d N).rank ≠ 2 := by
    intro e
    have hx : y ∈ body (d N).tree := by
      intro i
      let j := max N i
      have f := fixN j (le_max_left ..)
      rw [f.2.2]
      exact (d j).tree.property (initial_prefix y (le_max_right N i))
        ((info j).2.1 (f.1.symm.trans e)).1
    obtain ⟨i,_,no⟩ := ((info N).2.1 e).2.2 y hx
    let j := 2*(N+i)
    have f := fixN j (by unfold j; omega)
    exact no (persist (j := j) (by unfold j; omega)
      (((info j).2.1 (f.1.symm.trans e)).2.1 (by rw [length_initial]; unfold j; omega)))
  have good (j : ℕ) (nj : N ≤ j) := (info j).2.2.1 (fun e => notAtk ((fixN j nj).1.trans e))
  have len (j : ℕ) (nj : N ≤ j) : (d j).hist.length = j := by
    simpa using congrArg List.length (good j nj).2
  let x : Run (Move M) := fun i =>
    (d (max N (i+1))).hist[i]'(by rw [len _ (le_max_left ..)]; omega)
  have eq (j : ℕ) (nj : N ≤ j) : initial x j = (d j).hist := by
    apply List.ext_getElem
    · rw [length_initial,len j nj]
    intro i hi _
    rw [length_initial] at hi
    simp only [initial,List.getElem_ofFn]
    exact (st (max N (i+1)) j (le_max_left ..) (by omega)).2.1.getElem
      (by rw [len _ (le_max_left ..)]; omega)
  have pref (i : ℕ) : initial x i <+: (d (max N i)).hist := by
    rw [← eq _ (le_max_left ..)]
    exact initial_prefix _ (le_max_right ..)
  refine ⟨x,fun i => A.val.property (pref i) (good _ (le_max_left ..)).1,?_⟩
  intro i
  have l := (pref i).map Prod.fst
  rw [(good _ (le_max_left ..)).2] at l
  exact (List.prefix_of_prefix_length_le l (initial_prefix y (le_max_right ..))
    (by simp)).eq_of_length (by simp)

theorem transfer_conditional : Expected.transfer.{u} := by
  intro M G F k S π L proj
  refine ⟨{
    send := fun A => ⟨tree G F k A.val, strategy L A π proj⟩
    early := fun A => early L A π proj
    through_eq := fun _ _ _ h => finite h
    lift := ?_ }⟩
  intro A y hy
  obtain ⟨x,hx,e⟩ := liftPath A y hy
  exact ⟨x,hx,fun n => ⟨(A.property.1.2.1 (hx n)).1,(proj _).trans (e n)⟩⟩

end PC2D1.FND06.TransferI

universe v8_closure_b7438f6bcc200703_u0
theorem _root_.«PC2D1».«FND06».«TransferI».«reconstruct» : _root_.«PC2D1».«FND06».«TransferI».«Expected».«reconstruct».{v8_closure_b7438f6bcc200703_u0} :=
  @_root_.«PC2D1».«FND06».«TransferI».«reconstruct_conditional».{v8_closure_b7438f6bcc200703_u0}
theorem _root_.«PC2D1».«FND06».«TransferI».«transfer» : _root_.«PC2D1».«FND06».«TransferI».«Expected».«transfer».{v8_closure_b7438f6bcc200703_u0} :=
  @_root_.«PC2D1».«FND06».«TransferI».«transfer_conditional».{v8_closure_b7438f6bcc200703_u0}
