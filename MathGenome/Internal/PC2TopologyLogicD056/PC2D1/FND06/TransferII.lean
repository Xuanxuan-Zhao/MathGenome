import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TransferII
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02

namespace PC2D1.FND06.TransferII
open GameRules Cover ClosedGameCover
open PC2D1.FND05.SequenceTrees (initial body length_initial cylinder)
open PC2D1.FND05.SequenceTrees renaming Tree → PT
open C06_01 (snoc)
open private initial_prefix from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
open private shorter from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
open scoped List
universe u
variable {M : Type u} {G : Game M} {F : Set (ℕ → M)} {S : Game (Move M)} {k : ℕ}
local notation "Tr" => PT (Move M)
local notation "Hist" => List (Move M)
private abbrev down (z : Hist) := z.map Prod.fst
private theorem flat (s : List M) : down (s.map plain) = s := by
  simp [down,List.map_map,Function.comp_def,plain]

private theorem earlyForm {z : Hist} (l : Legal G F k z) (h : z.length ≤ 2*k) :
    z = (down z).map plain := by
  cases l with
  | early => rw [flat]
  | offered | later => simp at h; omega

private theorem decode {s : List M} {a b : M} {P : PT M} {r : Tag M} {v : Hist}
    (len : s.length = 2*k)
    (l : Legal G F k (s.map plain ++ [(a,.offer P),(b,r)] ++ v)) :
    Reply F P (s ++ [a,b]) r ∧ v = (down v).map plain ∧ Follows (s ++ [a,b]) (down v) r ∧ Offer G (s ++ [a]) P := by
  generalize e : s.map plain ++ [(a,Tag.offer P),(b,r)] ++ v = z at l
  have el := congrArg List.length e
  cases l with
  | early | offered => simp at el; omega
  | later t c d U q w h ho hr _ hf =>
    obtain ⟨e₁,rfl⟩ := List.append_inj e (by simp [len,h])
    obtain ⟨e₂,e₃⟩ := List.append_inj e₁ (by simp [len,h])
    have es : s = t := by simpa only [flat] using congrArg down e₂
    simp at e₃
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e₃
    subst t
    rw [flat]
    exact ⟨hr,rfl,hf,ho⟩

private def Hit (k : ℕ) (A : Tr) (t : List M) :=
  ∃ s a b P w, s.length = 2*k ∧
    s.map plain ++ [(a,Tag.offer P),(b,Tag.exit w)] ∈ A.val ∧ t = (s ++ [a,b]) ++ w

private def test (G : Game M) (k : ℕ) (A : Tr) : Game M :=
  { G with payoff := {x | x ∈ body G.tree ∧ ¬ ∃ n, Hit k A (initial x n)}
           legal := fun _ h => h.1 }

private theorem testOpen (G : Game M) (k : ℕ) (A : Tr) :
    OpenGame.OpenFor (test G k A) .II := by
  intro x hx hw
  obtain ⟨n,h⟩ : ∃ n, Hit k A (initial x n) := Classical.byContradiction (fun e => hw ⟨hx,e⟩)
  refine ⟨initial x n,by simp [cylinder],?_⟩
  intro y _ hy e
  change initial y (initial x n).length = _ at hy
  rw [length_initial] at hy
  exact e.2 ⟨n,hy.symm ▸ h⟩


private inductive Mode (M : Type u)
  | pre
  | wait
  | seek (T : PT M)
  | sim (free : Bool) (z : List (Move M))

private def Mode.rank : Mode M → ℕ
  | .pre => 4
  | .wait => 3
  | .sim false _ => 2
  | .seek _ => 1
  | .sim true _ => 0

private def Step (d e : Mode M) :=
  e.rank < d.rank ∨ e = d ∨ ∃ f z w, d = .sim f z ∧ e = .sim f w ∧ z <+: w

private def Clear (k : ℕ) (D : Tr) (s : List M) :=
  ∀ t, t <+: s → ¬ Hit k D t

private def Chase (G : Game M) (k : ℕ) (D : Tr) (s : List M) (T : PT M) :=
  Clear k D s ∧ s ∈ T.val ∧
    (∃ p : Subgame (test G k D), p.val <+: s ∧ WinningAt (test G k D) p .II T)

private def Backup (G : Game M) (S : Game (Move M)) (k : ℕ) (D : Tr)
    (f : Bool) (z : Hist) :=
  ∀ w ∈ S.tree.val, z <+: w → turn (down w) = .I →
    ∀ a, down w ++ [a] ∈ G.tree.val →
      w ++ [plain a] ∈ S.tree.val ∨
      (f = false ∧ Clear k D (down w) ∧
        ∃ h : down w ++ [a] ∈ G.tree.val, ∃ T,
          WinningAt (test G k D) ⟨down w ++ [a],h⟩ .II T)

private def Valid (G : Game M) (S : Game (Move M)) (k : ℕ) (A : Tr) (s : List M) :
    Mode M → Prop
  | .pre => s.length ≤ 2*k ∧ s.map plain ∈ A.val
  | .wait => ∃ t a, t.length = 2*k ∧ s = t ++ [a] ∧ t.map plain ∈ A.val
  | .seek T => 2*k+2 ≤ s.length ∧ Chase G k (through A (2*k+2)) s T
  | .sim f z => 2*k+2 ≤ s.length ∧ down z = s ∧ z ∈ A.val ∧
      Backup G S k (through A (2*k+2)) f z

private theorem forgetBlock (s : List M) (a b : M) (P : PT M) (r : Tag M) (v : Hist) :
    down (s.map plain ++ [(a,Tag.offer P),(b,r)] ++ v) = (s ++ [a,b]) ++ down v := by
  simp only [down,List.map_append,List.map_cons,List.map_nil]
  rw [show (s.map plain).map Prod.fst = s from flat s]

variable {A : Strategies S .II}
private theorem recover (L : S.tree.val = {s | Legal G F k s})
    {t : List M} (hit : Hit k (through A.val (2*k+2)) t) :
    ∃ z, Valid G S k A.val t (.sim true z) := by
  obtain ⟨s,a,b,P,u,len,hz,rfl⟩ := hit
  let z := s.map plain ++ [(a,Tag.offer P),(b,Tag.exit u)]
  have hz' : z ∈ A.val.val := hz.1
  obtain ⟨x,hx,ex⟩ := C06_01.extend A.property.1.2.2.1 hz'
  have pref := initial_prefix x (Nat.le_add_right z.length u.length)
  rw [ex] at pref
  obtain ⟨v,ev⟩ := pref
  have lv : v.length = u.length := by
    have := congrArg List.length ev
    simpa using this
  have hv := hx (z.length + u.length)
  rw [← ev] at hv
  have hl := (A.property.1.2.1 hv).1
  rw [L] at hl
  obtain ⟨hr,_,hf,ho⟩ := decode len hl
  have eu : down v = u := by
    rcases hf with h|h
    · exact h.eq_of_length (by simp [down,lv])
    · exact (h.eq_of_length (by simp [down,lv])).symm
  refine ⟨z ++ v,by simp [len],(forgetBlock ..).trans (by rw [eu]),hv,?_⟩
  rintro w hw ⟨q,rfl⟩ _ c hc
  left
  rw [L,List.append_assoc z v q] at hw
  have eq := (decode len hw).2.1
  rw [L,List.append_assoc z v q,eq,List.append_assoc z]
  rw [List.append_assoc z v q,forgetBlock] at hc
  have h := Legal.later s a b P (.exit u) (down (v ++ q) ++ [c]) len ho hr
    (by rwa [← List.append_assoc]) (.inr (by
      rw [show down (v ++ q) = down v ++ down q from List.map_append,eu]
      exact (List.prefix_append ..).trans (List.prefix_append ..)))
  rw [List.map_append] at h
  exact h

private theorem advance (L : S.tree.val = {s | Legal G F k s})
    {t : List M} {T : PT M} {a : M} (len : 2*k+2 ≤ (t ++ [a]).length)
    (cl : Clear k (through A.val (2*k+2)) t)
    (mem : t ++ [a] ∈ T.val)
    (hw : ∃ p : Subgame (test G k (through A.val (2*k+2))),
      p.val <+: t ++ [a] ∧ WinningAt (test G k (through A.val (2*k+2))) p .II T) :
    ∃ d, Valid G S k A.val (t ++ [a]) d ∧ Step (.seek T) d := by
  by_cases h : Hit k (through A.val (2*k+2)) (t ++ [a])
  · obtain ⟨z,hz⟩ := recover L h
    exact ⟨_,hz,.inl (by exact Nat.zero_lt_one)⟩
  refine ⟨.seek T,⟨len,?_,mem,hw⟩,.inr (.inl rfl)⟩
  intro s hs
  rcases shorter hs with hs|rfl
  · exact cl s hs
  · exact h

private theorem safeStart (L : S.tree.val = {s | Legal G F k s})
    {s : List M} {a : M} (len : s.length = 2*k) (hs : s.map plain ∈ A.val.val)
    (ha : s ++ [a] ∈ G.tree.val) :
    ∃ b d, Valid G S k A.val (s ++ [a] ++ [b]) d ∧ Step .wait d ∧
      s ++ [a] ++ [b] ∈ G.tree.val := by
  let D := through A.val (2*k+2)
  let H := test G k D
  let p : Subgame H := ⟨s ++ [a],ha⟩
  rcases OpenGame.dichotomy H .II (testOpen G k D) p with ⟨T,hT⟩|⟨P,U,hP,_,_,avoid,full⟩
  · obtain ⟨b,hb⟩ := hT.1.1.2.2.1 _ hT.1.1.1
    have cl : Clear k D (s ++ [a]) := by
      rintro t ht ⟨u,c,d,Q,w,lu,_,rfl⟩
      have := ht.length_le
      simp [len,lu] at this
    obtain ⟨d,hd,e⟩ := advance (A := A) (t := s ++ [a]) (a := b) L
      (by simp [len]) cl hb ⟨p,List.prefix_append ..,hT⟩
    refine ⟨b,d,hd,.inl ?_,(hT.1.1.2.1 hb).1⟩
    rcases e with e|rfl|⟨_,_,_,e,_⟩
    · exact lt_trans e (by simp [Mode.rank])
    · simp [Mode.rank]
    · contradiction
  have clear (t) (ht : t ∈ P.val) : Clear k D t := by
    intro w hw hit
    obtain ⟨x,hx,ex⟩ := C06_01.extend hP.2.2.1 (P.property hw ht)
    exact (avoid x hx).2 ⟨w.length,by rwa [ex]⟩
  have ho : Offer G (s ++ [a]) P := ⟨ha,hP⟩
  have offered := A.property.1.2.2.2 _ hs List.nil_prefix (by simp [turn,len])
    (a,Tag.offer P) (by rw [L]; exact Legal.offered s a P len ho)
  obtain ⟨⟨b,r⟩,hb⟩ := A.property.1.2.2.1 _ offered
  rw [List.append_assoc] at hb
  have l := (A.property.1.2.1 hb).1
  rw [L] at l
  have hr := (decode (v := []) (b := b) (r := r) len (by simpa using l)).1
  cases hr with
  | exit u _ mem =>
    exact (clear _ mem _ (List.prefix_refl _) ⟨s,a,b,P,u,len,⟨hb,by simp [len]⟩,rfl⟩).elim
  | safe Q root sub _ _ _ keep =>
    let z := s.map plain ++ [(a,Tag.offer P),(b,Tag.safe Q)]
    have base := (hP.2.1 (sub root)).1
    simp only [List.append_assoc,List.singleton_append]
    refine ⟨b,.sim false z,⟨by simp [len],by simp [z,down,List.map_map,Function.comp_def,plain],
      hb,?_⟩,.inl (by simp [Mode.rank]),base⟩
    rintro w hw ⟨q,rfl⟩ ht c hc
    rw [L] at hw
    obtain ⟨_,eq,hq,_⟩ := decode len hw
    rw [forgetBlock] at ht hc ⊢
    by_cases m : (s ++ [a,b]) ++ down q ++ [c] ∈ P.val
    · left
      have hh := keep _ hq (List.prefix_append ..) ht c m
      rw [L,eq,List.append_assoc z]
      rw [List.append_assoc (s ++ [a,b])] at hh hc
      have v := Legal.later s a b P (.safe Q) (down q ++ [c]) len ho
        (decode len hw).1 hc hh
      rw [List.map_append] at v
      exact v
    · right
      refine ⟨rfl,clear _ (sub hq),hc,Classical.byContradiction fun no => m ?_⟩
      have ep : s ++ [a] <+: s ++ [a,b] := ⟨[b],by simp⟩
      exact (full _ (sub hq) (ep.trans (List.prefix_append ..)) c hc).mpr no

variable {π : Projection k S G}
private theorem projectNode (π : Projection k S G)
    (proj : ∀ s, (π.project s).val = down s.val)
    {z : Hist} (h : z ∈ A.val.val) : down z ∈ G.tree.val := by
  let t : Subgame S := ⟨z,(A.property.1.2.1 h).1⟩
  exact proj t ▸ (π.project t).property

private def Next (G : Game M) (S : Game (Move M)) (k : ℕ) (A : Tr)
    (s : List M) (d : Mode M) (a : M) (e : Mode M) :=
  s ++ [a] ∈ G.tree.val ∧ Valid G S k A (s ++ [a]) e ∧ Step d e

private theorem total (L : S.tree.val = {s | Legal G F k s})
    (proj : ∀ s, (π.project s).val = down s.val)
    {s : List M} {d : Mode M} (hs : s ∈ G.tree.val) (hd : Valid G S k A.val s d)
    (c : M) (hc : s ++ [c] ∈ G.tree.val) :
    ∃ a e, Next G S k A.val s d a e ∧ (turn s ≠ .II → a = c) := by
  cases d with
  | pre =>
    obtain ⟨len,h⟩ := hd
    by_cases eq : s.length = 2*k
    · exact ⟨c,.wait,⟨hc,⟨s,c,eq,rfl,h⟩,.inl (by simp [Mode.rank])⟩,fun _ => rfl⟩
    have ex : ∃ a, (s ++ [a]).map plain ∈ A.val.val ∧ (turn s ≠ .II → a = c) := by
      by_cases ht : turn s ≠ .II
      · refine ⟨c,?_,fun _ => rfl⟩
        rw [List.map_append]
        apply A.property.1.2.2.2 _ h List.nil_prefix (by simpa [turn] using ht) (plain c)
        rw [L]
        simpa using Legal.early (k := k) (F := F) (s ++ [c]) hc (by simp; omega)
      obtain ⟨m,hm⟩ := A.property.1.2.2.1 _ h
      have l := (A.property.1.2.1 hm).1
      rw [L] at l
      have e := earlyForm l (by simp; omega)
      rw [e] at hm
      rw [show down (s.map plain ++ [m]) = s ++ [m.1] by
        simp [down,List.map_map,Function.comp_def,plain]] at hm
      exact ⟨_,hm,fun i => (ht i).elim⟩
    obtain ⟨a,ha,u⟩ := ex
    have m := projectNode π proj (A := A) ha
    rw [flat] at m
    exact ⟨a,.pre,⟨m,⟨by simp; omega,ha⟩,.inr (.inl rfl)⟩,u⟩
  | wait =>
    obtain ⟨t,a,l,rfl,h⟩ := hd
    obtain ⟨b,e,v,j,m⟩ := safeStart (A := A) L l h hs
    exact ⟨b,e,⟨m,v,j⟩,by simp [turn,l]⟩
  | seek T =>
    obtain ⟨len,cl,m,p,hp,w⟩ := hd
    have ex : ∃ a, s ++ [a] ∈ T.val ∧ (turn s ≠ .II → a = c) := by
      by_cases ht : turn s ≠ .II
      · exact ⟨c,w.1.1.2.2.2 _ m hp ht c hc,fun _ => rfl⟩
      obtain ⟨a,h⟩ := w.1.1.2.2.1 _ m
      exact ⟨a,h,fun i => (ht i).elim⟩
    obtain ⟨a,h,u⟩ := ex
    obtain ⟨e,v,j⟩ := advance (A := A) L (by simp; omega) cl h
      ⟨p,hp.trans (List.prefix_append ..),w⟩
    exact ⟨a,e,⟨(w.1.1.2.1 h).1,v,j⟩,u⟩
  | sim f z =>
    obtain ⟨len,rfl,h,bk⟩ := hd
    have go (m : Move M) (hm : z ++ [m] ∈ A.val.val) :
        Next G S k A.val (down z) (.sim f z) m.1 (.sim f (z ++ [m])) := by
      have e : down (z ++ [m]) = down z ++ [m.1] := by simp [down]
      refine ⟨e ▸ projectNode π proj (A := A) hm,⟨by simp only [List.length_append,List.length_singleton]; omega,e,hm,?_⟩,
        .inr (.inr ⟨f,z,_,rfl,rfl,List.prefix_append ..⟩)⟩
      exact fun w hw p => bk w hw ((List.prefix_append ..).trans p)
    by_cases ht : turn (down z) = .II
    · obtain ⟨m,hm⟩ := A.property.1.2.2.1 _ h
      exact ⟨_,_,go m hm,fun i => (i ht).elim⟩
    have hi : turn (down z) = .I := by cases e : turn (down z) <;> simp_all only [not_true_eq_false]
    rcases bk _ (A.property.1.2.1 h).1 (List.prefix_refl _) hi c hc with m|⟨rfl,cl,u,T,w⟩
    · exact ⟨_,_,go (plain c) (A.property.1.2.2.2 _ h List.nil_prefix
        (by simpa [turn,down] using ht) _ m),fun _ => rfl⟩
    obtain ⟨e,v,j⟩ := advance (A := A) (t := down z) (a := c) L (by simp only [List.length_append,List.length_singleton]; omega)
      cl w.1.1.1 ⟨⟨_,u⟩,List.prefix_refl _,w⟩
    refine ⟨c,e,⟨hc,v,.inl ?_⟩,fun _ => rfl⟩
    rcases j with j|rfl|⟨_,_,_,j,_⟩
    · exact lt_trans j (by simp [Mode.rank])
    · simp [Mode.rank]
    · contradiction

private theorem restrictEq {U V : Tr} {m n : ℕ} (e : through U m = through V m)
    (l : n ≤ m) : through U n = through V n := by
  apply Subtype.ext
  ext z
  have h : z ∈ (through U m).val ↔ z ∈ (through V m).val := by rw [e]
  exact ⟨fun k => ⟨(h.mp ⟨k.1,k.2.trans l⟩).1,k.2⟩,
    fun k => ⟨(h.mpr ⟨k.1,k.2.trans l⟩).1,k.2⟩⟩

private theorem validMono {U V : Tr} {s : List M} {d : Mode M}
    (e : through U s.length = through V s.length) (h : Valid G S k U s d) :
    Valid G S k V s d := by
  have mem (z : Hist) (hz : z ∈ U.val) (l : z.length ≤ s.length) : z ∈ V.val := by
    have m : z ∈ (through U s.length).val := ⟨hz,l⟩
    rw [e] at m
    exact m.1
  cases d with
  | pre => exact ⟨h.1,mem _ h.2 (by simp)⟩
  | wait =>
    obtain ⟨t,a,l,rfl,m⟩ := h
    exact ⟨_,_,l,rfl,mem _ m (by simp)⟩
  | seek T => exact ⟨h.1,restrictEq e h.1 ▸ h.2⟩
  | sim f z =>
    exact ⟨h.1,h.2.1,mem _ h.2.2.1 (by rw [← h.2.1]; simp [down]),
      restrictEq e h.1 ▸ h.2.2.2⟩

noncomputable section
open Classical
private def pick {X : Type u} (x : X) (P : X → Prop) :=
  if h : ∃ y, P y then h.choose else x

private theorem picked {X : Type u} (x : X) {P : X → Prop} (h : ∃ y, P y) :
    P (pick x P) := by rw [pick,dite_eq_left h]; exact h.choose_spec

variable (G S k)
private def state (U : Tr) (s : List M) : Mode M :=
  s.reverseRecOn (motive := fun _ => Mode M) .pre
    fun t a d => pick .pre (Next G S k U t d a)

private theorem stateAdd (U : Tr) (s : List M) (a : M) :
    state G S k U (s ++ [a]) =
      pick .pre (Next G S k U s (state G S k U s) a) := by simp [state]

private def options (U : Tr) (s : List M) (a : M) :=
  ∃ e, Next G S k U s (state G S k U s) a e

private def rule (U : Tr) (s : List M) (a : M) :=
  options G S k U s a ∧
    (turn s = .II → a = pick (G.pruned [] G.root).choose (options G S k U s))

private def sendTree (U : Tr) : PT M :=
  ⟨{t | ∀ s a, s ++ [a] <+: t → rule G S k U s a},
    fun _ _ h p s a l => p s a (l.trans h)⟩

variable {G S k}
private theorem add {U : Tr} {s : List M} {a : M}
    (m : s ∈ (sendTree G S k U).val) (r : rule G S k U s a) :
    s ++ [a] ∈ (sendTree G S k U).val := by
  intro t b p
  rcases shorter p with p|p
  · exact m t b p
  have l := congrArg List.length p
  simp at l
  obtain ⟨rfl,rfl⟩ := (List.append_inj p l).imp_right List.singleton_inj.mp
  exact r

private theorem transition {U : Tr} {s : List M} {a : M}
    (m : s ++ [a] ∈ (sendTree G S k U).val) :
    Next G S k U s (state G S k U s) a (state G S k U (s ++ [a])) := by
  rw [stateAdd]
  exact picked _ (m s a (List.prefix_refl _)).1

private theorem invariant {s : List M} (m : s ∈ (sendTree G S k A.val).val) :
    s ∈ G.tree.val ∧ Valid G S k A.val s (state G S k A.val s) := by
  induction s using List.reverseRecOn with
  | nil =>
    simp only [state,List.reverseRecOn_nil]
    exact ⟨G.root,Nat.zero_le _,A.property.1.1⟩
  | append_singleton s a _ => exact ⟨(transition m).1,(transition m).2.1⟩

private theorem strategy (L : S.tree.val = {s | Legal G F k s})
    (proj : ∀ s, (π.project s).val = down s.val) (A : Strategies S .II) :
    Strategy G .II (sendTree G S k A.val) := by
  have ex (s) (m : s ∈ (sendTree G S k A.val).val) (c) (hc : s ++ [c] ∈ G.tree.val) :
      ∃ a, options G S k A.val s a ∧ (turn s ≠ .II → a = c) := by
    obtain ⟨h,v⟩ := invariant (A := A) m
    obtain ⟨a,e,t,u⟩ := total (A := A) L proj h v c hc
    exact ⟨a,⟨e,t⟩,u⟩
  have prune : Pruned (sendTree G S k A.val) := by
    intro s m
    obtain ⟨c,hc⟩ := G.pruned _ (invariant (A := A) m).1
    obtain ⟨a,h,_⟩ := ex s m c hc
    exact ⟨_,add m ⟨picked _ (show ∃ b, options G S k A.val s b from ⟨a,h⟩),fun _ => rfl⟩⟩
  rw [strategy_iff]
  refine ⟨?_,fun _ m => (invariant (A := A) m).1,prune,?_,?_⟩
  · intro s a h
    have := h.length_le
    simp at this
  · intro s m ht c hc
    obtain ⟨a,h,u⟩ := ex s m c hc
    rw [← u ht]
    exact add m ⟨h,fun i => (ht i).elim⟩
  · intro s m ht
    obtain ⟨a,h⟩ := prune s m
    exact ⟨a,h,fun b hb => ((hb s b (List.prefix_refl _)).2 ht).trans
      ((h s a (List.prefix_refl _)).2 ht).symm⟩

variable (G S k)
private theorem nextEq {U V : Tr} {s : List M} (d : Mode M)
    (e : through U (s.length+1) = through V (s.length+1)) :
    Next G S k U s d = Next G S k V s d := by
  funext a f
  have h : through U (s ++ [a]).length = through V (s ++ [a]).length := by simpa
  exact propext ⟨fun m => ⟨m.1,validMono h m.2.1,m.2.2⟩,
    fun m => ⟨m.1,validMono h.symm m.2.1,m.2.2⟩⟩

private theorem stateEq {U V : Tr} {s : List M} (e : through U s.length = through V s.length) :
    state G S k U s = state G S k V s := by
  induction s using List.reverseRecOn with
  | nil => simp [state]
  | append_singleton s a ih =>
    simp only [List.length_append,List.length_singleton] at e
    rw [stateAdd,stateAdd,ih (restrictEq e (Nat.le_succ _)),nextEq G S k _ e]

private theorem finiteInfo {U V : Tr} {m : ℕ} (e : through U m = through V m) :
    through (sendTree G S k U) m = through (sendTree G S k V) m := by
  have eq (t : List M) (l : t.length ≤ m) :
      t ∈ (sendTree G S k U).val ↔ t ∈ (sendTree G S k V).val := by
    have r (s : List M) (a : M) (p : s ++ [a] <+: t) :
        rule G S k U s a = rule G S k V s a := by
      have len := p.length_le.trans l
      simp only [List.length_append,List.length_singleton] at len
      unfold rule options
      rw [stateEq G S k (s := s) (restrictEq e (by omega)),nextEq G S k _ (restrictEq e len)]
    exact ⟨fun h s a p => (r s a p).mp (h s a p),fun h s a p => (r s a p).mpr (h s a p)⟩
  apply Subtype.ext
  ext t
  exact ⟨fun h => ⟨(eq t h.2).mp h.1,h.2⟩,fun h => ⟨(eq t h.2).mpr h.1,h.2⟩⟩

variable {G S k}
private theorem earlyMem {s : List M} (len : s.length ≤ 2*k)
    (h : s ∈ (sendTree G S k A.val).val) : s.map plain ∈ A.val.val := by
  have v := (invariant (A := A) h).2
  generalize state G S k A.val s = d at v
  cases d with
  | pre => exact v.2
  | wait =>
    obtain ⟨t,a,l,rfl,_⟩ := v
    simp [l] at len
  | seek | sim => have := v.1; omega

private theorem earlyRev (L : S.tree.val = {s | Legal G F k s})
    (proj : ∀ s, (π.project s).val = down s.val)
    {s : List M} (len : s.length ≤ 2*k) (h : s.map plain ∈ A.val.val) :
    s ∈ (sendTree G S k A.val).val := by
  have st := (strategy_iff ..).mp (strategy L proj A)
  induction s using List.reverseRecOn with
  | nil => exact st.1
  | append_singleton s a ih =>
    have m := projectNode π proj (A := A) h
    rw [flat] at m
    simp only [List.length_append,List.length_singleton] at len
    rw [List.map_append] at h
    have hs := A.val.property (List.prefix_append ..) h
    have t := ih (by omega) hs
    by_cases e : turn s = .II
    · obtain ⟨b,hb⟩ := st.2.2.1 s t
      have ha := earlyMem (A := A) (by simpa using len : (s ++ [b]).length ≤ 2*k) hb
      rw [List.map_append] at ha
      have u := A.property.2 _ hs List.nil_prefix (by simpa [turn] using e)
      have ab : a = b := congrArg Prod.fst (u.unique (y₁ := plain a) (y₂ := plain b) h ha)
      rwa [ab]
    exact st.2.2.2.1 _ t e a m

/-- Read a single infinite history from the increasing reconstructed histories. -/
private theorem glue {N : ℕ} (y : ℕ → M) (z : ℕ → Hist)
    (mem : ∀ i, z i ∈ A.val.val) (eq : ∀ i, down (z i) = initial y (N+i))
    (step : ∀ i, z i <+: z (i+1)) :
    ∃ x ∈ body A.val, ∀ n, down (initial x n) = initial y n := by
  have len (i) : (z i).length = N+i := by
    simpa [down] using congrArg List.length (eq i)
  have mono {i j : ℕ} (h : i ≤ j) : z i <+: z j := by
    induction j,h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ j _ ih => exact ih.trans (step j)
  let x := fun i => (z (i+1))[i]'(by rw [len]; omega)
  have pref (n) : initial x n <+: z n := by
    refine List.prefix_iff_getElem.mpr ⟨by rw [length_initial,len];omega,?_⟩
    intro i hi
    have l := hi
    rw [length_initial] at l
    simp only [initial,List.getElem_ofFn]
    exact (mono (Nat.succ_le_of_lt l)).getElem (by rw [len]; omega)
  refine ⟨x,fun n => A.val.property (pref n) (mem n),fun n => ?_⟩
  have p : down (initial x n) <+: initial y (N+n) := by
    rw [← eq]
    exact (pref n).map Prod.fst
  exact (List.prefix_of_prefix_length_le p (initial_prefix y (Nat.le_add_left n N))
    (by simp [down])).eq_of_length (by simp [down])

private theorem liftRun (y : ℕ → M) (hy : y ∈ body (sendTree G S k A.val)) :
    ∃ x ∈ body A.val, ∀ n, down (initial x n) = initial y n := by
  let d := fun i => state G S k A.val (initial y i)
  have val (i) : Valid G S k A.val (initial y i) (d i) := (invariant (A := A) (hy i)).2
  have step (i) : Step (d i) (d (i+1)) := by
    have h := hy (i+1)
    rw [snoc] at h
    unfold d
    rw [snoc]
    exact (transition h).2.2
  have ex : ∃ r, ∃ i ≥ 2*k+2, (d i).rank = r := ⟨_,2*k+2,le_rfl,rfl⟩
  obtain ⟨N,lN,hN⟩ := Nat.find_spec ex
  have fixed (i) (li : N ≤ i) :
      (d i).rank = Nat.find ex ∧
      (d (i+1) = d i ∨ ∃ f z w, d i = .sim f z ∧ d (i+1) = .sim f w ∧ z <+: w) := by
    have stable (j) (lj : N ≤ j) (hj : (d j).rank = Nat.find ex) :=
      (step j).resolve_left (not_lt_of_ge
        (hj.symm ▸ Nat.find_min' ex ⟨j+1,by omega,rfl⟩ :
          (d j).rank ≤ (d (j+1)).rank))
    induction i,li using Nat.le_induction with
    | base => exact ⟨hN,stable N le_rfl hN⟩
    | succ i hi ih =>
      have e : (d (i+1)).rank = Nat.find ex := by
        rcases ih.2 with e|⟨f,z,w,u,v,_⟩
        · rw [e,ih.1]
        · rw [v,← ih.1,u]; cases f <;> rfl
      exact ⟨e,stable _ (by omega) e⟩
  have vn := val N
  cases h : d N with
  | pre =>
    rw [h] at vn
    have := vn.1
    rw [length_initial] at this
    omega
  | wait =>
    rw [h] at vn
    obtain ⟨t,a,l,e,_⟩ := vn
    have := congrArg List.length e
    simp [l] at this
    omega
  | seek T =>
    have stays (i) (hi : N ≤ i) : d i = .seek T := by
      induction i,hi using Nat.le_induction with
      | base => exact h
      | succ i hi ih =>
        rcases (fixed i hi).2 with e|⟨_,_,_,e,_⟩
        · exact e.trans ih
        · rw [ih] at e; contradiction
    have v (i) (hi : N ≤ i) : Chase G k (through A.val (2*k+2)) (initial y i) T := by
      have a := val i
      rw [stays i hi] at a
      exact a.2
    obtain ⟨p,_,w⟩ := (v N le_rfl).2.2
    have byT : y ∈ body T := fun n =>
      T.property (initial_prefix y (Nat.le_add_left n N)) (v (N+n) (by omega)).2.1
    exact (w.2 y byT ⟨fun n => (invariant (A := A) (hy n)).1,by
      rintro ⟨i,hit⟩
      exact (v (N+i) (by omega)).1 _ (initial_prefix y (by omega)) hit⟩).elim
  | sim f z =>
    have path (i : ℕ) : ∃ w, d (N+i) = .sim f w := by
      induction i with
      | zero => exact ⟨z,h⟩
      | succ i ih =>
        obtain ⟨w,hw⟩ := ih
        rcases (fixed (N+i) (by omega)).2 with e|⟨g,u,v,e,r,_⟩
        · exact ⟨w,e.trans hw⟩
        · rw [hw] at e
          cases e
          exact ⟨v,r⟩
    choose Z hZ using path
    have info (i) : down (Z i) = initial y (N+i) ∧ Z i ∈ A.val.val := by
      have v := val (N+i)
      rw [hZ] at v
      exact ⟨v.2.1,v.2.2.1⟩
    apply glue (A := A) (N := N) y Z (fun i => (info i).2) (fun i => (info i).1)
    intro i
    have e := (fixed (N+i) (by omega)).2
    rw [Nat.add_assoc,hZ,hZ] at e
    rcases e with e|⟨g,u,v,e,r,p⟩
    · rw [Mode.sim.inj e |>.2]
    · cases e; cases r; exact p

theorem transfer_conditional : Expected.transfer.{u} := by
  intro M G F k S π L proj
  refine ⟨⟨fun A => ⟨sendTree G S k A.val,strategy L proj A⟩,?_,?_,?_⟩⟩
  · intro A s len
    have legal : Legal G F k s.val := (show S.tree.val ⊆ {s | Legal G F k s} from L.le) s.property
    have e := earlyForm legal len
    rw [proj]
    change down s.val ∈ (sendTree G S k A.val).val ↔ s.val ∈ A.val.val
    have l : (down s.val).length ≤ 2*k := by simpa [down]
    exact ⟨fun h => e.symm ▸ earlyMem (A := A) l h,
      fun h => earlyRev (A := A) L proj l (e ▸ h)⟩
  · intro m A B e
    exact finiteInfo G S k e
  · intro A y hy
    obtain ⟨x,hx,eq⟩ := liftRun (A := A) (G := G) (k := k) y hy
    exact ⟨x,hx,fun n => ⟨(A.property.1.2.1 (hx n)).1,(proj _).trans (eq n)⟩⟩

end
end PC2D1.FND06.TransferII

universe v8_closure_dc1a1642e387499d_u0
theorem _root_.«PC2D1».«FND06».«TransferII».«transfer» : _root_.«PC2D1».«FND06».«TransferII».«Expected».«transfer».{v8_closure_dc1a1642e387499d_u0} :=
  @_root_.«PC2D1».«FND06».«TransferII».«transfer_conditional».{v8_closure_dc1a1642e387499d_u0}
