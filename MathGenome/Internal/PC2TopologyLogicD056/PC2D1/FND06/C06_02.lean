import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_01
import Batteries.Tactic.OpenPrivate
universe u
namespace PC2D1.FND06.OpenGame
open GameRules FND05.SequenceTrees
open scoped List
open C06_01 (snoc)
open private initial_prefix from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
section
variable {A : Type u} {G : Game A} {P : Player} {p : Subgame G}
local notation "Tr" => FND05.SequenceTrees.Tree A

private theorem shorter {s t : List A} {a : A} (h : s <+: t ++ [a]) :
    s <+: t ∨ s = t ++ [a] := by
  by_cases k : s.length ≤ t.length
  · exact .inl (List.prefix_of_prefix_length_le h (List.prefix_append ..) k)
  have l := h.length_le
  simp at l
  exact .inr (h.eq_of_length (by simp; omega))

private theorem past {s : List A} (h : s <+: p.val) (ne : s ≠ p.val) :
    ∃ a, s ++ [a] <+: p.val := by
  obtain ⟨l,e⟩ := h
  cases l with
  | nil => simp at e; exact (ne e).elim
  | cons a l => exact ⟨a,l,by simp [e]⟩

private theorem thin {Q : Tr} (h : QuasistrategyAt G p P Q) :
    ∃ S, StrategyAt G p P S ∧ S.val ⊆ Q.val := by
  classical
  choose f hf using h.2.2.1
  let S : Tr := ⟨{t | t ∈ Q.val ∧ ∀ s (hs : s ∈ Q.val) a, s ++ [a] <+: t →
      p.val <+: s → turn s = P → a = f s hs},
    fun _ _ k u => ⟨Q.property k u.1,fun s hs a e => u.2 s hs a (e.trans k)⟩⟩
  have root : p.val ∈ S.val := by
    refine ⟨h.1,?_⟩
    intro s _ a k l
    have i := k.length_le
    have j := l.length_le
    simp at i
    omega
  have add (s) (hs : s ∈ S.val) (a) (ha : s ++ [a] ∈ Q.val)
      (e : turn s = P → a = f s hs.1) : s ++ [a] ∈ S.val := by
    refine ⟨ha,?_⟩
    intro t ht b k l m
    rcases shorter k with k|k
    · exact hs.2 t ht b k l m
    have len := congrArg List.length k
    simp at len
    obtain ⟨rfl,rfl⟩ := List.append_inj k len |>.imp_right List.singleton_inj.mp
    exact e m
  exact ⟨S,⟨⟨root,fun _ hs => h.2.1 hs.1,fun s hs =>
    ⟨_,add s hs _ (hf s hs.1) (fun _ => rfl)⟩,fun s hs l m a ha =>
    add s hs a (h.2.2.2 s hs.1 l m a ha) (fun e => (m e).elim)⟩,
    fun s hs l m => ⟨_,add s hs _ (hf s hs.1) (fun _ => rfl),
      fun a ha => ha.2 s hs.1 a (List.prefix_refl _) l m⟩⟩,fun _ hs => hs.1⟩

private def Can (G : Game A) (P : Player) (s : List A) :=
  ∃ h : s ∈ G.tree.val, ∃ S, WinningAt G ⟨s,h⟩ P S

private theorem graft (D : Set A) (ne : D.Nonempty)
    (all : turn p.val ≠ P → ∀ a, p.val ++ [a] ∈ G.tree.val → a ∈ D)
    (one : turn p.val = P → D.Subsingleton)
    (win : ∀ a ∈ D, Can G P (p.val ++ [a])) : Can G P p.val := by
  classical
  unfold Can at win
  choose legal S h using win
  let T : Tr := ⟨{s | ∃ a, ∃ ha : a ∈ D, s ∈ (S a ha).val},by
    rintro s t k ⟨a,ha,u⟩
    exact ⟨a,ha,(S a ha).property k u⟩⟩
  have root (a) (ha : a ∈ D) : p.val ++ [a] ∈ T.val :=
    ⟨a,ha,(h a ha).1.1.1⟩
  have loc (a) (ha : a ∈ D) (s) (k : p.val ++ [a] <+: s) (hs : s ∈ T.val) :
      s ∈ (S a ha).val := by
    obtain ⟨b,hb,v⟩ := hs
    have e : p.val ++ [a] <+: p.val ++ [b] := by
      rcases ((h b hb).1.1.2.1 v).2 with l|l
      · exact k.trans l
      · exact List.prefix_of_prefix_length_le k l (by simp)
    have eq : a = b := by simpa using e.eq_of_length (by simp)
    subst b
    exact v
  have splitAt (s) (hs : s ∈ T.val) (k : p.val <+: s) :
      s = p.val ∨ ∃ a ∈ D, p.val ++ [a] <+: s := by
    obtain ⟨a,ha,v⟩ := hs
    rcases ((h a ha).1.1.2.1 v).2 with l|l
    · rcases shorter (show s <+: p.val ++ [a] from l) with l|l
      · exact .inl (l.eq_of_length (Nat.le_antisymm l.length_le k.length_le))
      · exact .inr ⟨a,ha,l ▸ List.prefix_refl _⟩
    · exact .inr ⟨a,ha,l⟩
  obtain ⟨a,ha⟩ := ne
  refine ⟨p.property,T,⟨⟨T.property (List.prefix_append ..) (root a ha),?_,?_,?_⟩,?_⟩,?_⟩
  · rintro s ⟨b,hb,v⟩
    have u := (h b hb).1.1.2.1 v
    refine ⟨u.1,?_⟩
    rcases u.2 with l|l
    · exact List.prefix_or_prefix_of_prefix l (List.prefix_append p.val [b])
    · exact .inr ((List.prefix_append ..).trans l)
  · rintro s ⟨b,hb,v⟩
    obtain ⟨c,k⟩ := (h b hb).1.1.2.2.1 s v
    exact ⟨c,b,hb,k⟩
  · intro s hs k m c hc
    rcases splitAt s hs k with rfl|⟨b,hb,l⟩
    · exact root c (all m c hc)
    · exact ⟨b,hb,(h b hb).1.1.2.2.2 s (loc b hb s l hs) l m c hc⟩
  · intro s hs k m
    rcases splitAt s hs k with rfl|⟨b,hb,l⟩
    · refine ⟨a,root a ha,?_⟩
      intro c hc
      rcases splitAt _ hc (List.prefix_append ..) with e|⟨b,hb,l⟩
      · have := congrArg List.length e
        simp at this
      · have e : b = c := by simpa using l.eq_of_length (by simp)
        exact e.symm.trans (one m hb ha)
    · obtain ⟨c,v,u⟩ := (h b hb).1.2 s (loc b hb s l hs) l m
      exact ⟨c,⟨b,hb,v⟩,fun d hd => u d (loc b hb _ (l.trans (List.prefix_append ..)) hd)⟩
  · intro x hx
    have k : p.val <+: initial x (p.val.length+1) := by
      obtain ⟨b,hb,v⟩ := hx (p.val.length+1)
      have u := ((h b hb).1.1.2.1 v).2
      have l : p.val ++ [b] <+: initial x (p.val.length+1) := by
        rcases u with l|l
        · rw [show initial x _ = p.val ++ [b] from l.eq_of_length (by simp)]
        · exact l
      exact (List.prefix_append ..).trans l
    rcases splitAt _ (hx _) k with e|⟨b,hb,l⟩
    · have := congrArg List.length e
      simp at this
    apply (h b hb).2 x
    intro n
    rcases le_total n (p.val.length+1) with i|i
    · exact (S b hb).property (initial_prefix x i) (loc b hb _ l (hx _))
    · exact loc b hb _ (l.trans (initial_prefix x i)) (hx _)

private theorem cert (h : ∀ x ∈ body G.tree, x ∈ cylinder p.val → Wins G P x) :
    Can G P p.val := by
  have q : QuasistrategyAt G p P (subgameTree G p) := by
    refine ⟨⟨p.property,.inl (List.prefix_refl _)⟩,Set.Subset.rfl,?_,
      fun s _ l _ a ha => ⟨ha,.inr (l.trans (List.prefix_append ..))⟩⟩
    intro s hs
    by_cases k : p.val <+: s
    · obtain ⟨a,ha⟩ := G.pruned s hs.1
      exact ⟨a,ha,.inr (k.trans (List.prefix_append ..))⟩
    obtain ⟨a,l⟩ := past (p := p) (hs.2.resolve_right k) (by rintro rfl; exact k (List.prefix_refl _))
    exact ⟨a,G.tree.property l p.property,.inl l⟩
  obtain ⟨S,v,u⟩ := thin q
  refine ⟨p.property,S,v,fun x hx => ?_⟩
  have l : x ∈ body (subgameTree G p) := fun n => u (hx n)
  rw [body_subgame] at l
  exact h x l.1 l.2

theorem dichotomy : Expected.dichotomy.{u} := by
  classical
  intro A G P op p
  by_cases c : Can G P p.val
  · obtain ⟨_,h⟩ := c
    exact .inl h
  right
  let Q : FND05.SequenceTrees.Tree A := ⟨{s | s ∈ (subgameTree G p).val ∧
    ∀ t, p.val <+: t → t <+: s → ¬ Can G P t},
    fun _ _ k h => ⟨(subgameTree G p).property k h.1,fun t l m => h.2 t l (m.trans k)⟩⟩
  have root : p.val ∈ Q.val := by
    refine ⟨⟨p.property,.inl (List.prefix_refl _)⟩,?_⟩
    intro t l m
    rwa [m.eq_of_length (Nat.le_antisymm m.length_le l.length_le)]
  have add (s) (hs : s ∈ Q.val) (l : p.val <+: s) (a) (ha : s ++ [a] ∈ G.tree.val) :
      s ++ [a] ∈ Q.val ↔ ¬ Can G P (s ++ [a]) := by
    have k := l.trans (List.prefix_append s [a])
    refine ⟨fun h => h.2 _ k (List.prefix_refl _),fun h => ⟨⟨ha,.inr k⟩,?_⟩⟩
    intro t m n
    rcases shorter n with n|rfl
    · exact hs.2 t m n
    · exact h
  have keep (s) (hs : s ∈ Q.val) (l : p.val <+: s) (e : turn s = P)
      (a) (ha : s ++ [a] ∈ G.tree.val) : s ++ [a] ∈ Q.val := by
    apply (add s hs l a ha).mpr
    intro hw
    exact hs.2 s l (List.prefix_refl _) (graft (p := ⟨s,hs.1.1⟩) {a} ⟨a,rfl⟩
      (fun k => (k e).elim) (fun _ => Set.subsingleton_singleton)
      (by rintro b (rfl : b = a); exact hw))
  have q : QuasistrategyAt G p (opponent P) Q := by
    refine ⟨root,fun _ h => h.1,?_,fun s hs l e => keep s hs l (by
      cases P <;> cases k : turn s <;> first | rfl | exact (e k).elim)⟩
    intro s hs
    by_cases l : p.val <+: s
    · obtain ⟨a,ha⟩ := G.pruned s hs.1.1
      by_cases e : turn s = P
      · exact ⟨a,keep s hs l e a ha⟩
      by_contra hn
      apply hs.2 s l (List.prefix_refl _)
      apply graft (p := ⟨s,hs.1.1⟩) {b | s ++ [b] ∈ G.tree.val} ⟨a,ha⟩
        (fun _ _ u => u) (fun h => (e h).elim)
      intro b hb
      exact Classical.byContradiction fun h => hn ⟨b,(add s hs l b hb).mpr h⟩
    obtain ⟨a,k⟩ := past (p := p) (hs.1.2.resolve_right l) (by rintro rfl; exact l (List.prefix_refl _))
    exact ⟨a,Q.property k root⟩
  have win (x) (hx : x ∈ body Q) : Wins G (opponent P) x := by
    have no : ¬ Wins G P x := by
      intro w
      obtain ⟨s,k,h⟩ := op x (fun n => (hx n).1.1) w
      let n := max s.length p.val.length
      have m := hx n
      have l : p.val <+: initial x n := by
        rcases m.1.2 with r|r
        · rw [r.eq_of_length (Nat.le_antisymm r.length_le (by rw [length_initial]; exact le_max_right ..))]
        · exact r
      apply m.2 _ l (List.prefix_refl _)
      apply cert (p := ⟨_,m.1.1⟩)
      intro y hy r
      apply h y hy
      change initial y (initial x n).length = initial x n at r
      rw [length_initial] at r
      have j := initial_prefix y (show s.length ≤ n from le_max_left ..)
      rw [r] at j
      exact (List.prefix_of_prefix_length_le j (initial_prefix x (le_max_left ..))
        (by simp)).eq_of_length (by simp) |>.trans k
    cases P <;> simpa [opponent,C06_01.other,Wins] using no
  obtain ⟨S,v,u⟩ := thin q
  refine ⟨Q,S,q,⟨v,fun x hx => win x (fun n => u (hx n))⟩,u,win,?_⟩
  intro s hs l a ha
  rw [add s hs l a ha]
  exact not_congr ⟨fun ⟨_,h⟩ => h,fun h => ⟨ha,h⟩⟩

theorem determined : Expected.determined.{u} := by
  intro A G h
  obtain ⟨P,op⟩ : ∃ P, OpenFor G P := h.elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
  rcases dichotomy G P op (start G) with h|⟨_,S,_,v,_⟩
  · exact ⟨P,h⟩
  · exact ⟨_,S,v⟩
end
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open InternalPlays.Meaning
open private satAll satEx satImp satIff satAnd satOr satNot satMem satEq satEmpty satSucc satSub satGraph satVal satRestr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
open private extSet power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut restrOn valSub voidEq nextEq closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open Recode
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {w a t b p q h f d i j s r n m k x y c z : M}
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

def beforeStageF {α : Type} (f i s : α) : Form α :=
  (Core.exist (Core.exist ((Core.mem (some none) (some (some i))) ⊓ ((Core.eval (some (some f)) (some none) none) ⊓ (Core.mem (some (some s)) none)))))

theorem beforeStageReal {α : Type} (E : M → M → Prop) (ρ : α → M) (f i s : α) :
  Core.satisfies E (beforeStageF f i s) ρ ↔ beforeStage E (ρ f) (ρ i) (ρ s) := by
  simp only [beforeStage, beforeStageF, Option.elim, satAnd, satEx, satMem, satVal]

def targetF {α : Type} (w a t b p s : α) : Form α :=
  (Core.univ ((InternalPlays.branch (some w) (some a) (some t) none).imp ((InternalPlays.cyl (some w) (some a) none (some s)).imp (InternalPlays.wins (some b) (some p) none))))

theorem targetReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a t b p s : α) :
  Core.satisfies E (targetF w a t b p s) ρ ↔ target E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) (ρ s) := by
  simp only [target, targetF, Option.elim, InternalPlays.branchReal, InternalPlays.cylReal, InternalPlays.winsReal, satAll, satImp]

def stage (E : M → M → Prop) (w a t b p f i s : M) :=
  ((target E w a t b p s) ∨ ((beforeStage E f i s) ∨ (∃ n, ((word E w a n s) ∧ (((E n p) → (∃ r, ((E r t) ∧ ((child E w n s r) ∧ (beforeStage E f i r))))) ∧ ((¬ (E n p)) → (∀ r, ((E r t) → ((child E w n s r) → (beforeStage E f i r))))))))))

def stageF {α : Type} (w a t b p f i s : α) : Form α :=
  ((targetF w a t b p s) ⊔ ((beforeStageF f i s) ⊔ (Core.exist ((InternalPlays.word (some w) (some a) none (some s)) ⊓ (((Core.mem none (some p)).imp (Core.exist ((Core.mem none (some (some t))) ⊓ ((InternalPlays.child (some (some w)) (some none) (some (some s)) none) ⊓ (beforeStageF (some (some f)) (some (some i)) none))))) ⊓ (((Core.mem none (some p)).not).imp (Core.univ ((Core.mem none (some (some t))).imp ((InternalPlays.child (some (some w)) (some none) (some (some s)) none).imp (beforeStageF (some (some f)) (some (some i)) none))))))))))

theorem stageReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a t b p f i s : α) :
  Core.satisfies E (stageF w a t b p f i s) ρ ↔ stage E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) (ρ f) (ρ i) (ρ s) := by
  simp only [stage, stageF, Option.elim, InternalPlays.childReal, InternalPlays.wordReal, beforeStageReal, satAll, satAnd, satEx, satImp, satMem, satNot, satOr, targetReal]

def stageEq (E : M → M → Prop) (w a t b p f i y : M) :=
  (∀ s, ((E s y) ↔ ((E s t) ∧ (stage E w a t b p f i s))))

def stageEqF {α : Type} (w a t b p f i y : α) : Form α :=
  (Core.univ ((Core.mem none (some y)).iff ((Core.mem none (some t)) ⊓ (stageF (some w) (some a) (some t) (some b) (some p) (some f) (some i) none))))

theorem stageEqReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a t b p f i y : α) :
  Core.satisfies E (stageEqF w a t b p f i y) ρ ↔ stageEq E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) (ρ f) (ρ i) (ρ y) := by
  simp only [stageEq, stageEqF, Option.elim, satAll, satAnd, satIff, satMem, stageReal]

private def iteration : Core.Recursion.Rule 5 :=
  stageEqF (some (some (some 0))) (some (some (some 1))) (some (some (some 2)))
    (some (some (some 3))) (some (some (some 4))) (some none) (some (some none)) none

private theorem iterationReal (w a t b p i f y : M) :
    Core.Recursion.ruleValue E iteration ![w,a,t,b,p] i f y ↔ stageEq E w a t b p f i y :=
  stageEqReal _ _ _ _ _ _ _ _ _ _

theorem stabilize : Expected.stabilize.{u} := by
  classical
  intro M _ E H w a t b p
  obtain ⟨pow,hpow⟩ := power H t
  obtain ⟨h,ord,no,_⟩ := hartogs E H pow
  have total : OrdinalRec.total E iteration ![w,a,t,b,p] := by
    intro i _ g _
    obtain ⟨y,v⟩ := cut H t (stage E w a t b p g i)
      (stageF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none)
      (![w,a,t,b,p,g,i] : Fin 7 → M) (fun _ => stageReal _ _ _ _ _ _ _ _ _ _)
    exact ⟨y,(iterationReal ..).mpr v,fun z hz =>
      extSet H fun s => (((iterationReal ..).mp hz) s).trans (v s).symm⟩
  obtain ⟨_,recurs⟩ := transfiniteRecursion.{u} iteration
  obtain ⟨f,⟨gf,sol⟩,_⟩ := (recurs E H _ total).2.1 h ord
  have eqn (i y) (hi : E i h) (hy : graphValue E f i y) : stageEq E w a t b p f i y := by
    obtain ⟨g,rg,z,hz,v⟩ := sol i hi
    have e : beforeStage E g i = beforeStage E f i := by
      funext s
      apply propext
      exact ⟨fun ⟨j,u,hj,k,l⟩ => ⟨j,u,hj,valSub (subRestr rg) k,l⟩,
        fun ⟨j,u,hj,k,l⟩ => ⟨j,u,hj,atRestr rg hj k,l⟩⟩
    rw [single gf hy hz]
    have v' := (iterationReal ..).mp v
    change ∀ s, E s z ↔ E s t ∧ step E w a t b p s (beforeStage E f i)
    rw [← e]
    exact v'
  have clash : ∃ i j d, E i h ∧ E j h ∧ E i j ∧ graphValue E f i d ∧ graphValue E f j d := by
    by_contra bad
    apply no
    refine ⟨f,gf,fun i y hy => (hpow y).mpr fun s hs =>
      ((eqn i y ((gf.1.1 i).mpr ⟨y,hy⟩) hy s).mp hs).1,?_⟩
    intro i j d v u
    have hi := (gf.1.1 i).mpr ⟨d,v⟩
    have hj := (gf.1.1 j).mpr ⟨d,u⟩
    rcases ord.2.2.2.1 i hi j hj with e|l|l
    · exact e
    · exact (bad ⟨i,j,d,hi,hj,l,v,u⟩).elim
    · exact (bad ⟨j,i,d,hj,hi,l,u,v⟩).elim
  obtain ⟨i,j,d,hi,hj,l,v,u⟩ := clash
  have e : beforeStage E f j = fun s => E s d := by
    funext s
    apply propext
    refine ⟨fun k => ?_,fun k => ⟨i,d,l,v,k⟩⟩
    obtain ⟨r,y,hr,hy,hs⟩ := k
    exact (eqn j d hj u s).mpr ⟨((eqn r y (ord.1 j hj r hr) hy s).mp hs).1,
      .inr (.inl ⟨r,y,hr,hy,hs⟩)⟩
  refine ⟨h,f,j,d,⟨ord,gf,eqn,hj,u,?_⟩,pow,hpow,no⟩
  rw [← e]
  exact eqn j d hj u

def leastMove (E : M → M → Prop) (r y x : M) :=
  ((E x y) ∧ (∀ v, ((E v y) → (¬ (graphValue E r v x)))))

def leastMoveF {α : Type} (r y x : α) : Form α :=
  ((Core.mem x y) ⊓ (Core.univ ((Core.mem none (some y)).imp ((Core.eval (some r) none (some x)).not))))

theorem leastMoveReal {α : Type} (E : M → M → Prop) (ρ : α → M) (r y x : α) :
  Core.satisfies E (leastMoveF r y x) ρ ↔ leastMove E (ρ r) (ρ y) (ρ x) := by
  simp only [leastMove, leastMoveF, Option.elim, satAll, satAnd, satImp, satMem, satNot, satVal]

def digit (E : M → M → Prop) (w U s n x : M) :=
  (∃ r, ((E r U) ∧ ((child E w n s r) ∧ (graphValue E r n x))))

def digitF {α : Type} (w U s n x : α) : Form α :=
  (Core.exist ((Core.mem none (some U)) ⊓ ((InternalPlays.child (some w) (some n) (some s) none) ⊓ (Core.eval none (some n) (some x)))))

theorem digitReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w U s n x : α) :
  Core.satisfies E (digitF w U s n x) ρ ↔ digit E (ρ w) (ρ U) (ρ s) (ρ n) (ρ x) := by
  simp only [digit, digitF, Option.elim, InternalPlays.childReal, satAnd, satEx, satMem, satVal]

def chosen (E : M → M → Prop) (w a U f s n R : M) :=
  (∃ y, ((∀ x, ((E x y) ↔ ((E x a) ∧ (digit E w U s n x)))) ∧ (∃ v, ((graphValue E f y v) ∧ (graphValue E R n v)))))

def chosenF {α : Type} (w a U f s n R : α) : Form α :=
  (Core.exist ((Core.univ ((Core.mem none (some none)).iff ((Core.mem none (some (some a))) ⊓ (digitF (some (some w)) (some (some U)) (some (some s)) (some (some n)) none)))) ⊓ (Core.exist ((Core.eval (some (some f)) (some none) none) ⊓ (Core.eval (some (some R)) (some (some n)) none)))))

theorem chosenReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a U f s n R : α) :
  Core.satisfies E (chosenF w a U f s n R) ρ ↔ chosen E (ρ w) (ρ a) (ρ U) (ρ f) (ρ s) (ρ n) (ρ R) := by
  simp only [chosen, chosenF, Option.elim, digitReal, satAll, satAnd, satEx, satIff, satMem, satVal]

def permitted (E : M → M → Prop) (w a U f R : M) :=
  (∀ s, (∀ n, ((E n w) → ((child E w n s R) → (chosen E w a U f s n R)))))

def permittedF {α : Type} (w a U f R : α) : Form α :=
  (Core.univ (Core.univ ((Core.mem none (some (some w))).imp ((InternalPlays.child (some (some w)) none (some none) (some (some R))).imp (chosenF (some (some w)) (some (some a)) (some (some U)) (some (some f)) (some none) none (some (some R)))))))

theorem permittedReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a U f R : α) :
  Core.satisfies E (permittedF w a U f R) ρ ↔ permitted E (ρ w) (ρ a) (ρ U) (ρ f) (ρ R) := by
  simp only [permitted, permittedF, Option.elim, InternalPlays.childReal, chosenReal, satAll, satImp, satMem]

theorem selector (H : modelsZF E)
    (ac : (∃ r, wellOrdersSet E a r) ∨ Core.satisfies E Core.choiceAx default) :
    ∃ f D, graphOn E f D ∧ ∀ y, incl E y a → (∃ x, E x y) → E y D ∧
      ∀ x, graphValue E f y x → E x y := by
  obtain ⟨pow,hp⟩ := power H a
  obtain ⟨D,hD⟩ := cut H pow (fun y => ∃ x, E x y)
    (Core.exist (Core.mem none (some none))) (Fin.elim0 : Fin 0 → M)
    (by intro y; simp only [satEx,satMem,Option.elim])
  have dom (y) (l : incl E y a) (ne : ∃ x, E x y) := (hD y).mpr ⟨(hp y).mpr l,ne⟩
  rcases ac with ⟨r,wo⟩|ac
  · have tot (y) (hy : E y D) : ∃! x, leastMove E r y x := by
      obtain ⟨k,ne⟩ := (hD y).mp hy
      have sub := (hp y).mp k
      obtain ⟨x,hx,m⟩ := wo.2.1 y sub ne
      refine ⟨x,⟨hx,m⟩,?_⟩
      rintro z ⟨hz,u⟩
      exact ((wo.2.2.2.1 z (sub z hz) x (sub x hx)).resolve_right
        (fun e => e.elim (m z hz) (u x hx)))
    obtain ⟨f,g,v⟩ := graphOfFormula H D _ (leastMoveF (some (some 0)) (some none) none)
      (![r] : Fin 1 → M) (fun _ _ => leastMoveReal _ _ _ _ _) tot
    exact ⟨f,D,g,fun y l ne => ⟨dom y l ne,fun x k => ((v y x).mp k).2.1⟩⟩
  · obtain ⟨id,g,v⟩ := graphOfFormula H D (fun y x => x = y)
      (Core.eq none (some none)) (Fin.elim0 : Fin 0 → M)
      (fun _ _ => Iff.rfl) (fun y _ => ⟨y,rfl,fun _ e => e⟩)
    obtain ⟨f,gf,hf⟩ := (choiceSemantics E).mp ac D id ⟨g,by
      intro y hy z hz
      rw [((v y z).mp hz).2]
      exact ((hD y).mp hy).2⟩
    refine ⟨f,D,gf,fun y l ne => ⟨dom y l ne,?_⟩⟩
    intro x k
    have hy := dom y l ne
    obtain ⟨z,hz,u⟩ := hf y hy y ((v y y).mpr ⟨hy,rfl⟩)
    rwa [single gf k u]

theorem parentEq (H : modelsZF E) (hw : leastInductive E w)
    {u : M} (hn : E n w) (hm : E m w) (l : child E w n s r) (k : child E w m u r) :
    n = m ∧ s = u := by
  obtain ⟨i,_,ni,gi,ri⟩ := l
  obtain ⟨j,_,mj,gj,rj⟩ := k
  rw [domEq H gj gi] at mj
  have e : n = m := by
    rcases (ni m).mp ((mj m).mpr (.inr rfl)) with mn|e
    · rcases (mj n).mp ((ni n).mpr (.inr rfl)) with nm|e
      · have h := (omegaOrder E H w hw).2 n hn
        exact (h.2.1 (h.1 m mn n nm)).elim
      · exact e
    · exact e.symm
  subst m
  exact ⟨rfl,(existsRestriction E H r n).unique ri rj⟩

theorem selectPolicy (H : modelsZF E) (hw : leastInductive E w) (T : treeCode E w a t)
    (ac : (∃ r, wellOrdersSet E a r) ∨ Core.satisfies E Core.choiceAx default)
    {U : M} (sub : incl E U t)
    (total : ∀ s n, E s t → word E w a n s → E n p → ∃ r, E r U ∧ child E w n s r) :
    ∃ c, Policy E w a t p c ∧ incl E c U := by
  obtain ⟨f,D,g,sel⟩ := selector H ac
  obtain ⟨c,hc⟩ := cut H U (permitted E w a U f)
    (permittedF (some 0) (some 1) (some 2) (some 3) none)
    (![w,a,U,f] : Fin 4 → M) (fun _ => permittedReal _ _ _ _ _ _ _)
  refine ⟨c,?_,fun _ k => ((hc _).mp k).1⟩
  intro s n hs gs pn
  obtain ⟨y,hy⟩ := cut H a (digit E w U s n)
    (digitF (some 0) (some 1) (some 2) (some 3) none)
    (![w,U,s,n] : Fin 4 → M) (fun _ => digitReal _ _ _ _ _ _ _)
  obtain ⟨r,hr,j,hj,sj,gr,rr⟩ := total s n hs gs pn
  obtain ⟨x,hx,_⟩ := gr.1.2 n ((sj n).mpr (.inr rfl))
  have xa := (T.atLength H (sub r hr) gr).1.2.2 n x hx
  obtain ⟨yd,vy⟩ := sel y (fun _ h => ((hy _).mp h).1)
    ⟨x,(hy x).mpr ⟨xa,r,hr,⟨j,hj,sj,gr,rr⟩,hx⟩⟩
  obtain ⟨v,hv,_⟩ := g.1.2 y yd
  obtain ⟨u,hu,cu,vu⟩ := ((hy v).mp (vy v hv)).2
  refine ⟨u,⟨sub u hu,cu,(hc u).mpr ⟨hu,?_⟩⟩,?_⟩
  · intro l m hm cl
    obtain ⟨rfl,rfl⟩ := parentEq H hw gs.1 hm cu cl
    exact ⟨y,hy,v,hv,vu⟩
  · rintro l ⟨_,cl,lc⟩
    obtain ⟨b,hb,z,hz,vz⟩ := ((hc l).mp lc).2 s n gs.1 cl
    rw [extSet H (fun x => (hb x).trans (hy x).symm)] at hz
    rw [single g hz hv] at vz
    exact Fault.sameDigit H gs.2.1 cl cu vz vu

def obeys (E : M → M → Prop) (p c n x : M) :=
  (∀ i, (∀ j, (∀ r, ((E i n) → ((E i p) → ((nextSet E i j) → ((isRestriction E x j r) → (E r c))))))))

def obeysF {α : Type} (p c n x : α) : Form α :=
  (Core.univ (Core.univ (Core.univ ((Core.mem (some (some none)) (some (some (some n)))).imp ((Core.mem (some (some none)) (some (some (some p)))).imp ((Core.successor (some (some none)) (some none)).imp ((Core.restriction (some (some (some x))) (some none) none).imp (Core.mem none (some (some (some c)))))))))))

theorem obeysReal {α : Type} (E : M → M → Prop) (ρ : α → M) (p c n x : α) :
  Core.satisfies E (obeysF p c n x) ρ ↔ obeys E (ρ p) (ρ c) (ρ n) (ρ x) := by
  simp only [obeys, obeysF, Option.elim, satAll, satImp, satMem, satRestr, satSucc]

def compatible (E : M → M → Prop) (w p c x : M) :=
  (∃ n, ((E n w) ∧ ((graphOn E x n) ∧ (obeys E p c n x))))

def compatibleF {α : Type} (w p c x : α) : Form α :=
  (Core.exist ((Core.mem none (some w)) ⊓ ((Core.functionGraph (some x) none) ⊓ (obeysF (some p) (some c) none (some x)))))

theorem compatibleReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w p c x : α) :
  Core.satisfies E (compatibleF w p c x) ρ ↔ compatible E (ρ w) (ρ p) (ρ c) (ρ x) := by
  simp only [compatible, compatibleF, Option.elim, obeysReal, satAnd, satEx, satGraph, satMem]

def FilterTree (E : M → M → Prop) (w t p c S : M) :=
  ∀ x, E x S ↔ E x t ∧ compatible E w p c x

theorem filterExists (H : modelsZF E) (w t p c : M) : ∃ S, FilterTree E w t p c S :=
  cut H t (compatible E w p c) (compatibleF (some 0) (some 1) (some 2) none)
    (![w,p,c] : Fin 3 → M) (fun _ => compatibleReal _ _ _ _ _ _)

variable {S U : M}
theorem FilterTree.inc (F : FilterTree E w t p c S) : incl E S t :=
  fun _ h => ((F _).mp h).1

theorem FilterTree.edge (H : modelsZF E) (hw : leastInductive E w)
    (F : FilterTree E w t p c S) (hs : E s S) (gs : word E w a n s)
    (hr : E r t) (cr : child E w n s r) : E r S ↔ (E n p → E r c) := by
  obtain ⟨k,hk,sk,gk,rk⟩ := cr
  have self := restrOfSub H gk gk (fun _ v => v)
  constructor
  · intro h hn
    obtain ⟨_,m,_,gm,u⟩ := (F r).mp h
    rw [domEq H gm gk] at u
    exact u n k r ((sk n).mpr (.inr rfl)) hn sk self
  · intro move
    obtain ⟨_,m,_,gm,u⟩ := (F s).mp hs
    rw [domEq H gm gs.2.1] at u
    refine (F r).mpr ⟨hr,k,hk,gk,?_⟩
    intro i j v hi hp sj rv
    rcases (sk i).mp hi with lt|rfl
    · exact u i j v lt hp sj (nested H gk rv rk (Fault.limitIncl H hw gs.1 lt sj)
        (fun z hz => (sk z).mpr (.inl hz)))
    · rw [nextEq H sj sk] at rv
      rw [(existsRestriction E H r k).unique rv self]
      exact move hp

theorem FilterTree.tree (H : modelsZF E) (hw : leastInductive E w)
    (T : treeCode E w a t) (F : FilterTree E w t p c S)
    (pr : ∀ s n, E s S → word E w a n s → ∃ r, E r S ∧ child E w n s r) :
    treeCode E w a S := by
  constructor
  · obtain ⟨z,hz,h0⟩ := T.1
    obtain ⟨u,hu,e⟩ := hw.1.1
    rw [voidEq H e h0] at hu
    exact ⟨z,(F z).mpr ⟨hz,z,hu,emptyGraph h0,fun i _ _ hi => (h0 i hi).elim⟩,h0⟩
  intro s hs
  obtain ⟨ht,n,hn,gn,ok⟩ := (F s).mp hs
  obtain ⟨gs,l,_⟩ := T.atLength H ht gn
  refine ⟨n,gs,?_,pr s n hs gs⟩
  intro m hm
  obtain ⟨r,hr,rr⟩ := l m hm
  have ord := omegaOrder E H w hw
  have mw := ord.1 n hn m hm
  have le := (ord.2 n hn).1 m hm
  have gr := restrOn H gn le rr
  refine ⟨r,(F r).mpr ⟨hr,m,mw,gr,?_⟩,rr⟩
  intro i j v hi hp sj rv
  exact ok i j v (le i hi) hp sj (restrOfSub H gn (restrOn H gr (Fault.limitIncl H hw mw hi sj) rv)
    (fun z hz => subRestr rr z (subRestr rv z hz)))

theorem policyTree (H : modelsZF E) (hw : leastInductive E w) (T : treeCode E w a t)
    (ap : alternates E w p) (pol : Policy E w a t p c) :
    ∃ S, strategy E w a t p S ∧ ∀ x, branch E w a S x →
      ∀ n k r, E n w → E n p → nextSet E n k → isRestriction E x k r → E r c := by
  classical
  obtain ⟨S,F⟩ := filterExists H w t p c
  refine ⟨S,⟨⟨ap,FilterTree.tree H hw T F ?_,F.inc,?_⟩,?_⟩,?_⟩
  · intro s n hs gs
    by_cases e : E n p
    · obtain ⟨r,⟨hr,cr,hc⟩,_⟩ := pol s n (F.inc s hs) gs e
      exact ⟨r,(F.edge H hw hs gs hr cr).mpr (fun _ => hc),cr⟩
    obtain ⟨r,hr,cr⟩ := (T.atLength H (F.inc s hs) gs.2.1).2.2
    exact ⟨r,(F.edge H hw hs gs hr cr).mpr (fun h => (e h).elim),cr⟩
  · rintro s n ⟨hs,gs,hp⟩ r ⟨hr,cr⟩
    exact (F.edge H hw hs gs hr cr).mpr (fun h => (hp h).elim)
  · rintro s n ⟨hs,gs,hp⟩ r u ⟨hr,hu,cr,cu⟩
    exact (pol s n (F.inc s hs) gs hp).unique
      ⟨F.inc r hr,cr,(F.edge H hw hs gs (F.inc r hr) cr).mp hr hp⟩
      ⟨F.inc u hu,cu,(F.edge H hw hs gs (F.inc u hu) cu).mp hu hp⟩
  · intro x hx n k r hn hp sk rr
    have kw := closeNext H hw.1 hn sk
    obtain ⟨v,hv,rv⟩ := hx.2 k kw
    rw [(existsRestriction E H x k).unique rv rr] at hv
    obtain ⟨_,m,_,gm,ok⟩ := (F r).mp hv
    have g := restrOn H hx.1.1 ((omegaOrder E H w hw).1 k kw) rr
    rw [domEq H gm g] at ok
    exact ok n k r ((sk n).mpr (.inr rfl)) hp sk (restrOfSub H g g (fun _ h => h))

def appears (E : M → M → Prop) (f s j : M) :=
  (∃ y, ((graphValue E f j y) ∧ (E s y)))

def appearsF {α : Type} (f s j : α) : Form α :=
  (Core.exist ((Core.eval (some f) (some j) none) ⊓ (Core.mem (some s) none)))

theorem appearsReal {α : Type} (E : M → M → Prop) (ρ : α → M) (f s j : α) :
  Core.satisfies E (appearsF f s j) ρ ↔ appears E (ρ f) (ρ s) (ρ j) := by
  simp only [appears, appearsF, Option.elim, satAnd, satEx, satMem, satVal]

def down (E : M → M → Prop) (w a t b p h f s r : M) :=
  ((¬ (target E w a t b p s)) → (∀ j, ((E j h) → ((appears E f s j) → (beforeStage E f j r)))))

def downF {α : Type} (w a t b p h f s r : α) : Form α :=
  (((targetF w a t b p s).not).imp (Core.univ ((Core.mem none (some h)).imp ((appearsF (some f) (some s) none).imp (beforeStageF (some f) none (some r))))))

theorem downReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a t b p h f s r : α) :
  Core.satisfies E (downF w a t b p h f s r) ρ ↔ down E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) (ρ h) (ρ f) (ρ s) (ρ r) := by
  simp only [down, downF, Option.elim, appearsReal, beforeStageReal, satAll, satImp, satMem, satNot, targetReal]

def good (E : M → M → Prop) (w a t b p h f r : M) :=
  (∀ s, (∀ n, ((E n w) → ((child E w n s r) → (down E w a t b p h f s r)))))

def goodF {α : Type} (w a t b p h f r : α) : Form α :=
  (Core.univ (Core.univ ((Core.mem none (some (some w))).imp ((InternalPlays.child (some (some w)) none (some none) (some (some r))).imp (downF (some (some w)) (some (some a)) (some (some t)) (some (some b)) (some (some p)) (some (some h)) (some (some f)) (some none) (some (some r)))))))

theorem goodReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a t b p h f r : α) :
  Core.satisfies E (goodF w a t b p h f r) ρ ↔ good E (ρ w) (ρ a) (ρ t) (ρ b) (ρ p) (ρ h) (ρ f) (ρ r) := by
  simp only [good, goodF, Option.elim, InternalPlays.childReal, downReal, satAll, satImp, satMem]

def onPath (E : M → M → Prop) (w a x m f j : M) :=
  (∃ n, (∃ s, ((incl E m n) ∧ ((word E w a n s) ∧ ((isRestriction E x n s) ∧ (appears E f s j))))))

def onPathF {α : Type} (w a x m f j : α) : Form α :=
  (Core.exist (Core.exist ((Core.subset (some (some m)) (some none)) ⊓ ((InternalPlays.word (some (some w)) (some (some a)) (some none) none) ⊓ ((Core.restriction (some (some x)) (some none) none) ⊓ (appearsF (some (some f)) none (some (some j))))))))

theorem onPathReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a x m f j : α) :
  Core.satisfies E (onPathF w a x m f j) ρ ↔ onPath E (ρ w) (ρ a) (ρ x) (ρ m) (ρ f) (ρ j) := by
  simp only [onPath, onPathF, Option.elim, InternalPlays.wordReal, appearsReal, satAnd, satEx, satRestr, satSub]

section Mark
variable (H : modelsZF E) (hw : leastInductive E w) (T : treeCode E w a t)
  (L : Marking E w a t b p h f i d)
include L

theorem Marking.sub : incl E d t := fun _ e => ((L.2.2.2.2.2 _).mp e).1

include H in
theorem Marking.move (hs : E s t) (gs : word E w a n s) (hn : E n p)
    (pr : ∃ r, E r t ∧ child E w n s r) :
    ∃ r, E r t ∧ child E w n s r ∧ down E w a t b p h f s r := by
  classical
  by_cases ne : ∃ j, E j h ∧ appears E f s j
  · obtain ⟨D,v⟩ := cut H h (appears E f s) (appearsF (some 0) (some 1) none)
      (![f,s] : Fin 2 → M) (fun _ => appearsReal _ _ _ _ _)
    obtain ⟨j,hj,minimal⟩ := L.1.2.1 D (fun _ k => ((v _).mp k).1)
      (ne.imp fun _ k => (v _).mpr k)
    obtain ⟨jh,y,hy,sy⟩ := (v j).mp hj
    rcases ((L.2.2.1 j y jh hy s).mp sy).2 with tar|old|⟨m,gm,u⟩
    · obtain ⟨r,hr,cr⟩ := pr
      exact ⟨r,hr,cr,fun k => (k tar).elim⟩
    · obtain ⟨l,z,lj,hz,sz⟩ := old
      exact (minimal l ((v l).mpr ⟨L.1.1 j jh l lj,z,hz,sz⟩) lj).elim
    · rw [domEq H gm.2.1 gs.2.1] at u
      obtain ⟨r,hr,cr,l,z,lj,hz,rz⟩ := u.1 hn
      refine ⟨r,hr,cr,fun _ k kh sk => ⟨l,z,?_,hz,rz⟩⟩
      rcases L.1.2.2.2.1 j jh k kh with rfl|jk|kj
      · exact lj
      · exact L.1.2.2.2.2 l (L.1.1 j jh l lj) j jh k kh ⟨lj,jk⟩
      · exact (minimal k ((v k).mpr ⟨kh,sk⟩) kj).elim
  obtain ⟨r,hr,cr⟩ := pr
  exact ⟨r,hr,cr,fun _ j hj v => (ne ⟨j,hj,v⟩).elim⟩

include H hw T in
theorem attackingPolicy
    (ac : (∃ r, wellOrdersSet E a r) ∨ Core.satisfies E Core.choiceAx default) :
    ∃ c, Policy E w a t p c ∧ ∀ r, E r c → good E w a t b p h f r := by
  obtain ⟨U,v⟩ := cut H t (good E w a t b p h f)
    (goodF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none)
    (![w,a,t,b,p,h,f] : Fin 7 → M) (fun _ => goodReal _ _ _ _ _ _ _ _ _ _)
  have tot (s n) (hs : E s t) (gs : word E w a n s) (hp : E n p) :
      ∃ r, E r U ∧ child E w n s r := by
    obtain ⟨r,hr,cr,k⟩ := L.move H hs gs hp (T.atLength H hs gs.2.1).2.2
    refine ⟨r,(v r).mpr ⟨hr,?_⟩,cr⟩
    intro u m hm cm
    obtain ⟨rfl,rfl⟩ := parentEq H hw gs.1 hm cr cm
    exact k
  obtain ⟨c,pol,sub⟩ := selectPolicy H hw T ac (fun _ e => ((v _).mp e).1) tot
  exact ⟨c,pol,fun r e => ((v r).mp (sub r e)).2⟩

include H hw in
theorem forceMarked (ok : ∀ r, E r c → good E w a t b p h f r)
    (s m : M) (hs : E s d) (gs : word E w a m s) (x : M) (hx : branch E w a t x)
    (rs : isRestriction E x m s) (follow : FollowsFrom E w p c m x) : wins E b p x := by
  classical
  obtain ⟨D,v⟩ := cut H h (onPath E w a x m f)
    (onPathF (some 0) (some 1) (some 2) (some 3) (some 4) none)
    (![w,a,x,m,f] : Fin 5 → M) (fun _ => onPathReal _ _ _ _ _ _ _ _)
  obtain ⟨j,hj,minimal⟩ := L.1.2.1 D (fun _ k => ((v _).mp k).1)
    ⟨i,(v i).mpr ⟨L.2.2.2.1,m,s,(fun _ e => e),gs,rs,d,L.2.2.2.2.1,hs⟩⟩
  obtain ⟨jh,n,u,le,gu,ru,y,hy,uy⟩ := (v j).mp hj
  by_contra bad
  have nt : ¬ target E w a t b p u := fun k => bad (k x hx ⟨n,gu,ru⟩)
  have no (l) (hl : E l j) : ¬ onPath E w a x m f l :=
    fun k => minimal l ((v l).mpr ⟨L.1.1 j jh l hl,k⟩) hl
  rcases ((L.2.2.1 j y jh hy u).mp uy).2 with tar|old|⟨l,gl,adv⟩
  · exact nt tar
  · obtain ⟨l,z,lj,hz,uz⟩ := old
    exact no l lj ⟨n,u,le,gu,ru,z,hz,uz⟩
  rw [domEq H gl.2.1 gu.2.1] at adv
  obtain ⟨k,hk,sk⟩ := hw.1.2 n gu.1
  obtain ⟨r,hr,rr⟩ := hx.2 k hk
  have kw := (omegaOrder E H w hw).1 k hk
  have gr := restrictSeq H hx.1 kw rr
  have nk : incl E n k := fun z hz => (sk z).mpr (.inl hz)
  have cr : child E w n u r := ⟨k,hk,sk,gr.1,nested H hx.1.1 ru rr nk kw⟩
  have old : beforeStage E f j r := by
    by_cases hp : E n p
    · exact ok r (follow n k r gu.1 le hp sk rr) u n gu.1 cr nt j jh ⟨y,hy,uy⟩
    exact adv.2 hp r hr cr
  obtain ⟨l,z,lj,hz,rz⟩ := old
  exact no l lj ⟨k,r,fun v h => nk v (le v h),⟨hk,gr⟩,rr,z,hz,rz⟩
end Mark

theorem startAt (H : modelsZF E) (hz : voidSet E z) (p : M) : starts E p ↔ E z p := by
  refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
  rintro ⟨u,hu,k⟩
  rwa [voidEq H hz hu]

theorem startOpp (H : modelsZF E) (hw : leastInductive E w) (op : opposite E w p q) :
    starts E p ↔ ¬ starts E q := by
  obtain ⟨z,hz,e⟩ := hw.1.1
  rw [startAt H e,startAt H e,op z hz]

theorem safeTree (H : modelsZF E) (hw : leastInductive E w) (T : treeCode E w a t)
    (L : Marking E w a t b p h f i d) (hz : voidSet E z) (out : ¬ E z d)
    (op : opposite E w p q) (aq : alternates E w q) (O : OpenInternal E w a t b p) :
    ∃ Q, quasi E w a t q Q ∧ (∀ x, branch E w a Q x → wins E b q x) ∧
      ∀ s n, E s Q → word E w a n s → ∀ r, E r t → child E w n s r →
        (E r Q ↔ ¬ E r d) := by
  classical
  obtain ⟨U,v⟩ := cut H t (fun r => ¬ E r d) (Core.mem none (some 0)).not
    (![d] : Fin 1 → M) (fun _ => satNot _ _ _)
  obtain ⟨Q,F⟩ := filterExists H w t w U
  have safe (s) (hs : E s Q) : ¬ E s d := by
    obtain ⟨_,n,hn,gn,ok⟩ := (F s).mp hs
    rcases ((omegaOrder E H w hw).2 n hn).2.2.1 with e|⟨m,hm,sm⟩
    · rwa [voidEq H ((graphVoid gn).mpr e) hz]
    exact ((v s).mp (ok m n s ((sm m).mpr (.inr rfl)) hm sm
      (restrOfSub H gn gn (fun _ k => k)))).2
  have edge (s n) (hs : E s Q) (gs : word E w a n s) (r) (hr : E r t)
      (cr : child E w n s r) : E r Q ↔ ¬ E r d :=
    ⟨safe r,fun e => (F.edge H hw hs gs hr cr).mpr fun _ => (v r).mpr ⟨hr,e⟩⟩
  have avoid (s n) (hs : E s Q) (gs : word E w a n s) :
      ¬ advance E w t p s n (fun r => E r d) :=
    fun adv => safe s hs ((L.2.2.2.2.2 s).mpr ⟨F.inc s hs,.inr (.inr ⟨n,gs,adv⟩)⟩)
  refine ⟨Q,⟨aq,F.tree H hw T ?_,F.inc,?_⟩,?_,edge⟩
  · intro s n hs gs
    by_contra bad
    have all (r) (hr : E r t) (cr : child E w n s r) : E r d :=
      Classical.byContradiction fun k => bad ⟨r,(edge s n hs gs r hr cr).mpr k,cr⟩
    obtain ⟨r,hr,cr⟩ := (T.atLength H (F.inc s hs) gs.2.1).2.2
    exact avoid s n hs gs ⟨fun _ => ⟨r,hr,cr,all r hr cr⟩,fun _ => all⟩
  · rintro s n ⟨hs,gs,k⟩ r ⟨hr,cr⟩
    exact (edge s n hs gs r hr cr).mpr fun e => avoid s n hs gs
      ⟨fun _ => ⟨r,hr,cr,e⟩,fun u => (u ((op n gs.1).mpr k)).elim⟩
  · intro x hx
    have lose : ¬ wins E b p x := by
      intro win
      obtain ⟨s,hs,⟨n,gs,rs⟩,tar⟩ := O x (Opening.branchSub F.inc hx) win
      obtain ⟨r,hr,rr⟩ := hx.2 n gs.1
      rw [(existsRestriction E H x n).unique rr rs] at hr
      exact safe s hr ((L.2.2.2.2.2 s).mpr ⟨hs,.inl tar⟩)
    unfold wins at *
    rw [startOpp H hw op] at lose
    tauto

theorem solve (H : modelsZF E) (hw : leastInductive E w) (T : treeCode E w a t)
    (ac : (∃ r, wellOrdersSet E a r) ∨ Core.satisfies E Core.choiceAx default)
    (ap : alternates E w p) (O : OpenInternal E w a t b p) : Solution E w a t b p := by
  obtain ⟨h,f,i,d,L,_⟩ := stabilize E H w a t b p
  obtain ⟨c,pol,goodC⟩ := attackingPolicy H hw T L ac
  have force := forceMarked H hw L goodC
  refine ⟨h,f,i,d,c,L,pol,force,?_⟩
  intro z hz
  constructor
  · intro zd
    obtain ⟨S,st,run⟩ := policyTree H hw T ap pol
    obtain ⟨u,hu,e⟩ := hw.1.1
    rw [voidEq H e hz] at hu
    refine ⟨S,st,fun x hx => force z z zd ⟨hu,emptyGraph hz,?_⟩ x
      (Opening.branchSub st.1.2.2.1 hx) (zeroRestr hz x) (fun n k r hn _ => run x hx n k r hn)⟩
    rintro _ _ ⟨v,hv,_⟩
    exact (hz v hv).elim
  · intro out
    obtain ⟨q,aq,op⟩ := Opening.other (playersIn H hw) p ap
    obtain ⟨Q,qq,win,edge⟩ := safeTree H hw T L hz out op aq O
    obtain ⟨u,pu,_⟩ := selectPolicy (p := q) H hw qq.2.1 ac (fun _ e => e)
      (fun _ _ hs gs _ => (qq.2.1.atLength H hs gs.2.1).2.2)
    obtain ⟨S,st,_⟩ := policyTree H hw qq.2.1 aq pu
    have sub := st.1.2.2.1
    refine ⟨q,Q,S,op,qq,⟨⟨⟨aq,st.1.2.1,fun r hr => qq.2.2.1 r (sub r hr),?_⟩,st.2⟩,
      fun x hx => win x (Opening.branchSub sub hx)⟩,sub,win,edge⟩
    rintro r n ⟨hr,gr,k⟩ v ⟨hv,cv⟩
    exact st.1.2.2.2 r n ⟨hr,gr,k⟩ v ⟨qq.2.2.2 r n ⟨sub r hr,gr,k⟩ v ⟨hv,cv⟩,cv⟩

theorem internal : Expected.internal.{u} := by
  classical
  intro M _ E H w a t b G ac
  refine ⟨?_,fun p => solve H G.1 G.2.1 ac⟩
  intro openOr
  obtain ⟨p,q,ap,aq,op,sp,_⟩ := playersIn H G.1
  have sq := (startOpp H G.1 op).mp sp
  obtain ⟨r,sol⟩ : ∃ r, Solution E w a t b r := by
    rcases openOr with o|o
    · refine ⟨p,solve H G.1 G.2.1 ac ap ?_⟩
      intro x hx k
      obtain ⟨s,hs,l,u⟩ := o x ⟨hx,k.mpr sp⟩
      exact ⟨s,hs,l,fun y hy m => iff_of_true (u y ⟨hy,m⟩) sp⟩
    · refine ⟨q,solve H G.1 G.2.1 ac aq ?_⟩
      intro x hx k
      obtain ⟨s,hs,l,u⟩ := o x ⟨hx,fun h => sq (k.mp h)⟩
      exact ⟨s,hs,l,fun y hy m => iff_of_false (u y ⟨hy,m⟩) sq⟩
  obtain ⟨_,_,_,d,_,_,_,_,root⟩ := sol
  obtain ⟨z,_,hz⟩ := G.1.1.1
  by_cases e : E z d
  · exact ⟨r,(root z hz).1 e⟩
  obtain ⟨l,_,S,_,_,v,_⟩ := (root z hz).2 e
  exact ⟨l,S,v⟩

def lastIs (E : M → M → Prop) (w v r : M) :=
  (∀ n, (∀ s, ((E n w) → ((child E w n s r) → (graphValue E r n v)))))

def lastIsF {α : Type} (w v r : α) : Form α :=
  (Core.univ (Core.univ ((Core.mem (some none) (some (some w))).imp ((InternalPlays.child (some (some w)) (some none) none (some (some r))).imp (Core.eval (some (some r)) (some none) (some (some v)))))))

theorem lastIsReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w v r : α) :
  Core.satisfies E (lastIsF w v r) ρ ↔ lastIs E (ρ w) (ρ v) (ρ r) := by
  simp only [lastIs, lastIsF, Option.elim, InternalPlays.childReal, satAll, satImp, satMem, satVal]

def wrong (E : M → M → Prop) (z o F x : M) :=
  (∃ i, (∃ y, (∃ v, ((graphValue E x z i) ∧ ((graphValue E F i y) ∧ ((graphValue E x o v) ∧ (¬ (E v y))))))))

def wrongF {α : Type} (z o F x : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.eval (some (some (some x))) (some (some (some z))) (some (some none))) ⊓ ((Core.eval (some (some (some F))) (some (some none)) (some none)) ⊓ ((Core.eval (some (some (some x))) (some (some (some o))) none) ⊓ ((Core.mem none (some none)).not)))))))

theorem wrongReal {α : Type} (E : M → M → Prop) (ρ : α → M) (z o F x : α) :
  Core.satisfies E (wrongF z o F x) ρ ↔ wrong E (ρ z) (ρ o) (ρ F) (ρ x) := by
  simp only [wrong, wrongF, Option.elim, satAnd, satEx, satMem, satNot, satVal]

def reply (E : M → M → Prop) (w a S z o i v : M) :=
  (∃ x, ((branch E w a S x) ∧ ((graphValue E x z i) ∧ (graphValue E x o v))))

def replyF {α : Type} (w a S z o i v : α) : Form α :=
  (Core.exist ((InternalPlays.branch (some w) (some a) (some S) none) ⊓ ((Core.eval none (some z) (some i)) ⊓ (Core.eval none (some o) (some v)))))

theorem replyReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w a S z o i v : α) :
  Core.satisfies E (replyF w a S z o i v) ρ ↔ reply E (ρ w) (ρ a) (ρ S) (ρ z) (ρ o) (ρ i) (ρ v) := by
  simp only [reply, replyF, Option.elim, InternalPlays.branchReal, satAnd, satEx, satVal]

variable {v o : M}

theorem appendMove (H : modelsZF E) (hw : leastInductive E w) (F : fullTree E w a t)
    (gs : word E w a n s) (hv : E v a) :
    ∃ r, E r t ∧ child E w n s r ∧ graphValue E r n v := by
  obtain ⟨k,hk,sk⟩ := hw.1.2 n gs.1
  obtain ⟨r,⟨app,gr⟩,_⟩ := (((finiteSequences E H w hw a).2 n gs.1).2 s gs.2).2.2 v hv k sk
  obtain ⟨l,hl,_⟩ := pairExists E H n v
  exact ⟨r,(F r).mpr ⟨k,hk,gr⟩,⟨k,hk,sk,gr.1,restrOfSub H gr.1 gs.2.1
    (fun b hb => (app b).mpr (.inl hb))⟩,l,(app l).mpr (.inr hl),hl⟩

theorem fullValid (H : modelsZF E) (hw : leastInductive E w) (F : fullTree E w a t)
    (hv : E v a) : treeCode E w a t := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  refine ⟨⟨z,(F z).mpr ⟨z,Opening.rootWord (show Opening.Context E w a v from
    ⟨H,hw,hv⟩) hz⟩,hz⟩,?_⟩
  intro s hs
  obtain ⟨n,gs⟩ := (F s).mp hs
  obtain ⟨r,hr,cr,_⟩ := appendMove H hw F gs hv
  refine ⟨n,gs,?_,r,hr,cr⟩
  intro i hi
  have ord := omegaOrder E H w hw
  obtain ⟨u,ru,_⟩ := existsRestriction E H s i
  exact ⟨u,(F u).mpr ⟨i,ord.1 n gs.1 i hi,restrictSeq H gs.2 ((ord.2 n gs.1).1 i hi) ru⟩,ru⟩

theorem againstConstant (H : modelsZF E) (hw : leastInductive E w) (F : fullTree E w a t)
    (st : strategy E w a t p S) (hn : E n w) (np : ¬ E n p) (hv : E v a) :
    ∃ x, branch E w a S x ∧ graphValue E x n v := by
  have T := fullValid H hw F hv
  obtain ⟨q,aq,op⟩ := Opening.other (playersIn H hw) p st.1.1
  obtain ⟨c,hc⟩ := cut H t (lastIs E w v) (lastIsF (some 0) (some 1) none)
    (![w,v] : Fin 2 → M) (fun _ => lastIsReal _ _ _ _ _)
  have pol : Policy E w a t q c := by
    intro s m _ gs _
    obtain ⟨r,hr,cr,u⟩ := appendMove H hw F gs hv
    refine ⟨r,⟨hr,cr,(hc r).mpr ⟨hr,?_⟩⟩,?_⟩
    · intro i l hi cl
      obtain ⟨rfl,rfl⟩ := parentEq H hw gs.1 hi cr cl
      exact u
    · rintro l ⟨_,cl,k⟩
      exact Fault.sameDigit H gs.2.1 cl cr (((hc l).mp k).2 m s gs.1 cl) u
  obtain ⟨R,sr,run⟩ := policyTree H hw T aq pol
  obtain ⟨x,⟨xs,xr⟩,_⟩ := playIn H hw a t p S q R ⟨T,st,sr,op⟩
  obtain ⟨k,hk,sk⟩ := hw.1.2 n hn
  obtain ⟨r,_,rr⟩ := xr.2 k hk
  obtain ⟨s,_,rs⟩ := xr.2 n hn
  have kw := (omegaOrder E H w hw).1 k hk
  have cr : child E w n s r := ⟨k,hk,sk,restrOn H xr.1.1 kw rr,
    nested H xr.1.1 rs rr (fun i hi => (sk i).mpr (.inl hi)) kw⟩
  have rc := run x xr n k r hn ((Opening.swap op n hn).mpr np) sk rr
  exact ⟨x,xs,valSub (subRestr rr) (((hc r).mp rc).2 n s hn cr)⟩

theorem agreeMove (H : modelsZF E) (hw : leastInductive E w)
    (st : strategy E w a t p S) (hn : E n w) (np : E n p)
    (hx : branch E w a S x) (hy : branch E w a S y)
    (same : ∀ j, E j n → ∀ l, graphValue E x j l → graphValue E y j l)
    (vx : graphValue E x n i) (vy : graphValue E y n v) : i = v := by
  have nw := (omegaOrder E H w hw).1 n hn
  obtain ⟨s,hs,rs⟩ := hx.2 n hn
  obtain ⟨u,_,ru⟩ := hy.2 n hn
  have gs := restrictSeq H hx.1 nw rs
  have e : s = u := graphSame H gs.1 (restrOn H hy.1.1 nw ru) fun j l h => by
    have jn := (gs.1.1.1 j).mpr ⟨l,h⟩
    exact atRestr ru jn (same j jn l (valSub (subRestr rs) h))
  subst u
  obtain ⟨k,hk,sk⟩ := hw.1.2 n hn
  have nk : incl E n k := fun j h => (sk j).mpr (.inl h)
  have kw := (omegaOrder E H w hw).1 k hk
  obtain ⟨r,hr,rr⟩ := hx.2 k hk
  obtain ⟨l,hl,rl⟩ := hy.2 k hk
  have gr := restrOn H hx.1.1 kw rr
  have e := st.2 s n ⟨hs,⟨hn,gs⟩,np⟩ r l ⟨hr,hl,
    ⟨k,hk,sk,gr,nested H hx.1.1 rs rr nk kw⟩,
    ⟨k,hk,sk,restrOn H hy.1.1 kw rl,nested H hy.1.1 ru rl nk kw⟩⟩
  subst l
  have h := (sk n).mpr (.inr rfl)
  exact single gr (atRestr rr h vx) (atRestr rl h vy)

theorem wrongPay (H : modelsZF E) (z o F w a t : M) :
    ∃ b, ∀ x, E x b ↔ branch E w a t x ∧ wrong E z o F x := by
  obtain ⟨f,hf,_⟩ := existsMaps E H w a
  obtain ⟨b,hb⟩ := cut H f (fun x => branch E w a t x ∧ wrong E z o F x)
    (InternalPlays.branch (some 0) (some 1) (some 2) none ⊓
      wrongF (some 3) (some 4) (some 5) none)
    (![w,a,t,z,o,F] : Fin 6 → M) (by
      intro x
      simp only [satAnd,InternalPlays.branchReal,wrongReal,Option.elim]
      rfl)
  refine ⟨b,fun x => (hb x).trans ⟨And.right,fun u => ⟨(hf x).mpr ⟨u.1.1.1,?_⟩,u⟩⟩⟩
  intro l hl
  obtain ⟨i,hi,y,hy⟩ := u.1.1.1.2 l hl
  exact ⟨i,hi,y,u.1.1.2 i y ⟨l,hl,hy⟩,hy⟩

theorem choice : Expected.choice.{u} := by
  classical
  intro M _ E H det
  apply (choiceSemantics E).mpr
  rintro I F ⟨gF,nonempty⟩
  by_cases empty : voidSet E I
  · exact ⟨I,emptyGraph empty,fun i hi => (empty i hi).elim⟩
  obtain ⟨i₀,hi₀⟩ := not_forall_not.mp empty
  obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists E H
  obtain ⟨z,hz,e⟩ := hw.1.1
  obtain ⟨o,ho,so⟩ := hw.1.2 z hz
  obtain ⟨range,hr,_⟩ := existsRange E H F
  obtain ⟨U,hU⟩ := unionSet H range
  obtain ⟨a,ha⟩ := existsJoin H I U
  have index (i) (hi : E i I) := (ha i).mpr (.inl hi)
  obtain ⟨t,ht,_⟩ := (finiteSequences E H w hw a).1
  have full : fullTree E w a t := ht
  obtain ⟨b,hb⟩ := wrongPay H z o F w a t
  have gameOk : game E w a t b :=
    ⟨hw,fullValid H hw full (index i₀ hi₀),fun x h => ((hb x).mp h).1⟩
  have test : TwoMove E w a t b := by
    intro l m el sm x y hx hy eq
    rw [voidEq H el e] at sm eq
    rw [nextEq H sm so] at eq
    rw [hb,hb,and_iff_right hx,and_iff_right hy]
    unfold wrong
    simp only [eq z (.inl rfl),eq o (.inr rfl)]
  obtain ⟨p,S,st,win⟩ := det w a t b gameOk test
  have second : ¬ E z p := by
    intro zp
    have np := (st.1.1.2 z o ⟨hz,ho,so⟩).mp zp
    have bad (x) (hx : branch E w a S x) :=
      ((hb x).mp ((win x hx).mpr ⟨z,e,zp⟩)).2
    obtain ⟨x,hx,_⟩ := againstConstant H hw full st ho np (index i₀ hi₀)
    obtain ⟨i,y,_,xi,fy,_⟩ := bad x hx
    obtain ⟨v,hv⟩ := nonempty i ((gF.1.1 i).mpr ⟨y,fy⟩) y fy
    have va := (ha v).mpr (.inr ((hU v).mpr ⟨y,(hr y).mpr ⟨i,fy⟩,hv⟩))
    obtain ⟨u,hu,uv⟩ := againstConstant H hw full st ho np va
    obtain ⟨j,l,r,uj,fl,ur,no⟩ := bad u hu
    have ij := agreeMove H hw st hz zp hx hu (fun k hk => (e k hk).elim) xi uj
    subst j
    rw [single gF fl fy,single hu.1.1 ur uv] at no
    exact no hv
  have op : E o p := Classical.byContradiction fun h =>
    second ((st.1.1.2 z o ⟨hz,ho,so⟩).mpr h)
  have answers (i) (hi : E i I) : ∃! v, reply E w a S z o i v := by
    obtain ⟨x,hx,xi⟩ := againstConstant H hw full st hz second (index i hi)
    obtain ⟨v,xv,_⟩ := hx.1.1.1.2 o ho
    refine ⟨v,⟨x,hx,xi,xv⟩,?_⟩
    rintro r ⟨y,hy,yi,yr⟩
    apply agreeMove H hw st ho op hy hx _ yr xv
    intro j hj l yl
    rcases (so j).mp hj with k|rfl
    · exact (e j k).elim
    rwa [single hy.1.1 yl yi]
  obtain ⟨f,gf,vf⟩ := graphOfFormula H I (reply E w a S z o)
    (replyF (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3))
      (some (some 4)) (some none) none)
    (![w,a,S,z,o] : Fin 5 → M) (fun _ _ => replyReal _ _ _ _ _ _ _ _ _) answers
  refine ⟨f,gf,?_⟩
  intro i hi y fy
  obtain ⟨v,hv,_⟩ := gf.1.2 i hi
  obtain ⟨_,x,hx,xi,xv⟩ := (vf i v).mp hv
  refine ⟨v,?_,hv⟩
  by_contra no
  exact second ((startAt H e p).mp ((win x hx).mp ((hb x).mpr
    ⟨Opening.branchSub st.1.2.2.1 hx,i,y,v,xi,fy,xv,no⟩)))

theorem clopen : Expected.clopen.{u} := by
  intro M _ E H w a t b G test
  obtain ⟨z,hz,e⟩ := G.1.1.1
  obtain ⟨o,ho,so⟩ := G.1.1.2 z hz
  obtain ⟨k,hk,sk⟩ := G.1.1.2 o ho
  have localTest (x) (hx : branch E w a t x) :
      ∃ s, E s t ∧ cyl E w a x s ∧ ∀ y, branch E w a t y → cyl E w a y s →
        (E x b ↔ E y b) := by
    obtain ⟨s,hs,rs⟩ := hx.2 k hk
    have gs := restrictSeq H hx.1 ((omegaOrder E H w G.1).1 k hk) rs
    refine ⟨s,hs,⟨k,⟨hk,gs⟩,rs⟩,?_⟩
    rintro y hy ⟨n,gn,rn⟩
    rw [domEq H gn.2.1 gs.1] at rn
    apply test z o e so x y hx hy
    intro i hi v
    have ik : E i k := by
      rcases hi with rfl|rfl
      · exact (sk _).mpr (.inl ((so _).mpr (.inr rfl)))
      · exact (sk _).mpr (.inr rfl)
    exact ⟨fun u => valSub (subRestr rn) (atRestr rs ik u),
      fun u => valSub (subRestr rs) (atRestr rn ik u)⟩
  constructor
  · rintro x ⟨hx,hb⟩
    obtain ⟨s,hs,l,u⟩ := localTest x hx
    exact ⟨s,hs,l,fun y k => (u y k.1 k.2).mp hb⟩
  · rintro x ⟨hx,hb⟩
    obtain ⟨s,hs,l,u⟩ := localTest x hx
    exact ⟨s,hs,l,fun y k h => hb ((u y k.1 k.2).mpr h)⟩

end PC2D1.FND06.OpenGame
