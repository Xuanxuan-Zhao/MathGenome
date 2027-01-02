import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TransferI
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TransferII
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.LimitCover
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TransferI
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TransferII
namespace PC2D1.FND06.C06_05
open GameRules Cover LimitCover ClosedGameCover
open PC2D1.FND05.SequenceTrees renaming Tree → PT, Stream → Run
open PC2D1.FND05.SequenceTrees (initial length_initial body cylinder cylinder_initial IsTree)
open scoped List
universe u
variable {M : Type u} {G : Game M} {F : Set (Run M)} {k : ℕ}
open private initial_prefix from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules

private theorem restrictPruned (T : PT M) (h : Pruned T) (t : List M) (ht : t ∈ T.val) :
    Pruned (⟨{s | s ∈ T.val ∧ (s <+: t ∨ t <+: s)}, by
      intro a b hab hb
      exact ⟨T.property hab hb.1, hb.2.elim (fun p => .inl (hab.trans p))
        (List.prefix_or_prefix_of_prefix hab)⟩⟩ : PT M) := by
  rintro s ⟨hs, hp⟩
  by_cases e : t <+: s
  · obtain ⟨a,ha⟩ := h s hs
    exact ⟨a,ha,.inr (e.trans (List.prefix_append _ _))⟩
  obtain ⟨w,rfl⟩ := hp.resolve_right e
  cases w with
  | nil => simp at e
  | cons a w =>
    have p : s ++ [a] <+: s ++ a :: w := ⟨w, by simp⟩
    exact ⟨a,T.property p ht,.inl p⟩

private theorem fullOffer (s : List M) (hs : s ∈ G.tree.val) :
    Offer G s (subgameTree G ⟨s,hs⟩) := by
  refine ⟨hs, ⟨hs,.inl (List.prefix_refl _)⟩, Set.Subset.rfl,
    restrictPruned G.tree G.pruned s hs, ?_⟩
  intro t _ p _ a ha
  exact ⟨ha,.inr (p.trans (List.prefix_append _ _))⟩

private theorem rPrefix {s t : List M} (p : s <+: t) (h : R F t) : R F s := by
  obtain ⟨x,hx,e⟩ := h
  refine ⟨x,hx,?_⟩
  have q := initial_prefix x p.length_le
  rw [e] at q
  exact (List.prefix_iff_eq_take.mp q).trans (by rw [length_initial, ← List.prefix_iff_eq_take.mp p])

private theorem replyExists (P : PT M) (hp : Pruned P) (t : List M) (ht : t ∈ P.val) :
    ∃ r, Reply F P t r := by
  by_cases h : ∃ w : List M, w.length % 2 = 0 ∧ t ++ w ∈ P.val ∧ ¬ R F (t ++ w)
  · obtain ⟨w,e,m,o⟩ := h
    exact ⟨_, .exit w e m o⟩
  have inside (w : List M) (m : t ++ w ∈ P.val) : R F (t ++ w) := by
    by_cases e : w.length % 2 = 0
    · exact Classical.byContradiction fun o => h ⟨w,e,m,o⟩
    obtain ⟨a,ha⟩ := hp _ m
    apply rPrefix (List.prefix_append _ [a])
    rw [List.append_assoc] at ha ⊢
    exact Classical.byContradiction fun o => h ⟨_,by simp; omega,ha,o⟩
  let H : Game M := ⟨P,P.property List.nil_prefix ht,hp,∅,Set.empty_subset _⟩
  let Q := subgameTree H ⟨t,ht⟩
  refine ⟨_, .safe Q ⟨ht,.inl (List.prefix_refl _)⟩ (fun _ a => a.1)
    (fun _ a => a.2) (restrictPruned P hp t ht) ?_ ?_⟩
  · rintro s ⟨hs,p|⟨w,rfl⟩⟩
    · exact rPrefix p (by simpa using inside [] (by simpa using ht))
    · exact inside w hs
  · intro s _ p _ a ha
    exact ⟨ha,.inr (p.trans (List.prefix_append _ _))⟩

private theorem parent {l : List (Move M)} (h : Legal G F k l) :
    Legal G F k l.dropLast := by
  cases h with
  | early s m e =>
    induction s using List.reverseRecOn with
    | nil => exact .early [] m e
    | append_singleton t a _ =>
      rw [List.map_append, List.map_singleton, List.dropLast_concat]
      exact .early t (G.tree.property (List.prefix_append _ _) m) (by simp at e; omega)
  | offered s a P e o =>
    rw [List.dropLast_concat]
    exact .early s (G.tree.property (List.prefix_append _ _) o.choose) e.le
  | later s a b P r v e o rep m p =>
    induction v using List.reverseRecOn with
    | nil =>
      rw [List.map_nil,List.append_nil,show [(a,Tag.offer P),(b,r)] =
        [(a,Tag.offer P)] ++ [(b,r)] from rfl, ← List.append_assoc,List.dropLast_concat]
      exact .offered s a P e o
    | append_singleton v c _ =>
      rw [List.map_append,List.map_singleton,← List.append_assoc,List.dropLast_concat]
      rw [← List.append_assoc] at m
      refine .later s a b P r v e o rep (G.tree.property (List.prefix_append _ _) m) ?_
      cases rep with
      | exit w _ _ _ =>
        exact Or.elim p (fun h => Or.inl ((List.prefix_append _ _).trans h))
          (List.prefix_or_prefix_of_prefix (List.prefix_append _ _))
      | safe Q _ _ _ _ _ _ =>
        change _ ++ (v ++ [c]) ∈ Q.val at p
        rw [← List.append_assoc] at p
        exact Q.property (List.prefix_append _ _) p

private theorem legalTree : IsTree {s | Legal G F k s} := by
  rintro s _ ⟨w,rfl⟩ h
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    apply ih
    rw [← List.append_assoc] at h
    simpa using parent (show Legal G F k _ from h)

private theorem legalNext {l : List (Move M)} (h : Legal G F k l) :
    ∃ d, Legal G F k (l ++ [d]) := by
  cases h with
  | early s m e =>
    obtain ⟨a,ha⟩ := G.pruned _ m
    rcases e.eq_or_lt with e|e
    · exact ⟨_,.offered s a _ e (fullOffer _ ha)⟩
    · refine ⟨plain a,?_⟩
      simpa using Legal.early (G := G) (F := F) (k := k) _ ha (by simp; omega)
  | offered s a P e o =>
    obtain ⟨hs,hp⟩ := o
    obtain ⟨b,hb⟩ := hp.2.2.1 _ hp.1
    have m := (hp.2.1 hb).1
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hb m
    obtain ⟨r,hr⟩ := replyExists (F := F) P hp.2.2.1 _ hb
    refine ⟨(b,r),?_⟩
    have p : Follows (s ++ [a,b]) [] r := by
      cases hr with
      | exit => exact Or.inl List.nil_prefix
      | safe Q root => simpa [Follows] using root
    simpa using Legal.later s a b P r [] e ⟨hs,hp⟩ hr (by simpa using m) p
  | later s a b P r v e o rep m p =>
    have sub : P.val ⊆ G.tree.val := fun _ h => (o.choose_spec.2.1 h).1
    suffices ∃ c, (s ++ [a,b]) ++ v ++ [c] ∈ G.tree.val ∧
        Follows (s ++ [a,b]) (v ++ [c]) r by
      obtain ⟨c,hc,q⟩ := this
      refine ⟨plain c,?_⟩
      rw [List.append_assoc] at hc
      simpa using Legal.later s a b P r (v ++ [c]) e o rep hc q
    cases rep with
    | safe Q _ hsub _ prune =>
      obtain ⟨c,hc⟩ := prune _ p
      exact ⟨c,sub (hsub hc),by simpa [Follows] using hc⟩
    | exit w _ hw =>
      by_cases q : w <+: v
      · obtain ⟨c,hc⟩ := G.pruned _ m
        exact ⟨c,hc,Or.inr (q.trans (List.prefix_append _ _))⟩
      obtain ⟨d,rfl⟩ := Or.resolve_right p q
      cases d with
      | nil => simp at q
      | cons c d =>
        have hv : v ++ [c] <+: v ++ c :: d := ⟨d,by simp⟩
        refine ⟨c,G.tree.property ?_ (sub hw),Or.inl hv⟩
        rw [List.append_assoc,List.prefix_append_right_inj]
        exact hv

private def aux (G : Game M) (F : Set (Run M)) (k : ℕ) : Game (Move M) :=
  ⟨⟨{s | Legal G F k s},legalTree⟩,Legal.early [] G.root (Nat.zero_le _),fun _ h => legalNext h,∅,Set.empty_subset _⟩

private theorem forget {l : List (Move M)} (h : Legal G F k l) :
    l.map Prod.fst ∈ G.tree.val := by
  cases h with
  | early s m => simpa [List.map_map, Function.comp_def,plain] using m
  | offered s a P e o => simpa [List.map_map, Function.comp_def,plain] using o.choose
  | later s a b P r v e o rep m => simpa [List.map_map, Function.comp_def,plain] using m

private def proj (G : Game M) (F : Set (Run M)) (k : ℕ) :
    Projection k (aux G F k) G where
  project s := ⟨_,forget (show Legal G F k _ from s.property)⟩
  length_eq _ := List.length_map _
  prefix_map _ _ h := h.map _
  early := by
    let i : Move M ↪ Move M ⊕ M := Function.Embedding.inl
    let j : M ↪ Move M ⊕ M := ⟨fun a => i (plain a),fun a b h => congrArg Prod.fst (i.injective h)⟩
    have eq (l : List (Move M)) (h : Legal G F k l) (e : l.length ≤ 2*k) :
        l.map i = (l.map Prod.fst).map j := by
      cases h with
      | early => simp only [List.map_map]; rfl
      | offered => simp at e; omega
      | later => simp at e; omega
    refine ⟨i,j,Set.Subset.antisymm ?_ ?_,fun s => eq _ s.property⟩
    · rintro _ ⟨l,⟨h,e⟩,rfl⟩
      exact ⟨_,⟨forget (show Legal G F k _ from h),by simpa using e⟩,(eq l h e).symm⟩
    · rintro _ ⟨s,⟨h,e⟩,rfl⟩
      exact ⟨s.map plain,⟨Legal.early s h e,by simpa using e⟩,by rw [List.map_map]; rfl⟩

private theorem neighborhood [TopologicalSpace M] [DiscreteTopology M]
    {T : PT M} {A : Set (body T)} (h : IsOpen A) (x : body T) (hx : x ∈ A) :
    ∃ n, ∀ y : body T, initial y.val n = initial x.val n → y ∈ A := by
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp h
  obtain ⟨_,⟨z,n,rfl⟩,hz,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => M)).exists_subset_of_mem_open
      (show x.val ∈ U from hx) hU
  rw [← PiNat.mem_cylinder_iff_eq.mp hz, ← cylinder_initial] at sub
  refine ⟨n,fun y hy => sub ?_⟩
  change initial y.val (initial x.val n).length = _
  rwa [length_initial]

private def down (x : body (aux G F k).tree) : body G.tree :=
  ⟨Prod.fst ∘ x.val,fun n => by
    rw [C06_01.ini_map]
    exact forget (show Legal G F k _ from x.property n)⟩

private theorem lateInfo (x : body (aux G F k).tree) (n : ℕ) (hn : 2*k+1 < n) :
    (Safe (x.val (2*k+1)).2 → R F (initial (down x).val n)) ∧
    (∀ w, (x.val (2*k+1)).2 = .exit w → w.length + (2*k+2) ≤ n →
      (down x).val ∉ F) ∧
    (Safe (x.val (2*k+1)).2 ∨ ∃ w, (x.val (2*k+1)).2 = .exit w) := by
  have h : Legal G F k (initial x.val n) := x.property n
  generalize he : initial x.val n = l at h
  have len : l.length = n := he ▸ length_initial x.val n
  have tag : (x.val (2*k+1)).2 = (l[2*k+1]'(by omega)).2 := by
    subst l
    simp [initial]
  have m : initial (down x).val n = l.map Prod.fst := by
    rw [← he]
    exact C06_01.ini_map Prod.fst x.val n
  rw [tag,m]
  cases h with
  | early => simp at len; omega
  | offered => simp at len; omega
  | later s a b P r v e o rep mem p =>
    have ix : 2*k+1 = (s.map plain).length + 1 := by simp [e]
    simp only [List.append_assoc,List.cons_append,List.nil_append,
      List.getElem_append_right (show (s.map plain).length ≤ 2*k+1 by omega),
      show 2*k+1 - (s.map plain).length = 1 by omega,List.getElem_cons_succ,
      List.getElem_cons_zero]
    cases rep with
    | safe Q root sub past pr inside =>
      refine ⟨fun _ => ?_, by simp, Or.inl trivial⟩
      simpa [Function.comp_def,plain] using inside _ p
    | exit w ev hw out =>
      refine ⟨by simp [Safe],?_,Or.inr ⟨w,rfl⟩⟩
      rintro _ eqw bound hf
      cases eqw
      have le : w.length ≤ v.length := by simp at len; omega
      have q : w <+: v := by
        rcases p with p|p
        · rw [p.eq_of_length (p.length_le.antisymm le)]
        · exact p
      apply out
      apply rPrefix (t := initial (down x).val n) _ ⟨_,hf,by rw [length_initial]⟩
      rw [m,List.map_append,List.map_append]
      simpa [Function.comp_def,plain] using (List.prefix_append_right_inj (s ++ [a,b])).mpr q

private structure Stage where
  α : Type u
  game : Game α
  top : TopologicalSpace α
  disc : @DiscreteTopology α top

attribute [local instance] Stage.top Stage.disc
private abbrev Paths (X : Stage) := body X.game.tree

private def Resolves (X : Stage.{u}) (A : Set (Paths X)) (k : ℕ) :=
  ∃ (Y : Stage.{u}) (C : KCover k Y.game X.game) (f : Paths Y → Paths X),
    Induces C.toProjection f ∧ Continuous f ∧ IsClopen (f ⁻¹' A)

private theorem inducedUnique {N : Type u} {S : Game N} {π : Projection k S G}
    {f g : body S.tree → body G.tree} (hf : Induces π f) (hg : Induces π g) : f = g := by
  funext x
  apply Subtype.ext
  funext n
  have e := (hf x (n+1)).symm.trans (hg x (n+1))
  rw [C06_01.snoc,C06_01.snoc] at e
  exact (List.append_singleton_inj.mp e).2

private theorem closedStep (hI : TransferI.Expected.transfer.{u})
    (hII : TransferII.Expected.transfer.{u}) (hb : LimitCover.Expected.branch.{u,u})
    (X : Stage.{u}) (A : Set (Paths X)) (ha : IsClosed A) (k : ℕ) : Resolves X A k := by
  classical
  let B := Subtype.val '' A
  let S := aux X.game B k
  let π := proj X.game B k
  let : TopologicalSpace (Move X.α) := ⊥
  let Y : Stage := ⟨Move X.α,S,⊥,⟨rfl⟩⟩
  let _ : DiscreteTopology Y.α := Y.disc
  obtain ⟨i⟩ := hI X.game B k S π rfl (fun _ => rfl)
  obtain ⟨j⟩ := hII X.game B k S π rfl (fun _ => rfl)
  let C : KCover k Y.game X.game := ⟨π,fun p => match p with
    | .I => i
    | .II => j⟩
  have hd : Induces C.toProjection down :=
    fun x n => (C06_01.ini_map Prod.fst x.val n).symm
  refine ⟨Y,C,down,hd,?_,?_⟩
  · obtain ⟨f,hf,cf⟩ := hb C.toProjection
    rwa [inducedUnique hd hf]
  have eq : (down (G := X.game) (F := B) (k := k)) ⁻¹' A =
      (fun x : Paths Y => x.val (2*k+1)) ⁻¹' {a : Move X.α | Safe a.2} := by
    ext x
    change down x ∈ A ↔ Safe (x.val (2*k+1)).2
    constructor
    · intro hx
      rcases (lateInfo x (2*k+2) (by omega)).2.2 with h|⟨w,hw⟩
      · exact h
      · exact False.elim ((lateInfo x (w.length + (2*k+2)) (by omega)).2.1 w hw
          le_rfl ⟨down x,hx,rfl⟩)
    · intro hs
      by_contra h
      obtain ⟨n,hn⟩ := neighborhood ha.isOpen_compl (down x) h
      obtain ⟨_,⟨y,hy,rfl⟩,ey⟩ := (lateInfo x (n + (2*k+2)) (by omega)).1 hs
      apply hn y _ hy
      rw [length_initial] at ey
      have p := initial_prefix y.val (show n ≤ n + (2*k+2) by omega)
      rw [ey] at p
      have q := initial_prefix (down x).val (show n ≤ n + (2*k+2) by omega)
      rw [List.prefix_iff_eq_take.mp p,List.prefix_iff_eq_take.mp q,length_initial,length_initial]
  rw [eq]
  have hc : Continuous (fun x : Paths Y => x.val (2*k+1)) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isClopen_discrete _).preimage hc

private theorem inducedComp {X Y Z : Stage.{u}} {a b c : ℕ}
    {C : KCover a X.game Y.game} {D : KCover b Y.game Z.game}
    {E : KCover c X.game Z.game} (h : ∀ s, E.project s = D.project (C.project s))
    {f : Paths X → Paths Y} {g : Paths Y → Paths Z}
    (hf : Induces C.toProjection f) (hg : Induces D.toProjection g) :
    Induces E.toProjection (g ∘ f) := by
  intro x n
  rw [h]
  have eq : C.project ⟨initial x.val n,x.property n⟩ =
      ⟨initial (f x).val n,(f x).property n⟩ := Subtype.ext (hf x n)
  rw [eq]
  exact hg _ _

private def Good {W : Type u} [TopologicalSpace W] (A : Set W) :=
  ∀ (X : Stage.{u}) (g : Paths X → W), Continuous g → ∀ k, Resolves X (g ⁻¹' A) k

private structure Over (W : Type u) [TopologicalSpace W] where
  base : Stage.{u}
  map : Paths base → W
  cont : Continuous map

private theorem unionStep (hb : LimitCover.Expected.branch.{u,u})
    (hc : LimitCover.Expected.compose.{u,u,u}) (ht : LimitCover.Expected.tower.{u})
    (closed : ∀ (X : Stage.{u}) (A : Set (Paths X)), IsClosed A → ∀ k, Resolves X A k)
    {W : Type u} [TopologicalSpace W] (A : ℕ → Set W) (ih : ∀ n, Good (A n)) :
    Good (⋃ n, A n) := by
  classical
  intro X g cg k
  have step (n : ℕ) (V : Over W) : ∃ (U : Over W)
      (C : KCover (k+n) U.base.game V.base.game) (f : Paths U.base → Paths V.base),
      Induces C.toProjection f ∧ U.map = V.map ∘ f ∧ IsClopen (U.map ⁻¹' A n) := by
    obtain ⟨Y,C,f,hf,cf,cl⟩ := ih n V.base V.map V.cont (k+n)
    exact ⟨⟨Y,V.map ∘ f,V.cont.comp cf⟩,C,f,hf,rfl,cl⟩
  choose next C f hf hm ha using step
  let V : ℕ → Over W := Nat.rec ⟨X,g,cg⟩ next
  let T := fun n => (V n).base
  let P : ∀ n, KCover (k+n) (T (n+1)).game (T n).game := fun n => C n (V n)
  obtain ⟨L,S,D,comm,_⟩ := ht k (fun n => (T n).α) (fun n => (T n).game) P
  let _ : TopologicalSpace L := ⊥
  let _ : DiscreteTopology L := ⟨rfl⟩
  let Y : Stage := ⟨L,S,⊥,⟨rfl⟩⟩
  have legs (n : ℕ) : ∃ d : Paths Y → Paths (T n),
      Induces (D n).toProjection d ∧ Continuous d := hb (D n).toProjection
  choose d hd cd using legs
  have stable (n : ℕ) : g ∘ d 0 = (V n).map ∘ d n := by
    induction n with
    | zero => rfl
    | succ n e =>
      have eq : d n = f n (V n) ∘ d (n+1) :=
        inducedUnique (hd n) (inducedComp (X := Y) (Y := T (n+1)) (Z := T n)
          (C := D (n+1)) (D := P n) (E := D n) (comm n) (hd (n+1)) (hf n (V n)))
      rw [e,eq]
      exact congrArg (fun m => m ∘ d (n+1)) (hm n (V n)).symm
  have op : IsOpen ((g ∘ d 0) ⁻¹' (⋃ n, A n)) := by
    rw [Set.preimage_iUnion]
    apply isOpen_iUnion
    intro n
    rw [stable (n+1)]
    exact (ha n (V n)).isOpen.preimage (cd (n+1))
  obtain ⟨Z,B,b,hb',cb,cl⟩ := closed Y _ op.isClosed_compl k
  obtain ⟨E,he,_⟩ := hc B (D 0)
  have hk : min k (k+0) = k := min_self _
  generalize min k (k+0) = m at E he hk
  subst m
  refine ⟨Z,E,d 0 ∘ b,?_,(cd 0).comp cb,?_⟩
  · exact inducedComp (X := Z) (Y := Y) (Z := X) (C := B) (D := D 0) (E := E) he hb' (hd 0)
  · rw [Set.preimage_compl] at cl
    exact isClopen_compl_iff.mp cl

theorem clopenCover_conditional
    (hb : LimitCover.Expected.branch.{u,u})
    (hc : LimitCover.Expected.compose.{u,u,u})
    (ht : LimitCover.Expected.tower.{u})
    (hI : TransferI.Expected.transfer.{u})
    (hII : TransferII.Expected.transfer.{u}) :
    Expected.clopenCover.{u} := by
  intro M top disc G h k
  have closed := closedStep hI hII hb
  have inductionBorel (A : Set (body G.tree)) (ha : @MeasurableSet _ (borel _) A) :
      Good A := by
    rw [borel_eq_generateFrom_isClosed] at ha
    change MeasurableSpace.GenerateMeasurable {s | IsClosed s} A at ha
    induction ha with
    | basic U hU =>
      intro X g cg k
      exact closed X _ (IsClosed.preimage cg hU) k
    | empty =>
      intro X g cg k
      exact closed X _ isClosed_empty k
    | compl U _ ih =>
      intro X g cg k
      obtain ⟨Y,C,f,hf,cf,cl⟩ := ih X g cg k
      exact ⟨Y,C,f,hf,cf,cl.compl⟩
    | iUnion U _ ih => exact unionStep hb hc ht closed U ih
  let X : Stage := ⟨M,G,top,disc⟩
  obtain ⟨Y,C,f,hf,cf,cl⟩ := inductionBorel _ h X id continuous_id k
  refine ⟨Y.α,Y.game,C,f,hf,?_⟩
  have e : Y.top = ⊥ := Y.disc.eq_bot
  rw [← e]
  exact ⟨cf,cl⟩

private def changePay (S : Game M) (A : Set (body S.tree)) : Game M :=
  ⟨S.tree,S.root,S.pruned,Subtype.val '' A,by
    rintro _ ⟨x,_,rfl⟩
    exact x.property⟩

private theorem pay_eq (S : Game M) (A : Set (body S.tree)) (x : body S.tree) :
    x.val ∈ (changePay S A).payoff ↔ x ∈ A :=
  ⟨by rintro ⟨y,hy,e⟩; exact (Subtype.ext e : y = x) ▸ hy, fun h => ⟨x,h,rfl⟩⟩

private def changeCover {N : Type u} {S : Game N} (C : KCover k S G)
    (A : Set (body S.tree)) : KCover k (changePay S A) G where
  project := C.project
  length_eq := C.length_eq
  prefix_map := C.prefix_map
  early := C.early
  transfer p := {
    send := (C.transfer p).send
    early := (C.transfer p).early
    through_eq := (C.transfer p).through_eq
    lift := (C.transfer p).lift }

theorem determined_conditional
    (hb : LimitCover.Expected.branch.{u,u})
    (hc : LimitCover.Expected.compose.{u,u,u})
    (ht : LimitCover.Expected.tower.{u})
    (hI : TransferI.Expected.transfer.{u})
    (hII : TransferII.Expected.transfer.{u})
    (hw : LimitCover.Expected.win.{u,u}) :
    Expected.determined.{u} := by
  intro M top disc G h
  obtain ⟨N,S,C,f,hf,cf,cl⟩ := clopenCover_conditional hb hc ht hI hII G h 0
  let _ : TopologicalSpace N := ⊥
  let _ : DiscreteTopology N := ⟨rfl⟩
  let A := f ⁻¹' (Subtype.val ⁻¹' G.payoff)
  have op : OpenGame.OpenFor (changePay S A) .I := by
    intro x hx win
    obtain ⟨n,hn⟩ := neighborhood cl.isOpen ⟨x,hx⟩ ((pay_eq S A ⟨x,hx⟩).mp win)
    refine ⟨initial x n,by simp [cylinder],?_⟩
    intro y hy ey
    apply (pay_eq S A ⟨y,hy⟩).mpr
    apply hn
    simpa [cylinder] using ey
  obtain ⟨p,B,win⟩ := OpenGame.determined (changePay S A) (.inl op)
  exact ⟨p,_,hw (changeCover C A) f hf (pay_eq S A) p ⟨B,win.1⟩ win⟩

end PC2D1.FND06.C06_05

universe v8_closure_42ef25b11ef0fc59_u0
theorem _root_.«PC2D1».«FND06».«C06_05».«clopenCover» : _root_.«PC2D1».«FND06».«C06_05».«Expected».«clopenCover».{v8_closure_42ef25b11ef0fc59_u0} :=
  @_root_.«PC2D1».«FND06».«C06_05».«clopenCover_conditional».{v8_closure_42ef25b11ef0fc59_u0} (@_root_.«PC2D1».«FND06».«LimitCover».«branch».{v8_closure_42ef25b11ef0fc59_u0, v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«LimitCover».«compose».{v8_closure_42ef25b11ef0fc59_u0, v8_closure_42ef25b11ef0fc59_u0, v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«LimitCover».«tower».{v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«TransferI».«transfer».{v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«TransferII».«transfer».{v8_closure_42ef25b11ef0fc59_u0})
theorem _root_.«PC2D1».«FND06».«C06_05».«determined» : _root_.«PC2D1».«FND06».«C06_05».«Expected».«determined».{v8_closure_42ef25b11ef0fc59_u0} :=
  @_root_.«PC2D1».«FND06».«C06_05».«determined_conditional».{v8_closure_42ef25b11ef0fc59_u0} (@_root_.«PC2D1».«FND06».«LimitCover».«branch».{v8_closure_42ef25b11ef0fc59_u0, v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«LimitCover».«compose».{v8_closure_42ef25b11ef0fc59_u0, v8_closure_42ef25b11ef0fc59_u0, v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«LimitCover».«tower».{v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«TransferI».«transfer».{v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«TransferII».«transfer».{v8_closure_42ef25b11ef0fc59_u0}) (@_root_.«PC2D1».«FND06».«LimitCover».«win».{v8_closure_42ef25b11ef0fc59_u0, v8_closure_42ef25b11ef0fc59_u0})
