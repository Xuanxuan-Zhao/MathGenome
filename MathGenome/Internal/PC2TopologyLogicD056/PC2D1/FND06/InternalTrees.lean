import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalTrees
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.InternalTrees
open JointFoundations.FND02 hiding univ exist functionGraph
open JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Recursion
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o X D F T e x y s t n : M}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up" => Option.some

section Syntax
variable {α : Type} (E : M → M → Prop) (v : α → M)
@[local simp] private theorem satNot (p : Form α) :
    Core.satisfies E (p.not) v ↔ (¬ Core.satisfies E p v) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, FirstOrder.Language.Formula.realize_not]
@[local simp] private theorem satAnd (p q : Form α) :
    Core.satisfies E (p ⊓ q) v ↔ (Core.satisfies E p v ∧ Core.satisfies E q v) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, FirstOrder.Language.Formula.realize_inf]
@[local simp] private theorem satOr (p q : Form α) :
    Core.satisfies E (p ⊔ q) v ↔ (Core.satisfies E p v ∨ Core.satisfies E q v) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, FirstOrder.Language.Formula.realize_sup]
@[local simp] private theorem satImp (p q : Form α) :
    Core.satisfies E (p.imp q) v ↔ (Core.satisfies E p v → Core.satisfies E q v) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, FirstOrder.Language.Formula.realize_imp]
@[local simp] private theorem satIff (p q : Form α) :
    Core.satisfies E (p.iff q) v ↔ (Core.satisfies E p v ↔ Core.satisfies E q v) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, FirstOrder.Language.Formula.realize_iff]
@[local simp] private theorem satAll (p : Form (Option α)) :
    Core.satisfies E (univ p) v ↔ (∀ x, Core.satisfies E p (fun i => i.elim x v)) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, univClause]
@[local simp] private theorem satEx (p : Form (Option α)) :
    Core.satisfies E (exist p) v ↔ (∃ x, Core.satisfies E p (fun i => i.elim x v)) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, existClause]
@[local simp] private theorem satMem (a b : α) :
    Core.satisfies E (Core.mem a b) v ↔ E (v a) (v b) := Iff.rfl
@[local simp] private theorem satPair (a b c : α) :
    Core.satisfies E (Core.pair a b c) v ↔ kuratowski E (v a) (v b) (v c) :=
  (graphFormulas E v a b c).1
@[local simp] private theorem satEval (a b c : α) :
    Core.satisfies E (Core.eval a b c) v ↔ graphValue E (v a) (v b) (v c) :=
  (graphFormulas E v a b c).2.1
@[local simp] private theorem satGraph (a b : α) :
    Core.satisfies E (functionGraph a b) v ↔ graphOn E (v a) (v b) :=
  (graphFormulas E v a b a).2.2.1

private def agreeF (a b n : α) : Form α :=
  univ ((Core.mem v0 (up n)).imp (univ
    ((Core.eval (up (up a)) v1 v0).iff (Core.eval (up (up b)) v1 v0))))

@[local simp] private theorem satAgree (a b n : α) :
    Core.satisfies E (agreeF a b n) v ↔ Agree E (v a) (v b) (v n) := by
  simp [agreeF, Agree, Option.elim]

private def seqF (o n s : α) : Form α :=
  functionGraph s n ⊓ univ (univ ((Core.eval (up (up s)) v1 v0).imp
    (Core.mem v0 (up (up o)))))

@[local simp] private theorem satSeq (o n s : α) :
    Core.satisfies E (seqF o n s) v ↔ finiteSeq E (v o) (v n) (v s) := by
  simp [seqF, finiteSeq, Option.elim]

private def nodeF (o F x s : α) : Form α :=
  exist (Core.mem v0 (up o) ⊓ (seqF (up o) v0 (up s) ⊓
    exist (exist (Core.eval (up (up (up F))) v1 v0 ⊓
      (agreeF (up (up (up x))) v1 v2 ⊓ agreeF (up (up (up s))) v0 v2)))))

@[local simp] private theorem satNode (o F x s : α) :
    Core.satisfies E (nodeF o F x s) v ↔ Node E (v o) (v F) (v x) (v s) := by
  simp [nodeF, Node, Option.elim]

private def treeF (o F x T : α) : Form α :=
  univ ((Core.mem v0 (up T)).iff (nodeF (up o) (up F) (up x) v0))

@[local simp] private theorem satTree (o F x T : α) :
    Core.satisfies E (treeF o F x T) v ↔
      ∀ s, E s (v T) ↔ Node E (v o) (v F) (v x) s := by
  simp [treeF, Option.elim]

private def diffF (s t k : α) : Form α :=
  exist (exist (Core.eval (up (up s)) (up (up k)) v1 ⊓
    (Core.eval (up (up t)) (up (up k)) v0 ⊓ Core.mem v1 v0)))

@[local simp] private theorem satDiff (s t k : α) :
    Core.satisfies E (diffF s t k) v ↔
      ∃ a b, graphValue E (v s) (v k) a ∧ graphValue E (v t) (v k) b ∧ E a b := by
  simp [diffF, Option.elim]

private def kbF (s t : α) : Form α :=
  exist (exist (functionGraph (up (up s)) v1 ⊓ (functionGraph (up (up t)) v0 ⊓
    ((Core.mem v0 v1 ⊓ agreeF (up (up s)) (up (up t)) v0) ⊔
      exist (Core.mem v0 v2 ⊓ (Core.mem v0 v1 ⊓
        (agreeF (up (up (up s))) (up (up (up t))) v0 ⊓
         diffF (up (up (up s))) (up (up (up t))) v0)))))))

@[local simp] private theorem satKB (s t : α) :
    Core.satisfies E (kbF s t) v ↔ KB E (v s) (v t) := by
  simp [kbF, KB, Option.elim]

private def beforeF (e T i j : α) : Form α :=
  exist (exist (Core.eval (up (up e)) (up (up i)) v1 ⊓
    (Core.eval (up (up e)) (up (up j)) v0 ⊓
      ((Core.mem v1 (up (up T)) ⊓ (Core.mem v0 (up (up T)) ⊓ kbF v1 v0)) ⊔
       ((Core.mem v0 (up (up T))).not ⊓
         (Core.mem v1 (up (up T)) ⊔ Core.mem (up (up i)) (up (up j))))))))

@[local simp] private theorem satBefore (e T i j : α) :
    Core.satisfies E (beforeF e T i j) v ↔ Before E (v e) (v T) (v i) (v j) := by
  simp [beforeF, Before, Option.elim]

private def entryF (e T z : α) : Form α :=
  exist (exist (Core.pair v1 v0 (up (up z)) ⊓ beforeF (up (up e)) (up (up T)) v1 v0))

@[local simp] private theorem satEntry (e T z : α) :
    Core.satisfies E (entryF e T z) v ↔
      ∃ i j, kuratowski E i j (v z) ∧ Before E (v e) (v T) i j := by
  simp [entryF, Option.elim]

private def orderF (U e x R : α) : Form α :=
  exist (Core.eval (up U) (up x) v0 ⊓
    univ ((Core.mem v0 (up (up R))).iff (entryF (up (up e)) v1 v0)))

private theorem satOrder (U e x R : α) :
    Core.satisfies E (orderF U e x R) v ↔
      ∃ T, graphValue E (v U) (v x) T ∧
        ∀ z, E z (v R) ↔ ∃ i j, kuratowski E i j z ∧ Before E (v e) T i j := by
  simp [orderF, Option.elim]
end Syntax

private theorem buildGraph (H : modelsZF E) (D : M) (P : M → M → Prop)
    {k : ℕ} (p : Form (Option (Option (Fin k)))) (v : Fin k → M)
    (real : ∀ x y, instanceRel E p v x y ↔ P x y)
    (total : ∀ x, E x D → ∃! y, P x y) :
    ∃ g, graphOn E g D ∧ ∀ x y, graphValue E g x y ↔ E x D ∧ P x y := by
  obtain ⟨g,⟨hg,h⟩,_⟩ := exactGraph E H p v D (by simpa only [real] using total)
  exact ⟨g,hg,fun x y => (h x y).trans (and_congr_right' (real x y))⟩

theorem synchronizedTrees (H : modelsZF E) (ho : leastInductive E o) (D F : M) :
    ∃ U, graphOn E U D ∧ ∀ x T, graphValue E U x T ↔
      E x D ∧ ∀ s, E s T ↔ Node E o F x s := by
  apply buildGraph H D _ (k := 2) (treeF (up (up 0)) (up (up 1)) v1 v0)
    (fun i => if i = 0 then o else F)
  · intro x T
    exact satTree E (fun i => i.elim T (fun j => j.elim x
      (fun i : Fin 2 => if i = 0 then o else F))) (up (up 0)) (up (up 1)) v1 v0
  intro x _
  obtain ⟨S,hS,_⟩ := (finiteSequences E H o ho o).1
  let v := fun i : Fin 3 => if i = 0 then o else if i = 1 then F else x
  obtain ⟨T,hT,_⟩ := exactSubset E H (nodeF (up 0) (up 1) (up 2) v0) v S
  have ht : ∀ s, E s T ↔ Node E o F x s := by
    intro s
    have h : Core.satisfies E (nodeF (up 0) (up 1) (up 2) v0)
        (fun i => i.elim s v) ↔ Node E o F x s :=
      satNode E (fun i => i.elim s v) (up 0) (up 1) (up 2) v0
    refine (hT s).trans ((and_congr_right' h).trans ?_)
    exact and_iff_right_of_imp fun ⟨n,hn,hs,_⟩ => (hS s).mpr ⟨n,hn,hs⟩
  exact ⟨T,ht,fun _ h => extSet H fun s => (h s).trans (ht s).symm⟩

omit [Nonempty M] in
theorem Agree.chain {z m : M} (a : Agree E x y m) (b : Agree E y z n)
    (l : incl E m n) : Agree E x z m :=
  fun i hi u => (a i hi u).trans (b i (l i hi) u)

omit [Nonempty M] in
theorem Agree.flip (a : Agree E x y n) : Agree E y x n :=
  fun i hi u => (a i hi u).symm

theorem synchronizedTree (H : modelsZF E) (ho : leastInductive E o)
    (hT : ∀ s, E s T ↔ Node E o F x s) : Tree E o T := by
  intro s hs
  obtain ⟨n,hn,hf,a,b,hp,hx,ha⟩ := (hT s).mp hs
  refine ⟨n,hn,hf,?_⟩
  intro m hm t ht hg
  have l := ((omegaOrder E H o ho).2 n hn).1 m hm
  exact (hT t).mpr ⟨m,(omegaOrder E H o ho).1 n hn m hm,ht,a,b,hp,
    fun i hi => hx i (l i hi),hg.chain ha l⟩

theorem synchronizedBranch (H : modelsZF E) (ho : leastInductive E o)
    (hc : ClosedOn E o X D F) (hx : E x D)
    (hT : ∀ s, E s T ↔ Node E o F x s) (y : M) :
    Branch E o T y ↔ graphValue E F x y := by
  constructor
  · rintro ⟨hy,ht⟩
    apply hc.2.2 x hx y hy
    intro n hn
    obtain ⟨s,hs,gs,ag⟩ := ht n hn
    obtain ⟨m,hm,hf,a,b,hp,ha,hb⟩ := (hT s).mp hs
    have eq := ((finiteSequences E H o ho o).2 m hm).2 s hf |>.1 n gs
    subst m
    exact ⟨a,b,hp,ha,ag.flip.chain hb (fun _ h => h)⟩
  · intro h
    obtain ⟨z,hz,p⟩ := h
    obtain ⟨a,_,b,hy,q⟩ := hc.2.1 z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x y a b z z p q).mp rfl
    refine ⟨hy,?_⟩
    intro n hn
    obtain ⟨s,hr,_⟩ := existsRestriction E H y n
    have gs := restrOn H hy.1 ((omegaOrder E H o ho).1 n hn) hr
    have sub : incl E s y := fun t ht => ((hr t).mp ht).1
    have fs : finiteSeq E o n s := ⟨gs,fun i u hu => hy.2 i u (valSub sub hu)⟩
    have ag : Agree E s y n := by
      intro i hi u
      refine ⟨valSub sub,?_⟩
      rintro ⟨w,hw,r⟩
      exact ⟨w,(hr w).mpr ⟨hw,i,hi,u,r⟩,r⟩
    exact ⟨s,(hT s).mpr ⟨n,hn,fs,x,y,⟨z,hz,p⟩,fun _ _ _ => Iff.rfl,ag⟩,gs,ag⟩

def Presents (E : M → M → Prop) (e T R : M) :=
  ∀ z, E z R ↔ ∃ i j, kuratowski E i j z ∧ Before E e T i j

theorem Presents.compare {R : M} (H : modelsZF E) (h : Presents E e T R) (i j : M) :
    graphValue E R i j ↔ Before E e T i j := by
  constructor
  · rintro ⟨z,hz,p⟩
    obtain ⟨a,b,q,hb⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i j a b z z p q).mp rfl
    exact hb
  · intro hb
    obtain ⟨z,p,_⟩ := pairExists E H i j
    exact ⟨z,(h z).mpr ⟨i,j,p,hb⟩,p⟩

theorem orderSet (H : modelsZF E) (he : Enumeration E o e) (T : M) :
    ∃! R, Presents E e T R := by
  obtain ⟨P,hP,_⟩ := existsProduct E H o o
  let v := fun i : Fin 2 => if i = 0 then e else T
  obtain ⟨R,hR,_⟩ := exactSubset E H (entryF (up 0) (up 1) v0) v P
  have hr : Presents E e T R := by
    intro z
    have h : Core.satisfies E (entryF (up 0) (up 1) v0)
        (fun i => i.elim z v) ↔ ∃ i j, kuratowski E i j z ∧ Before E e T i j :=
      satEntry E (fun i => i.elim z v) (up 0) (up 1) v0
    refine (hR z).trans ((and_congr_right' h).trans (and_iff_right_of_imp ?_))
    rintro ⟨i,j,p,s,t,hs,ht,_⟩
    exact (hP z).mpr ⟨i,(he.1.1.1 i).mpr ⟨s,hs⟩,j,(he.1.1.1 j).mpr ⟨t,ht⟩,p⟩
  exact ⟨R,hr,fun _ h => extSet H fun z => (h z).trans (hr z).symm⟩

theorem orderFamily {U : M} (H : modelsZF E) (he : Enumeration E o e) (hu : graphOn E U D) :
    ∃ V, graphOn E V D ∧ ∀ x R, graphValue E V x R ↔
      E x D ∧ ∃ T, graphValue E U x T ∧ Presents E e T R := by
  apply buildGraph H D _ (k := 2) (orderF (up (up 0)) (up (up 1)) v1 v0)
    (fun i => if i = 0 then U else e)
  · intro x R
    exact satOrder E (fun i => i.elim R (fun j => j.elim x
      (fun i : Fin 2 => if i = 0 then U else e))) (up (up 0)) (up (up 1)) v1 v0
  intro x hx
  obtain ⟨T,ht,ut⟩ := hu.1.2 x hx
  obtain ⟨R,hr,ur⟩ := orderSet H he T
  refine ⟨R,⟨T,ht,hr⟩,?_⟩
  rintro S ⟨T',ht',hs⟩
  rw [ut T' ht'] at hs
  exact ur S hs

private theorem nodeTransfer {i : M} (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hn : E n o) (ag : Agree E x y n) (hi : E i n)
    (hs : graphValue E e i s) (h : Node E o F x s) : Node E o F y s := by
  obtain ⟨m,hm,hf,l⟩ := he.2.1 i s hs
  obtain ⟨k,_,hk,a,b,hp,ha,hb⟩ := h
  have eq := ((finiteSequences E H o ho o).2 m hm).2 s hf |>.1 k hk.1
  subst k
  have sub := ((omegaOrder E H o ho).2 n hn).1 i hi
  exact ⟨m,hm,hf,a,b,hp,fun j hj u => (ag j (sub j (l j hj)) u).symm.trans (ha j hj u),hb⟩

theorem localComparison {S R Q i j : M} (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hn : E n o) (ag : Agree E x y n) (hi : E i n) (hj : E j n)
    (ht : ∀ s, E s T ↔ Node E o F x s) (hs : ∀ s, E s S ↔ Node E o F y s)
    (hr : Presents E e T R) (hq : Presents E e S Q) :
    graphValue E R i j ↔ graphValue E Q i j := by
  have same (k : M) (hk : E k n) (s : M) (h : graphValue E e k s) : E s T ↔ E s S :=
    (ht s).trans (Iff.trans ⟨nodeTransfer H ho he hn ag hk h,
      nodeTransfer H ho he hn ag.flip hk h⟩ (hs s).symm)
  rw [hr.compare H,hq.compare H]
  constructor
  · rintro ⟨s,t,a,b,h⟩
    exact ⟨s,t,a,b,by rwa [← same i hi s a,← same j hj t b]⟩
  · rintro ⟨s,t,a,b,h⟩
    exact ⟨s,t,a,b,by rwa [same i hi s a,same j hj t b]⟩

theorem assignmentOfOrders (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hc : ClosedOn E o X D F)
    (kb : ∀ T R, Tree E o T → Presents E e T R → Orders E o e T R) :
    ∃ U V, Assignment E o e D F U V := by
  obtain ⟨U,hu,gu⟩ := synchronizedTrees H ho D F
  obtain ⟨V,hv,gv⟩ := orderFamily H he hu
  refine ⟨U,V,hu,hv,?_,?_⟩
  · intro x hx T R ht hr
    obtain ⟨_,S,hs,hp⟩ := (gv x R).mp hr
    have eq := (hu.1.2 x hx).unique hs ht
    subst S
    have nodes := ((gu x T).mp ht).2
    have tree := synchronizedTree H ho nodes
    have br := synchronizedBranch H ho hc hx nodes
    have ord := kb T R tree hp
    exact ⟨nodes,tree,br,ord,ord.2.2.2.2.trans (not_congr (exists_congr br))⟩
  · intro x y R S hr hs n hn ag i hi j hj
    obtain ⟨_,T,ht,hp⟩ := (gv x R).mp hr
    obtain ⟨_,Q,hq,hb⟩ := (gv y S).mp hs
    exact localComparison H ho he hn ag hi hj ((gu x T).mp ht).2 ((gu y Q).mp hq).2 hp hb

open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

private theorem leastWhere (H : modelsZF E) (A : M) (P : M → Prop)
    {k : ℕ} (p : Form (Option (Fin k))) (v : Fin k → M)
    (real : ∀ x, Core.satisfies E p (fun i => i.elim x v) ↔ P x)
    (ex : ∃ x, E x A ∧ P x) :
    ∃ x, E x A ∧ P x ∧ ∀ y, E y A → P y → ¬ E y x := by
  obtain ⟨B,hB,_⟩ := exactSubset E H p v A
  have hb := fun x => (hB x).trans (and_congr_right' (real x))
  obtain ⟨x,hx,hmin⟩ := minimalMember H B ((exists_congr hb).mpr ex)
  exact ⟨x,((hb x).mp hx).1,((hb x).mp hx).2,
    fun y hy hp => hmin y ((hb y).mpr ⟨hy,hp⟩)⟩

private theorem domainEq {m : M} (H : modelsZF E) (a : graphOn E s m)
    (b : graphOn E s n) : m = n :=
  extSet H fun i => (a.1.1 i).trans (b.1.1 i).symm

private theorem graphEq (H : modelsZF E) (a : graphOn E s n)
    (b : graphOn E t n) (h : Agree E s t n) : s = t := by
  have sub {u v : M} (g : graphOn E u n) (ag : Agree E u v n) : incl E u v := by
    intro z hz
    obtain ⟨i,hi,y,p⟩ := g.2 z hz
    obtain ⟨w,hw,q⟩ := (ag i hi y).mp ⟨z,hz,p⟩
    rwa [(pairExists E H i y).unique p q]
  exact extSet H fun z => ⟨sub a h z,sub b h.flip z⟩

private theorem kbShorter {m : M} (H : modelsZF E) (ho : leastInductive E o)
    (hm : E m o) (hn : E n o) (l : E m n ∨ m = n)
    (a : finiteSeq E o m s) (b : finiteSeq E o n t) (ne : s ≠ t) :
    KB E s t ∨ KB E t s := by
  by_cases h : Agree E s t m
  · rcases l with l | rfl
    · exact .inr ⟨n,m,b.1,a.1,.inl ⟨l,h.flip⟩⟩
    exact (ne (graphEq H a.1 b.1 h)).elim
  have bad : ∃ i, E i m ∧ ¬ (∀ u, graphValue E s i u ↔ graphValue E t i u) := by
    by_contra! hh
    exact h hh
  let v := fun i : Fin 2 => if i = 0 then s else t
  let p : Form (Option (Fin 2)) := (univ ((Core.eval (up (up 0)) v1 v0).iff
    (Core.eval (up (up 1)) v1 v0))).not
  have real (i : M) : Core.satisfies E p (fun j => j.elim i v) ↔
      ¬ (∀ u, graphValue E s i u ↔ graphValue E t i u) := by
    simp only [p,satNot,satAll,satIff,satEval]
    rfl
  obtain ⟨i,hi,hd,least⟩ := leastWhere H m _ p v real bad
  have ag : Agree E s t i := fun j hj => Classical.byContradiction fun hn =>
    least j (((omegaOrder E H o ho).2 m hm).1 i hi j hj) hn hj
  have hin : E i n := by
    rcases l with l | rfl
    · exact ((omegaOrder E H o ho).2 n hn).1 m l i hi
    exact hi
  obtain ⟨u,hu,uu⟩ := a.1.1.2 i hi
  obtain ⟨w,hw,uw⟩ := b.1.1.2 i hin
  rcases ((omegaOrder E H o ho).2 w (b.2 i w hw)).2.2.2.1 u (a.2 i u hu) with h|rfl|h
  · exact .inl ⟨m,n,a.1,b.1,.inr ⟨i,hi,hin,ag,u,w,hu,hw,h⟩⟩
  · exact (hd fun z => ⟨fun hz => (uu z hz).symm ▸ hw,fun hz => (uw z hz).symm ▸ hu⟩).elim
  · exact .inr ⟨n,m,b.1,a.1,.inr ⟨i,hin,hi,ag.flip,w,u,hw,hu,h⟩⟩

private theorem kbIrrefl (H : modelsZF E) (ho : leastInductive E o)
    (hn : E n o) (hs : finiteSeq E o n s) : ¬ KB E s s := by
  rintro ⟨m,k,a,b,h⟩
  obtain rfl := domainEq H a hs.1
  obtain rfl := domainEq H b hs.1
  rcases h with ⟨h,_⟩ | ⟨i,hi,_,_,u,v,hu,hv,h⟩
  · exact ((omegaOrder E H o ho).2 _ hn).2.1 h
  obtain rfl := (a.1.2 i hi).unique hu hv
  exact ((omegaOrder E H o ho).2 u (hs.2 i u hu)).2.1 h

private def Pivot (E : M → M → Prop) (s t m n k : M) :=
  E k m ∧ Agree E s t k ∧
    (k = n ∨ (E k n ∧ ∃ a b, graphValue E s k a ∧ graphValue E t k b ∧ E a b))

private theorem pivotIff {m : M} (H : modelsZF E) (a : graphOn E s m)
    (b : graphOn E t n) : KB E s t ↔ ∃ k, Pivot E s t m n k := by
  constructor
  · rintro ⟨p,q,g,f,h⟩
    obtain rfl := domainEq H a g
    obtain rfl := domainEq H b f
    rcases h with ⟨l,r⟩ | ⟨k,hk,hl,ag,d⟩
    · exact ⟨n,l,r,.inl rfl⟩
    exact ⟨k,hk,ag,.inr ⟨hl,d⟩⟩
  · rintro ⟨k,hk,ag,rfl|⟨hl,d⟩⟩
    · exact ⟨m,k,a,b,.inl ⟨hk,ag⟩⟩
    exact ⟨m,n,a,b,.inr ⟨k,hk,hl,ag,d⟩⟩

private theorem kbTrans {m p r : M} (H : modelsZF E) (ho : leastInductive E o)
    (hm : E m o) (hn : E n o) (hp' : E p o) (a : finiteSeq E o m s) (b : finiteSeq E o n t)
    (c : finiteSeq E o p r) (h : KB E s t) (g : KB E t r) : KB E s r := by
  obtain ⟨k,hk,ak,dk⟩ := (pivotIff H a.1 b.1).mp h
  obtain ⟨l,hl,al,dl⟩ := (pivotIff H b.1 c.1).mp g
  have ord := omegaOrder E H o ho
  have ko := ord.1 m hm k hk
  have lo := ord.1 n hn l hl
  apply (pivotIff H a.1 c.1).mpr
  rcases (ord.2 l lo).2.2.2.1 k ko with lt | rfl | gt
  · rcases dk with rfl | ⟨_,u,v,hu,hv,lt'⟩
    · exact ((ord.2 k ko).2.1 ((ord.2 k ko).1 l hl k lt)).elim
    have kp : E k p := by
      rcases dl with rfl | ⟨hp,_⟩
      · exact lt
      exact ((omegaOrder E H o ho).2 p hp').1 l hp k lt
    exact ⟨k,hk,ak.chain al ((ord.2 l lo).1 k lt),
      .inr ⟨kp,u,v,hu,(al k lt v).mp hv,lt'⟩⟩
  · rcases dk with rfl | ⟨_,u,v,hu,hv,lt⟩
    · exact ((ord.2 k ko).2.1 hl).elim
    refine ⟨k,hk,ak.chain al (fun _ h => h),?_⟩
    rcases dl with eq | ⟨hp,w,z,hw,hz,gt⟩
    · exact .inl eq
    obtain rfl := (b.1.1.2 k hl).unique hv hw
    exact .inr ⟨hp,u,z,hu,hz,(ord.2 z (c.2 k z hz)).1 v gt u lt⟩
  · refine ⟨l,(ord.2 m hm).1 k hk l gt,
      (al.flip.chain ak.flip ((ord.2 k ko).1 l gt)).flip,?_⟩
    rcases dl with eq | ⟨hp,w,z,hw,hz,lt⟩
    · exact .inl eq
    exact .inr ⟨hp,w,z,(ak l gt w).mpr hw,hz,lt⟩

theorem strictLinear {R : M} (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hr : Presents E e T R) :
    (∀ i, E i o → ¬ graphValue E R i i) ∧
    (∀ i j k, graphValue E R i j → graphValue E R j k → graphValue E R i k) ∧
    (∀ i, E i o → ∀ j, E j o → i ≠ j → graphValue E R i j ∨ graphValue E R j i) := by
  have ord := omegaOrder E H o ho
  simp only [hr.compare H]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rintro ⟨s,t,a,b,h⟩
    obtain rfl := (he.1.1.2 i hi).unique a b
    obtain ⟨n,hn,hs,_⟩ := he.2.1 i s a
    rcases h with ⟨_,_,h⟩ | ⟨h,h'|h'⟩
    · exact kbIrrefl H ho hn hs h
    · exact h h'
    exact (ord.2 i hi).2.1 h'
  · rintro i j k ⟨s,t,a,b,h⟩ ⟨u,r,c,d,g⟩
    have hj := (he.1.1.1 j).mpr ⟨t,b⟩
    obtain rfl := (he.1.1.2 j hj).unique b c
    obtain ⟨m,hm,hs,_⟩ := he.2.1 i s a
    obtain ⟨n,hn,ht,_⟩ := he.2.1 j t b
    obtain ⟨p,hp,hu,_⟩ := he.2.1 k r d
    refine ⟨s,r,a,d,?_⟩
    rcases g with ⟨gt,gr,kg⟩ | ⟨gr,gt|lt⟩
    · rcases h with ⟨hs',_,kh⟩ | ⟨nt,_⟩
      · exact .inl ⟨hs',gr,kbTrans H ho hm hn hp hs ht hu kh kg⟩
      exact (nt gt).elim
    · rcases h with ⟨hs',_⟩ | ⟨nt,_⟩
      · exact .inr ⟨gr,.inl hs'⟩
      exact (nt gt).elim
    · refine .inr ⟨gr,?_⟩
      rcases h with ⟨hs',_⟩ | ⟨_,hs'|lt'⟩
      · exact .inl hs'
      · exact .inl hs'
      exact .inr ((ord.2 k ((he.1.1.1 k).mpr ⟨r,d⟩)).1 j lt i lt')
  · intro i hi j hj ne
    obtain ⟨s,a,_⟩ := he.1.1.2 i hi
    obtain ⟨t,b,_⟩ := he.1.1.2 j hj
    obtain ⟨m,hm,hs,_⟩ := he.2.1 i s a
    obtain ⟨n,hn,ht,_⟩ := he.2.1 j t b
    by_cases st : E s T
    · by_cases tt : E t T
      · have neq : s ≠ t := by
          rintro rfl
          exact ne ((he.2.2.1 m hm s hs).unique a b)
        have h : KB E s t ∨ KB E t s := by
          rcases (ord.2 n hn).2.2.2.1 m hm with l | l | l
          · exact kbShorter H ho hm hn (.inl l) hs ht neq
          · exact kbShorter H ho hm hn (.inr l) hs ht neq
          exact (kbShorter H ho hn hm (.inl l) ht hs neq.symm).symm
        exact h.imp (fun k => ⟨s,t,a,b,.inl ⟨st,tt,k⟩⟩)
          (fun k => ⟨t,s,b,a,.inl ⟨tt,st,k⟩⟩)
      exact .inl ⟨s,t,a,b,.inr ⟨tt,.inl st⟩⟩
    by_cases tt : E t T
    · exact .inr ⟨t,s,b,a,.inr ⟨st,.inl tt⟩⟩
    rcases (ord.2 j hj).2.2.2.1 i hi with l|eq|l
    · exact .inl ⟨s,t,a,b,.inr ⟨tt,.inr l⟩⟩
    · exact (ne eq).elim
    exact .inr ⟨t,s,b,a,.inr ⟨st,.inr l⟩⟩

section
attribute [local simp] satNot satAnd satOr satImp satIff satAll satEx satMem satEval satGraph
  satAgree satSeq satKB satBefore satPair

private theorem separate (H : modelsZF E) (A : M) (P : M → Prop)
    {k : ℕ} (p : Form (Option (Fin k))) (v : Fin k → M)
    (real : ∀ x, Core.satisfies E p (fun i => i.elim x v) ↔ P x) :
    ∃ B, ∀ x, E x B ↔ E x A ∧ P x := by
  obtain ⟨B,hB,_⟩ := exactSubset E H p v A
  exact ⟨B,fun x => (hB x).trans (and_congr_right' (real x))⟩

theorem noBranch {R : M} (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hr : Presents E e T R) (wf : minimalProperty E o R) :
    ¬ ∃ y, Branch E o T y := by
  rintro ⟨y,fy,hy⟩
  let P := fun i => ∃ s n, graphValue E e i s ∧ E s T ∧ graphOn E s n ∧ Agree E s y n
  let v := fun i : Fin 3 => if i = 0 then e else if i = 1 then T else y
  let p : Form (Option (Fin 3)) :=
    exist (exist (Core.eval (up (up (up 0))) v2 v1 ⊓ (Core.mem v1 (up (up (up 1))) ⊓
      (functionGraph v1 v0 ⊓ agreeF v1 (up (up (up 2))) v0))))
  have real (i : M) : Core.satisfies E p (fun j => j.elim i v) ↔ P i := by
    simp only [p,P,satEx,satAnd,satEval,satMem,satGraph,satAgree]
    rfl
  obtain ⟨B,hB⟩ := separate H o P p v real
  have ix (n : M) (hn : E n o) :
      ∃ i s, E i B ∧ graphValue E e i s ∧ E s T ∧ graphOn E s n ∧ Agree E s y n := by
    obtain ⟨s,hs,g,a⟩ := hy n hn
    have fs : finiteSeq E o n s := by
      refine ⟨g,?_⟩
      intro i u hu
      exact fy.2 i u ((a i ((g.1.1 i).mpr ⟨u,hu⟩) u).mp hu)
    obtain ⟨i,hi,_⟩ := he.2.2.1 n hn s fs
    exact ⟨i,s,(hB i).mpr ⟨(he.1.1.1 i).mpr ⟨s,hi⟩,s,n,hi,hs,g,a⟩,hi,hs,g,a⟩
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨i,_,hi,_⟩ := ix z hz
  obtain ⟨j,hj,minj⟩ := wf B (fun k hk => ((hB k).mp hk).1) ⟨i,hi⟩
  obtain ⟨_,t,n,b,ht,g,a⟩ := (hB j).mp hj
  obtain ⟨m,hm,f,_⟩ := he.2.1 j t b
  obtain rfl := domainEq H g f.1
  obtain ⟨l,hl,sl⟩ := ho.1.2 n hm
  obtain ⟨k,s,hk,c,hs,d,q⟩ := ix l hl
  exact minj k hk ((hr.compare H k j).mpr ⟨s,t,c,b,.inl ⟨hs,ht,l,n,d,g,
    .inl ⟨(sl n).mpr (.inr rfl),(a.chain q.flip (fun u h => (sl u).mpr (.inl h))).flip⟩⟩⟩)

variable {R B i j k : M}
-- A cut i in B witnesses stability if all earlier members agree up to n.
-- Keeping the cut internal allows induction through nonstandard lengths.
private def Stable (E : M → M → Prop) (e R B n : M) :=
  ∃ i, E i B ∧ ∀ j k s t, E j B → E k B → graphValue E R j i → graphValue E R k i →
    graphValue E e j s → graphValue E e k t → Agree E s t n

private def Eventually (E : M → M → Prop) (e R B n u : M) :=
  ∃ i, E i B ∧ ∀ j s, E j B → graphValue E R j i → graphValue E e j s → graphValue E s n u

private def Down (E : M → M → Prop) (R B : M) :=
  ∀ i, E i B → ∃ j, E j B ∧ graphValue E R j i

private theorem lowerNode (H : modelsZF E)
    (hr : Presents E e T R)  (ne : ∃ i, E i B) (down : Down E R B) :
    ∃ i s, E i B ∧ graphValue E e i s ∧ E s T := by
  obtain ⟨i,hi,mi⟩ := minimalMember H B ne
  obtain ⟨j,hj,h⟩ := down i hi
  obtain ⟨s,t,a,b,g⟩ := (hr.compare H j i).mp h
  rcases g with ⟨hs,_⟩ | ⟨_,hs|l⟩
  · exact ⟨j,s,hj,a,hs⟩
  · exact ⟨j,s,hj,a,hs⟩
  exact (mi j hj l).elim

private theorem commonLower (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hr : Presents E e T R) (sub : incl E B o)
    (down : Down E R B) (hi : E i B) (hj : E j B) :
    ∃ k, E k B ∧ graphValue E R k i ∧ graphValue E R k j := by
  obtain ⟨_,tr,cmp⟩ := strictLinear H ho he hr
  obtain ⟨k,hk,l⟩ := down i hi
  by_cases eq : i = j
  · subst j
    exact ⟨k,hk,l,l⟩
  rcases cmp i (sub i hi) j (sub j hj) eq with h|h
  · exact ⟨k,hk,l,tr k i j l h⟩
  obtain ⟨m,hm,q⟩ := down j hj
  exact ⟨m,hm,tr m j i q h,q⟩

private theorem earlierKB (he : Enumeration E o e) (H : modelsZF E)
    (hr : Presents E e T R) (a : graphValue E e i s) (b : graphValue E e j t)
    (lt : graphValue E R i j) (ht : E t T) : E s T ∧ KB E s t := by
  obtain ⟨s',t',a',b',h⟩ := (hr.compare H i j).mp lt
  obtain rfl := (he.1.1.2 i ((he.1.1.1 i).mpr ⟨s,a⟩)).unique a a'
  obtain rfl := (he.1.1.2 j ((he.1.1.1 j).mpr ⟨t,b⟩)).unique b b'
  rcases h with ⟨hs,_,k⟩|⟨nt,_⟩
  · exact ⟨hs,k⟩
  exact (nt ht).elim

private theorem pivotBound {m p : M} (H : modelsZF E) (ho : leastInductive E o)
    (hn : E n o) (hm : E m o) (a : finiteSeq E o m s) (b : finiteSeq E o p t)
    (h : KB E s t) (ag : Agree E s t n) :
    E n m ∧ ∀ u v, graphValue E s n u → graphValue E t n v → (u = v ∨ E u v) := by
  obtain ⟨k,hk,ak,dk⟩ := (pivotIff H a.1 b.1).mp h
  have ord := omegaOrder E H o ho
  have ko := ord.1 m hm k hk
  rcases (ord.2 n hn).2.2.2.1 k ko with l|rfl|l
  · obtain ⟨u,hu,_⟩ := a.1.1.2 k hk
    have hv := (ag k l u).mp hu
    have hp := (b.1.1.1 k).mpr ⟨u,hv⟩
    rcases dk with rfl|⟨_,x,y,hx,hy,hxy⟩
    · exact ((ord.2 k ko).2.1 hp).elim
    obtain rfl := (a.1.1.2 k hk).unique hu hx
    obtain rfl := (b.1.1.2 k hp).unique hv hy
    exact ((ord.2 u (a.2 k u hu)).2.1 hxy).elim
  · refine ⟨hk,?_⟩
    intro u v hu hv
    have hp := (b.1.1.1 k).mpr ⟨v,hv⟩
    rcases dk with rfl|⟨_,x,y,hx,hy,hxy⟩
    · exact ((ord.2 k ko).2.1 hp).elim
    obtain rfl := (a.1.1.2 k hk).unique hu hx
    obtain rfl := (b.1.1.2 k hp).unique hv hy
    exact .inr hxy
  · refine ⟨(ord.2 m hm).1 k hk n l,?_⟩
    intro u v hu hv
    exact .inl ((b.1.1.2 n ((b.1.1.1 n).mpr ⟨v,hv⟩)).unique ((ak n l u).mp hu) hv)

-- Below the cut, take the least digit attained at n. Earlier nodes must
-- have that same digit by the pivot comparison.
private theorem stabilizeDigit (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hr : Presents E e T R) (sub : incl E B o)
    (down : Down E R B) (hn : E n o) (st : Stable E e R B n) :
    ∃ u, E u o ∧ Eventually E e R B n u := by
  obtain ⟨i,hi,ag⟩ := st
  obtain ⟨j,t,hj,b,ht⟩ := lowerNode H hr ⟨i,hi⟩ down
  obtain ⟨k,hk,ki,kj⟩ := commonLower H ho he hr sub down hi hj
  obtain ⟨r,c,_⟩ := he.1.1.2 k (sub k hk)
  have rt := (earlierKB he H hr c b kj ht).1
  have tr := (strictLinear H ho he hr).2.1
  let P := fun u => ∃ l s, E l B ∧ graphValue E R l k ∧ graphValue E e l s ∧ graphValue E s n u
  have dig (l s : M) (hl : E l B) (lk : graphValue E R l k) (a : graphValue E e l s) :
      ∃ u, E u o ∧ graphValue E s n u := by
    obtain ⟨m,hm,f,_⟩ := he.2.1 l s a
    obtain ⟨_,_,g,_⟩ := he.2.1 k r c
    have bound := (pivotBound H ho hn hm f g (earlierKB he H hr a c lk rt).2
      (ag l k s r hl hk (tr l k i lk ki) ki a c)).1
    obtain ⟨u,hu,_⟩ := f.1.1.2 n bound
    exact ⟨u,f.2 n u hu,hu⟩
  have ex : ∃ u, E u o ∧ P u := by
    obtain ⟨l,hl,lk⟩ := down k hk
    obtain ⟨s,a,_⟩ := he.1.1.2 l (sub l hl)
    obtain ⟨u,hu,hv⟩ := dig l s hl lk a
    exact ⟨u,hu,l,s,hl,lk,a,hv⟩
  let v := fun z : Fin 5 => if z = 0 then B else if z = 1 then R else
    if z = 2 then k else if z = 3 then e else n
  let p : Form (Option (Fin 5)) := exist (exist (Core.mem v1 (up (up (up 0))) ⊓
    (Core.eval (up (up (up 1))) v1 (up (up (up 2))) ⊓
    (Core.eval (up (up (up 3))) v1 v0 ⊓ Core.eval v0 (up (up (up 4))) v2))))
  have real (u : M) : Core.satisfies E p (fun z => z.elim u v) ↔ P u := by
    simp only [p,P,satEx,satAnd,satMem,satEval]
    rfl
  obtain ⟨u,hu,⟨l,s,hl,lk,a,au⟩,least⟩ := leastWhere H o P p v real ex
  refine ⟨u,hu,l,hl,?_⟩
  intro q w hq ql d
  have qk := tr q l k ql lk
  obtain ⟨z,hz,dz⟩ := dig q w hq qk d
  obtain ⟨m,hm,f,_⟩ := he.2.1 q w d
  obtain ⟨_,_,g,_⟩ := he.2.1 l s a
  have cmp := (pivotBound H ho hn hm f g
    (earlierKB he H hr d a ql (earlierKB he H hr a c lk rt).1).2
    (ag q l w s hq hl (tr q k i qk ki) (tr l k i lk ki) d a)).2 z u dz au
  exact (cmp.resolve_right (least z hz ⟨q,w,hq,qk,d,dz⟩)) ▸ dz

private theorem stableAll (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hr : Presents E e T R) (sub : incl E B o)
    (ne : ∃ i, E i B) (down : Down E R B) : ∀ n, E n o → Stable E e R B n := by
  let v := fun z : Fin 3 => if z = 0 then B else if z = 1 then R else e
  let p : Form (Option (Fin 3)) :=
    exist (Core.mem v0 (up (up 0)) ⊓ univ (univ (univ (univ
      ((Core.mem v3 (up (up (up (up (up (up 0))))))).imp
       ((Core.mem v2 (up (up (up (up (up (up 0))))))).imp
       ((Core.eval (up (up (up (up (up (up 1)))))) v3 (up v3)).imp
       ((Core.eval (up (up (up (up (up (up 1)))))) v2 (up v3)).imp
       ((Core.eval (up (up (up (up (up (up 2)))))) v3 v1).imp
       ((Core.eval (up (up (up (up (up (up 2)))))) v2 v0).imp
         (agreeF v1 v0 (up (up v3)))))))))))))
  have real (n : M) : Core.satisfies E p (fun z => z.elim n v) ↔ Stable E e R B n := by
    simp only [p,Stable,satEx,satAnd,satMem,satAll,satImp,satEval,satAgree]
    rfl
  obtain ⟨A,ha⟩ := separate H o _ p v real
  have ind : inductiveSet E A := by
    obtain ⟨z,hz,vz⟩ := ho.1.1
    obtain ⟨i,hi⟩ := ne
    refine ⟨⟨z,(ha z).mpr ⟨hz,i,hi,?_⟩,vz⟩,?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ j hj
      exact (vz j hj).elim
    intro n ha'
    obtain ⟨hn,st⟩ := (ha n).mp ha'
    obtain ⟨m,hm,sl⟩ := ho.1.2 n hn
    obtain ⟨u,_,i,hi,hval⟩ := stabilizeDigit H ho he hr sub down hn st
    obtain ⟨j,hj,ag⟩ := st
    obtain ⟨l,hl,li,lj⟩ := commonLower H ho he hr sub down hi hj
    refine ⟨m,(ha m).mpr ⟨hm,l,hl,?_⟩,sl⟩
    intro a b s t ha hb al bl f g k hk w
    have tr := (strictLinear H ho he hr).2.1
    rcases (sl k).mp hk with lt|rfl
    · exact ag a b s t ha hb (tr _ _ _ al lj) (tr _ _ _ bl lj) f g k lt w
    have fs := hval a s ha (tr _ _ _ al li) f
    have gt := hval b t hb (tr _ _ _ bl li) g
    obtain ⟨_,_,hs,_⟩ := he.2.1 a s f
    obtain ⟨_,_,ht,_⟩ := he.2.1 b t g
    constructor
    · intro h
      rwa [(hs.1.1.2 _ ((hs.1.1.1 _).mpr ⟨u,fs⟩)).unique h fs]
    · intro h
      rwa [(ht.1.1.2 _ ((ht.1.1.1 _).mpr ⟨u,gt⟩)).unique h gt]
  exact fun n hn => ((ha n).mp (ho.2 A ind n hn)).2

private theorem branchFromDescent (H : modelsZF E) (ho : leastInductive E o)
    (he : Enumeration E o e) (hr : Presents E e T R) (tree : Tree E o T)
    (sub : incl E B o) (ne : ∃ i, E i B) (down : Down E R B) : ∃ y, Branch E o T y := by
  have st := stableAll H ho he hr sub ne down
  have dig (n : M) (hn : E n o) := stabilizeDigit H ho he hr sub down hn (st n hn)
  have total (n : M) (hn : E n o) : ∃! u, Eventually E e R B n u := by
    obtain ⟨u,_,i,hi,a⟩ := dig n hn
    refine ⟨u,⟨i,hi,a⟩,?_⟩
    rintro w ⟨j,hj,b⟩
    obtain ⟨k,hk,ki,kj⟩ := commonLower H ho he hr sub down hi hj
    obtain ⟨s,f,_⟩ := he.1.1.2 k (sub k hk)
    obtain ⟨_,_,g,_⟩ := he.2.1 k s f
    have hu := a k s hk ki f
    exact (g.1.1.2 n ((g.1.1.1 n).mpr ⟨u,hu⟩)).unique (b k s hk kj f) hu
  let v := fun z : Fin 3 => if z = 0 then B else if z = 1 then R else e
  let p : Form (Option (Option (Fin 3))) :=
    exist (Core.mem v0 (up (up (up 0))) ⊓ univ (univ
      ((Core.mem v1 (up (up (up (up (up 0)))))).imp
       ((Core.eval (up (up (up (up (up 1))))) v1 v2).imp
       ((Core.eval (up (up (up (up (up 2))))) v1 v0).imp
        (Core.eval v0 (up v3) v3))))))
  have real (n u : M) : instanceRel E p v n u ↔ Eventually E e R B n u := by
    unfold instanceRel
    simp only [p,Eventually,satEx,satAnd,satMem,satAll,satImp,satEval]
    rfl
  obtain ⟨y,gy,hy⟩ := buildGraph H o _ p v real total
  have fy : finiteSeq E o o y := by
    refine ⟨gy,?_⟩
    intro n u hu
    obtain ⟨hn,h⟩ := (hy n u).mp hu
    obtain ⟨w,hw,hv⟩ := dig n hn
    rwa [(total n hn).unique h hv]
  refine ⟨y,fy,?_⟩
  intro n hn
  obtain ⟨i,hi,ag⟩ := st n hn
  obtain ⟨j,t,hj,b,ht⟩ := lowerNode H hr ⟨i,hi⟩ down
  obtain ⟨k,hk,ki,kj⟩ := commonLower H ho he hr sub down hi hj
  obtain ⟨l,hl,lk⟩ := down k hk
  obtain ⟨s,a,_⟩ := he.1.1.2 l (sub l hl)
  obtain ⟨r,c,_⟩ := he.1.1.2 k (sub k hk)
  obtain ⟨hs,kb⟩ := earlierKB he H hr a c lk (earlierKB he H hr c b kj ht).1
  obtain ⟨m,hm,f,closed⟩ := tree s hs
  obtain ⟨_,_,g,_⟩ := he.2.1 k r c
  have li := (strictLinear H ho he hr).2.1 l k i lk ki
  have lt := (pivotBound H ho hn hm f g kb (ag l k s r hl hk li ki a c)).1
  obtain ⟨w,⟨res,fw⟩,_⟩ := ((finiteSequences E H o ho o).2 m hm).2 s f |>.2.1 n
    (((omegaOrder E H o ho).2 m hm).1 n lt) hn
  have aw : Agree E w s n := by
    intro d hd u
    refine ⟨valSub (fun z hz => ((res z).mp hz).1),?_⟩
    rintro ⟨z,hz,p⟩
    exact ⟨z,(res z).mpr ⟨hz,d,hd,u,p⟩,p⟩
  refine ⟨w,closed n lt w fw aw,fw.1,?_⟩
  intro d hd u
  obtain ⟨hn',j',hj',ev⟩ := (hy d _).mp (gy.1.2 d ((omegaOrder E H o ho).1 n hn d hd)).choose_spec.1
  obtain ⟨q,hq,qi,qj⟩ := commonLower H ho he hr sub down hi hj'
  obtain ⟨z,hz,_⟩ := he.1.1.2 q (sub q hq)
  refine (aw d hd u).trans ((ag l q s z hl hq li qi a hz d hd u).trans ?_)
  obtain ⟨_,_,fz,_⟩ := he.2.1 q z hz
  have hv := ev q z hq qj hz
  have hy' := (gy.1.2 d hn').choose_spec.1
  constructor
  · intro h
    rw [(fz.1.1.2 d ((fz.1.1.1 d).mpr ⟨u,h⟩)).unique h hv]
    exact hy'
  · intro h
    rw [(gy.1.2 d hn').unique h hy']
    exact hv
end

theorem construction : Expected.construction.{u} := by
  intro M _ E h o ho e he X D F hc
  have H : modelsZF E := fun σ hσ => h σ (Set.mem_insert_of_mem _ hσ)
  apply assignmentOfOrders H ho he hc
  intro T R tree hr
  obtain ⟨irr,tr,cmp⟩ := strictLinear H ho he hr
  refine ⟨hr,irr,tr,cmp,noBranch H ho he hr,?_⟩
  intro nb B sub ne
  by_contra! bad
  exact nb (branchFromDescent H ho he hr tree sub ne bad)

-- The empty word has index zero. At successor i+1, decode i as a
-- parent index and a digit using the internal grid bijection. The grid
-- bound places the parent inside the recursion history.
namespace Indexing
open JointFoundations.FND02.Codes (Num Step total total_unique total_spec)
open JointFoundations.FND02.Codes.Grid (Base lastForm coords last_spec coords_unique indN)
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable (B : Base E o) (U : Codes.Grid.Enumeration B)
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
local notation "L3" x:max => some (some (some x))
local notation "L4" x:max => some (L3 x)
local notation "L5" x:max => some (L4 x)

private def appendF {α : Type} (x m a y : α) : Form α :=
  univ ((Core.mem v0 (up y)).iff (Core.mem v0 (up x) ⊔ Core.pair (up m) (up a) v0))

private theorem satAppend {α : Type} (v : α → M) (x m a y : α) :
    Core.satisfies E (appendF x m a y) v ↔ appended E (v x) (v m) (v a) (v y) := by
  simp only [appendF,satAll,satIff,satOr,satPair,satMem,appended,Option.elim]

private def childF {α : Type} (r o f y : α) :=
  exist (Core.mem v0 (up o) ⊓ (lastForm (up r) v0 ⊓
    exist (exist (coords (L3 f) v2 v1 v0 ⊓
      exist (exist (Core.eval (L5 r) v3 v1 ⊓
        (functionGraph v1 v0 ⊓ appendF v1 v0 v2 (L5 y))))))))

private def stepF : Step 2 := childF v1 (up (up 0)) (up (up 1)) v0

private theorem childReal (i : Num E o) {r : M} (g : graphOn E r (B.s i).val)
    (h : graphValue E r (U.atN i).1.val x) (gx : graphOn E x n) (y : M) :
    instanceRel E stepF ![o,U.f] r y ↔ appended E x n (U.atN i).2.val y := by
  let v := fun j : Option (Option (Fin 2)) => j.elim y (fun k => k.elim r ![o,U.f])
  change Core.satisfies E (childF v1 (up (up 0)) (up (up 1)) v0) v ↔ _
  simp only [childF,satEx,satAnd,satMem,satEval,satGraph,satAppend]
  let w := fun (a : M) (j : Option _) => j.elim a v
  let d := fun (a b : M) (j : Option (Option _)) => j.elim b (fun k => k.elim a (w i.val))
  have last (a : M) (ha : E a o) := last_spec B (w a) v2 v0 i g ha
  have cr (a b : M) := coords_unique B (d a b) (L5 1) v2 v1 v0 U.hist.1 _ _ (U.val i)
  constructor
  · rintro ⟨m,hm,hl,a,b,hc,s,k,hs,hk,app⟩
    have eq : m = i.val := (last m hm).mp hl
    subst m
    obtain ⟨ea,eb⟩ : a = (U.atN i).1.val ∧ b = (U.atN i).2.val := (cr a b).mp hc
    subst a b
    have es : s = x := (g.1.2 _ ((g.1.1 _).mpr ⟨x,h⟩)).unique hs h
    subst s
    obtain rfl := domainEq B.Z gx hk
    exact app
  · intro app
    exact ⟨i.val,i.property,(last _ i.property).mpr rfl,_,_,(cr _ _).mpr ⟨rfl,rfl⟩,x,n,h,gx,app⟩

private def History (e : M) :=
  historyRec E (total stepF) (Fin.cons B.z.val ![o,U.f]) B.z.val o e

private theorem root (h : History B U e) : graphValue E e B.z.val B.z.val := by
  obtain ⟨y,hy,_,_,k⟩ := h.2 _ B.z.property
  rw [(k.resolve_right (fun t => t.1 B.hz)).2] at hy
  exact hy

include U in
private theorem parentLt (i : Num E o) : (U.atN i).1 ≺ B.s i :=
  (B.ltS _ _).mpr (by
    rcases B.cmp (U.atN i).1 i with l|l|l
    · exact .inl l
    · exact .inr l
    exact ((U.bound i).1 l).elim)

private theorem child (h : History B U e) (i : Num E o)
    (a : graphValue E e (U.atN i).1.val x) (g : graphOn E x n)
    (app : appended E x n (U.atN i).2.val y) : graphValue E e (B.s i).val y := by
  obtain ⟨t,ht,r,hr,k⟩ := h.2 _ (B.s i).property
  have st := (k.resolve_left (fun q => q.1 _ (B.self i))).2
  have gr := restrOn B.Z h.1 ((omegaOrder E B.Z o B.ho).1 _ (B.s i).property) hr
  have ar : graphValue E r (U.atN i).1.val x := by
    obtain ⟨p,hp,kp⟩ := a
    exact ⟨p,(hr p).mpr ⟨hp,_,parentLt B U i,_,kp⟩,kp⟩
  have real := childReal B U i gr ar g
  have eq := (total_unique (E := E) stepF B.z.val ![o,U.f] r).unique st
    ((total_spec ..).mpr (.inl ⟨(real y).mpr app,fun w hw =>
      extSet B.Z fun z => ((real w).mp hw z).trans (app z).symm⟩))
  rwa [← eq]

private theorem emptyWord : finiteSeq E o B.z.val B.z.val := by
  have no (i y : M) : ¬ graphValue E B.z.val i y := fun ⟨p,hp,_⟩ => B.hz p hp
  exact ⟨⟨⟨fun i => iff_of_false (B.hz i) (fun ⟨y,h⟩ => no i y h),
    fun i hi => (B.hz i hi).elim⟩,fun p hp => (B.hz p hp).elim⟩,fun i y h => (no i y h).elim⟩

private theorem bounded (h : History B U e) (i : Num E o) :
    ∃ s n, graphValue E e i.val s ∧ E n o ∧ finiteSeq E o n s ∧ ¬ E i.val n := by
  let P := fun j => ¬ ∃ s n, graphValue E e j s ∧ E n o ∧ finiteSeq E o n s ∧ ¬ E j n
  let v := fun z : Fin 2 => if z = 0 then e else o
  let p : Form (Option (Fin 2)) := (exist (exist (Core.eval (L3 0) v2 v1 ⊓
    (Core.mem v0 (L3 1) ⊓ (seqF (L3 1) v0 v1 ⊓ (Core.mem v2 v0).not))))).not
  have real (j : M) : Core.satisfies E p (fun z => z.elim j v) ↔ P j := by
    simp only [p,P,satEx,satNot,satAnd,satMem,satEval,satSeq]
    rfl
  by_contra bad
  obtain ⟨j,hj,fail,least⟩ := leastWhere B.Z o P p v real ⟨i.val,i.property,bad⟩
  let a : Num E o := ⟨j,hj⟩
  change P a.val at fail
  change ∀ t, E t o → P t → ¬ E t a.val at least
  rcases B.casesN a with eq|⟨k,eq⟩
  · rw [eq] at fail
    exact fail ⟨_,_,root B U h,B.z.property,emptyWord B,B.hz _⟩
  rw [eq] at fail least
  have good : ¬ P (U.atN k).1.val := fun b =>
    least _ (U.atN k).1.property b (parentLt B U k)
  obtain ⟨s,m,gs,hm,f,le⟩ := not_not.mp good
  let d : Num E o := ⟨m,hm⟩
  obtain ⟨y,⟨app,fy⟩,_⟩ := ((finiteSequences E B.Z o B.ho o).2 m hm).2 s f |>.2.2
    _ (U.atN k).2.property _ (B.hs d)
  refine fail ⟨y,_,child B U h k gs f.1 app,(B.s d).property,fy,?_⟩
  intro lt
  have l := (B.sLt k d).mp lt
  rcases (B.ltS _ _).mp (parentLt B U k) with q|q
  · exact le (((omegaOrder E B.Z o B.ho).2 m hm).1 _ l _ q)
  exact le (q.symm ▸ l)

private theorem valid (h : History B U e) {i : M} (g : graphValue E e i s) :
    ∃ n, E n o ∧ finiteSeq E o n s ∧ incl E n i := by
  have hi := (h.1.1.1 i).mpr ⟨s,g⟩
  obtain ⟨t,n,a,hn,f,l⟩ := bounded B U h ⟨i,hi⟩
  obtain rfl := (h.1.1.2 i hi).unique g a
  refine ⟨n,hn,f,?_⟩
  rcases ((omegaOrder E B.Z o B.ho).2 i hi).2.2.2.1 n hn with lt|rfl|lt
  · exact ((omegaOrder E B.Z o B.ho).2 i hi).1 n lt
  · exact fun _ h => h
  exact (l lt).elim

private theorem childData (h : History B U e) (i : Num E o)
    (a : graphValue E e (B.s i).val y) :
    ∃ (d : Num E o) (x : M), graphValue E e (U.atN i).1.val x ∧
      finiteSeq E o d.val x ∧ graphOn E y (B.s d).val ∧ Agree E x y d.val ∧
      graphValue E y d.val (U.atN i).2.val := by
  obtain ⟨x,m,g,hm,f,_⟩ := bounded B U h (U.atN i).1
  let d : Num E o := ⟨m,hm⟩
  obtain ⟨w,⟨app,fw⟩,_⟩ := ((finiteSequences E B.Z o B.ho o).2 m hm).2 x f |>.2.2
    _ (U.atN i).2.property _ (B.hs d)
  obtain rfl := (h.1.1.2 _ (B.s i).property).unique a (child B U h i g f.1 app)
  refine ⟨d,x,g,f,fw.1,?_,?_⟩
  · intro j hj u
    have sub : incl E x y := fun z hz => (app z).mpr (.inl hz)
    refine ⟨valSub sub,?_⟩
    intro hu
    obtain ⟨v,hv,_⟩ := f.1.1.2 j hj
    rwa [(fw.1.1.2 j ((fw.1.1.1 j).mpr ⟨u,hu⟩)).unique hu (valSub sub hv)]
  obtain ⟨p,hp,_⟩ := pairExists E B.Z m (U.atN i).2.val
  exact ⟨p,(app p).mpr (.inr hp),hp⟩

private theorem rootUnique (h : History B U e) (gx : graphOn E x B.z.val) :
    ∃! i, graphValue E e i x := by
  have eq := graphEq B.Z gx (emptyWord B).1 (fun i hi => (B.hz i hi).elim)
  subst x
  refine ⟨_,root B U h,?_⟩
  intro j hj
  have jo := (h.1.1.1 j).mpr ⟨_,hj⟩
  rcases B.casesN ⟨j,jo⟩ with q|⟨l,q⟩
  · exact congrArg Subtype.val q
  have q' : j = (B.s l).val := congrArg Subtype.val q
  subst j
  obtain ⟨d,_,_,_,gd,_⟩ := childData B U h l hj
  exact (B.nz d (Subtype.ext (domainEq B.Z gd gx))).elim

private theorem extendUnique (h : History B U e) (d : Num E o)
    (fy : finiteSeq E o (B.s d).val y) (fx : finiteSeq E o d.val x) (ag : Agree E x y d.val)
    (ux : ∃! i, graphValue E e i x) :
    ∃! j, graphValue E e j y := by
  obtain ⟨i,hi,ui⟩ := ux
  obtain ⟨u,hu,_⟩ := fy.1.1.2 d.val (B.self d)
  let p : Num E o := ⟨i,(h.1.1.1 i).mpr ⟨_,hi⟩⟩
  let q : Num E o := ⟨u,fy.2 _ _ hu⟩
  obtain ⟨k,hk⟩ := U.onto (p,q)
  have eq (l : Num E o) (hl : graphValue E e (B.s l).val y) : l = k := by
    obtain ⟨m,s,a,fs,g,as',v⟩ := childData B U h l hl
    have md : m = d := B.inj (Subtype.ext (domainEq B.Z g fy.1))
    subst m
    have sx := graphEq B.Z fs.1 fx.1 (as'.chain ag.flip (fun _ h => h))
    subst s
    apply U.inj
    rw [hk]
    exact Prod.ext (Subtype.ext (ui _ a)) (Subtype.ext ((fy.1.1.2 _ (B.self d)).unique v hu))
  have a : graphValue E e (U.atN k).1.val x := by rw [hk]; exact hi
  obtain ⟨w,⟨app,fw⟩,_⟩ := ((finiteSequences E B.Z o B.ho o).2 _ d.property).2 x fx |>.2.2
    _ (U.atN k).2.property _ (B.hs d)
  have cw := child B U h k a fx.1 app
  obtain ⟨m,s,b,fs,g,ag',v⟩ := childData B U h k cw
  have md : m = d := B.inj (Subtype.ext (domainEq B.Z g fw.1))
  subst m
  obtain rfl := (h.1.1.2 _ (U.atN k).1.property).unique a b
  have wy : w = y := by
    apply graphEq B.Z fw.1 fy.1
    intro j hj z
    rcases (B.hs d j).mp hj with lt|rfl
    · exact (ag'.flip.chain ag (fun _ h => h)) j lt z
    rw [hk] at v
    change graphValue E w d.val u at v
    constructor
    · intro hz
      rwa [(fw.1.1.2 _ (B.self d)).unique hz v]
    · intro hz
      rwa [(fy.1.1.2 _ (B.self d)).unique hz hu]
  subst w
  refine ⟨_,cw,?_⟩
  intro j hj
  have jo := (h.1.1.1 j).mpr ⟨_,hj⟩
  rcases B.casesN ⟨j,jo⟩ with r|⟨l,r⟩
  · have r' : j = B.z.val := congrArg Subtype.val r
    subst j
    have yz := (h.1.1.2 _ B.z.property).unique hj (root B U h)
    subst y
    exact (B.nz d (Subtype.ext (domainEq B.Z fy.1 (emptyWord B).1))).elim
  have r' : j = (B.s l).val := congrArg Subtype.val r
  subst j
  rw [eq l hj]

private def Good (E : M → M → Prop) (o e n : M) :=
  ∀ y, finiteSeq E o n y → (∃! j, graphValue E e j y) ∧
    ∀ j, graphValue E e j y → ∀ i x m, graphValue E e i x → graphOn E x m →
      E m n → Agree E x y m → E i j

private def uniqueF {α : Type} (e y : α) : Form α :=
  exist (Core.eval (up e) v0 (up y) ⊓
    univ ((Core.eval (up (up e)) v0 (up (up y))).imp (Core.eq v0 v1)))

private theorem satUnique {α : Type} (v : α → M) (e y : α) :
    Core.satisfies E (uniqueF e y) v ↔ ∃! j, graphValue E (v e) j (v y) := by
  simp only [uniqueF,ExistsUnique,satEx,satAnd,satEval,satAll,satImp,Codes.sat_eq,Option.elim]

private def earlierF {α : Type} (e n y : α) : Form α :=
  univ ((Core.eval (up e) v0 (up y)).imp (univ (univ (univ
    ((Core.eval (L4 e) v2 v1).imp ((functionGraph v1 v0).imp
      ((Core.mem v0 (L4 n)).imp ((agreeF v1 (L4 y) v0).imp (Core.mem v2 v3)))))))))

private theorem satEarlier {α : Type} (v : α → M) (e n y : α) :
    Core.satisfies E (earlierF e n y) v ↔
    ∀ j, graphValue E (v e) j (v y) → ∀ i x m, graphValue E (v e) i x → graphOn E x m →
      E m (v n) → Agree E x (v y) m → E i j := by
  simp only [earlierF,satAll,satImp,satEval,satGraph,satMem,satAgree,Option.elim]

private theorem goodAll (h : History B U e) (n : Num E o) : Good E o e n.val := by
  let p : Form (Option (Fin 2)) := univ ((seqF (up (up 0)) v1 v0).imp
    (uniqueF (up (up 1)) v0 ⊓ earlierF (up (up 1)) v1 v0))
  let v := fun i : Fin 2 => if i = 0 then o else e
  have real (d : Num E o) : Core.satisfies E p (fun z => z.elim d.val v) ↔ Good E o e d.val := by
    simp only [p,satAll,satImp,satSeq,satAnd,satUnique,satEarlier,Good]
    rfl
  apply indN B (fun d => Good E o e d.val) p v real _ _ n
  · intro y fy
    exact ⟨rootUnique B U h fy.1,fun _ _ _ _ m _ _ hm => (B.hz m hm).elim⟩
  intro d ih y fy
  have sub : incl E d.val (B.s d).val := fun i hi => (B.hs d i).mpr (.inl hi)
  obtain ⟨s,⟨res,fs⟩,_⟩ := ((finiteSequences E B.Z o B.ho o).2 _ (B.s d).property).2 y fy
    |>.2.1 _ sub d.property
  have ag : Agree E s y d.val := by
    intro i hi u
    refine ⟨valSub (fun z hz => ((res z).mp hz).1),?_⟩
    rintro ⟨z,hz,p⟩
    exact ⟨z,(res z).mpr ⟨hz,i,hi,u,p⟩,p⟩
  obtain ⟨us,early⟩ := ih s fs
  refine ⟨extendUnique B U h d fy fs ag us,?_⟩
  intro j hj i x m a gx hm ax
  have jo := (h.1.1.1 j).mpr ⟨_,hj⟩
  rcases B.casesN ⟨j,jo⟩ with r|⟨l,r⟩
  · have r' : j = B.z.val := congrArg Subtype.val r
    subst j
    have yz := (h.1.1.2 _ B.z.property).unique hj (root B U h)
    subst y
    exact (B.nz d (Subtype.ext (domainEq B.Z fy.1 (emptyWord B).1))).elim
  have r' : j = (B.s l).val := congrArg Subtype.val r
  subst j
  obtain ⟨b,t,g,ft,gt,at',_⟩ := childData B U h l hj
  have bd : b = d := B.inj (Subtype.ext (domainEq B.Z gt fy.1))
  subst b
  have ts := graphEq B.Z ft.1 fs.1 (at'.chain ag.flip (fun _ h => h))
  subst t
  have lt := parentLt B U l
  rcases (B.hs d m).mp hm with hmd|eq
  · have am := ((omegaOrder E B.Z o B.ho).2 _ d.property).1 m hmd
    exact ((omegaOrder E B.Z o B.ho).2 _ (B.s l).property).1 _ lt _
      (early _ g i x m a gx hmd (ax.chain ag.flip am))
  subst m
  have xs := graphEq B.Z gx fs.1 (ax.chain ag.flip (fun _ h => h))
  subst x
  rw [us.unique a g]
  exact lt

include U in
theorem enumerateWords : ∃ e, Enumeration E o e := by
  obtain ⟨e,h,_⟩ := (omegaRecursion E B.Z o B.ho (total stepF)
    (Fin.cons B.z.val ![o,U.f]) B.z.val (fun _ _ _ r _ => total_unique _ _ _ r)).2.1
  change History B U e at h
  refine ⟨e,h.1,fun _ _ a => valid B U h a,?_,?_⟩
  · intro n hn s fs
    exact (goodAll B U h ⟨n,hn⟩ s fs).1
  intro i j s t m n a b gs gt lt ag
  obtain ⟨k,hk,f,_⟩ := valid B U h b
  obtain rfl := domainEq B.Z gt f.1
  exact (goodAll B U h ⟨n,hk⟩ t f).2 j b i s m a gs lt ag

end Indexing

theorem enumeration : Expected.enumeration.{u} := by
  intro M _ E h o ho
  have H : modelsZF E := fun σ hσ => h σ (Set.mem_insert_of_mem _ hσ)
  obtain ⟨B⟩ := Codes.Grid.baseExists H ho
  obtain ⟨U⟩ := Codes.Grid.enumerate B
  exact Indexing.enumerateWords B U

/-- Full powers are available as internal domains without any size restriction. -/
theorem streamDomain (H : modelsZF E) (o X : M) :
    ∃ D, ∀ x, E x D ↔ finiteSeq E X o x := by
  obtain ⟨D,hD,_⟩ := existsMaps E H o X
  refine ⟨D,?_⟩
  intro x
  rw [hD]
  refine and_congr_right fun g => ⟨?_,?_⟩
  · rintro h i y ⟨z,hz,p⟩
    obtain ⟨a,_,b,hb,q⟩ := h z hz
    exact ((pairEquality E H i y a b z z p q).mp rfl).2.symm ▸ hb
  · intro h z hz
    obtain ⟨i,hi,y,p⟩ := g.2 z hz
    exact ⟨i,hi,y,h i y ⟨z,hz,p⟩,p⟩

/-- The body is an internal domain for any set of positions G, in particular
for every tree on discrete moves X. -/
theorem gameDomain (H : modelsZF E) (o X G : M) :
    ∃ D, ∀ x, E x D ↔ finiteSeq E X o x ∧
      ∀ n, E n o → ∃ s, E s G ∧ graphOn E s n ∧ Agree E s x n := by
  obtain ⟨A,hA⟩ := streamDomain H o X
  let v := fun i : Fin 2 => if i = 0 then o else G
  let p : Form (Option (Fin 2)) :=
    univ ((Core.mem v0 (up (up 0))).imp (exist (Core.mem v0 (up (up (up 1))) ⊓
      (functionGraph v0 v1 ⊓ agreeF v0 v2 v1))))
  have real (x : M) : Core.satisfies E p (fun z => z.elim x v) ↔
      ∀ n, E n o → ∃ s, E s G ∧ graphOn E s n ∧ Agree E s x n := by
    simp only [p,satAll,satImp,satMem,satEx,satAnd,satGraph,satAgree]
    rfl
  obtain ⟨D,hD⟩ := separate H A _ p v real
  exact ⟨D,fun x => (hD x).trans (and_congr_left' (hA x))⟩

/-- Apply the construction to any coanalytic payoff A on D. The witness
F may contain arbitrary parameters. The same e works for every payoff. -/
theorem coanalyticOrders (h : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (he : Enumeration E o e) (A : M) (hc : ClosedOn E o X D F)
    (ha : ∀ x, E x D → (E x A ↔ ¬ ∃ y, graphValue E F x y)) :
    ∃ U V, Assignment E o e D F U V ∧
      ∀ x R, graphValue E V x R → (minimalProperty E o R ↔ E x A) := by
  obtain ⟨U,V,a⟩ := construction E h o ho e he X D F hc
  refine ⟨U,V,a,?_⟩
  intro x R hr
  have hx := (a.2.1.1.1 x).mpr ⟨R,hr⟩
  obtain ⟨T,ht,_⟩ := a.1.1.2 x hx
  exact (a.2.2.1 x hx T R ht hr).2.2.2.2.trans (ha x hx).symm

end PC2D1.FND06.InternalTrees
