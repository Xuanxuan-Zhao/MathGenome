import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranchRank
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalBranchTables
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Recursion Core.Omega Reflection
open private power extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy nextEq closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

universe u
namespace PC2D1.FND06.InternalBranchRank
open InternalIteration InternalBranchTables
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o t θ A R : M}
variable {α : Type} {P Q : (α → M) → Prop}

private theorem disjD (p : D E P) (q : D E Q) : D E (fun s => P s ∨ Q s) :=
  (p.neg.imp q).cong fun _ => by tauto

private theorem iffD (p : D E P) (q : D E Q) : D E (fun s => P s ↔ Q s) :=
  ((p.imp q).and (q.imp p)).cong fun _ => iff_iff_implies_and_implies.symm

private theorem eqD (E : M → M → Prop) (i j : α) : D E (fun s => s i = s j) :=
  ⟨Bool,inferInstance,Core.eq true false,fun b => .inl (if b then i else j),fun _ => Iff.rfl⟩

private theorem rightD (E : M → M → Prop) (i : α) (a : M) : D E (fun s => E (s i) a) :=
  ⟨Bool,inferInstance,Core.mem true false,fun b => if b then .inl i else .inr a,fun _ => Iff.rfl⟩

private theorem leftD (E : M → M → Prop) (a : M) (i : α) : D E (fun s => E a (s i)) :=
  ⟨Bool,inferInstance,Core.mem true false,fun b => if b then .inr a else .inl i,fun _ => Iff.rfl⟩

private theorem constEqD (E : M → M → Prop) (i : α) (a : M) : D E (fun s => s i = a) :=
  ⟨Bool,inferInstance,Core.eq true false,fun b => if b then .inl i else .inr a,fun _ => Iff.rfl⟩

private theorem valD (E : M → M → Prop) (f : M) (i j : α) :
    D E (fun s => graphValue E f (s i) (s j)) :=
  ⟨Fin 3,inferInstance,Core.eval 0 1 2,![.inr f,.inl i,.inl j],
    fun _ => (graphFormulas E _ 0 1 2).2.1⟩

private theorem pairD (E : M → M → Prop) (i j k : α) :
    D E (fun s => kuratowski E (s i) (s j) (s k)) :=
  ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl i,.inl j,.inl k],
    fun _ => (graphFormulas E _ 0 1 2).1⟩

private theorem onD (E : M → M → Prop) (i j : α) :
    D E (fun s => graphOn E (s i) (s j)) :=
  ⟨Bool,inferInstance,Core.functionGraph true false,fun b => .inl (if b then i else j),
    fun _ => (graphFormulas E _ true false true).2.2.1⟩

set_option maxHeartbeats 2000000

local macro "formula" : tactic => `(tactic|
  repeat' first
    | dsimp only [Function.comp_apply]
    | with_reducible apply D.and
    | with_reducible apply disjD
    | with_reducible apply iffD
    | with_reducible apply D.ex
    | with_reducible apply D.neg
    | with_reducible apply D.imp
    | with_reducible apply D.all
    | with_reducible apply D.mem
    | with_reducible apply eqD
    | with_reducible apply graphD
    | with_reducible apply pairD
    | with_reducible apply onD
    | with_reducible apply rightD
    | with_reducible apply leftD
    | with_reducible apply constEqD
    | with_reducible apply valD)

private theorem linkD (E : M → M → Prop) (t : M) (i j : α) :
    D E (fun s => Link E t (s i) (s j)) := by
  unfold Link Next Parent Active Pad InternalIteration.Zero
  formula

private theorem ancD (E : M → M → Prop) (o t : M) (i j : α) :
    D E (fun s => Ancestor E o t (s i) (s j)) := by
  unfold Ancestor Node Le InternalIteration.Zero Next
  formula
  all_goals apply linkD

private theorem cofD (E : M → M → Prop) (o t : M) (i : α) :
    D E (fun s => Cofinal E o t (s i)) := by
  unfold Cofinal setIncl InternalIteration.Zero
  formula
  all_goals apply ancD

private theorem vertexD (E : M → M → Prop) (o t θ : M) (i : α) :
    D E (fun s => Vertex E o t θ (s i)) := by
  unfold Vertex Into
  formula
  all_goals apply cofD

private theorem belowD (E : M → M → Prop) (o t : M) (i j : α) :
    D E (fun s => Below E o t (s i) (s j)) := by
  unfold Below Ne
  formula
  all_goals first | apply ancD | apply cofD

private theorem sep (H : modelsZF E) (a : M) (P : M → Prop)
    (d : D E (fun s : Unit → M => P (s ()))) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  obtain ⟨_,p,v,r⟩ := one (P := P) d
  exact cut H a P p v r

theorem testExists (H : modelsZF E) (o t θ : M) : ∃ A R, Test E o t θ A R := by
  obtain ⟨B,hB⟩ := power H o
  obtain ⟨C,hC,_⟩ := existsProduct E H B θ
  obtain ⟨F,hF⟩ := power H C
  obtain ⟨X,hX,_⟩ := existsProduct E H o F
  obtain ⟨A,hA⟩ := sep H X (Vertex E o t θ) (vertexD E o t θ ())
  have nodes : ∀ x, E x A ↔ Vertex E o t θ x := by
    intro x
    rw [hA, and_iff_right_of_imp]
    rintro ⟨n,f,d,hn,p,hd,hf⟩
    refine (hX x).mpr ⟨n,hn,f,(hF f).mpr ?_,p⟩
    intro z hz
    obtain ⟨b,hb,y,q⟩ := hf.1.2 z hz
    exact (hC z).mpr ⟨b,(hB b).mpr ((hd b).mp hb).1.1,y,hf.2 b y ⟨z,hz,q⟩,q⟩
  obtain ⟨Y,hY,_⟩ := existsProduct E H A A
  obtain ⟨R,hR⟩ := sep H Y (fun p => ∃ x y, E x A ∧ E y A ∧ Below E o t x y ∧
      kuratowski E x y p) (by formula; all_goals apply belowD)
  refine ⟨A,R,nodes,fun p => ?_⟩
  rw [hR, and_iff_right_of_imp]
  rintro ⟨x,y,hx,hy,_,q⟩
  exact (hY p).mpr ⟨x,hx,y,hy,q⟩

private theorem coords {i j f g x : M} (H : modelsZF E)
    (p : kuratowski E i f x) (q : kuratowski E j g x) : i = j ∧ f = g :=
  (pairEquality E H _ _ _ _ _ _ p q).mp rfl

private theorem edge (H : modelsZF E) (T : Test E o t θ A R) {x y : M}
    (h : graphValue E R x y) : Below E o t x y := by
  obtain ⟨p,hp,q⟩ := h
  obtain ⟨a,b,_,_,l,r⟩ := (T.edges p).mp hp
  obtain ⟨rfl,rfl⟩ := coords H q r
  exact l

private theorem inductionD (H : modelsZF E) (ho : leastInductive E o) (P : M → Prop)
    (d : D E (fun s : Unit → M => P (s ())))
    (z : ∀ x, E x o → voidSet E x → P x)
    (step : ∀ x y, E x o → nextSet E x y → P x → P y) :
    ∀ x, E x o → P x := by
  obtain ⟨_,p,v,r⟩ := one (P := P) d
  apply indBy H ho P p v r _ step
  intro x hx
  obtain ⟨a,ha,e⟩ := ho.1.1
  have eq : x = a := extSet H fun i => iff_of_false (hx i) (e i)
  exact z x (eq.symm ▸ ha) hx

private theorem leTrans (H : modelsZF E) (ho : leastInductive E o)
    {i j k : M} (hk : E k o) (a : Le E i j) (b : Le E j k) : Le E i k := by
  rcases b with b | rfl
  · rcases a with a | rfl
    · exact .inl (((omegaOrder E H o ho).2 k hk).1 j b i a)
    · exact .inl b
  · exact a

private theorem transAnc (H : modelsZF E) (ho : leastInductive E o)
    {i j k : M} (a : Ancestor E o t i j) (b : Ancestor E o t j k) :
    Ancestor E o t i k :=
  ⟨a.1,b.2.1,leTrans H ho b.2.1.1 a.2.2.1 b.2.2.1,fun S h c =>
    a.2.2.2 S (b.2.2.2 S h c) fun x y hy l =>
      c x y hy (leTrans H ho b.2.1.1 l b.2.2.1)⟩

omit [Nonempty M] in
private theorem reflAnc {i : M} (h : Node E o t i) : Ancestor E o t i i :=
  ⟨h,h,.inr rfl,fun _ a _ => a⟩

private theorem nodeOf (H : modelsZF E) (ht : OmegaTree E o t)
    {n : M} (hn : E n o) : Node E o t n := by
  refine ⟨hn,?_⟩
  rcases ((omegaOrder E H o ht.1).2 n hn).2.2.1 with z | ⟨i,hi,s⟩
  · exact .inl z
  obtain ⟨x,v⟩ := (ht.2.1.1.1 i).mp hi
  exact .inr ⟨i,x,s,v⟩

private theorem parentUnique (H : modelsZF E) (ht : OmegaTree E o t)
    {i : M} (hi : E i o) {b c : M} (p : Parent E t i b) (q : Parent E t i c) : b = c := by
  have uniq := ht.2.1.1.2 i hi
  have conflict (e : Pad E t i) {a k r g} (f : Active E t i a k r g) : False := by
    obtain ⟨x,v,h⟩ := e
    obtain ⟨y,_,_,w,⟨s,_,u,_,d⟩,_⟩ := f
    cases uniq.unique v w
    exact h s ((d s).mpr (.inl rfl))
  rcases p with ⟨h,rfl⟩ | ⟨k,r,g,p⟩ <;> rcases q with ⟨e,rfl⟩ | ⟨l,s,f,q⟩
  · rfl
  · exact (conflict h q).elim
  · exact (conflict e p).elim
  · obtain ⟨x,_,_,v,u,_⟩ := p
    obtain ⟨y,_,_,w,d,_⟩ := q
    cases uniq.unique v w
    exact (coords H u d).1

private theorem previous (H : modelsZF E) (ht : OmegaTree E o t)
    {n : M} (hn : E n o) (nz : ¬ voidSet E n) :
    ∃ b, E b n ∧ Ancestor E o t b n ∧ Link E t b n ∧ (∀ c, Link E t c n → c = b) ∧
      ∀ i, Ancestor E o t i n → i ≠ n → Ancestor E o t i b := by
  have O := omegaOrder E H o ht.1
  obtain ⟨j,hj,s⟩ := (((O.2 n hn).2.2.1).resolve_left nz)
  have ex : ∃ b, Parent E t j b ∧ Le E b j := by
    rcases ht.2.2 j hj with p | ⟨b,k,r,g,q,l,_⟩
    · exact ⟨j,.inl ⟨p,rfl⟩,.inr rfl⟩
    · exact ⟨b,.inr ⟨k,r,g,q⟩,l⟩
  obtain ⟨b,p,l⟩ := ex
  have bn := (s b).mpr l
  have bo := O.1 n hn b bn
  have link : Link E t b n := ⟨j,s,p⟩
  have unique (c) (hc : Link E t c n) : c = b := by
    obtain ⟨k,hk,q⟩ := hc
    have kn := (hk k).mpr (.inr rfl)
    have ko := O.1 n hn k kn
    rcases (s k).mp kn with kj | rfl
    · rcases (hk j).mp ((s j).mpr (.inr rfl)) with jk | e
      · exact ((O.2 j hj).2.1 ((O.2 j hj).1 k kj j jk)).elim
      · subst k
        exact parentUnique H ht hj q p
    · exact parentUnique H ht hj q p
  refine ⟨b,bn,⟨nodeOf H ht bo,nodeOf H ht hn,.inl bn,fun A h c =>
    c b n h (.inr rfl) link⟩,link,unique,?_⟩
  intro i a ne
  have lift (A) (ha : E b A) (cl : ∀ x y, E y A → Le E y b → Link E t x y → E x A) :
      E i A ∧ Le E i b := by
    obtain ⟨S,hS⟩ := sep H o (fun y => y = n ∨ (E y A ∧ Le E y b))
      (by unfold Le; formula)
    have c : ∀ x y, E y S → Le E y n → Link E t x y → E x S := by
      intro x y hy _ e
      obtain ⟨yo,h⟩ := (hS y).mp hy
      apply (hS x).mpr
      rcases h with rfl | ⟨ya,yb⟩
      · rw [unique x e]
        exact ⟨bo,.inr ⟨ha,.inr rfl⟩⟩
      obtain ⟨u,su,pu⟩ := e
      have uo := O.1 y yo u ((su u).mpr (.inr rfl))
      have xu : Le E x u := by
        rcases ht.2.2 u uo with h | ⟨d,k,r,g,q,v,_⟩
        · rw [parentUnique H ht uo pu (.inl ⟨h,rfl⟩)]
          exact .inr rfl
        · rw [parentUnique H ht uo pu (.inr ⟨k,r,g,q⟩)]
          exact v
      have xy := (su x).mpr xu
      exact ⟨O.1 y yo x xy,.inr ⟨cl x y ya yb ⟨u,su,pu⟩,leTrans H ht.1 bo (.inl xy) yb⟩⟩
    exact ((hS i).mp (a.2.2.2 S ((hS n).mpr ⟨hn,.inl rfl⟩) c)).2.resolve_left ne
  refine ⟨a.1,nodeOf H ht bo,?_,fun A h c => (lift A h c).1⟩
  obtain ⟨U,hU⟩ := ht.1.1.2 b bo
  exact (lift U ((hU.2 b).mpr (.inr rfl)) (by
    intro x y _ yb e
    obtain ⟨u,su,pu⟩ := e
    have yo : E y o := yb.elim (O.1 b bo y) (fun h => h.symm ▸ bo)
    have uo := O.1 y yo u ((su u).mpr (.inr rfl))
    apply (hU.2 x).mpr
    apply leTrans H ht.1 bo _ yb
    apply Or.inl
    apply (su x).mpr
    rcases ht.2.2 u uo with h | ⟨d,k,r,g,q,v,_⟩
    · exact .inr (parentUnique H ht uo pu (.inl ⟨h,rfl⟩))
    · rw [parentUnique H ht uo pu (.inr ⟨k,r,g,q⟩)]
      exact v)).2

private theorem minD (H : modelsZF E) (a : M) (P : M → Prop)
    (d : D E (fun s : Unit → M => P (s ()))) (ex : ∃ x, E x a ∧ P x) :
    ∃ x, E x a ∧ P x ∧ ∀ y, E y x → E y a → ¬ P y := by
  obtain ⟨b,hb⟩ := sep H a P d
  obtain ⟨x,hx⟩ := ex
  obtain ⟨y,hy,m⟩ := (foundationSemantics E).mp (H _ (by simp [Core.ZF]))
    b ⟨x,(hb x).mpr hx⟩
  exact ⟨y,((hb y).mp hy).1,((hb y).mp hy).2,fun z e f g => m z e ((hb z).mpr ⟨f,g⟩)⟩

-- A least common descendant must equal one of the two ancestors.
private theorem treeLinear (H : modelsZF E) (ht : OmegaTree E o t)
    {i j n : M} (a : Ancestor E o t i n) (b : Ancestor E o t j n) :
    Ancestor E o t i j ∨ Ancestor E o t j i := by
  have d (k : M) : D E (fun s : Unit → M => Ancestor E o t k (s ())) :=
    (ancD E o t true false).sub (fun u => if u then .inr k else .inl ())
  obtain ⟨x,hx,⟨p,q⟩,m⟩ := minD H o (fun y => Ancestor E o t i y ∧ Ancestor E o t j y)
    ((d i).and (d j)) ⟨n,a.2.1.1,a,b⟩
  by_cases hi : i = x
  · subst x; exact .inr q
  by_cases hj : j = x
  · subst x; exact .inl p
  obtain ⟨y,e,r,_,_,h⟩ := previous H ht hx (fun z => z i (p.2.2.1.resolve_right hi))
  exact (m y e r.1.1 ⟨h i p hi,h j q hj⟩).elim

private def AtIndex (E : M → M → Prop) (F k n : M) :=
  ∃ x f, graphValue E F k x ∧ kuratowski E n f x

private theorem indexD (E : M → M → Prop) (F : M) (i j : α) :
    D E (fun s => AtIndex E F (s i) (s j)) := by
  unfold AtIndex
  formula

private theorem indexUnique (H : modelsZF E) {F k i j : M} (hf : graphOn E F o)
    (a : AtIndex E F k i) (b : AtIndex E F k j) : i = j := by
  obtain ⟨x,f,v,p⟩ := a
  obtain ⟨y,g,w,q⟩ := b
  cases (hf.1.2 k ((hf.1.1 k).mpr ⟨x,v⟩)).unique v w
  exact (coords H p q).1

private def Path (E : M → M → Prop) (o t F : M) :=
  ∀ k, E k o → ∃ l i j, nextSet E k l ∧ AtIndex E F k i ∧ AtIndex E F l j ∧
    Ancestor E o t i j ∧ E i j

private theorem pathMono (H : modelsZF E) (ho : leastInductive E o)
    {F k i : M} (hf : graphOn E F o) (h : Path E o t F) (a : AtIndex E F k i) :
    ∀ l, E l o → ∀ j, AtIndex E F l j → E k l → Ancestor E o t i j := by
  apply inductionD H ho (fun l => ∀ j, AtIndex E F l j → E k l → Ancestor E o t i j)
  · apply D.all
    apply D.imp
    · exact indexD E F (some ()) none
    apply D.imp
    · exact leftD E k (some ())
    exact (ancD E o t true false).sub (fun u => if u then .inr i else .inl none)
  · exact fun _ _ z _ _ e => (z k e).elim
  intro x y hx s ih j w e
  obtain ⟨l,b,c,r,v,u,p,_⟩ := h x hx
  cases nextEq H s r
  rw [indexUnique H hf w u]
  rcases (s k).mp e with f | rfl
  · exact transAnc H ho (ih b v f) p
  · rw [indexUnique H hf a v]
    exact p

-- Separate the downward closure in omega. Internal induction makes it unbounded.
private theorem generated (H : modelsZF E) (ht : OmegaTree E o t)
    {F : M} (hf : graphOn E F o) (h : Path E o t F) :
    ∃ B, Cofinal E o t B ∧ ∀ k i, AtIndex E F k i → E i B := by
  have O := omegaOrder E H o ht.1
  obtain ⟨B,hB⟩ := sep H o (fun x => ∃ k i, AtIndex E F k i ∧ Ancestor E o t x i)
    (by apply D.ex; apply D.ex; apply D.and
        · exact indexD E F (some none) none
        · exact ancD E o t (some (some ())) none)
  have ko {k i} (a : AtIndex E F k i) : E k o := by
    obtain ⟨x,_,v,_⟩ := a
    exact (hf.1.1 k).mpr ⟨x,v⟩
  have mem (k i) (a : AtIndex E F k i) : E i B := by
    obtain ⟨_,j,_,_,v,_,p,_⟩ := h k (ko a)
    cases indexUnique H hf a v
    exact (hB i).mpr ⟨p.1.1,k,i,a,reflAnc p.1⟩
  have down (x y) (hy : E y B) (a : Ancestor E o t x y) : E x B := by
    obtain ⟨_,k,i,v,b⟩ := (hB y).mp hy
    exact (hB x).mpr ⟨a.1.1,k,i,v,transAnc H ht.1 a b⟩
  obtain ⟨z,hz,_⟩ := ht.1.1.1
  obtain ⟨_,i,_,_,v,_⟩ := h z hz
  obtain ⟨r,hr,m⟩ := (foundationSemantics E).mp (H _ (by simp [Core.ZF])) B ⟨i,mem z i v⟩
  have root : voidSet E r := by
    by_contra nz
    obtain ⟨b,e,a,_⟩ := previous H ht ((hB r).mp hr).1 nz
    exact m b e (down b r hr a)
  have more (x) (hx : E x B) : ∃ y, E y B ∧ E x y := by
    obtain ⟨_,k,j,w,p⟩ := (hB x).mp hx
    obtain ⟨l,u,y,_,q,f,a,e⟩ := h k (ko w)
    cases indexUnique H hf w q
    refine ⟨y,mem l y f,?_⟩
    rcases p.2.2.1 with d | rfl
    · exact (O.2 y a.2.1.1).1 j e x d
    · exact e
  refine ⟨B,⟨fun x hx => ((hB x).mp hx).1,⟨r,root,hr⟩,?_,?_,down⟩,mem⟩
  · apply inductionD H ht.1 (fun x => ∃ y, E y B ∧ E x y) (by formula)
    · intro x _ e
      have eq : x = r := extSet H fun y => iff_of_false (e y) (root y)
      exact more x (eq.symm ▸ hr)
    intro x y hx s ih
    obtain ⟨j,hj,xj⟩ := ih
    obtain ⟨u,_,p,g⟩ := (O.2 x hx).2.2.2.2
    cases nextEq H s p
    rcases (g j ((hB j).mp hj).1).mp xj with rfl | e
    · exact more y hj
    · exact ⟨j,hj,e⟩
  · intro x y hx hy
    obtain ⟨_,k,a,w,p⟩ := (hB x).mp hx
    obtain ⟨_,l,b,u,q⟩ := (hB y).mp hy
    rcases (O.2 l (ko u)).2.2.2.1 k (ko w) with e | rfl | e
    · exact treeLinear H ht (transAnc H ht.1 p (pathMono H ht.1 hf h w l (ko u) b u e)) q
    · cases indexUnique H hf w u
      exact treeLinear H ht p q
    · exact treeLinear H ht p (transAnc H ht.1 q (pathMono H ht.1 hf h u k (ko w) a w e))

theorem minimal (Z : SetTheory.models E Core.ZFC) (ht : OmegaTree E o t)
    (T : Test E o t θ A R) : minimalProperty E A R := by
  have H : modelsZF E := fun σ h => Z σ (Set.mem_insert_of_mem _ h)
  apply (AbsoluteTree.criterion E Z A R).mpr
  rintro ⟨F,d,hd,hf,step⟩
  have eq : d = o := extSet H fun x => ⟨hd.2 o ht.1.1 x,ht.1.2 d hd.1 x⟩
  subst d
  have path : Path E o t F := by
    intro k hk
    obtain ⟨l,_,s,x,_,y,_,v,w,e⟩ := step k hk
    obtain ⟨j,g,i,f,p,q,a,ne,_⟩ := edge H T e
    exact ⟨l,i,j,s,⟨x,f,v,q⟩,⟨y,g,w,p⟩,a,a.2.2.1.resolve_right ne⟩
  obtain ⟨B,hB,allB⟩ := generated H ht hf path
  let P := fun a => ∃ k x i f, graphValue E F k x ∧ kuratowski E i f x ∧ graphValue E f B a
  have dP : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    formula
    exact (graphD E (0 : Fin 3) 1 2).sub
      ![.inl none,.inr B,.inl (some (some (some (some ()))))]
  have ex : ∃ a, E a θ ∧ P a := by
    obtain ⟨k,hk,_⟩ := ht.1.1.1
    obtain ⟨_,_,_,x,hx,_,_,v,_⟩ := step k hk
    obtain ⟨i,f,c,_,p,hc,g⟩ := (T.nodes x).mp hx
    obtain ⟨a,u⟩ := (g.1.1.1 B).mp ((hc B).mpr ⟨hB,allB k i ⟨x,f,v,p⟩⟩)
    exact ⟨a,g.2 B a u,k,x,i,f,v,p,u⟩
  obtain ⟨a,_,⟨k,x,i,f,v,p,u⟩,m⟩ := minD H θ P dP ex
  have hk := (hf.1.1 k).mpr ⟨x,v⟩
  obtain ⟨l,_,_,z,hz,y,hy,w,r,e⟩ := step k hk
  cases (hf.1.2 k hk).unique v w
  obtain ⟨j,g,i',f',q,p',_,_,less⟩ := edge H T e
  obtain ⟨rfl,rfl⟩ := coords H p p'
  obtain ⟨_,_,_,_,p',_,gf⟩ := (T.nodes x).mp hz
  obtain ⟨rfl,rfl⟩ := coords H p p'
  obtain ⟨_,_,_,_,q',_,gg⟩ := (T.nodes y).mp hy
  obtain ⟨rfl,rfl⟩ := coords H q q'
  obtain ⟨c,b,hc,hb,cb⟩ := less B hB (allB l _ ⟨y,_,r,q⟩)
  cases (gf.1.1.2 B ((gf.1.1.1 B).mpr ⟨a,u⟩)).unique u hb
  exact m c cb (gg.2 B c hc) ⟨l,y,_,_,r,q,hc⟩

theorem rankedTest (Z : SetTheory.models E Core.ZFC) (ht : OmegaTree E o t) (θ : M) :
    ∃ A R h, Test E o t θ A R ∧ minimalProperty E A R ∧ RankGraph E A R h := by
  have H : modelsZF E := fun σ h => Z σ (Set.mem_insert_of_mem _ h)
  obtain ⟨A,R,T⟩ := testExists H o t θ
  have wf := minimal Z ht T
  obtain ⟨h,g,r⟩ := Recursion.treeRank E H A R wf
  exact ⟨A,R,h,T,wf,⟨g,fun x hx y v => ⟨(r x hx y v).1,(r x hx y v).2.2⟩⟩,
    fun x y hx v => (r x hx y v).2.1⟩

/- Formulas for Replacement on the ambient graph of the iteration. -/
private theorem codingD (E : M → M → Prop) (i j : α) :
    D E (fun s => Coding E (s i) (s j)) := by
  unfold Coding PreExtender.PairBefore PreExtender.Maximum ExistsUnique Pair
  formula
  all_goals apply D.ord

private theorem boundD (E : M → M → Prop) (i : α) :
    D E (fun s => Bound E (s i)) := by
  unfold InternalIteration.Bound InternalIteration.Zero Next setIncl
  formula
  all_goals apply D.ord

private theorem collapseD (E : M → M → Prop) (i j k l m : α) :
    D E (fun s => Collapse E (s i) (s j) (s k) (s l) (s m)) := by
  unfold Collapse Name Atom Binary Pair Rep
  formula
  all_goals apply codingD

private theorem stepD (E : M → M → Prop) (t : M) (i j k l m : α) :
    D E (fun s => Step E t (s i) (s j) (s k) (s l) (s m)) := by
  unfold Step Name Pad Active InternalIteration.Zero Le
  formula
  all_goals apply collapseD

private theorem calcD (E : M → M → Prop) (t : M) (i j k l : α) :
    D E (fun s => Calculation E t (s i) (s j) (s k) (s l)) := by
  unfold Calculation Next InternalIteration.Zero
  formula
  all_goals first | apply boundD | apply stepD

private theorem domainD (E : M → M → Prop) (o t : M) (i j : α) :
    D E (fun s => Domain E o t (s i) (s j)) := by
  unfold Domain Node Next InternalIteration.Zero
  formula
  all_goals apply calcD

private theorem edgeD (E : M → M → Prop) (o t : M) (i j k l : α) :
    D E (fun s => Edge E o t (s i) (s j) (s k) (s l)) := by
  unfold Edge QuotientName Name Node Pad Active Next InternalIteration.Zero
  formula
  all_goals apply calcD

theorem mapD (E : M → M → Prop) (o t : M) (i j k l : α) :
    D E (fun s => Map E o t (s i) (s j) (s k) (s l)) := by
  unfold Map
  formula
  all_goals first | apply ancD | apply domainD | apply edgeD | apply linkD

open Core.Absolute FirstOrder.Language
-- A single formula, valid with quantifiers restricted to any transitive stage.
private def U (E : M → M → Prop) (P : Set M → (α → M) → Prop) :=
  ∃ p : Form α, ∀ (S : Set M) [Nonempty S], Down E S →
    ∀ s : α → S, Core.satisfies (sub E S) p s ↔ P S (Subtype.val ∘ s)

namespace U
variable {P Q : Set M → (α → M) → Prop}

omit [Nonempty M] in
private theorem conj (a : U E P) (b : U E Q) : U E (fun S s => P S s ∧ Q S s) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  refine ⟨p ⊓ q,fun S _ d s => ?_⟩
  let _ := Core.interpret (sub E S)
  exact Formula.realize_inf.trans (and_congr (h S d s) (g S d s))

omit [Nonempty M] in
private theorem impl (a : U E P) (b : U E Q) : U E (fun S s => P S s → Q S s) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  refine ⟨p.imp q,fun S _ d s => ?_⟩
  let _ := Core.interpret (sub E S)
  exact Formula.realize_imp.trans (imp_congr (h S d s) (g S d s))

omit [Nonempty M] in
private theorem all {R : Set M → (α → M) → M → Prop}
    (a : U E (fun S (s : Option α → M) => R S (s ∘ some) (s none))) :
    U E (fun S s => ∀ x, x ∈ S → R S s x) := by
  obtain ⟨p,h⟩ := a
  refine ⟨Core.univ p,fun S _ d s => ?_⟩
  let _ := Core.interpret (sub E S)
  exact (univClause s p).trans ((forall_congr' fun x => h S d (fun i => i.elim x s)).trans
    ⟨fun g x hx => g ⟨x,hx⟩,fun g x => g x.val x.property⟩)

omit [Nonempty M] in
private theorem ex {R : Set M → (α → M) → M → Prop}
    (a : U E (fun S (s : Option α → M) => R S (s ∘ some) (s none))) :
    U E (fun S s => ∃ x, x ∈ S ∧ R S s x) := by
  obtain ⟨p,h⟩ := a
  refine ⟨Core.exist p,fun S _ d s => ?_⟩
  let _ := Core.interpret (sub E S)
  refine (existClause s p).trans ((exists_congr fun x => h S d (fun i => i.elim x s)).trans ?_)
  constructor
  · rintro ⟨x,e⟩; exact ⟨x.val,x.property,e⟩
  · rintro ⟨x,hx,e⟩; exact ⟨⟨x,hx⟩,e⟩

omit [Nonempty M] in
private theorem mem (E : M → M → Prop) (i j : α) : U E (fun _ s => E (s i) (s j)) :=
  ⟨Core.mem i j,fun _ _ _ _ => Iff.rfl⟩

omit [Nonempty M] in
private theorem value (E : M → M → Prop) (i j k : α) :
    U E (fun _ s => graphValue E (s i) (s j) (s k)) :=
  ⟨Core.eval i j k,fun S _ d s =>
    (graphFormulas (sub E S) s i j k).2.1.trans (valueIff d _ _ _)⟩

omit [Nonempty M] in
private theorem pair (E : M → M → Prop) (i j k : α) :
    U E (fun _ s => kuratowski E (s i) (s j) (s k)) :=
  ⟨Core.pair i j k,fun S _ d s =>
    (graphFormulas (sub E S) s i j k).1.trans ⟨pairUp d,pairDown d⟩⟩

omit [Nonempty M] in
private theorem graph (E : M → M → Prop) (i j : α) :
    U E (fun _ s => graphOn E (s i) (s j)) :=
  ⟨Core.functionGraph i j,fun S _ d s =>
    (graphFormulas (sub E S) s i j i).2.2.1.trans (graphIff d _ _)⟩

private theorem ord (H : modelsZF E) (i : α) :
    U E (fun _ s => isOrdSet E (s i)) :=
  ⟨Core.ordinal i,fun S _ d s =>
    (ordinalRealize (sub E S) s i).2.1.trans (Absolute.ordIff H d _)⟩

omit [Nonempty M] in
private theorem zero (E : M → M → Prop) (i : α) :
    U E (fun _ s => voidSet E (s i)) := by
  refine ⟨Core.empty i,fun S _ d s => ?_⟩
  let _ := Core.interpret (sub E S)
  refine (univClause s _).trans ?_
  change (∀ x : S, ¬ E x.val (s i).val) ↔ _
  exact ⟨fun h x e => h ⟨x,d _ _ e (s i).property⟩ e,fun h x => h x.val⟩

omit [Nonempty M] in
private theorem succ (E : M → M → Prop) (i j : α) :
    U E (fun _ s => nextSet E (s i) (s j)) := by
  refine ⟨Core.univ ((Core.mem none (some j)).iff
    (Core.mem none (some i) ⊔ Core.eq none (some i))),fun S _ d s => ?_⟩
  let _ := Core.interpret (sub E S)
  refine (univClause s _).trans ((forall_congr' fun x =>
    Formula.realize_iff.trans (iff_congr Iff.rfl Formula.realize_sup)).trans ?_)
  change nextSet (sub E S) (s i) (s j) ↔ nextSet E (s i).val (s j).val
  exact ⟨nextUp d,fun h x => (h x.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩

end U

variable {z i j n m f x y h : M}

open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

-- The root calculation needs a limit-height segment containing the input.
private theorem boundCover (H : modelsZF E) (x : M) :
    ∃ v, InternalIteration.Bound E v ∧ E x v := by
  obtain ⟨r,q,hq⟩ := cumulativeHierarchy.{u}
  have C := hq E H Fin.elim0
  obtain ⟨a,ra⟩ := (C.1.1 x).exists
  have oa := (C.1.2 x a ra).1
  have grow : Reflection.Bound E (fun i j => isOrdSet E i → E i j) := by
    refine ⟨fun i j => (D.ord E i).imp (D.mem E i j),?_,?_⟩
    · intro i
      by_cases hi : isOrdSet E i
      · obtain ⟨b,hb,e⟩ := bigger H hi
        exact ⟨b,hb,fun _ => e⟩
      exact ⟨a,oa,fun h => (hi h).elim⟩
    · exact fun i b c _ hc e h hi => hc.1 b e i (h hi)
  obtain ⟨s,hs,os,step⟩ := iterateBound H grow oa
  obtain ⟨_,l,sup,ol,_⟩ := ordinalFamily E H s os
  have lt (b) (h : E b s) : E b l := by
    obtain ⟨c,hc,p⟩ := step b h
    exact (sup b).mpr ⟨c,hc,p (os b h)⟩
  obtain ⟨d,od,nd⟩ := HierarchyProof.successorOrd H ol
  have ord (i) (hi : E i d) : isOrdSet E i := by
    rcases (nd i).mp hi with e | rfl
    · exact ordMember ol e
    · exact ol
  obtain ⟨G,⟨onG,valG⟩,_⟩ := exactGraph E H q Fin.elim0 d
    (fun i e => C.2.2.1 i (ord i e))
  obtain ⟨v,hv⟩ := (onG.1.1 l).mp ((nd l).mpr (.inr rfl))
  have level := C.2.2.2.1 l v ((valG l v).mp hv).2
  refine ⟨v,⟨l,d,G,ol,fun z => z a (lt a hs),?_,nd,onG,hv,?_⟩,
    (level.2.2.2.2.2 x a ra).mpr (lt a hs)⟩
  · intro i e
    obtain ⟨b,hb,ib⟩ := (sup i).mp e
    exact ⟨b,lt b hb,ib⟩
  intro i U vi y
  obtain ⟨hi,qi⟩ := (valG i U).mp vi
  obtain ⟨b,rb⟩ := (C.1.1 y).exists
  have ob := (C.1.2 y b rb).1
  have law := (C.2.2.2.1 i U qi).2.2.2.2.2 y b rb
  rw [law]
  constructor
  · intro bi
    obtain ⟨W,vw⟩ := (onG.1.1 b).mp (od.1 i hi b bi)
    refine ⟨b,W,bi,vw,?_⟩
    intro z zy
    obtain ⟨c,rc⟩ := (C.1.1 z).exists
    exact ((C.2.2.2.1 b W ((valG b W).mp vw).2).2.2.2.2.2 z c rc).mpr
      (((C.1.2 y b rb).2.1 c).mpr ⟨z,zy,c,rc,.inr rfl⟩)
  rintro ⟨j,W,ji,vw,sub⟩
  have oj := ordMember (ord i hi) ji
  have bj : setIncl E b j := ((C.1.2 y b rb).2.2.2 j oj).mpr fun z zy c rc =>
    ((C.2.2.2.1 j W ((valG j W).mp vw).2).2.2.2.2.2 z c rc).mp (sub z zy)
  rcases (ordinalComparison E H b j ob oj).2.2.2.1.mp bj with e | rfl
  · exact (ord i hi).1 j ji b e
  · exact ji

theorem rootDomain (H : modelsZF E) (ho : leastInductive E o) (t : M)
    (hz : voidSet E z) (x : M) : Domain E o t z x := by
  obtain ⟨v,b,hx⟩ := boundCover H x
  obtain ⟨w,hw,zw⟩ := ho.1.1
  have eq (k) (e : voidSet E k) : k = z := extSet H fun y => iff_of_false (e y) (hz y)
  have zo : E z o := eq w zw ▸ hw
  obtain ⟨d,_,nd⟩ := ho.1.2 z zo
  obtain ⟨_,p,s,r⟩ := D.binary (R := fun _ y => y = v)
    (constEqD E (α := Bool) false v)
  obtain ⟨F,⟨g,bF⟩,_⟩ := exactGraph E H p s d (by
    intro i _
    exact ⟨v,(r i v).mpr rfl,fun y h => (r i y).mp h⟩)
  have e := (bF z v).mpr ⟨(nd z).mpr (.inr rfl),(r z v).mpr rfl⟩
  have empty : graphOn E z z := by
    refine ⟨⟨fun i => ⟨fun h => (hz i h).elim,?_⟩,fun i h => (hz i h).elim⟩,
      fun i h => (hz i h).elim⟩
    rintro ⟨_,a,ha,_⟩
    exact (hz a ha).elim
  refine ⟨⟨zo,.inl hz⟩,v,F,z,v,⟨b,⟨d,nd,g⟩,empty,?_,fun i h => (hz i h).elim⟩,e,hx⟩
  intro k hk
  rw [eq k hk]
  exact e

omit [Nonempty M] in
private theorem boundDown {v : M} (h : InternalIteration.Bound E v) : Core.transSet E v := by
  obtain ⟨a,_,_,oa,_,_,_,_,e,levels⟩ := h
  intro x hx y hy
  obtain ⟨i,W,ia,w,sub⟩ := (levels a v e x).mp hx
  obtain ⟨j,U,ji,u,s⟩ := (levels i W w y).mp (sub y hy)
  exact (levels a v e y).mpr ⟨j,U,oa.1 i ia j ji,u,s⟩

-- A first nontransitive cut cannot be a pad. At an active step every
-- member of a collapsed name has a name in the same calculation.
theorem domainDown (H : modelsZF E) (ho : leastInductive E o) (t j : M) :
    Down E (Domain E o t j) := by
  intro y x yx hx
  obtain ⟨node,v,F,U,T,computation,val,hx⟩ := (show Domain E o t j x from hx)
  obtain ⟨bound,⟨d,nd,onF⟩,onU,root,steps⟩ := computation
  refine ⟨node,v,F,U,T,⟨bound,⟨d,nd,onF⟩,onU,root,steps⟩,val,?_⟩
  by_contra hy
  have O := omegaOrder E H o ho
  have hd := closeNext H ho.1 node.1 nd
  obtain ⟨k,hk,⟨W,w,xw,yw⟩,least⟩ := minD H d
    (fun k => ∃ W, graphValue E F k W ∧ E x W ∧ ¬ E y W)
    (by formula) ⟨j,(nd j).mpr (.inr rfl),T,val,hx,hy⟩
  have ko := O.1 d hd k hk
  rcases (O.2 k ko).2.2.1 with z | ⟨i,_,s⟩
  · cases (onF.1.2 k hk).unique w (root k z)
    exact yw (boundDown bound x xw y yx)
  have ik := (s i).mpr (.inr rfl)
  have ij : E i j := by
    rcases (nd k).mp hk with e | rfl
    · exact (O.2 j node.1).1 k e i ik
    · exact ik
  obtain ⟨l,A,C,nl,a,_,step⟩ := steps i ij
  cases nextEq H s nl
  cases (onF.1.2 k hk).unique w a
  rcases step with ⟨_,p,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,collapse,range⟩
  · exact least i ik ((nd i).mpr (.inl ij)) ⟨W,p,xw,yw⟩
  obtain ⟨xv,f,b,name⟩ := (range x).mp xw
  obtain ⟨_,_,_,_,_,_,test⟩ := collapse
  exact yw ((range y).mpr ⟨boundDown bound x xv y yx,(test f b x name).2 y yx⟩)

-- Restrict the original path graph to any subinterval of its domain.
private theorem restrictPath (H : modelsZF E)
    {d F : M} (ab : Ancestor E o t i j)
    (sub : ∀ k, Ancestor E o t i k → Ancestor E o t k j → E k d)
    (g : graphOn E F d) (v : graphValue E F i x) (w : graphValue E F j y)
    (dom : ∀ n z, graphValue E F n z → Domain E o t n z)
    (edges : ∀ b n z w, Link E t b n → graphValue E F b z → graphValue E F n w →
      Edge E o t b n z w) : Map E o t i j x y := by
  obtain ⟨D',hD⟩ := sep H d (fun k => Ancestor E o t i k ∧ Ancestor E o t k j) (by
    apply D.and
    · exact (ancD E o t true false).sub (fun u => if u then .inr i else .inl ())
    · exact (ancD E o t true false).sub (fun u => if u then .inl () else .inr j))
  have hd (k) : E k D' ↔ Ancestor E o t i k ∧ Ancestor E o t k j :=
    (hD k).trans (and_iff_right_of_imp fun h => sub k h.1 h.2)
  obtain ⟨_,p,s,r⟩ := D.binary (R := graphValue E F) (valD E F true false)
  obtain ⟨G,⟨onG,val⟩,_⟩ := exactGraph E H p s D' (by
    intro k hk
    simp only [r]
    exact g.1.2 k ((hD k).mp hk).1)
  have back (k z) (e : graphValue E G k z) := (r k z).mp ((val k z).mp e).2
  exact ⟨ab,D',G,hd,onG,
    (val i x).mpr ⟨(hd i).mpr ⟨reflAnc ab.1,ab⟩,(r i x).mpr v⟩,
    (val j y).mpr ⟨(hd j).mpr ⟨ab,reflAnc ab.2.1⟩,(r j y).mpr w⟩,
    fun k z e => dom k z (back k z e),
    fun b k z u l e f => edges b k z u l (back b z e) (back k u f)⟩

theorem factorMap (H : modelsZF E) (ho : leastInductive E o)
    (p : Ancestor E o t i j) (q : Ancestor E o t j n) (e : Map E o t i n x y) :
    ∃ a, Map E o t i j x a ∧ Map E o t j n a y := by
  obtain ⟨_,d,F,hd,g,v,w,dom,edges⟩ := e
  obtain ⟨a,r⟩ := (g.1.1 j).mp ((hd j).mpr ⟨p,q⟩)
  exact ⟨a,restrictPath H p (fun k b c => (hd k).mpr ⟨b,transAnc H ho c q⟩) g v r dom edges,
    restrictPath H q (fun k b c => (hd k).mpr ⟨transAnc H ho p b,c⟩) g r w dom edges⟩

omit [Nonempty M] in
private theorem ends (a : Map E o t i j x y) :
    Domain E o t i x ∧ Domain E o t j y := by
  obtain ⟨_,_,_,_,_,v,w,g,_⟩ := a
  exact ⟨g i x v,g j y w⟩

private theorem linkLt (H : modelsZF E) (ht : OmegaTree E o t)
    (hn : E n o) (l : Link E t i n) : E i n := by
  obtain ⟨b,s,p⟩ := l
  have bo := (omegaOrder E H o ht.1).1 n hn b ((s b).mpr (.inr rfl))
  apply (s i).mpr
  rcases ht.2.2 b bo with h | ⟨d,k,r,g,q,v,_⟩
  · exact .inr (parentUnique H ht bo p (.inl ⟨h,rfl⟩))
  · rw [parentUnique H ht bo p (.inr ⟨k,r,g,q⟩)]
    exact v

private theorem intervalGraph (H : modelsZF E) (a : Ancestor E o t i j)
    (P : M → M → Prop) (defP : D E (fun s : Bool → M => P (s true) (s false)))
    (tot : ∀ k, Ancestor E o t i k → Ancestor E o t k j → ∃! z, P k z)
    (start : P i x) (stop : P j y)
    (dom : ∀ k z, Ancestor E o t i k → Ancestor E o t k j → P k z → Domain E o t k z)
    (step : ∀ k l z w, Link E t k l → Ancestor E o t i k → Ancestor E o t k j →
      Ancestor E o t i l → Ancestor E o t l j → P k z → P l w → Edge E o t k l z w) :
    Map E o t i j x y := by
  obtain ⟨d,hd⟩ := sep H o (fun k => Ancestor E o t i k ∧ Ancestor E o t k j) (by
    apply D.and
    · exact (ancD E o t true false).sub (fun u => if u then .inr i else .inl ())
    · exact (ancD E o t true false).sub (fun u => if u then .inl () else .inr j))
  have dd (k) : E k d ↔ Ancestor E o t i k ∧ Ancestor E o t k j :=
    (hd k).trans (and_iff_right_of_imp fun h => h.2.1.1)
  obtain ⟨_,p,v,r⟩ := D.binary (R := P) defP
  obtain ⟨F,⟨onF,val⟩,_⟩ := exactGraph E H p v d (by
    intro k hk
    simp only [r]
    exact tot k ((dd k).mp hk).1 ((dd k).mp hk).2)
  simp only [r,dd] at val
  refine ⟨a,d,F,dd,onF,(val i x).mpr ⟨⟨reflAnc a.1,a⟩,start⟩,
    (val j y).mpr ⟨⟨a,reflAnc a.2.1⟩,stop⟩,?_,?_⟩
  · intro k z e
    obtain ⟨⟨b,c⟩,q⟩ := (val k z).mp e
    exact dom k z b c q
  intro k l z w link e f
  obtain ⟨⟨b,c⟩,q⟩ := (val k z).mp e
  obtain ⟨⟨b',c'⟩,q'⟩ := (val l w).mp f
  exact step k l z w link b c b' c' q q'

private theorem antiAnc (H : modelsZF E) (ho : leastInductive E o)
    (a : Ancestor E o t i j) (b : Ancestor E o t j i) : i = j := by
  have h := (omegaOrder E H o ho).2 i a.1.1
  rcases a.2.2.1 with p | p
  · rcases b.2.2.1 with q | q
    · exact (h.2.1 (h.1 j q i p)).elim
    · exact q.symm
  · exact p

theorem identityMap (H : modelsZF E) (ht : OmegaTree E o t)
    (hx : Domain E o t i x) : Map E o t i i x x := by
  refine intervalGraph H (reflAnc hx.1) (fun _ z => z = x) (constEqD E false x)
    (fun _ _ _ => ⟨x,rfl,fun _ e => e⟩) rfl rfl ?_ ?_
  · intro k z a b e
    cases antiAnc H ht.1 a b
    cases e
    exact hx
  intro k l z w link a b c d _ _
  cases antiAnc H ht.1 a b
  cases antiAnc H ht.1 c d
  exact (((omegaOrder E H o ht.1).2 i hx.1.1).2.1 (linkLt H ht hx.1.1 link)).elim

omit [Nonempty M] in
private theorem identityValue (p : Map E o t i i x y) : x = y := by
  obtain ⟨_,_,_,_,g,a,b,_⟩ := p
  exact (g.1.2 i ((g.1.1 i).mpr ⟨x,a⟩)).unique a b

private theorem appendMap (H : modelsZF E) (ht : OmegaTree E o t)
    (p : Map E o t i j x y) (q : Map E o t j n y z)
    (jn : E j n) (link : Link E t j n) (unique : ∀ k, Link E t k n → k = j)
    (prev : ∀ k, Ancestor E o t k n → k ≠ n → Ancestor E o t k j) :
    Map E o t i n x z := by
  have O := omegaOrder E H o ht.1
  have nz := (ends q).2
  have step : Edge E o t j n y z := by
    obtain ⟨_,_,_,_,_,u,v,_,e⟩ := q
    exact e j n y z link u v
  obtain ⟨ij,d,F,dd,g,v,w,dom,edges⟩ := p
  have old (k) (b : Ancestor E o t i k) (c : Ancestor E o t k n) (ne : k ≠ n) :=
    (dd k).mpr ⟨b,prev k c ne⟩
  have lt (k) (kj : Ancestor E o t k j) : E k n := by
    rcases kj.2.2.1 with e | rfl
    · exact (O.2 n nz.1.1).1 j jn k e
    · exact jn
  have ne (k) (kj : Ancestor E o t k j) : k ≠ n := by
    intro e
    exact (O.2 n nz.1.1).2.1 (e ▸ lt k kj)
  let P := fun k u => (k = n ∧ u = z) ∨ (k ≠ n ∧ graphValue E F k u)
  have before {k u} (h : P k u) (e : k ≠ n) : graphValue E F k u :=
    (h.resolve_left (fun a => e a.1)).2
  refine intervalGraph H (transAnc H ht.1 ij q.1) P (by unfold P Ne; formula)
    ?_ (.inr ⟨ne i ij,v⟩) (.inl ⟨rfl,rfl⟩) ?_ ?_
  · intro k b c
    by_cases h : k = n
    · exact ⟨z,.inl ⟨h,rfl⟩,fun _ e => (e.resolve_right (fun r => r.1 h)).2⟩
    obtain ⟨a,r,u⟩ := g.1.2 k (old k b c h)
    exact ⟨a,.inr ⟨h,r⟩,fun _ e => u _ (before e h)⟩
  · rintro k u _ _ (⟨rfl,rfl⟩ | ⟨_,e⟩)
    · exact nz
    · exact dom k u e
  intro k l u a kl b c b' c' e f
  rcases f with ⟨rfl,rfl⟩ | ⟨ln,va⟩
  · cases unique k kl
    cases (g.1.2 _ ((g.1.1 _).mpr ⟨_,w⟩)).unique (before e (ne _ (reflAnc ij.2.1))) w
    exact step
  have kn : k ≠ n := by
    intro eq
    have el := linkLt H ht c'.1.1 kl
    rw [eq] at el
    exact (O.2 n nz.1.1).2.1 ((O.2 n nz.1.1).1 l (c'.2.2.1.resolve_right ln) n el)
  exact edges k l u a kl (before e kn) va

private theorem pathInduction (H : modelsZF E) (ht : OmegaTree E o t)
    (P : M → Prop) (defP : D E (fun s : Unit → M => P (s ())))
    (base : P i)
    (step : ∀ b l, Ancestor E o t i b → Ancestor E o t b l → E b l → Link E t b l →
      (∀ k, Link E t k l → k = b) →
      (∀ k, Ancestor E o t k l → k ≠ l → Ancestor E o t k b) → P b → P l)
    (a : Ancestor E o t i j) : P j := by
  by_contra bad
  have da : D E (fun s : Unit → M => Ancestor E o t i (s ())) :=
    (ancD E o t true false).sub (fun u => if u then .inr i else .inl ())
  obtain ⟨l,hl,⟨al,fail⟩,least⟩ := minD H o (fun l => Ancestor E o t i l ∧ ¬ P l)
    (da.and defP.neg) ⟨j,a.2.1.1,a,bad⟩
  have ne : i ≠ l := fun e => fail (e ▸ base)
  obtain ⟨b,e,p,link,unique,prev⟩ := previous H ht hl (fun z => z i (al.2.2.1.resolve_right ne))
  have ib := prev i al ne
  apply fail
  exact step b l ib p e link unique prev (by
    by_contra h
    exact least b e p.1.1 ⟨ib,h⟩)

private def LinkMaps (E : M → M → Prop) (o t : M) :=
  ∀ b l, Ancestor E o t b l → Link E t b l → InternalStages.Elementary E o t b l

omit [Nonempty M] in
private theorem elementaryImage (el : InternalStages.Elementary E o t i j)
    (hx : Domain E o t i x) : ∃! y, Map E o t i j x y := by
  obtain ⟨_,_,f,hf,_⟩ := el
  let X : {x // Domain E o t i x} := ⟨x,hx⟩
  refine ⟨(f X).val,(hf X (f X)).mpr rfl,?_⟩
  intro y hy
  exact congrArg Subtype.val ((hf X ⟨y,(ends hy).2⟩).mp hy).symm

private theorem mapAtD (E : M → M → Prop) (o t i x : M) (k l : α) :
    D E (fun s => Map E o t i (s k) x (s l)) :=
  (mapD E o t (0 : Fin 4) 1 2 3).sub ![.inr i,.inl k,.inr x,.inl l]

private theorem pathImage (H : modelsZF E) (ht : OmegaTree E o t) (links : LinkMaps E o t)
    (a : Ancestor E o t i j) (hx : Domain E o t i x) : ∃! y, Map E o t i j x y := by
  apply pathInduction H ht (fun k => ∃! y, Map E o t i k x y) _ _ _ a
  · unfold ExistsUnique
    formula
    all_goals apply mapAtD
  · exact ⟨x,identityMap H ht hx,fun _ p => (identityValue p).symm⟩
  intro b l ib bl e link unique prev ih
  obtain ⟨y,p,u⟩ := ih
  obtain ⟨w,q,v⟩ := elementaryImage (links b l bl link) (ends p).2
  refine ⟨w,appendMap H ht p q e link unique prev,?_⟩
  intro z h
  obtain ⟨y',p',q'⟩ := factorMap H ht.1 ib bl h
  cases u y' p'
  exact v z q'

-- Quantification over one standard finite tuple is a finite list of
-- individual quantifiers, even in a model with nonstandard naturals.
private theorem tupleAll {k : ℕ} (P : (α → M) → (Fin k → M) → Prop)
    (h : ∀ {β : Type} (a : α → β) (b : Fin k → β),
      D E (fun s : β → M => P (s ∘ a) (s ∘ b))) :
    D E (fun s => ∀ v, P s v) := by
  induction k generalizing α with
  | zero =>
    exact (h id Fin.elim0).cong fun s =>
      ⟨fun g v => by rw [show v = s ∘ (Fin.elim0 : Fin 0 → α) from Subsingleton.elim _ _]; exact g,
       fun g => g _⟩
  | succ k ih =>
    have d := ih (α := Option α) (fun s v => P (s ∘ some) (Fin.cons (s none) v)) (by
      intro β a b
      refine (h (a ∘ some) (Fin.cons (a none) b)).cong ?_
      intro s
      have e : s ∘ (Fin.cons (a none) b : Fin (k+1) → β) =
          Fin.cons (s (a none)) (s ∘ b) := by
        funext l; cases l using Fin.cases <;> simp
      rw [e]; rfl)
    have q := D.all (R := fun s x => ∀ v, P s (Fin.cons x v)) d
    apply q.cong
    intro s
    constructor
    · intro g v
      simpa using g (v 0) (Fin.tail v)
    · exact fun g x v => g _

private theorem finiteAnd {k : ℕ} (P : (α → M) → Fin k → Prop)
    (h : ∀ l, D E (fun s => P s l)) : D E (fun s => ∀ l, P s l) := by
  induction k with
  | zero =>
    have d := D.ord E (α := Option α) none
    have a := D.all (R := fun _ x => isOrdSet E x → isOrdSet E x) (d.imp d)
    exact a.cong fun _ => ⟨fun _ i => Fin.elim0 i,fun _ _ => id⟩
  | succ k ih =>
    exact ((h 0).and (ih (fun s i => P s i.succ) (fun i => h i.succ))).cong
      fun _ => Fin.forall_fin_succ.symm

-- Relativize a fixed formula to the domain at a variable stage. The
-- domain's defining formula has the stage as its input and a member as
-- its output, exactly the slot order needed for the quantifier guard.
private theorem stageFormula (E : M → M → Prop) (o t : M) {k : ℕ} (p : TupleForm k) :
    ∃ P : M → (Fin k → M) → Prop,
      (∀ {β : Type} (i : β) (a : Fin k → β), D E (fun s => P (s i) (s ∘ a))) ∧
      ∀ i (a : Fin k → {x // Domain E o t i x}),
        Core.inside E (Domain E o t i) p a ↔ P i (Subtype.val ∘ a) := by
  obtain ⟨n,q,v,r⟩ := D.binary (R := Domain E o t) (domainD E o t true false)
  let γ := Fin k ⊕ Option (Fin n)
  let guard : Form (Option γ) := Formula.relabel (Option.map Sum.inr) q
  let F := Core.translate guard Sum.inl p
  let env := fun (i : M) (a : Fin k → M) => Sum.elim a (fun j => Option.elim j i v)
  refine ⟨fun i a => Core.truth E F (env i a),?_,?_⟩
  · intro β i a
    refine ⟨γ,inferInstance,F,Sum.elim (Sum.inl ∘ a)
      (fun j => j.elim (.inl i) (Sum.inr ∘ v)),?_⟩
    intro s
    unfold Core.truth JointFoundations.FND02.satisfies
    apply iff_of_eq
    congr 1
    funext j
    rcases j with l | (_ | l) <;> rfl
  intro i a
  apply interpretation E (Domain E o t i) guard Sum.inl p a (env i (Subtype.val ∘ a))
    (fun _ => rfl)
  intro x
  let _ := Core.interpret E
  refine Formula.realize_relabel.trans (Iff.trans ?_ (r i x))
  unfold instanceRel Core.satisfies
  apply iff_of_eq
  congr 1
  funext j
  rcases j with (_ | _ | l) <;> rfl

private theorem pathTruth (H : modelsZF E) (ht : OmegaTree E o t) (links : LinkMaps E o t)
    (a : Ancestor E o t i j) {k : ℕ} (p : TupleForm k)
    (u : Fin k → {x // Domain E o t i x}) (v : Fin k → {x // Domain E o t j x})
    (e : ∀ l, Map E o t i j (u l).val (v l).val) :
    Core.inside E (Domain E o t i) p u ↔ Core.inside E (Domain E o t j) p v := by
  classical
  obtain ⟨P,d,r⟩ := stageFormula E o t p
  let Q := fun b => ∀ w : Fin k → M, (∀ l, Map E o t i b (u l).val (w l)) →
    (P i (Subtype.val ∘ u) ↔ P b w)
  have defQ : D E (fun s : Unit → M => Q (s ())) := by
    apply tupleAll (fun s w => (∀ l, Map E o t i (s ()) (u l).val (w l)) →
      (P i (Subtype.val ∘ u) ↔ P (s ()) w))
    intro β a b
    apply D.imp
    · exact finiteAnd _ (fun l => mapAtD E o t i (u l).val (a ()) (b l))
    apply iffD
    · exact (d (none : Option (Fin k)) some).sub
        (fun l => .inr (l.elim i (Subtype.val ∘ u)))
    · exact d (a ()) b
  rw [r i u,r j v]
  suffices q : Q j from q (Subtype.val ∘ v) e
  apply pathInduction H ht Q defQ _ _ a
  · intro w f
    rw [show Subtype.val ∘ u = w from funext fun l => identityValue (f l)]
  intro b l ib bl _ link _ _ ih w f
  choose y hy gy using fun m => factorMap H ht.1 ib bl (f m)
  obtain ⟨_,_,g,eq,el⟩ := links b l bl link
  let Y : Fin k → {x // Domain E o t b x} := fun m => ⟨y m,(ends (hy m)).2⟩
  have ew : Subtype.val ∘ (g ∘ Y) = w :=
    funext fun m => congrArg Subtype.val ((eq (Y m) ⟨w m,(ends (f m)).2⟩).mp (gy m))
  have h := (ih y hy).trans ((r b Y).symm.trans ((el p Y).trans (r l (g ∘ Y))))
  exact h.trans (iff_of_eq (congrArg (P l) ew))

theorem elementaryOfLinks (H : modelsZF E) (ht : OmegaTree E o t)
    (links : ∀ b l, Ancestor E o t b l → Link E t b l → InternalStages.Elementary E o t b l)
    (ne : ∀ i, E i o → ∃ x, Domain E o t i x)
    (a : Ancestor E o t i j) : InternalStages.Elementary E o t i j := by
  classical
  let S : Set M := Domain E o t i
  let T : Set M := Domain E o t j
  have img (x : S) := pathImage H ht links a x.property
  let f : S → T := fun x => ⟨(img x).choose,(ends (img x).choose_spec.1).2⟩
  have e (x : S) : Map E o t i j x.val (f x).val := (img x).choose_spec.1
  refine ⟨ne i a.1.1,ne j a.2.1.1,f,?_,?_⟩
  · intro x y
    constructor
    · intro r
      exact Subtype.ext ((img x).unique (e x) r)
    · rintro rfl
      exact e x
  intro k p v
  exact pathTruth H ht links a p v (f ∘ v) (fun m => e (v m))

open private restrOn extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem addEntry (H : modelsZF E) {F : M} (g : graphOn E F i)
    (s : nextSet E i j) (x : M) :
    ∃ G, graphOn E G j ∧ graphValue E G i x ∧
      ∀ b y, graphValue E F b y → graphValue E G b y := by
  obtain ⟨G,a,h⟩ := extendGraph H g s x
  obtain ⟨p,e,_⟩ := pairExists E H i x
  refine ⟨G,h,⟨p,(a p).mpr (.inr e),e⟩,?_⟩
  rintro b y ⟨q,hq,u⟩
  exact ⟨q,(a q).mpr (.inl hq),u⟩

private theorem takeEntries (H : modelsZF E) {F : M} (g : graphOn E F j)
    (s : nextSet E i j) :
    ∃ G, graphOn E G i ∧ ∀ b y, E b i → graphValue E F b y → graphValue E G b y := by
  obtain ⟨G,a,_⟩ := existsRestriction E H F i
  refine ⟨G,restrOn H g (fun b hb => (s b).mpr (.inl hb)) a,?_⟩
  rintro b y hb ⟨q,hq,u⟩
  exact ⟨q,(a q).mpr ⟨hq,b,hb,y,u⟩,u⟩

omit [Nonempty M] in
private theorem changeEntries {v F G T C : M} (e : Step E t v F i T C)
    (agree : ∀ b y, Le E b i → graphValue E F b y → graphValue E G b y) :
    Step E t v G i T C := by
  rcases e with ⟨pad,w,z⟩ | ⟨b,k,r,g,P,active,l,hk,hr,hg,w,c,u⟩
  · exact .inl ⟨pad,agree i T (.inr rfl) w,z⟩
  · exact .inr ⟨b,k,r,g,P,active,l,hk,hr,hg,agree b P l w,c,u⟩

omit [Nonempty M] in
private theorem padExcludes (ht : OmegaTree E o t) (hi : E i o)
    (pad : Pad E t i) {b k r g : M} (e : Active E t i b k r g) : False := by
  obtain ⟨x,v,z⟩ := pad
  obtain ⟨y,_,_,w,⟨s,_,_,_,d⟩,_⟩ := e
  cases (ht.2.1.1.2 i hi).unique v w
  exact z s ((d s).mpr (.inl rfl))

private theorem predEq (H : modelsZF E) (ho : leastInductive E o) (hj : E j o)
    (s : nextSet E i j) (r : nextSet E n j) : i = n := by
  have O := omegaOrder E H o ho
  have io := O.1 j hj i ((s i).mpr (.inr rfl))
  rcases (r i).mp ((s i).mpr (.inr rfl)) with e | e
  · rcases (s n).mp ((r n).mpr (.inr rfl)) with f | f
    · exact ((O.2 i io).2.1 ((O.2 i io).1 n f i e)).elim
    · exact f.symm
  · exact e

theorem padDomains (H : modelsZF E) (ht : OmegaTree E o t) (hi : E i o)
    (s : nextSet E i j) (pad : Pad E t i) :
    Domain E o t i = Domain E o t j := by
  have O := omegaOrder E H o ht.1
  have hj := closeNext H ht.1.1 hi s
  have ij := (s i).mpr (.inr rfl)
  funext x
  apply propext
  constructor
  · rintro ⟨_,v,F,U,T,⟨b,⟨d,e,g⟩,a,root,steps⟩,w,hx⟩
    cases nextEq H s e
    obtain ⟨l,_,jl⟩ := ht.1.1.2 j hj
    obtain ⟨z,_,hz⟩ := ht.1.1.1
    obtain ⟨G,gG,tG,extG⟩ := addEntry H g jl T
    obtain ⟨V,gV,zV,extV⟩ := addEntry H a s z
    refine ⟨nodeOf H ht hj,v,G,V,T,⟨b,⟨l,jl,gG⟩,gV,fun k h => extG k v (root k h),?_⟩,tG,hx⟩
    intro k hk
    rcases (s k).mp hk with e | rfl
    · obtain ⟨n,S,C,r,u,c,p⟩ := steps k e
      exact ⟨n,S,C,r,extG n S u,extV k C c,changeEntries p (fun l y _ => extG l y)⟩
    · exact ⟨j,T,z,s,tG,zV,.inl ⟨pad,extG _ _ w,hz⟩⟩
  rintro ⟨_,v,F,U,T,⟨b,⟨d,e,g⟩,a,root,steps⟩,w,hx⟩
  obtain ⟨l,S,_,r,u,_,p⟩ := steps i ij
  cases nextEq H s r
  cases (g.1.2 j ((e j).mpr (.inr rfl))).unique w u
  rcases p with ⟨_,ti,_⟩ | ⟨_,_,_,_,_,act,_⟩
  · obtain ⟨G,gG,resG⟩ := takeEntries H g e
    obtain ⟨V,gV,resV⟩ := takeEntries H a s
    refine ⟨nodeOf H ht hi,v,G,V,T,⟨b,⟨j,s,gG⟩,gV,?_,?_⟩,resG i T ij ti,hx⟩
    · intro z hz
      obtain ⟨l,hl,void⟩ := ht.1.1.1
      have zo : E z o := (show l = z from extSet H fun k =>
        iff_of_false (void k) (hz k)) ▸ hl
      apply resG z v _ (root z hz)
      apply (s z).mpr
      rcases (O.2 i hi).2.2.2.1 z zo with h | h | h
      · exact .inl h
      · exact .inr h
      · exact (hz i h).elim
    intro k ki
    have kj := (s k).mpr (.inl ki)
    obtain ⟨n,A,C,kn,vn,vc,st⟩ := steps k kj
    have ko := O.1 i hi k ki
    obtain ⟨m,_,km,gap⟩ := (O.2 k ko).2.2.2.2
    cases nextEq H kn km
    have nj : E n j := (s n).mpr (((gap i hi).mp ki).symm)
    refine ⟨n,A,C,kn,resG n A nj vn,resV k C ki vc,changeEntries st ?_⟩
    intro l y lk
    exact resG l y ((s l).mpr (leTrans H ht.1 hi lk (.inl ki)))
  · exact (padExcludes ht hi pad act).elim

private theorem padValue (H : modelsZF E) (ht : OmegaTree E o t)
    (p : Ancestor E o t i j) (s : nextSet E i j) (pad : Pad E t i) (hx : Domain E o t i x) :
    Map E o t i j x y ↔ x = y := by
  constructor
  · rintro ⟨_,_,_,_,_,v,w,_,e⟩
    obtain ⟨k,r,a⟩ := e i j x y ⟨i,s,.inl ⟨pad,rfl⟩⟩ v w
    cases predEq H ht.1 p.2.1.1 s r
    rcases a with ⟨_,_,eq⟩ | ⟨_,_,_,_,act,_⟩
    · exact eq
    · exact (padExcludes ht p.1.1 pad act).elim
  rintro rfl
  have O := omegaOrder E H o ht.1
  have ij := (s i).mpr (.inr rfl)
  have split (k) (a : Ancestor E o t i k) (b : Ancestor E o t k j) :
      k = i ∨ k = j := by
    rcases b.2.2.1 with e | e
    · rcases (s k).mp e with ki | ki
      · rcases a.2.2.1 with ik | ik
        · exact ((O.2 i p.1.1).2.1 ((O.2 i p.1.1).1 k ki i ik)).elim
        · exact .inl ik.symm
      · exact .inl ki
    · exact .inr e
  refine intervalGraph H p (fun _ z => z = x) (constEqD E false x)
    (fun _ _ _ => ⟨x,rfl,fun _ e => e⟩) rfl rfl ?_ ?_
  · rintro k _ a b rfl
    rcases split k a b with rfl | rfl
    · exact hx
    · rw [← padDomains H ht p.1.1 s pad]
      exact hx
  rintro k l _ _ link a b c d rfl rfl
  have kl := linkLt H ht d.1.1 link
  have h : l = j := by
    rcases split l c d with e | e
    · rw [e] at kl
      rcases a.2.2.1 with ik | ik
      · exact ((O.2 i p.1.1).2.1 ((O.2 i p.1.1).1 k kl i ik)).elim
      · exact ((O.2 i p.1.1).2.1 (ik.symm ▸ kl)).elim
    · exact e
  subst l
  have e := (split k a b).resolve_right (fun e => (O.2 j p.2.1.1).2.1 (e ▸ kl))
  exact ⟨i,s,.inl ⟨pad,e,rfl⟩⟩

omit [Nonempty M] in
private theorem sameStage {S T : Set M} (h : S = T) (ne : S.Nonempty)
    (R : M → M → Prop) (eq : ∀ x y, x ∈ S → (R x y ↔ x = y)) :
    ∃ (s : S.Nonempty) (w : T.Nonempty) (f : S → T),
      (∀ x y, R x.val y.val ↔ f x = y) ∧
      SetTheory.elementary (InternalEvaluation.stage E S s).r
        (InternalEvaluation.stage E T w).r f := by
  subst T
  exact ⟨ne,ne,id,fun x y => (eq x.val y.val x.property).trans Subtype.val_inj,
    fun _ _ => Iff.rfl⟩

/-- It suffices to check the ultrapower steps. Identity steps and internal
composites require no further stage assumptions. -/
theorem elementaryOfActive (H : modelsZF E) (ht : OmegaTree E o t)
    (ne : ∀ i, E i o → ∃ x, Domain E o t i x)
    (active : ∀ k l b c r g, E k o → Next E k l → Ancestor E o t b l →
      Active E t k b c r g → InternalStages.Elementary E o t b l)
    (a : Ancestor E o t i j) : InternalStages.Elementary E o t i j := by
  apply elementaryOfLinks H ht _ ne a
  rintro b l p ⟨k,s,⟨pad,rfl⟩ | ⟨c,r,g,act⟩⟩
  · exact sameStage (E := E) (S := Domain E o t b) (T := Domain E o t l)
      (padDomains H ht p.1.1 s pad) (ne b p.1.1) (Map E o t b l)
      (fun _ _ hx => padValue H ht p s pad hx)
  · have ko := (omegaOrder E H o ht.1).1 l p.2.1.1 k ((s k).mpr (.inr rfl))
    exact active k l b c r g ko s p act

/-- The transport argument uses only elementarity of the actual interval maps
in addition to the ambient set theory and the internal clock. -/
structure MapSystem {M : Type u} (E : M → M → Prop) [Nonempty M] (o t : M) : Prop where
  theory : modelsZF E
  clock : leastInductive E o
  elementary : ∀ i j, Ancestor E o t i j → InternalStages.Elementary E o t i j

private theorem MapSystem.root (st : MapSystem E o t) (i : M) (hi : voidSet E i) (x : M) :
    Domain E o t i x := rootDomain st.theory st.clock t hi x

private theorem MapSystem.down (st : MapSystem E o t) (j : M) : Down E (Domain E o t j) :=
  domainDown st.theory st.clock t j

private theorem move (st : MapSystem E o t) (a : Ancestor E o t i j)
    {k : ℕ} {P : Set M → (Fin k → M) → Prop} (u : U E P)
    (v w : Fin k → M) (e : ∀ l, Map E o t i j (v l) (w l))
    (p : P (Domain E o t i) v) : P (Domain E o t j) w := by
  let S : Set M := Domain E o t i
  let T : Set M := Domain E o t j
  obtain ⟨s,r,g,b,el⟩ := st.elementary i j a
  let : Nonempty S := ⟨⟨_,s.choose_spec⟩⟩
  let : Nonempty T := ⟨⟨_,r.choose_spec⟩⟩
  let V : Fin k → S := fun l => ⟨v l,(ends (e l)).1⟩
  let W : Fin k → T := fun l => ⟨w l,(ends (e l)).2⟩
  have eq : g ∘ V = W := funext fun l => (b (V l) (W l)).mp (e l)
  obtain ⟨q,hq⟩ := u
  have bq : Core.satisfies (sub E T) q (g ∘ V) :=
    (el q V).mp ((hq S (st.down i) V).mpr p)
  rw [eq] at bq
  exact (hq T (st.down j) W).mp bq

private theorem image (st : MapSystem E o t) (a : Ancestor E o t i j)
    (hx : Domain E o t i x) : ∃! y, Map E o t i j x y :=
  elementaryImage (st.elementary i j a) hx

private theorem fixedNat (H : modelsZF E) (ho : leastInductive E o)
    (st : MapSystem E o t) (a : Ancestor E o t i j)
    (hz : voidSet E i) : ∀ k, E k o → Map E o t i j k k := by
  apply inductionD H ho (fun k => Map E o t i j k k)
  · exact (mapD E o t (0 : Fin 4) 1 2 3).sub ![.inr i,.inr j,.inl (),.inl ()]
  · intro k _ e
    obtain ⟨l,b,_⟩ := image st a (st.root i hz k)
    have c : voidSet E l := move st a (U.zero E (0 : Fin 1)) ![k] ![l] (by
      intro u; fin_cases u; exact b) e
    have eq : k = l := extSet H fun x => iff_of_false (e x) (c x)
    cases eq; exact b
  · intro k l _ s b
    obtain ⟨m,c,_⟩ := image st a (st.root i hz l)
    have r : nextSet E k m := move st a (U.succ E (0 : Fin 2) 1) ![k,l] ![k,m]
      (by intro u; fin_cases u <;> first | exact b | exact c) s
    cases nextEq H s r
    exact c

local macro "uniform_formula" : tactic => `(tactic|
  repeat' first
    | dsimp only [Function.comp_apply]
    | with_reducible apply U.all
    | with_reducible apply U.ex
    | with_reducible apply U.impl
    | with_reducible apply U.conj
    | with_reducible apply U.graph
    | with_reducible apply U.mem
    | with_reducible apply U.pair
    | with_reducible apply U.value)

-- Transfer these two local rules with the fixed domain as a parameter.
-- This avoids treating the entire iteration code as fixed.
private def nodeRule (E : M → M → Prop) (S : Set M) (n d θ A h : M) :=
  ∀ f, f ∈ S → graphOn E f d →
    (∀ b, b ∈ S → ∀ c, c ∈ S → graphValue E f b c → E c θ) →
    ∃ x, x ∈ S ∧ kuratowski E n f x ∧ E x A ∧
      ∃ a, a ∈ S ∧ graphValue E h x a ∧ isOrdSet E a

private def edgeRule (E : M → M → Prop) (S : Set M) (n m d A R h : M) :=
  ∀ f, f ∈ S → ∀ g, g ∈ S → ∀ x, x ∈ S → ∀ y, y ∈ S →
  ∀ a, a ∈ S → ∀ c, c ∈ S →
    kuratowski E n f x → kuratowski E m g y → E x A → E y A →
    graphValue E h x a → graphValue E h y c →
    (∀ b, b ∈ S → E b d → ∃ u, u ∈ S ∧ ∃ v, v ∈ S ∧
      graphValue E f b u ∧ graphValue E g b v ∧ E u v) →
    graphValue E R x y ∧ E a c

private theorem nodeRuleU (H : modelsZF E) :
    U E (fun S (s : Fin 5 → M) => nodeRule E S (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  unfold nodeRule
  uniform_formula
  all_goals apply U.ord H

omit [Nonempty M] in
private theorem edgeRuleU (E : M → M → Prop) :
    U E (fun S (s : Fin 6 → M) => edgeRule E S (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) := by
  unfold edgeRule
  uniform_formula

private theorem nodeRuleV (H : modelsZF E) (T : Test E o t θ A R) (r : RankGraph E A R h)
    {S : Set M} (all : ∀ x, x ∈ S) (hn : E n o) {d : M}
    (hd : ∀ b, E b d ↔ Cofinal E o t b ∧ E n b) : nodeRule E S n d θ A h := by
  intro f _ g b
  obtain ⟨x,p,_⟩ := pairExists E H n f
  have hx := (T.nodes x).mpr ⟨n,f,d,hn,p,hd,g,fun i y => b i (all i) y (all y)⟩
  obtain ⟨a,v⟩ := (r.1.1.1.1 x).mp hx
  exact ⟨x,all x,p,hx,a,all a,v,(r.1.2 x hx a v).1⟩

private theorem edgeRuleV (H : modelsZF E) (T : Test E o t θ A R) (r : RankGraph E A R h)
    {S : Set M} (all : ∀ x, x ∈ S) (p : Ancestor E o t m n) (ne : m ≠ n) {d : M}
    (hd : ∀ b, E b d ↔ Cofinal E o t b ∧ E n b) : edgeRule E S n m d A R h := by
  intro f _ g _ x _ y _ a _ c _ u v hx hy va vc branch
  have l : Below E o t x y := by
    refine ⟨n,f,m,g,u,v,p,ne,?_⟩
    intro b hb nb
    obtain ⟨w,_,z,_,h1,h2,e⟩ := branch b (all b) ((hd b).mpr ⟨hb,nb⟩)
    exact ⟨w,z,h1,h2,e⟩
  obtain ⟨q,hq,_⟩ := pairExists E H x y
  have e : graphValue E R x y := ⟨q,(T.edges q).mpr ⟨x,y,hx,hy,l,hq⟩,hq⟩
  exact ⟨e,(r.1.2 y hy c vc).2 x hx e a va⟩

variable {P Q B D₀ F d a c g : M}

omit [Nonempty M] in
private theorem through (tb : Tables E o t P Q B D₀ θ F) (v : graphValue E D₀ n d) (b) :
    E b d ↔ Cofinal E o t b ∧ E n b :=
  (tb.through n d v b).trans (and_congr (tb.branches b) Iff.rfl)

omit [Nonempty M] in
private theorem rootAnc (tb : Tables E o t P Q B D₀ θ F) (hz : voidSet E z)
    (hn : E n o) : Ancestor E o t z n := by
  obtain ⟨_,p,_⟩ := tb.moved z n hz hn
  exact p.1

private theorem composeMap (st : MapSystem E o t)
    (p : Map E o t i j x y) (q : Map E o t j n y a) : Map E o t i n x a :=
  by
    have r := transAnc st.theory st.clock p.1 q.1
    obtain ⟨b,hb,_⟩ := image st r (ends p).1
    obtain ⟨c,u,v⟩ := factorMap st.theory st.clock p.1 q.1 hb
    cases (image st p.1 (ends p).1).unique p u
    cases (image st q.1 (ends q).1).unique q v
    exact hb

private theorem uniqueMap (st : MapSystem E o t)
    (p : Map E o t i j x y) (q : Map E o t i j x a) : y = a :=
  (image st p.1 (ends p).1).unique p q

private theorem fixBetween (H : modelsZF E) (ho : leastInductive E o)
    (st : MapSystem E o t) (tb : Tables E o t P Q B D₀ θ F)
    (p : Ancestor E o t m n) (hi : E i o) : Map E o t m n i i := by
  obtain ⟨z,_,hz⟩ := ho.1.1
  have a := fixedNat H ho st (rootAnc tb hz p.1.1) hz i hi
  have b := fixedNat H ho st (rootAnc tb hz p.2.1.1) hz i hi
  obtain ⟨y,q,_⟩ := image st p (ends a).2
  cases uniqueMap st b (composeMap st a q)
  exact q

private def Evaluation (E : M → M → Prop) (o t z h F n a : M) :=
  ∃ f G x, graphValue E F n f ∧ Map E o t z n h G ∧ kuratowski E n f x ∧ graphValue E G x a

private theorem evaluationD (E : M → M → Prop) (o t z h F : M) :
    Reflection.D E (fun s : Bool → M => Evaluation E o t z h F (s true) (s false)) := by
  unfold Evaluation
  formula
  exact (mapD E o t (0 : Fin 4) 1 2 3).sub
    ![.inr z,.inl (some (some (some true))),.inr h,.inl (some none)]

private def Point (E : M → M → Prop) (o t z A R h n f a : M) :=
  Domain E o t n f ∧ Domain E o t n a ∧ isOrdSet E a ∧
    ∃ U S G x, Map E o t z n A U ∧ Map E o t z n R S ∧ Map E o t z n h G ∧
      graphOn E G U ∧ Domain E o t n x ∧ kuratowski E n f x ∧ E x U ∧ graphValue E G x a

private theorem pointExists (H : modelsZF E) (ho : leastInductive E o)
    (st : MapSystem E o t) (tb : Tables E o t P Q B D₀ θ F)
    (T : Test E o t θ A R) (r : RankGraph E A R h)
    (hz : voidSet E z) (v : graphValue E F n f) :
    ∃ a, Point E o t z A R h n f a := by
  have hn := (tb.family.1.1 n).mpr ⟨f,v⟩
  have p := rootAnc tb hz hn
  obtain ⟨d,b⟩ := (tb.domains.1.1 n).mp hn
  obtain ⟨g,hf,_⟩ := tb.rows n d f b v
  obtain ⟨l,q,le⟩ := tb.moved z n hz hn
  obtain ⟨X,u,_⟩ := image st p (st.root z hz A)
  obtain ⟨Y,w,_⟩ := image st p (st.root z hz R)
  obtain ⟨G,e,_⟩ := image st p (st.root z hz h)
  have fixed := fixedNat H ho st p hz n hn
  have fd := (tb.fixDomain n d b).2 z n p
  have rule : nodeRule E (Domain E o t n) n d l X G :=
    move st p (nodeRuleU H) ![n,d,θ,A,h] ![n,d,l,X,G] (by
      intro i; fin_cases i <;> first | exact fixed | exact fd | exact q | exact u | exact e)
      (nodeRuleV H T r (st.root z hz) hn (through tb b))
  have onG := move st p (U.graph E (0 : Fin 2) 1) ![h,A] ![G,X]
    (by intro i; fin_cases i <;> first | exact e | exact u) r.1.1
  have ol : isOrdSet E l := move st p (U.ord H (0 : Fin 1)) ![θ] ![l]
    (by intro i; fin_cases i; exact q) tb.bound
  obtain ⟨x,hx,k,ex,a,ha,y,oa⟩ := rule f hf g.1 (by
    intro i _ c _ val
    rcases le with lt | eq
    · exact ol.1 θ lt c (g.2 i c val)
    · exact eq ▸ g.2 i c val)
  exact ⟨a,hf,ha,oa,X,Y,G,x,u,w,e,onG,hx,k,ex,y⟩

private theorem evaluationGraph (H : modelsZF E) (ho : leastInductive E o)
    (st : MapSystem E o t) (tb : Tables E o t P Q B D₀ θ F)
    (T : Test E o t θ A R) (r : RankGraph E A R h) (hz : voidSet E z) :
    ∃ L, graphOn E L o ∧ ∀ n f a, graphValue E F n f → graphValue E L n a →
      Point E o t z A R h n f a := by
  obtain ⟨_,p,v,b⟩ := Reflection.D.binary (R := Evaluation E o t z h F) (evaluationD E o t z h F)
  have uniq (n f a) (w : graphValue E F n f) (pt : Point E o t z A R h n f a)
      (c) (e : instanceRel E p v n c) : c = a := by
    obtain ⟨_,_,_,X,_,G,x,_,_,q,g,_,k,hx,y⟩ := pt
    obtain ⟨f',G',x',w',q',k',y'⟩ := (b n c).mp e
    cases (tb.family.1.2 n ((tb.family.1.1 n).mpr ⟨f,w⟩)).unique w w'
    cases uniqueMap st q q'
    cases (pairExists E H n f).unique k k'
    exact (g.1.2 x hx).unique y' y
  obtain ⟨L,⟨gl,el⟩,_⟩ := exactGraph E H p v o (by
    intro n hn
    obtain ⟨f,w⟩ := (tb.family.1.1 n).mp hn
    obtain ⟨a,pt⟩ := pointExists H ho st tb T r hz w
    refine ⟨a,(b n a).mpr ?_,uniq n f a w pt⟩
    obtain ⟨_,_,_,_,_,G,x,_,_,q,_,_,k,_,y⟩ := pt
    exact ⟨f,G,x,w,q,k,y⟩)
  refine ⟨L,gl,?_⟩
  intro n f a w u
  obtain ⟨c,pt⟩ := pointExists H ho st tb T r hz w
  rw [uniq n f c w pt a ((el n a).mp u).2]
  exact pt

private theorem moveValue (st : MapSystem E o t)
    {f' x' y' : M} (w : Map E o t i j f f') (u : Map E o t i j x x')
    (v : Map E o t i j y y') (e : graphValue E f x y) : graphValue E f' x' y' :=
  move st w.1 (U.value E (0 : Fin 3) 1 2) ![f,x,y] ![f',x',y']
    (by intro l; fin_cases l <;> first | exact w | exact u | exact v) e

private theorem moveAlong (st : MapSystem E o t)
    (p : Ancestor E o t m n) (u : Map E o t z m x a) (v : Map E o t z n x c) :
    Map E o t m n a c := by
  obtain ⟨y,q,_⟩ := image st p (ends u).2
  cases uniqueMap st v (composeMap st u q)
  exact q

private theorem pointCompare (H : modelsZF E) (ho : leastInductive E o)
    (st : MapSystem E o t) (tb : Tables E o t P Q B D₀ θ F)
    (T : Test E o t θ A R) (r : RankGraph E A R h) (hz : voidSet E z)
    (p : Ancestor E o t m n) (ne : m ≠ n)
    (v : graphValue E F n f) (w : graphValue E F m g)
    (earlier : Point E o t z A R h m g c)
    {X Y G : M} (u : Map E o t z n A X) (s : Map E o t z n R Y)
    (e : Map E o t z n h G) (hf : Domain E o t n f) (ha : Domain E o t n a)
    (hx : Domain E o t n x) (q : kuratowski E n f x) (ex : E x X) (val : graphValue E G x a) :
    (∃ k y, Map E o t m n g k ∧ kuratowski E m k y ∧ E y X ∧ graphValue E Y x y) ∧
    ∃ b, Map E o t m n c b ∧ E a b := by
  obtain ⟨hg,hc,_,X₀,_,G₀,y₀,u₀,_,e₀,_,hy₀,q₀,ey₀,val₀⟩ := earlier
  obtain ⟨k,mk,_⟩ := image st p hg
  obtain ⟨y,my,_⟩ := image st p hy₀
  obtain ⟨b,mb,_⟩ := image st p hc
  have mm := fixBetween H ho st tb p p.1.1
  have ky : kuratowski E m k y := move st p (U.pair E (0 : Fin 3) 1 2)
    ![m,g,y₀] ![m,k,y] (by intro l; fin_cases l <;> first | exact mm | exact mk | exact my) q₀
  have mx := moveAlong st p u₀ u
  have ey : E y X := move st p (U.mem E (0 : Fin 2) 1) ![y₀,X₀] ![y,X]
    (by intro l; fin_cases l <;> first | exact my | exact mx) ey₀
  have vb := moveValue st (moveAlong st p e₀ e) my mb val₀
  obtain ⟨d,vd⟩ := (tb.domains.1.1 n).mp p.2.1.1
  obtain ⟨l,vl⟩ := (tb.domains.1.1 m).mp p.1.1
  have fn := fixedNat H ho st u.1 hz n p.2.1.1
  have fm := fixedNat H ho st u.1 hz m p.1.1
  have fd := (tb.fixDomain n d vd).2 z n u.1
  have rule : edgeRule E (Domain E o t n) n m d X Y G :=
    move st u.1 (edgeRuleU E) ![n,m,d,A,R,h] ![n,m,d,X,Y,G] (by
      intro i
      fin_cases i <;> first | exact fn | exact fm | exact fd | exact u | exact s | exact e)
      (edgeRuleV H T r (st.root z hz) p ne (through tb vd))
  have both := rule f hf k (ends mk).2 x hx y (ends my).2 a ha b (ends mb).2 q ky ex ey val vb (by
    intro β _ hd
    obtain ⟨hB,hn⟩ := (tb.through n d vd β).mp hd
    have hm := ((tb.branches β).mp hB).2.2.2.2 m n hn p
    obtain ⟨i,vi⟩ := ((tb.rows n d f vd v).1.1.1.1 β).mp hd
    obtain ⟨j,vj⟩ := ((tb.rows m l g vl w).1.1.1.1 β).mp ((tb.through m l vl β).mpr ⟨hB,hm⟩)
    obtain ⟨j',mj,lt⟩ := tb.decrease m n g f β j i p ne w v hB hn vj vi
    have hj := (ends mj).2
    have hi := (st.down n) i j' lt hj
    exact ⟨i,hi,j',hj,vi,moveValue st mk ((tb.fixReal β hB).2 m n p) mj vj,lt⟩)
  exact ⟨⟨k,y,mk,ky,ey,both.1⟩,b,mb,both.2⟩

theorem transportOfMaps (H : modelsZF E) (ho : leastInductive E o)
    (st : MapSystem E o t) (tb : Tables E o t P Q B D₀ θ F)
    (T : Test E o t θ A R) (r : RankGraph E A R h) :
    ∃ L, Transport E o t A R h F L ∧ Descent E o t := by
  obtain ⟨z,_,hz⟩ := ho.1.1
  obtain ⟨L,onL,pt⟩ := evaluationGraph H ho st tb T r hz
  have dec : InternalBranchCodes.Decreases E o t L := by
    refine ⟨onL,?_,?_⟩
    · intro i a v
      obtain ⟨f,w⟩ := (tb.family.1.1 i).mp ((onL.1.1 i).mpr ⟨a,v⟩)
      have p := pt i f a w v
      exact ⟨p.2.1,p.2.2.1⟩
    intro m n c a p ne vc va
    obtain ⟨f,v⟩ := (tb.family.1.1 n).mp p.2.1.1
    obtain ⟨g,w⟩ := (tb.family.1.1 m).mp p.1.1
    obtain ⟨hf,ha,_,_,_,_,_,u,s,e,_,hx,q,ex,val⟩ := pt n f a v va
    exact (pointCompare H ho st tb T r hz p ne v w (pt m g c w vc) u s e hf ha hx q ex val).2
  refine ⟨L,⟨dec,?_⟩,L,dec⟩
  intro z' n f a hz' v va
  have eq : z' = z := extSet H fun k => iff_of_false (hz' k) (hz k)
  subst z'
  obtain ⟨hf,ha,_,X,Y,G,x,u,s,e,_,hx,q,ex,val⟩ := pt n f a v va
  refine ⟨X,Y,G,x,u,s,e,q,ex,val,?_⟩
  intro m g p ne w
  obtain ⟨c,vc⟩ := (onL.1.1 m).mp p.1.1
  exact (pointCompare H ho st tb T r hz p ne v w (pt m g c w vc) u s e hf ha hx q ex val).1

theorem rankAtTree (tables : InternalBranchTables.Expected.tables.{u})
    (Z : SetTheory.models E Core.ZFC) (ho : leastInductive E o) (ht : OmegaTree E o t)
    (active : ∀ P Q B D θ F, Tables E o t P Q B D θ F →
      ∀ k l b c r g, E k o → Next E k l → Ancestor E o t b l →
        Active E t k b c r g → InternalStages.Elementary E o t b l) :
    (∀ θ, isOrdSet E θ → ∃ A R h, Test E o t θ A R ∧ minimalProperty E A R ∧
      RankGraph E A R h ∧ ∀ P Q B D F, Tables E o t P Q B D θ F →
        ∃ L, Transport E o t A R h F L ∧ Descent E o t) ∧
    ((∀ b, Cofinal E o t b → Bad E o t b) → Descent E o t) := by
  have H : modelsZF E := fun σ h => Z σ (Set.mem_insert_of_mem _ h)
  have st {P Q B D θ F} (tb : Tables E o t P Q B D θ F) : MapSystem E o t :=
    ⟨H,ho,fun _ _ => elementaryOfActive H ht
      (fun i hi => ⟨B,tb.fixBranches.1 i hi⟩) (active P Q B D θ F tb)⟩
  constructor
  · intro θ _
    obtain ⟨A,R,h,T,wf,g⟩ := rankedTest Z ht θ
    exact ⟨A,R,h,T,wf,g,fun _ _ _ _ _ tb => transportOfMaps H ho (st tb) tb T g⟩
  intro bad
  obtain ⟨_,_,_,_,θ,_,tb⟩ := tables E Z o ho t ht bad
  obtain ⟨_,_,_,T,_,g⟩ := rankedTest Z ht θ
  obtain ⟨_,_,d⟩ := transportOfMaps H ho (st tb) tb T g
  exact d

/-- Assembly once both upstream results are available. -/
theorem rankOfStages (stages : InternalStages.Expected.stages.{u})
    (tables : InternalBranchTables.Expected.tables.{u}) : Expected.rank.{u} := by
  intro V _ r Z o ho t ht
  apply rankAtTree tables Z ho ht
  intro _ _ _ _ _ _ _ k l b c d g hk s _ act
  obtain ⟨_,q,w,A,_,_,_,_,_,_,_,maps,elem⟩ :=
    ((stages r Z o ho t o (.inr rfl) ht).active k l b c d g hk s act).presentation
  exact ⟨q,w,A.map,maps,elem⟩

theorem rank : Expected.rank.{u} :=
  rankOfStages InternalStages.stages InternalBranchTables.tables

end PC2D1.FND06.InternalBranchRank
