import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LatticePoints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (Form L exactGraph exactSubset graphFormulas pairEquality pairExists existsProduct existsRange powerSetSemantics memZF unionSemantics existClause univClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology.Syntax
open private memReal eqReal extSet two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private characteristic makeFilter filterLaws Laws Laws.mk closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime
namespace JointFoundations.FND07.Points
abbrev orderedDef := @ordered
abbrev cuDef := @cu
abbrev separatesDef := @separates
abbrev priestleyDef := @priestley
abbrev closedOrderDef := @closedOrder
abbrev pointSetDef := @pointSet
abbrev hatDef := @hat
abbrev cylindersDef := @cylinders
abbrev leastTopologyDef := @leastTopology
abbrev spectrumDef := @spectrum
abbrev cupDef := @cup
abbrev upsetLatticeDef := @upsetLattice

theorem separation : Specs.JointFoundations.FND07.Points.separation_type.{w} := by
  intro M _ E X T R t r sep
  have side (x y : M) (hx : E x X) (hy : E y X) (h : ¬ graphValue E R x y) :
      ∃ U, E U T ∧ E x U ∧ ∃ V, E V T ∧ E y V ∧ ∀ z, E z U → ¬ E z V := by
    obtain ⟨U,⟨⟨o,_,V,v,c⟩,_⟩,i,j⟩ := sep x hx y hy h
    exact ⟨U,o,i,V,v,(c y).mpr ⟨hy,j⟩,fun z a b => ((c z).mp b).2 a⟩
  refine ⟨⟨t,?_⟩,?_⟩
  · intro x hx y hy ne
    by_cases h : graphValue E R x y
    · obtain ⟨U,o,i,V,v,j,d⟩ := side y x hy hx (fun q => ne (r.2.2.1 x y hx hy h q))
      exact ⟨V,v,j,U,o,i,fun z a b => d z b a⟩
    · exact side x y hx hy h
  · intro x hx y hy h
    obtain ⟨U,⟨⟨o,_,V,v,c⟩,up⟩,i,j⟩ := sep x hx y hy h
    exact ⟨U,o,i,V,v,(c y).mpr ⟨hy,j⟩,fun u a w b e =>
      ((c w).mp b).2 (up u a w ((c w).mp b).1 e)⟩

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {X T R A B U V W : M}

private theorem power (H : modelsZF E) (X : M) : ∃ P, ∀ U, E U P ↔ incl E U X :=
  (powerSetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inr (.inr (.inr (.inl rfl))))))) X

private theorem unionSet (H : modelsZF E) (A : M) : ∃ B, ∀ x, E x B ↔ ∃ U, E U A ∧ E x U :=
  (unionSemantics E).mp (H _ ((memZF _).mpr (.inr (.inr (.inr (.inl rfl)))))) A

private theorem cut (H : modelsZF E) (A : M) (P : M → Prop) {n : ℕ}
    (p : Form (Option (Fin n))) (v : Fin n → M)
    (h : ∀ x, satisfies E p (fun i => i.elim x v) ↔ P x) :
    ∃ B, ∀ x, E x B ↔ E x A ∧ P x := by
  obtain ⟨B,b,_⟩ := exactSubset E H p v A
  exact ⟨B,fun x => (b x).trans (and_congr_right fun _ => h x)⟩

private theorem build (H : modelsZF E) (A : M) (P : M → M → Prop) {n : ℕ}
    (p : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (h : ∀ x y, instanceRel E p v x y ↔ P x y)
    (u : ∀ x, E x A → ∃! y, P x y) :
    ∃ g, graphOn E g A ∧ ∀ x y, graphValue E g x y ↔ E x A ∧ P x y := by
  obtain ⟨g,⟨a,b⟩,_⟩ := exactGraph E H p v A (by simpa only [h] using u)
  exact ⟨g,a,fun x y => (b x y).trans (and_congr_right fun _ => h x y)⟩

private theorem pairSem (E : M → M → Prop) {α : Type} (s : α → M) (a b c : α) :
    @Formula.Realize L M (interpret E) α (pair a b c) s ↔ kuratowski E (s a) (s b) (s c) :=
  (graphFormulas E s a b c).1

private theorem valSem (E : M → M → Prop) {α : Type} (s : α → M) (a b c : α) :
    @Formula.Realize L M (interpret E) α (eval a b c) s ↔ graphValue E (s a) (s b) (s c) :=
  (graphFormulas E s a b c).2.1

private theorem graphSem (E : M → M → Prop) {α : Type} (s : α → M) (a b : α) :
    @Formula.Realize L M (interpret E) α (functionGraph a b) s ↔ graphOn E (s a) (s b) :=
  (graphFormulas E s a b b).2.2.1

private def binF {α : Type} (f x y z : α) : Form α :=
  exist (pair (some x) (some y) none ⊓ eval (some f) none (some z))

private theorem binSem (E : M → M → Prop) {α : Type} (s : α → M) (f x y z : α) :
    @Formula.Realize L M (interpret E) α (binF f x y z) s ↔ boolBinaryValue E (s f) (s x) (s y) (s z) := by
  let _ := interpret E
  simp only [binF, boolBinaryValue, existClause, Formula.realize_inf, pairSem, valSem, Option.elim]

private theorem interExists (H : modelsZF E) (U V : M) : ∃ W, Topology.intersection E U V W := by
  apply cut H U (fun x => E x V) (mem none (some 0)) (fun _ : Fin 1 => V)
  intro x
  rfl

private theorem cupExists (H : modelsZF E) (U V : M) :
    ∃ D W, twoSet E U V D ∧ (∀ x, E x W ↔ ∃ Y, E Y D ∧ E x Y) ∧ cup E U V W := by
  obtain ⟨D,d⟩ := two H U V
  obtain ⟨W,w⟩ := unionSet H D
  refine ⟨D,W,d,w,fun x => (w x).trans ?_⟩
  unfold twoSet at d
  simp only [d, or_and_right, exists_or, exists_eq_left]

private theorem unionOpen (H : modelsZF E) (t : Topology.isTopology E X T)
    (a : E U T) (b : E V T) (c : cup E U V W) : E W T := by
  obtain ⟨D,d⟩ := two H U V
  obtain ⟨Y,y,k⟩ := t.2.2.2.1 D (by
    intro Z hz
    rcases (d Z).mp hz with rfl|rfl <;> assumption)
  have e : W = Y := by
    apply extSet H
    intro x
    rw [c,k]
    unfold twoSet at d
    simp only [d, or_and_right, exists_or, exists_eq_left]
  exact e.symm ▸ y

private theorem interOpen (H : modelsZF E) (t : Topology.isTopology E X T)
    (a : E U T) (b : E V T) (c : Topology.intersection E U V W) : E W T := by
  obtain ⟨Y,y,k⟩ := t.2.2.2.2 U a V b
  have e : W = Y := extSet H fun x => (c x).trans (k x).symm
  exact e.symm ▸ y

private theorem cuInter (H : modelsZF E) (t : Topology.isTopology E X T)
    (a : cu E X T R U) (b : cu E X T R V) (c : Topology.intersection E U V W) :
    cu E X T R W := by
  obtain ⟨⟨o,s,D,d,k⟩,p⟩ := a
  obtain ⟨⟨l,_,J,j,q⟩,r⟩ := b
  obtain ⟨_,Y,_,_,y⟩ := cupExists H D J
  refine ⟨⟨interOpen H t o l c,fun x h => s x ((c x).mp h).1,Y,unionOpen H t d j y,?_⟩,?_⟩
  · intro x
    rw [y,k,q,c]
    tauto
  · intro x h z hz e
    exact (c z).mpr ⟨p x ((c x).mp h).1 z hz e,r x ((c x).mp h).2 z hz e⟩

private theorem cuCup (H : modelsZF E) (t : Topology.isTopology E X T)
    (a : cu E X T R U) (b : cu E X T R V) (c : cup E U V W) :
    cu E X T R W := by
  obtain ⟨⟨o,s,D,d,k⟩,p⟩ := a
  obtain ⟨⟨l,g,J,j,q⟩,r⟩ := b
  obtain ⟨Y,y⟩ := interExists H D J
  refine ⟨⟨unionOpen H t o l c,fun x h => ((c x).mp h).elim (s x) (g x),Y,interOpen H t d j y,?_⟩,?_⟩
  · intro x
    rw [y,k,q,c]
    tauto
  · intro x h z hz e
    exact (c z).mpr (((c x).mp h).imp (fun v => p x v z hz e) (fun v => r x v z hz e))

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))

private theorem operation (H : modelsZF E) (A : M) (P : M → M → M → Prop)
    (p : Form (Option (Option (Fin 0))))
    (sem : ∀ x y, instanceRel E p Fin.elim0 x y ↔ ∃ a b, kuratowski E a b x ∧ P a b y)
    (uniq : ∀ a b, ∃! y, P a b y)
    (cl : ∀ a b y, E a A → E b A → P a b y → E y A) :
    ∃ f, boolBinaryOp E A f ∧ ∀ a b, E a A → E b A → ∀ y, boolBinaryValue E f a b y ↔ P a b y := by
  obtain ⟨D,d,_⟩ := existsProduct E H A A
  have red (a b x y) (k : kuratowski E a b x) :
      (∃ u v, kuratowski E u v x ∧ P u v y) ↔ P a b y := by
    refine ⟨?_,fun e => ⟨a,b,k,e⟩⟩
    rintro ⟨u,v,l,h⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E H a b u v x x k l).mp rfl
    exact h
  obtain ⟨f,g,v⟩ := build H D _ p Fin.elim0 sem (by
    intro x hx
    obtain ⟨a,_,b,_,k⟩ := (d x).mp hx
    simpa only [red a b x _ k] using uniq a b)
  refine ⟨f,⟨D,d,g,?_⟩,?_⟩
  · intro x y hx e
    obtain ⟨a,ha,b,hb,k⟩ := (d x).mp hx
    exact cl a b y ha hb ((red a b x y k).mp ((v x y).mp e).2)
  · intro a b ha hb y
    constructor
    · rintro ⟨x,k,e⟩
      exact (red a b x y k).mp ((v x y).mp e).2
    · intro e
      obtain ⟨x,k,_⟩ := pairExists E H a b
      exact ⟨x,k,(v x y).mpr ⟨(d x).mpr ⟨a,ha,b,hb,k⟩,a,b,k,e⟩⟩

private theorem lattice (H : modelsZF E) {z i u : M} (bot : voidSet E z)
    (hz : E z A) (hx : E X A) (sub : Topology.familyOn E X A)
    (mi : boolBinaryOp E A i) (ju : boolBinaryOp E A u)
    (inf : ∀ a b, E a A → E b A → ∀ y, boolBinaryValue E i a b y ↔ Topology.intersection E a b y)
    (sup : ∀ a b, E a A → E b A → ∀ y, boolBinaryValue E u a b y ↔ cup E a b y) :
    boolDistribLattice E A z X i u ∧ ∀ a b, E a A → E b A → (boolLE E i a b ↔ incl E a b) := by
  have le (a b) (ha : E a A) (hb : E b A) : boolLE E i a b ↔ incl E a b := by
    rw [boolLE,inf a b ha hb]
    exact ⟨fun c x h => ((c x).mp h).2,fun s x => ⟨fun h => ⟨h,s x h⟩,And.left⟩⟩
  refine ⟨⟨⟨hz,hx,mi,ju,?_,?_,?_,?_,?_⟩,?_,?_⟩,le⟩
  · intro a ha
    exact ⟨(le a a ha ha).mpr (fun _ h => h),(le z a hz ha).mpr (fun x h => (bot x h).elim),
      (le a X ha hx).mpr (sub a ha)⟩
  · intro a b ha hb e f
    exact extSet H fun x => ⟨(le a b ha hb).mp e x,(le b a hb ha).mp f x⟩
  · intro a b c ha hb hc e f
    exact (le a c ha hc).mpr fun x h => (le b c hb hc).mp f x ((le a b ha hb).mp e x h)
  · intro a b c ha hb e t ht
    rw [le t c ht (closed mi ha hb e),le t a ht ha,le t b ht hb]
    have k := (inf a b ha hb c).mp e
    exact ⟨fun s => ⟨fun x h => ((k x).mp (s x h)).1,fun x h => ((k x).mp (s x h)).2⟩,
      fun s x h => (k x).mpr ⟨s.1 x h,s.2 x h⟩⟩
  · intro a b c ha hb e t ht
    rw [le c t (closed ju ha hb e) ht,le a t ha ht,le b t hb ht]
    have k := (sup a b ha hb c).mp e
    exact ⟨fun s => ⟨fun x h => s x ((k x).mpr (.inl h)),fun x h => s x ((k x).mpr (.inr h))⟩,
      fun s x h => ((k x).mp h).elim (s.1 x) (s.2 x)⟩
  · intro a b c ha hb hc d e f g hd he hf hg
    apply (sup e f (closed mi ha hb he) (closed mi ha hc hf) g).mpr
    intro x
    rw [(inf a d ha (closed ju hb hc hd) g).mp hg x,(sup b c hb hc d).mp hd x,
      (inf a b ha hb e).mp he x,(inf a c ha hc f).mp hf x,and_or_left]
  · intro a b c ha hb hc d e f g hd he hf hg
    apply (inf e f (closed ju ha hb he) (closed ju ha hc hf) g).mpr
    intro x
    rw [(sup a d ha (closed mi hb hc hd) g).mp hg x,(inf b c hb hc d).mp hd x,
      (sup a b ha hb e).mp he x,(sup a c ha hc f).mp hf x,or_and_left]

theorem formUpsets : Specs.JointFoundations.FND07.Points.formUpsets_type.{w} := by
  intro M _ E H X T R t
  let _ := interpret E
  obtain ⟨A,k⟩ := cut H T (cu E X T R)
    (isClopenF (↑₁ 0) (↑₁ 1) v0 ⊓ ball v0 (ball (↑₂ 0) ((eval (↑₃ 2) v1 v0).imp (mem v0 v2))))
    (fun i : Fin 3 => if i = 0 then X else if i = 1 then T else R) (by
      intro x
      simp only [satisfies,cu,ball,univClause,Formula.realize_inf,Formula.realize_imp,
        isClopenSemantics,valSem,memReal,Option.elim]
      rfl)
  have a (U) : E U A ↔ cu E X T R U := (k U).trans ⟨And.right,fun h => ⟨h.1.1,h⟩⟩
  obtain ⟨z,hz,bot⟩ := t.2.1
  have az := (a z).mpr ⟨⟨hz,t.1 z hz,X,t.2.2.1,fun x => ⟨fun h => ⟨h,bot x⟩,And.left⟩⟩,
    fun x h => (bot x h).elim⟩
  have ax := (a X).mpr ⟨⟨t.2.2.1,fun _ h => h,z,hz,
    fun x => ⟨fun h => (bot x h).elim,fun h => (h.2 h.1).elim⟩⟩,fun _ _ _ h _ => h⟩
  obtain ⟨i,mi,inf⟩ := operation H A (Topology.intersection E)
    (exist (exist (pair v1 v0 v3 ⊓ intersectionF v1 v0 v2))) (by
      intro x y
      simp only [instanceRel,satisfies,existClause,Formula.realize_inf,pairSem,intersectionSemantics,Option.elim])
    (by
      intro U V
      obtain ⟨W,w⟩ := interExists H U V
      exact ⟨W,w,fun Y y => extSet H fun x => (y x).trans (w x).symm⟩)
    (fun U V _ h l e => (a _).mpr (cuInter H t ((a U).mp h) ((a V).mp l) e))
  obtain ⟨u,ju,sup⟩ := operation H A (cup E)
    (exist (exist (pair v1 v0 v3 ⊓ exactSet (mem v0 v2 ⊔ mem v0 v1) v2))) (by
      intro x y
      simp only [instanceRel,satisfies,existClause,Formula.realize_inf,pairSem,exactSet,
        univClause,Formula.realize_iff,Formula.realize_sup,memReal,Option.elim,cup])
    (by
      intro U V
      obtain ⟨_,W,_,_,w⟩ := cupExists H U V
      exact ⟨W,w,fun Y y => extSet H fun x => (y x).trans (w x).symm⟩)
    (fun U V _ h l e => (a _).mpr (cuCup H t ((a U).mp h) ((a V).mp l) e))
  obtain ⟨L,le⟩ := lattice H bot az ax (fun U h => ((a U).mp h).1.2.1) mi ju inf sup
  exact ⟨A,z,i,u,a,bot,L,fun U V h l => ⟨le U V h l,inf U V h l,sup U V h l⟩⟩

private theorem topologyExists (H : modelsZF E) {S : M} (s : Topology.familyOn E X S) :
    ∃ T, leastTopology E X S T := by
  obtain ⟨P,p⟩ := power H X
  obtain ⟨T,t⟩ := cut H P (fun U => ∀ W, Topology.isTopology E X W → incl E S W → E U W)
    (univ ((isTopologyF (↑₂ 0) v0).imp ((subset (↑₂ 1) v0).imp (mem v1 v0))))
    (fun i : Fin 2 => if i = 0 then X else S) (by
      intro U
      let _ := interpret E
      simp only [satisfies,univClause,Formula.realize_imp,isTopologySemantics,subset,ball,memReal,Option.elim,incl]
      rfl)
  have sub (U) (h : E U T) := (p U).mp ((t U).mp h).1
  have least (W) (w : Topology.isTopology E X W) (i : incl E S W) : incl E T W :=
    fun U h => ((t U).mp h).2 W w i
  refine ⟨T,⟨sub,?_,?_,?_,?_⟩,fun U h => (t U).mpr ⟨(p U).mpr (s U h),fun _ _ i => i U h⟩,least⟩
  · obtain ⟨z,b⟩ := (FND02.emptySetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inl rfl))))
    refine ⟨z,(t z).mpr ⟨(p z).mpr (fun x h => (b x h).elim),?_⟩,b⟩
    intro W w _
    obtain ⟨y,o,d⟩ := w.2.1
    have e : y = z := extSet H fun x => iff_of_false (d x) (b x)
    exact e ▸ o
  · exact (t X).mpr ⟨(p X).mpr fun _ h => h,fun _ w _ => w.2.2.1⟩
  · intro C c
    obtain ⟨U,u⟩ := unionSet H C
    refine ⟨U,(t U).mpr ⟨(p U).mpr ?_,?_⟩,u⟩
    · intro x h
      obtain ⟨V,v,i⟩ := (u x).mp h
      exact sub V (c V v) x i
    · intro W w i
      obtain ⟨Y,y,k⟩ := w.2.2.2.1 C (fun Z h => least W w i Z (c Z h))
      have e : Y = U := extSet H fun x => (k x).trans (u x).symm
      exact e ▸ y
  · intro U a V b
    obtain ⟨Y,y⟩ := interExists H U V
    exact ⟨Y,(t Y).mpr ⟨(p Y).mpr (fun x h => sub U a x ((y x).mp h).1),
      fun W w i => interOpen H w (least W w i U a) (least W w i V b) y⟩,y⟩

private theorem inclusionExists (H : modelsZF E) (X : M) :
    ∃ R, ordered E X R ∧ ∀ F G, E F X → E G X → (graphValue E R F G ↔ incl E F G) := by
  obtain ⟨D,d,_⟩ := existsProduct E H X X
  obtain ⟨R,r⟩ := cut H D (fun p => ∃ x y, kuratowski E x y p ∧ incl E x y)
    (exist (exist (pair v1 v0 v2 ⊓ subset v1 v0))) (Fin.elim0 : Fin 0 → M) (by
      intro x
      let _ := interpret E
      simp only [satisfies,existClause,Formula.realize_inf,pairSem,subset,ball,univClause,
        Formula.realize_imp,memReal,Option.elim,incl])
  have val (x y) (a : E x X) (b : E y X) : graphValue E R x y ↔ incl E x y := by
    constructor
    · rintro ⟨p,h,k⟩
      obtain ⟨_,u,v,l,i⟩ := (r p).mp h
      obtain ⟨rfl,rfl⟩ := (pairEquality E H x y u v p p k l).mp rfl
      exact i
    · intro i
      obtain ⟨p,k,_⟩ := pairExists E H x y
      exact ⟨p,(r p).mpr ⟨(d p).mpr ⟨x,a,y,b,k⟩,x,y,k,i⟩,k⟩
  exact ⟨R,⟨fun p h => (d p).mp ((r p).mp h).1,
    fun x a => (val x x a a).mpr fun _ h => h,
    fun x y a b i j => extSet H fun t => ⟨(val x y a b).mp i t,(val y x b a).mp j t⟩,
    fun x y z a b c i j => (val x z a c).mpr fun t h =>
      (val y z b c).mp j t ((val x y a b).mp i t h)⟩,val⟩

private theorem pointsExist (H : modelsZF E) {b a m j : M} (L : boolDistribLattice E B b a m j) :
    ∃ X, pointSet E B b a m j X := by
  obtain ⟨P,p⟩ := power H B
  obtain ⟨X,k⟩ := cut H P (fun F => ¬ E b F ∧ E a F ∧
    (∀ x y z, E x B → E y B → boolBinaryValue E m x y z → (E z F ↔ E x F ∧ E y F)) ∧
    (∀ x y z, E x B → E y B → boolBinaryValue E j x y z → (E z F ↔ E x F ∨ E y F)))
    ((mem (↑₁ 0) v0).not ⊓ (mem (↑₁ 1) v0 ⊓
      (univ (univ (univ ((mem v2 (↑₄ 2)).imp ((mem v1 (↑₄ 2)).imp
        ((binF (↑₄ 3) v2 v1 v0).imp ((mem v0 v3).iff (mem v2 v3 ⊓ mem v1 v3))))))) ⊓
       univ (univ (univ ((mem v2 (↑₄ 2)).imp ((mem v1 (↑₄ 2)).imp
        ((binF (↑₄ 4) v2 v1 v0).imp ((mem v0 v3).iff (mem v2 v3 ⊔ mem v1 v3))))))))))
    (fun i : Fin 5 => if i = 0 then b else if i = 1 then a else if i = 2 then B else if i = 3 then m else j)
    (by
      intro F
      let _ := interpret E
      simp only [satisfies,Formula.realize_not,Formula.realize_inf,Formula.realize_sup,univClause,
        Formula.realize_imp,Formula.realize_iff,memReal,binSem,Option.elim]
      rfl)
  refine ⟨X,fun F => (k F).trans ?_⟩
  constructor
  · rintro ⟨s,h,l,i,u⟩
    exact makeFilter ((p F).mp s) (Laws.mk h l i u)
  · intro f
    obtain ⟨h,l,i,u⟩ := filterLaws L.1 f
    exact ⟨(p F).mpr f.1.1.1,h,l,i,u⟩

theorem formSpectrum : Specs.JointFoundations.FND07.Points.formSpectrum_type.{w} := by
  intro M _ E H B b a m j L
  obtain ⟨X,f⟩ := pointsExist H L
  obtain ⟨R,r,e⟩ := inclusionExists H X
  obtain ⟨P,p⟩ := power H X
  obtain ⟨S,k⟩ := cut H P (fun U => ∃ x, E x B ∧ (hat E X x U ∨ ∀ F, E F U ↔ E F X ∧ ¬ E x F))
    (bex (↑₁ 0) (exactSet (mem v0 (↑₃ 1) ⊓ mem v1 v0) v1 ⊔
      exactSet (mem v0 (↑₃ 1) ⊓ (mem v1 v0).not) v1))
    (fun i : Fin 2 => if i = 0 then B else X) (by
      intro U
      let _ := interpret E
      simp only [satisfies,bex,exactSet,existClause,univClause,Formula.realize_iff,Formula.realize_sup,
        Formula.realize_inf,Formula.realize_not,memReal,Option.elim,hat]
      rfl)
  obtain ⟨T,t⟩ := topologyExists H (S := S) (X := X) (fun U h => (p U).mp ((k U).mp h).1)
  refine ⟨X,R,S,T,f,r,e,fun U => (k U).trans ⟨And.right,fun h => ⟨(p U).mpr ?_,h⟩⟩,t⟩
  intro F hF
  rcases h with ⟨x,_,q|q⟩ <;> exact ((q F).mp hF).1

theorem characters : Specs.JointFoundations.FND07.Points.characters_type.{w} := by
  intro M _ E H B b a m j L X p D l h r s K
  obtain ⟨forward,back⟩ := primeCharacters E H B b a m j L D l h r s K
  obtain ⟨g,onG,val⟩ := build H X (fun F f => membershipTruthMap E B F l h f)
    (subset v1 (↑₂ 0) ⊓ ((eq (↑₂ 1) (↑₂ 2)).not ⊓ (functionGraph v0 (↑₂ 0) ⊓
      ball (↑₂ 0) (((mem v0 v2).imp (eval v1 v0 (↑₃ 2))) ⊓
        ((mem v0 v2).not.imp (eval v1 v0 (↑₃ 1)))))))
    (fun i : Fin 3 => if i = 0 then B else if i = 1 then l else h) (by
      intro F f
      let _ := interpret E
      simp only [instanceRel,satisfies,membershipTruthMap,boolSubset,subset,ball,univClause,
        Formula.realize_imp,Formula.realize_inf,Formula.realize_not,memReal,eqReal,valSem,graphSem,Option.elim]
      rfl)
    (fun F e => characteristic H ((p F).mp e).1.1.1 K.1.1)
  obtain ⟨C,c,_⟩ := existsRange E H g
  have inj (F G f) (u : graphValue E g F f) (v : graphValue E g G f) : F = G := by
    have one (Y) (e : graphValue E g Y f) (x) : E x Y ↔ E x B ∧ graphValue E f x h := by
      obtain ⟨_,sub,ne,onF,t⟩ := (val Y f).mp e
      refine ⟨fun i => ⟨sub x i,(t x (sub x i)).1 i⟩,fun i => Classical.byContradiction fun n => ?_⟩
      exact ne ((onF.1.2 x i.1).unique ((t x i.1).2 n) i.2)
    exact extSet H fun x => (one F u x).trans (one G v x).symm
  refine ⟨C,g,fun f => (c f).trans ?_,onG,val,fun f => (c f).trans ?_⟩
  · constructor
    · rintro ⟨F,e⟩
      have i := ((val F f).mp e).1
      obtain ⟨k,⟨m',t⟩,_⟩ := forward F ((p F).mp i)
      have d := (onG.1.2 F i).unique ((val F k).mpr ⟨i,t⟩) e
      exact d ▸ m'
    · intro e
      obtain ⟨F,⟨q,t,_⟩,_⟩ := back f e
      exact ⟨F,(val F f).mpr ⟨(p F).mpr q,t⟩⟩
  · exact ⟨fun ⟨F,e⟩ => ⟨F,e,fun G d => inj G F f d e⟩,ExistsUnique.exists⟩

private theorem hatExists (H : modelsZF E) (X x : M) : ∃! U, hat E X x U := by
  obtain ⟨U,u⟩ := cut H X (fun F => E x F) (mem (some 0) none) (fun _ : Fin 1 => x) (fun _ => Iff.rfl)
  exact ⟨U,u,fun V v => extSet H fun F => (v F).trans (u F).symm⟩

private theorem positive (H : modelsZF E) {b a m j S x : M}
    (p : spectrum E B b a m j X R S T) (hx : E x B) (u : hat E X x U) :
    cu E X T R U := by
  obtain ⟨_,_,le,c,t⟩ := p
  obtain ⟨V,v⟩ := cut H X (fun F => ¬ E x F) (mem (some 0) none).not (fun _ : Fin 1 => x)
    (by
      intro F
      let _ := interpret E
      simp only [satisfies,Formula.realize_not,memReal,Option.elim])
  refine ⟨⟨t.2.1 U ((c U).mpr ⟨x,hx,.inl u⟩),fun F h => ((u F).mp h).1,
    V,t.2.1 V ((c V).mpr ⟨x,hx,.inr v⟩),?_⟩,?_⟩
  · intro F
    rw [v,u]
    tauto
  · intro F f G g e
    obtain ⟨i,d⟩ := (u F).mp f
    exact (u G).mpr ⟨g,(le F G i g).mp e x d⟩

theorem hatMap : Specs.JointFoundations.FND07.Points.hatMap_type.{w} := by
  intro M _ E H B b a m j L X R S T p
  have pts := p.1
  constructor
  · intro F f G g n
    have q : ¬ incl E F G := fun i => n ((p.2.2.1 F G f g).mpr i)
    unfold incl at q
    push Not at q
    obtain ⟨x,i,d⟩ := q
    obtain ⟨U,u,_⟩ := hatExists H X x
    exact ⟨U,positive H p (((pts F).mp f).1.1.1 x i) u,(u F).mpr ⟨f,i⟩,
      fun e => d ((u G).mp e).2⟩
  intro A z i u K
  obtain ⟨f,onF,v⟩ := build H B (hat E X) (exactSet (mem v0 (↑₃ 0) ⊓ mem v2 v0) v0)
    (fun _ : Fin 1 => X) (by
      intro x U
      let _ := interpret E
      simp only [instanceRel,satisfies,exactSet,hat,univClause,Formula.realize_iff,
        Formula.realize_inf,memReal,Option.elim]) (fun x _ => hatExists H X x)
  have ran (x U) (_ : E x B) (e : graphValue E f x U) : E U A :=
    (K.1 U).mpr (positive H p ((v x U).mp e).1 ((v x U).mp e).2)
  refine ⟨f,⟨onF,ran,(v b z).mpr ⟨L.1.1,?_⟩,(v a X).mpr ⟨L.1.2.1,?_⟩,?_,?_⟩,v⟩
  · intro F
    exact iff_of_false (K.2.1 F) (fun e => ((pts F).mp e.1).1.2 e.2)
  · intro F
    exact ⟨fun h => ⟨h,((pts F).mp h).1.1.2.1⟩,And.left⟩
  · intro x y w U V W hx hy e h k l
    apply ((K.2.2.2 U V (ran x U hx h) (ran y V hy k)).2.1 W).mpr
    intro F
    rw [((v w W).mp l).2 F,((v x U).mp h).2 F,((v y V).mp k).2 F]
    by_cases d : E F X
    · obtain ⟨_,_,inf,_⟩ := filterLaws L.1 ((pts F).mp d)
      simp only [d,true_and,inf x y w hx hy e]
    · simp only [d,false_and]
  · intro x y w U V W hx hy e h k l
    apply ((K.2.2.2 U V (ran x U hx h) (ran y V hy k)).2.2 W).mpr
    intro F
    rw [((v w W).mp l).2 F,((v x U).mp h).2 F,((v y V).mp k).2 F]
    by_cases d : E F X
    · obtain ⟨_,_,_,sup⟩ := filterLaws L.1 ((pts F).mp d)
      simp only [d,true_and,sup x y w hx hy e]
    · simp only [d,false_and,or_self]

end JointFoundations.FND07.Points
