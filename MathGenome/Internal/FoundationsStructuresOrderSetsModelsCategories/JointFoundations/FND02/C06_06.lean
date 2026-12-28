import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CountableClosure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import Batteries.Tactic.OpenPrivate

universe u w
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax
open NameProof SyntaxProof ExtensionProof TruthProof FormulaTruth BasicProof Preservation
open DecisionProof ClosureProof Arithmetic
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Closure
open Specs.JointFoundations.FND02.CollapseCH
open Specs.JointFoundations.FND02 (forcingConclusion extensionFacts Params)
open private extSet two power unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realEval cut valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private posF posReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions

namespace CollapseProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {a b s l P R o p q d f x y : A}
local notation "sat" => @Formula.Realize L _ (interpret E) _
set_option maxHeartbeats 1800000

omit [Nonempty A] in
theorem subReal (x y : α) (v : α → A) :
    sat (Core.subset x y) v ↔ setIncl E (v x) (v y) := by
  let _ := interpret E
  simp only [Core.subset,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim,setIncl]

def condF (a b l p : α) := exist (functionGraph (↑₁ p) v0 ⊓
  Core.subset v0 (↑₁ b) ⊓ injForm v0 (↑₁ a) ⊓
  univ (univ ((Core.eval (↑₃ p) v1 v0).imp (Core.mem v0 (↑₃ l)))))

theorem condReal (a b l p : α) (v : α → A) :
    sat (condF a b l p) v ↔ condition E (v a) (v b) (v l) (v p) := by
  let _ := interpret E
  simp only [condF,condition,existClause,univClause,Formula.realize_inf,Formula.realize_imp,
    subReal,injReal,realGraph,realEval,memReal,Option.elim,and_assoc]

theorem poset (H : modelsZF E) (a b l : A) :
    ∃ P R o, (∀ p, E p P ↔ condition E a b l p) ∧
      (∀ q, E q P → ∀ p, E p P → (stronger E R q p ↔ setIncl E p q)) ∧
      Omega.voidSet E o ∧ isForcing E P R o := by
  obtain ⟨t,ht,_⟩ := existsProduct E H b l
  obtain ⟨u,hu⟩ := power H t
  obtain ⟨P,hP⟩ := cut H u (condition E a b l) (condF (some 0) (some 1) (some 2) v0)
    ![a,b,l] (fun p => condReal _ _ _ _ _)
  have m (p) : E p P ↔ condition E a b l p := by
    rw [hP,hu]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨d,g,i,_,r⟩ := h
    intro z hz
    obtain ⟨x,hx,y,k⟩ := g.2 z hz
    exact (ht z).mpr ⟨x,i x hx,y,r x y ⟨z,hz,k⟩,k⟩
  obtain ⟨o,ho⟩ := (emptySetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inl rfl))))
  have eo : E o P := by
    have g : graphOn E o o :=
      ⟨⟨fun x => ⟨fun h => (ho x h).elim,by rintro ⟨_,z,h,_⟩; exact (ho z h).elim⟩,
       fun x h => (ho x h).elim⟩,fun z h => (ho z h).elim⟩
    exact (m o).mpr ⟨o,g,fun x h => (ho x h).elim,
      inclusionInjection H (fun x h => (ho x h).elim),by
        rintro _ _ ⟨z,h,_⟩; exact (ho z h).elim⟩
  obtain ⟨v,hv,_⟩ := existsProduct E H P P
  let F : Form (Option (Fin 0)) := exist (exist (Core.pair v1 v0 v2 ⊓ Core.subset v0 v1))
  obtain ⟨R,hR⟩ := cut H v (fun z => ∃ q p, kuratowski E q p z ∧ setIncl E p q) F
    Fin.elim0 (by
      intro z
      let _ := interpret E
      simp only [F,Core.satisfies,existClause,Formula.realize_inf,Hartogs.rp,subReal,Option.elim])
  have r (q) (hq : E q P) (p) (hp : E p P) : stronger E R q p ↔ setIncl E p q := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨_,q',p',k',s⟩ := (hR z).mp hz
      obtain ⟨rfl,rfl⟩ := coords H k k'
      exact s
    intro s
    obtain ⟨z,k,_⟩ := pairExists E H q p
    exact ⟨z,(hR z).mpr ⟨(hv z).mpr ⟨q,hq,p,hp,k⟩,q,p,k,s⟩,k⟩
  refine ⟨P,R,o,m,r,ho,⟨⟨⟨o,eo⟩,fun z h => (hv z).mp ((hR z).mp h).1,
    fun p hp => (r p hp p hp).mpr (fun _ h => h),?_⟩,?_⟩,eo,
    fun p hp => (r p hp o eo).mpr (fun x h => (ho x h).elim)⟩
  · intro x y z hx hy hz i j
    exact (r x hx z hz).mpr fun t h => (r x hx y hy).mp i t ((r y hy z hz).mp j t h)
  intro p q hp hq i j
  exact extSet H fun t => ⟨(r q hq p hp).mp j t,(r p hp q hq).mp i t⟩

theorem unionSmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ha : Omega.leastInductive E a) (ia : isInitial E a)
    {n : ℕ} (F : Form (Option (Option (Fin n)))) (v : Fin n → A) (D : A → A → Prop)
    (spec : ∀ i t, instanceRel E F v i t ↔ D i t)
    (fn : ∀ i, E i a → ∃! t, D i t)
    (small : ∀ i t, E i a → D i t → injectsInto E t a)
    (cov : ∀ x, E x d → ∃ i t, E i a ∧ D i t ∧ E x t) : injectsInto E d a := by
  obtain ⟨g,⟨hg,k⟩,_⟩ := exactGraph E H F v a (by simp only [spec]; exact fn)
  simp only [spec] at k
  obtain ⟨u,hu,j⟩ := boundedUnion E H ac a a ia ha (fun _ h => h) a g hg
    (inclusionInjection H fun _ h => h) (fun i t h => (k i t).mp h |>.elim (small i t))
  refine injectionTrans H (inclusionInjection H ?_) j
  intro x hx
  obtain ⟨i,t,hi,ht,h⟩ := cov x hx
  exact (hu x).mpr ⟨i,t,(k i t).mpr ⟨hi,ht⟩,h⟩

theorem closed (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ha : Omega.leastInductive E a) (ia : isInitial E a)
    (m : ∀ p, E p P ↔ condition E a b l p)
    (r : ∀ q, E q P → ∀ p, E p P → (stronger E R q p ↔ setIncl E p q)) :
    countablyClosed E P R := by
  refine ⟨a,ha,?_⟩
  rintro f ⟨gf,hf,le⟩
  obtain ⟨s,hs,_⟩ := existsRange E H f
  obtain ⟨u,hu⟩ := unionSet H s
  obtain ⟨d,hd,_⟩ := existsDomain E H u
  have get {p} (hp : E p s) : condition E a b l p := by
    obtain ⟨i,v⟩ := (hs p).mp hp
    exact (m p).mp (hf i p v)
  have sub {p} (hp : E p s) : setIncl E p u := fun z hz => (hu z).mpr ⟨p,hp,hz⟩
  have locate {x y} (v : graphValue E u x y) : ∃ p, E p s ∧ graphValue E p x y := by
    obtain ⟨z,hz,k⟩ := v
    obtain ⟨p,hp,h⟩ := (hu z).mp hz
    exact ⟨p,hp,z,h,k⟩
  have cmp {p q} (hp : E p s) (hq : E q s) : setIncl E p q ∨ setIncl E q p := by
    obtain ⟨i,v⟩ := (hs p).mp hp
    obtain ⟨j,w⟩ := (hs q).mp hq
    have hi := (gf.1.1 i).mpr ⟨p,v⟩
    rcases ((omegaOrder E H a ha).2 i hi).2.2.2.1 j ((gf.1.1 j).mpr ⟨q,w⟩) with h|h|h
    · exact .inr ((r p (hf i p v) q (hf j q w)).mp (le j i q p h w v))
    · subst j
      obtain rfl := (gf.1.2 i hi).unique v w
      exact .inl fun _ e => e
    exact .inl ((r q (hf j q w) p (hf i p v)).mp (le i j p q h v w))
  have uniq {p x y z} (hp : E p s) (v : graphValue E p x y) (w : graphValue E p x z) : y = z := by
    obtain ⟨t,g,_⟩ := get hp
    exact (g.1.2 x ((g.1.1 x).mpr ⟨y,v⟩)).unique v w
  suffices up : E u P from ⟨u,up,fun i p v => (r u up p (hf i p v)).mpr (sub ((hs p).mpr ⟨i,v⟩))⟩
  · apply (m u).mpr
    refine ⟨d,⟨⟨hd,?_⟩,?_⟩,?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,v⟩ := (hd x).mp hx
      refine ⟨y,v,?_⟩
      intro z w
      obtain ⟨p,hp,k⟩ := locate v
      obtain ⟨q,hq,t⟩ := locate w
      exact (cmp hp hq).elim (fun i => uniq hq t (valSub i k)) (fun i => uniq hp (valSub i t) k)
    · intro z hz
      obtain ⟨p,hp,h⟩ := (hu z).mp hz
      obtain ⟨_,g,_⟩ := get hp
      obtain ⟨x,_,y,k⟩ := g.2 z h
      exact ⟨x,(hd x).mpr ⟨y,z,hz,k⟩,y,k⟩
    · intro x hx
      obtain ⟨y,v⟩ := (hd x).mp hx
      obtain ⟨p,hp,k⟩ := locate v
      obtain ⟨_,g,i,_⟩ := get hp
      exact i x ((g.1.1 x).mpr ⟨y,k⟩)
    · let F : Form (Option (Option (Fin 1))) := exist
        (Core.eval (↑₃ 0) v2 v0 ⊓ Core.domain v0 v1)
      let D := fun i t => ∃ p, graphValue E f i p ∧ isDomain E p t
      apply unionSmall H ac ha ia F ![f] D
      · intro i t
        let _ := interpret E
        simp only [F,D,instanceRel,Core.satisfies,Core.domain,isDomain,existClause,univClause,
          Formula.realize_iff,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl
      · intro i hi
        obtain ⟨p,v,k⟩ := gf.1.2 i hi
        obtain ⟨t,ht,j⟩ := existsDomain E H p
        refine ⟨t,⟨p,v,ht⟩,?_⟩
        rintro t' ⟨q,w,h⟩
        exact j _ (k q w ▸ h)
      · rintro i t _ ⟨p,v,h⟩
        obtain ⟨e,g,_,j,_⟩ := (m p).mp (hf i p v)
        exact (existsDomain E H p).unique g.1.1 h ▸ j
      intro x hx
      obtain ⟨y,v⟩ := (hd x).mp hx
      obtain ⟨p,hp,k⟩ := locate v
      obtain ⟨i,w⟩ := (hs p).mp hp
      obtain ⟨t,ht,_⟩ := existsDomain E H p
      exact ⟨i,t,(gf.1.1 i).mpr ⟨p,w⟩,⟨p,w,ht⟩,(ht x).mpr ⟨y,k⟩⟩
    intro x y v
    obtain ⟨p,hp,k⟩ := locate v
    obtain ⟨_,_,_,_,j⟩ := get hp
    exact j x y k

open private skipPoint from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal

theorem adjoin (H : modelsZF E) (d x : A) : ∃ e, ∀ t, E t e ↔ E t d ∨ t = x := by
  obtain ⟨s,hs⟩ := two H x x
  obtain ⟨u,hu⟩ := two H d s
  obtain ⟨e,he⟩ := unionSet H u
  refine ⟨e,fun t => (he t).trans ?_⟩
  constructor
  · rintro ⟨v,hv,h⟩
    rcases (hu v).mp hv with rfl|rfl
    · exact .inl h
    exact .inr (or_self_iff.mp ((hs t).mp h))
  rintro (h|h)
  · exact ⟨d,(hu d).mpr (.inl rfl),h⟩
  exact ⟨s,(hu s).mpr (.inr rfl),(hs t).mpr (.inl h)⟩

theorem addSmall (H : modelsZF E) (ha : Omega.leastInductive E a)
    (i : injectsInto E d a) (x e : A) (he : ∀ t, E t e ↔ E t d ∨ t = x)
    (hx : ¬ E x d) : injectsInto E e a := by
  obtain ⟨z,hz,_⟩ := ha.1.1
  obtain ⟨u,hu,j⟩ := skipPoint H ha z hz
  obtain ⟨g,hg,r,k⟩ := injectionTrans H i j
  let F : Form (Option (Option (Fin 3))) :=
    Core.eval (↑₂ 0) v1 v0 ⊔ (Core.eq v1 (↑₂ 1) ⊓ Core.eq v0 (↑₂ 2))
  refine (buildInjection H e a (fun t y => graphValue E g t y ∨ t = x ∧ y = z)
    F ![g,x,z] ?_ ?_ ?_ ?_).1
  · intro t y
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,Formula.realize_sup,Formula.realize_inf,
      realEval,eqReal,Option.elim]
    rfl
  · intro t ht
    rcases (he t).mp ht with h|rfl
    · have ne : t ≠ x := fun e => hx (e ▸ h)
      simpa [ne] using hg.1.2 t h
    have no (y) : ¬ graphValue E g t y := fun v => hx ((hg.1.1 t).mpr ⟨y,v⟩)
    simp [no]
  · rintro t y _ (v|⟨_,rfl⟩)
    · exact ((hu y).mp (r _ _ v)).1
    exact hz
  rintro t w y _ _ (v|⟨rfl,rfl⟩) (q|⟨h,h'⟩)
  · exact k t w y v q
  · exact (((hu y).mp (r _ _ v)).2 h').elim
  · exact (((hu _).mp (r _ _ q)).2 rfl).elim
  exact h.symm

theorem extend (H : modelsZF E) (ha : Omega.leastInductive E a)
    (hp : condition E a b l p) (hx : E x b) (hy : E y l)
    (fresh : ¬ ∃ t, graphValue E p x t) :
    ∃ q, condition E a b l q ∧ setIncl E p q ∧ graphValue E q x y := by
  obtain ⟨d,g,i,j,r⟩ := hp
  have nd : ¬ E x d := fun h => fresh ((g.1.1 x).mp h)
  obtain ⟨e,he⟩ := adjoin H d x
  obtain ⟨z,hz,_⟩ := pairExists E H x y
  obtain ⟨q,hq⟩ := adjoin H p z
  have sub : setIncl E p q := fun t h => (hq t).mpr (.inl h)
  have xy : graphValue E q x y := ⟨z,(hq z).mpr (.inr rfl),hz⟩
  have split {t u} (v : graphValue E q t u) : graphValue E p t u ∨ t = x ∧ u = y := by
    obtain ⟨w,hw,k⟩ := v
    rcases (hq w).mp hw with h|h
    · exact .inl ⟨w,h,k⟩
    exact .inr (coords H k (h.symm ▸ hz))
  have total (t) (ht : E t e) : ∃! u, graphValue E q t u := by
    rcases (he t).mp ht with h|rfl
    · obtain ⟨u,v,k⟩ := g.1.2 t h
      refine ⟨u,valSub sub v,fun w hw => (split hw).elim (k w) (fun h' => ?_)⟩
      exact (nd (h'.1 ▸ h)).elim
    exact ⟨y,xy,fun w hw => (split hw).elim (fun v => (fresh ⟨w,v⟩).elim) And.right⟩
  refine ⟨q,⟨e,⟨⟨?_,total⟩,?_⟩,?_,addSmall H ha j x e he nd,?_⟩,sub,xy⟩
  · intro t
    refine ⟨fun h => (total t h).exists,?_⟩
    rintro ⟨u,v⟩
    exact (he t).mpr ((split v).imp (fun k => (g.1.1 t).mpr ⟨u,k⟩) And.left)
  · intro w hw
    rcases (hq w).mp hw with h|rfl
    · obtain ⟨t,ht,u,k⟩ := g.2 w h
      exact ⟨t,(he t).mpr (.inl ht),u,k⟩
    exact ⟨x,(he x).mpr (.inr rfl),y,hz⟩
  · intro t ht
    exact ((he t).mp ht).elim (i t) (fun e => e.symm ▸ hx)
  intro t u v
  exact (split v).elim (r t u) (fun h => h.2.symm ▸ hy)

theorem _root_.JointFoundations.FND02.collapseInternal : internal_type.{w} := by
  intro A _ E H ac a b ha hb
  obtain ⟨s,hs⟩ := power H a
  obtain ⟨l,⟨hl,_⟩,_⟩ := cardinalExists E H ac s
  obtain ⟨P,R,o,m,r,ho,pos⟩ := poset H a b l
  refine ⟨s,l,P,R,o,hs,hl,m,r,ho,pos,closed H ac ha hb.1 m r,?_,?_⟩
  · intro x hx
    obtain ⟨D,hD⟩ := cut H P (fun p => ∃ y, graphValue E p x y)
      (Core.domainEntry v0 (some 0)) ![x] (fun p => (graphFormulas E
        (fun i : Option (Fin 1) => i.elim p ![x]) v0 v0 (some 0)).2.2.2.2.1)
    refine ⟨D,⟨fun p h => ((hD p).mp h).1,?_⟩,fun p h => ((hD p).mp h).2⟩
    intro p hp
    by_cases k : ∃ y, graphValue E p x y
    · exact ⟨p,(hD p).mpr ⟨hp,k⟩,pos.1.1.2.2.1 p hp⟩
    obtain ⟨g,hg,rg,_⟩ := hl.2.1
    obtain ⟨y,v⟩ := (hg.1.1 o).mp ((hs o).mpr (fun t h => (ho t h).elim))
    obtain ⟨q,c,i,w⟩ := extend H ha ((m p).mp hp) hx ((rg y).mpr ⟨o,v⟩) k
    exact ⟨q,(hD q).mpr ⟨(m q).mpr c,y,w⟩,(r q ((m q).mpr c) p hp).mpr i⟩
  intro y hy
  obtain ⟨D,hD⟩ := cut H P (fun p => ∃ x, graphValue E p x y)
    (Core.rangeEntry v0 (some 0)) ![y] (fun p => (graphFormulas E
      (fun i : Option (Fin 1) => i.elim p ![y]) v0 v0 (some 0)).2.2.2.2.2.1)
  refine ⟨D,⟨fun p h => ((hD p).mp h).1,?_⟩,fun p h => ((hD p).mp h).2⟩
  intro p hp
  obtain ⟨d,g,_,j,_⟩ := (m p).mp hp
  have fresh : ∃ x, E x b ∧ ¬ E x d := by
    by_contra! h
    exact (successorBounds E H a b hb).1 (injectionTrans H (inclusionInjection H h) j)
  obtain ⟨x,hx,n⟩ := fresh
  obtain ⟨q,c,i,w⟩ := extend H ha ((m p).mp hp) hx hy (fun h => n ((g.1.1 x).mpr h))
  exact ⟨q,(hD q).mpr ⟨(m q).mpr c,x,w⟩,(r q ((m q).mpr c) p hp).mpr i⟩


open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def binary (E : A → A → Prop) (a t m : A) :=
  ∀ f, E f m ↔ graphOn E f a ∧ ∀ i, E i a → ∃ y, E y t ∧ graphValue E f i y

theorem bits (H : modelsZF E) {t m z u : A} (ht : twoSet E z u t) (ne : z ≠ u)
    (hs : ∀ x, E x s ↔ setIncl E x a) (bm : binary E a t m) : sameSize E m s := by
  let D := fun f x => ∀ i, E i x ↔ E i a ∧ graphValue E f i u
  let F : Form (Option (Option (Fin 2))) :=
    univ ((mem v0 v1).iff (mem v0 (↑₃ 0) ⊓ Core.eval v2 v0 (↑₃ 1)))
  have spec (f x) : instanceRel E F ![a,u] f x ↔ D f x := by
    let _ := interpret E
    simp only [instanceRel,F,D,Core.satisfies,univClause,Formula.realize_iff,
      Formula.realize_inf,memReal,realEval,Option.elim]
    rfl
  have fn (f) (_ : E f m) : ∃! x, D f x := by
    obtain ⟨x,hx⟩ := cut H a (fun i => graphValue E f i u)
      (Core.eval (some 0) v0 (some 1)) ![f,u] (fun i => realEval _ _ _ _)
    exact ⟨x,hx,fun y hy => extSet H fun i => (hy i).trans (hx i).symm⟩
  have inj (f g x) (hf : E f m) (hg : E g m) (df : D f x) (dg : D g x) : f = g := by
    have aux {f g} (hf : E f m) (hg : E g m) (df : D f x) (dg : D g x)
        (i y) (v : graphValue E f i y) : graphValue E g i y := by
      obtain ⟨gf,rf⟩ := (bm f).mp hf
      obtain ⟨gg,rg⟩ := (bm g).mp hg
      have hi := (gf.1.1 i).mpr ⟨y,v⟩
      obtain ⟨w,hw,k⟩ := rf i hi
      obtain rfl := (gf.1.2 i hi).unique v k
      obtain ⟨w,hw',j⟩ := rg i hi
      rcases (ht _).mp hw with e|e
      · rcases (ht _).mp hw' with h|h
        · exact (h.trans e.symm) ▸ j
        have val := ((df i).mp ((dg i).mpr ⟨hi,h ▸ j⟩)).2
        exact (ne (e.symm.trans ((gf.1.2 i hi).unique v val))).elim
      exact e.symm ▸ ((dg i).mp ((df i).mpr ⟨hi,e ▸ v⟩)).2
    exact graphExt H ((bm f).mp hf).1 ((bm g).mp hg).1 fun i y =>
      ⟨aux hf hg df dg i y,aux hg hf dg df i y⟩
  apply (buildInjection H m s D F ![a,u] spec fn
    (fun _ x _ dx => (hs x).mpr fun i h => ((dx i).mp h).1) inj).2
  intro x hx
  let G : Form (Option (Option (Fin 3))) :=
    (mem v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔ ((mem v1 (↑₂ 0)).not ⊓ Core.eq v0 (↑₂ 2))
  have gs (i y) : instanceRel E G ![x,u,z] i y ↔ (E i x ∧ y = u) ∨ (¬ E i x ∧ y = z) := by
    let _ := interpret E
    simp only [instanceRel,G,Core.satisfies,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,memReal,eqReal,Option.elim]
    rfl
  obtain ⟨f,⟨gf,k⟩,_⟩ := exactGraph E H G ![x,u,z] a (by
    intro i _
    by_cases h : E i x <;> simp [gs,h])
  simp only [gs] at k
  refine ⟨f,(bm f).mpr ⟨gf,?_⟩,?_⟩
  · intro i hi
    by_cases h : E i x
    · exact ⟨u,(ht u).mpr (.inr rfl),(k i u).mpr ⟨hi,.inl ⟨h,rfl⟩⟩⟩
    exact ⟨z,(ht z).mpr (.inl rfl),(k i z).mpr ⟨hi,.inr ⟨h,rfl⟩⟩⟩
  intro i
  rw [k]
  simp only [Ne.symm ne,and_false,or_false,and_true,and_self_left]
  exact ⟨fun h => ⟨(hs x).mp hx i h,h⟩,And.right⟩

theorem chReal :
    satisfies E CH default ↔ ∃ a, Omega.leastInductive E a ∧ ∃ b,
      (∃ o, Omega.leastInductive E o ∧ isSuccessorCardinal E o b) ∧
      ∃ t, (∃ u, (∃ z, Omega.voidSet E z ∧ Omega.nextSet E z u) ∧ Omega.nextSet E u t) ∧
        isInitial E t ∧ isInitial E a ∧ ∃ m, binary E a t m ∧ isCardOf E m b := by
  let _ := interpret E
  have init (β : Type) (x : β) (v : β → A) :
      sat (initialOrdinal x) v ↔ isInitial E (v x) := (sizeRealize E v x x).2.2.1
  have card (β : Type) (x y : β) (v : β → A) :
      sat (cardinalOf x y) v ↔ isCardOf E (v x) (v y) := (sizeRealize E v x y).2.1
  simp only [Core.satisfies,Core.CH,Core.omegaOne,Core.twoPower,Core.cardinalPow,Core.numeral,Core.empty,Core.successor,
    Core.functionSet,Core.ball,Core.bex,existClause,univClause,Formula.realize_iff,
    Formula.realize_imp,Formula.realize_inf,Formula.realize_sup,Formula.realize_not,
    memReal,eqReal,omReal,succReal,init,card,realGraph,realEval,Option.elim,
    Omega.voidSet,Omega.nextSet,binary,and_assoc]

theorem chOfBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ha : Omega.leastInductive E a) (hb : isSuccessorCardinal E a b)
    (hs : ∀ x, E x s ↔ setIncl E x a) (upper : injectsInto E s b) :
    satisfies E CH default := by
  obtain ⟨k,⟨ck,_⟩,_⟩ := cardinalExists E H ac s
  have sk := sizeInjections H ck.2.1
  have lower : injectsInto E b s := by
    have h := (successorBounds E H a b hb).2.1 k ck.1
      (fun j => (cantorPower E H a s hs).2.1 (injectionTrans H sk.1 j))
    rcases h with h|rfl
    · exact injectionTrans H (inclusionInjection H (ck.1.1 b h)) sk.2
    exact sk.2
  obtain ⟨z,hz,zero⟩ := ha.1.1
  obtain ⟨u,hu,one⟩ := ha.1.2 z hz
  obtain ⟨t,ht,two'⟩ := ha.1.2 u hu
  have uz (i) : E i u ↔ i = z := by simp [one i,zero i]
  have tu : twoSet E z u t := fun i => (two' i).trans (or_congr_left (uz i))
  have ne : z ≠ u := fun e => zero z (e.symm ▸ (uz z).mpr rfl)
  have it : isInitial E t := by
    refine ⟨(ordinalSegments E H a t hb.1.1).2 ht,?_⟩
    rintro i hi ⟨g,hg,rg,j⟩
    obtain ⟨v,hv⟩ := (hg.1.1 z).mp ((tu z).mpr (.inl rfl))
    obtain ⟨w,hw⟩ := (hg.1.1 u).mp ((tu u).mpr (.inr rfl))
    have iv := (rg v).mpr ⟨z,hv⟩
    have iw := (rg w).mpr ⟨u,hw⟩
    rcases (tu i).mp hi with rfl|rfl
    · exact zero v iv
    exact ne (j z _ v hv ((((uz w).mp iw).trans ((uz v).mp iv).symm) ▸ hw))
  obtain ⟨m,hm,_⟩ := existsMaps E H a t
  have bm : binary E a t m := by
    intro g
    rw [hm]
    apply and_congr_right
    intro gg
    constructor
    · intro h i hi
      obtain ⟨y,v⟩ := (gg.1.1 i).mp hi
      obtain ⟨w,hw,p⟩ := v
      obtain ⟨x,_,y',hy,q⟩ := h w hw
      exact ⟨y,(coords H p q).2.symm ▸ hy,w,hw,p⟩
    intro h w hw
    obtain ⟨x,hx,y,p⟩ := gg.2 w hw
    obtain ⟨y',hy,v⟩ := h x hx
    exact ⟨x,hx,y,((gg.1.2 x hx).unique v ⟨w,hw,p⟩) ▸ hy,p⟩
  have j := sizeInjections H (bits H tu ne hs bm)
  exact chReal.mpr ⟨a,ha,b,⟨a,ha,hb⟩,t,⟨u,⟨z,zero,one⟩,two'⟩,it,hb.1,m,bm,
    squeezeCard H hb.2.1 (injectionTrans H j.1 upper) (injectionTrans H lower j.2)⟩

def bound (E : A → A → Prop) (a b s l f : A) :=
  Omega.leastInductive E a ∧ isSuccessorCardinal E a b ∧
  (∀ x, E x s ↔ setIncl E x a) ∧ injectsInto E s l ∧ graphOn E f b ∧
  ∀ y, E y l → ∃ i, E i b ∧ graphValue E f i y

theorem chOfSurjection (H : modelsZF E) (ac : satisfies E choiceAx default)
    (h : bound E a b s l f) : satisfies E Core.CH default := by
  obtain ⟨ha,hb,hs,⟨g,gg,rg,j⟩,gf,sur⟩ := h
  let F : Form (Option (Option (Fin 2))) :=
    exist (Core.eval (↑₃ 0) v2 v0 ⊓ Core.eval (↑₃ 1) v1 v0)
  obtain ⟨k,gk,hk⟩ := Arithmetic.uniform H ac s b
    (fun x i => ∃ y, graphValue E g x y ∧ graphValue E f i y) F ![g,f] (by
      intro x i
      let _ := interpret E
      simp only [instanceRel,F,Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl) (by
        intro x hx
        obtain ⟨y,v⟩ := (gg.1.1 x).mp hx
        obtain ⟨i,hi,w⟩ := sur y (rg x y v)
        exact ⟨i,hi,y,v,w⟩)
  apply chOfBound H ac ha hb hs
  refine ⟨k,gk,fun x y v => (hk x y v).1,?_⟩
  intro x x' i v w
  obtain ⟨hi,y,u,t⟩ := hk x i v
  obtain ⟨_,y',u',t'⟩ := hk x' i w
  exact j x x' y u (((gf.1.2 i hi).unique t' t) ▸ u')

def powerF (s a : α) := univ ((mem v0 (↑₁ s)).iff (Core.subset v0 (↑₁ a)))

def boundSentence : L.Sentence := Core.choiceAx.imp
  ((exist (exist (exist (exist (exist
    (Core.omegaSet v4 ⊓ Core.successorCardinal v4 v3 ⊓ powerF v2 v4 ⊓
     injForm v2 v1 ⊓ functionGraph v0 v3 ⊓ ball v1 (bex v4 (Core.eval v2 v0 v1)))))))).imp Core.CH)

def criterion (E : A → A → Prop) :=
  satisfies E choiceAx default → (∃ a b s l f, bound E a b s l f) → satisfies E Core.CH default

theorem boundReal : satisfies E boundSentence default ↔ criterion E := by
  let _ := interpret E
  simp only [criterion,boundSentence,bound,Core.satisfies,Formula.realize_imp,existClause,
    univClause,Formula.realize_inf,Formula.realize_iff,omReal,succReal,powerF,subReal,
    memReal,injReal,realGraph,Core.ball,Core.bex,realEval,Option.elim,and_assoc]

theorem criterionSupport : Supported.{u} fun W _ => criterion (B W) := by
  apply weaken (sentence boundSentence ?_)
  · exact fun _ _ _ h => boundReal.mp h
  intro A _ E H
  apply boundReal.mpr
  rintro ac ⟨a,b,s,l,f,h⟩
  exact chOfSurjection H ac h

def denseF (P R D : α) := Core.subset D P ⊓
  ball P (bex (↑₁ D) (Core.eval (↑₂ R) v0 v1))

theorem denseReal (P R D : α) (v : α → A) :
    sat (denseF P R D) v ↔ dense E (v P) (v R) (v D) := by
  let _ := interpret E
  simp only [denseF,dense,stronger,Core.ball,Core.bex,subReal,setIncl,Omega.incl,existClause,
    univClause,Formula.realize_inf,Formula.realize_imp,memReal,realEval,Option.elim]

def descF (P R a f : α) :=
  functionGraph f a ⊓ univ (univ ((Core.eval (↑₂ f) v1 v0).imp (mem v0 (↑₂ P)))) ⊓
    univ (univ (univ (univ ((mem v3 v2).imp ((Core.eval (↑₄ f) v3 v1).imp
      ((Core.eval (↑₄ f) v2 v0).imp (Core.eval (↑₄ R) v0 v1)))))))

def closedF (P R : α) := exist (Core.omegaSet v0 ⊓
  univ ((descF (↑₂ P) (↑₂ R) v1 v0).imp (bex (↑₂ P)
    (univ (univ ((Core.eval v3 v1 v0).imp (Core.eval (↑₅ R) v2 v0)))))))

theorem closedReal (P R : α) (v : α → A) :
    sat (closedF P R) v ↔ countablyClosed E (v P) (v R) := by
  let _ := interpret E
  simp only [closedF,descF,countablyClosed,descending,lowerBound,stronger,Core.bex,
    existClause,univClause,Formula.realize_inf,Formula.realize_imp,omReal,realGraph,
    realEval,memReal,Option.elim,and_assoc]

def buildF (a b s l P R o : α) :=
  powerF s a ⊓ Core.cardinalOf s l ⊓
  univ ((mem v0 (↑₁ P)).iff (condF (↑₁ a) (↑₁ b) (↑₁ l) v0)) ⊓
  ball P (ball (↑₁ P) ((Core.eval (↑₂ R) v1 v0).iff (Core.subset v0 v1))) ⊓
  Core.empty o ⊓ posF P R o ⊓ closedF P R ⊓
  ball b (exist (denseF (↑₂ P) (↑₂ R) v0 ⊓ ball v0 (exist (Core.eval v1 v3 v0)))) ⊓
  ball l (exist (denseF (↑₂ P) (↑₂ R) v0 ⊓ ball v0 (exist (Core.eval v1 v0 v3))))

theorem cardReal (s l : α) (v : α → A) :
    sat (Core.cardinalOf s l) v ↔ isCardOf E (v s) (v l) := (sizeRealize E v s l).2.1

theorem buildReal (a b s l P R o : α) (v : α → A) :
    sat (buildF a b s l P R o) v ↔ construction E (v a) (v b) (v s) (v l) (v P) (v R) (v o) := by
  let _ := interpret E
  simp only [buildF,powerF,construction,Core.ball,Core.empty,Omega.voidSet,stronger,
    existClause,univClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_not,memReal,subReal,cardReal,condReal,realEval,posReal,closedReal,
    denseReal,Option.elim,and_assoc]

def buildSentence : L.Sentence := Core.choiceAx.imp
  (univ (univ ((Core.omegaSet v1).imp ((Core.successorCardinal v1 v0).imp
    (exist (exist (exist (exist (exist (buildF v6 v5 v4 v3 v2 v1 v0))))))))))

def available (E : A → A → Prop) :=
  satisfies E choiceAx default → ∀ a b, Omega.leastInductive E a →
    isSuccessorCardinal E a b → ∃ s l P R o, construction E a b s l P R o

theorem availReal : satisfies E buildSentence default ↔ available E := by
  let _ := interpret E
  simp only [available,Core.satisfies,buildSentence,univClause,Formula.realize_imp,
    omReal,succReal,existClause,buildReal,Option.elim]

theorem buildSupported : Supported.{u} fun M _ => available (B M) := by
  apply weaken (sentence buildSentence ?_)
  · exact fun _ _ _ h => availReal.mp h
  exact fun E H => availReal.mpr (collapseInternal E H)

open private graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private graphIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

section External
variable {M W G : ZFSet.{u}} {a b s l P R o : ↥M}
  {C : Atomic.Codes} {N : Names.Codes}

theorem genericUnion (tr : transSet Vmem M) (h : construction (B M) a b s l P R o)
    (gen : isGeneric Vmem M P.val R.val G) {f : ZFSet.{u}}
    (hf : ∀ z, z ∈ f ↔ ∃ p ∈ G, z ∈ p) :
    graphOn Vmem f b.val ∧ isRange Vmem f l.val := by
  obtain ⟨_,_,m,r,_,_,_,dom,ran⟩ := h
  have hit {D : ↥M} (hd : dense (B M) P R D) : ∃ p : ↥M, p.val ∈ G ∧ (B M) p D := by
    obtain ⟨p,hp,k⟩ := gen.2 D.val D.property ((ExternalGround.groundDense M tr P R D).mp hd)
    exact ⟨⟨p,tr _ D.property _ k⟩,hp,k⟩
  have filt := (ExternalGround.groundFilter M tr P R G gen.1.1).mpr gen.1
  have up {p x y : ↥M} (hp : p.val ∈ G) (v : graphValue (B M) p x y) :
      graphValue Vmem f x.val y.val := by
    obtain ⟨z,hz,k⟩ := (graphIff tr p x y).mp v
    exact ⟨z,(hf z).mpr ⟨p.val,hp,hz⟩,k⟩
  have down {x y} (v : graphValue Vmem f x y) :
      ∃ p : ↥M, p.val ∈ G ∧ graphValue Vmem p.val x y := by
    obtain ⟨z,hz,k⟩ := v
    obtain ⟨p,hp,t⟩ := (hf z).mp hz
    exact ⟨⟨p,tr _ P.property _ (gen.1.1 p hp)⟩,hp,z,t,k⟩
  have loc {x y} (v : graphValue Vmem f x y) : x ∈ b.val ∧ y ∈ l.val := by
    obtain ⟨p,hp,w⟩ := down v
    obtain ⟨hx,hy,k⟩ := graphDown tr (x := p) w
    obtain ⟨d,g,i,_,j⟩ := (m p).mp (filt.1 p hp)
    exact ⟨i _ ((g.1.1 _).mpr ⟨_,k⟩),j _ _ k⟩
  have total (x) (hx : x ∈ b.val) : ∃! y, graphValue Vmem f x y := by
    let i : ↥M := ⟨x,tr _ b.property _ hx⟩
    obtain ⟨D,hd,k⟩ := dom i hx
    obtain ⟨p,hp,t⟩ := hit hd
    obtain ⟨y,v⟩ := k p t
    refine ⟨y.val,up hp v,?_⟩
    intro z w
    obtain ⟨q,hq,wq⟩ := down w
    obtain ⟨_,hz,vq⟩ := graphDown tr (x := q) wq
    obtain ⟨u,hu,le,le'⟩ := filt.2.2.2 p hp q hq
    obtain ⟨d,g,_⟩ := (m u).mp (filt.1 u hu)
    have vy := valSub ((r u (filt.1 u hu) p (filt.1 p hp)).mp le) v
    have vz := valSub ((r u (filt.1 u hu) q (filt.1 q hq)).mp le') vq
    exact congrArg (fun t : ↥M => t.val) ((g.1.2 i ((g.1.1 i).mpr ⟨_,vy⟩)).unique vz vy)
  refine ⟨⟨⟨fun x => ⟨fun hx => (total x hx).exists,?_⟩,total⟩,?_⟩,?_⟩
  · rintro ⟨y,v⟩
    exact (loc v).1
  · intro z hz
    obtain ⟨p,hp,t⟩ := (hf z).mp hz
    let q : ↥M := ⟨p,tr _ P.property _ (gen.1.1 p hp)⟩
    obtain ⟨d,g,i,_⟩ := (m q).mp (filt.1 q hp)
    obtain ⟨x,hx,y,k⟩ := ((ExternalGround.groundFunction M tr q d).mp g).2 z t
    exact ⟨x,(ExternalGround.groundSubset M tr d b).mp i hx,y,k⟩
  intro y
  constructor
  · intro hy
    obtain ⟨D,hd,k⟩ := ran ⟨y,tr _ l.property _ hy⟩ hy
    obtain ⟨p,hp,t⟩ := hit hd
    obtain ⟨x,v⟩ := k p t
    exact ⟨x.val,up hp v⟩
  rintro ⟨x,v⟩
  exact (loc v).2

variable [Nonempty ↥M] [Nonempty ↥W]

omit [Nonempty ↥M] in
theorem extensionCH (tr : transSet Vmem M) (tw : transSet Vmem W) (inc : M ⊆ W)
    (h : construction (B M) a b s l P R o) (old : unchanged M W a b)
    (crit : criterion (B W)) (ac : satisfies (B W) choiceAx default)
    (f : ↥W) (gf : graphOn Vmem f.val b.val) (rf : isRange Vmem f.val l.val) :
    satisfies (B W) Core.CH default := by
  obtain ⟨d,k,ed,ek,hd,hk,_,nr,_⟩ := old
  obtain ⟨g,gg,rg,j⟩ := h.2.1.2.1
  have i : injectsInto (B M) s l := ⟨g,gg,fun x y v => (rg y).mpr ⟨x,v⟩,j⟩
  have gb := (ExternalGround.groundFunction W tw f k).mpr (by rw [ek]; exact gf)
  apply crit ac
  refine ⟨d,k,image inc s,image inc l,f,hd,hk,?_,injUp tr tw inc i,gb,?_⟩
  · intro x
    rw [show setIncl (B W) x d ↔ x.val ⊆ d.val from ExternalGround.groundSubset W tw x d]
    rw [ed]
    constructor
    · intro hx
      let t : ↥M := ⟨x.val,tr _ s.property _ hx⟩
      exact (ExternalGround.groundSubset M tr t a).mp ((h.1 t).mp hx)
    intro hx
    have sub := (ExternalGround.groundSubset W tw x d).mpr (by rw [ed]; exact hx)
    exact (h.1 ⟨x.val,nr x sub⟩).mpr ((ExternalGround.groundSubset M tr _ a).mpr hx)
  intro y hy
  obtain ⟨x,v⟩ := (rf y.val).mp hy
  obtain ⟨hx,_,w⟩ := graphDown tw (x := f) v
  exact ⟨⟨x,hx⟩,(gb.1.1 _).mpr ⟨y,w⟩,w⟩

def After (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] (a b l P R : ↥M) :=
  ∀ G, isGeneric Vmem M P.val R.val G →
    ∀ (W : ZFSet.{u}) [Nonempty ↥W], Ext N M P.val G W →
      unchanged M W a b ∧ satisfies (B W) Core.CH default ∧
        ∃ f : ↥W, (∀ z, z ∈ f.val ↔ ∃ p ∈ G, z ∈ p) ∧
          graphOn Vmem f.val b.val ∧ isRange Vmem f.val l.val

def uniqueSentence : L.Sentence :=
  univ (univ (univ (univ ((Core.omegaSet v3).imp ((Core.omegaSet v2).imp
    ((Core.successorCardinal v3 v1).imp ((Core.successorCardinal v2 v0).imp
      (Core.eq v3 v2 ⊓ Core.eq v1 v0))))))))

def uniqueFirst (E : A → A → Prop) :=
  ∀ a d b k, Omega.leastInductive E a → Omega.leastInductive E d →
    isSuccessorCardinal E a b → isSuccessorCardinal E d k → a = d ∧ b = k

theorem uniqueReal : satisfies E uniqueSentence default ↔ uniqueFirst E := by
  let _ := interpret E
  simp only [Core.satisfies,uniqueSentence,uniqueFirst,univClause,Formula.realize_imp,
    Formula.realize_inf,omReal,succReal,eqReal,Option.elim]

theorem uniqueSupport : Supported.{u} fun M _ => uniqueFirst (B M) := by
  apply weaken (sentence uniqueSentence ?_)
  · exact fun _ _ _ h => uniqueReal.mp h
  intro A _ E H
  apply uniqueReal.mpr
  intro a d b k ha hd hb hk
  obtain rfl : a = d := extSet H fun x => ⟨ha.2 d hd.1 x,hd.2 a ha.1 x⟩
  exact ⟨rfl,successorUnique H hb hk⟩

def Valid (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  satisfies (B M) choiceAx default →
    ∀ a b s l P R o : ↥M, Omega.leastInductive (B M) a →
      isSuccessorCardinal (B M) a b → construction (B M) a b s l P R o →
      After N M a b l P R

theorem validSupport (law : laws (M := ZFSet.{u}) Vmem N)
    (base : Supported.{u} (ground C N)) : Supported.{u} (Valid N) := by
  have ex : Supported.{u} fun M _ => extensionFacts N M :=
    weaken base fun _ _ _ h => h.2.2.1
  have pr := finitePreserves law ex ∅ (by simp)
  have ext := liftSupport law (FormulaTruth.join closedSupport criterionSupport)
  apply weaken (FormulaTruth.join base (FormulaTruth.join uniqueSupport (FormulaTruth.join pr ext)))
  rintro M _ tr ⟨gr,uniq,pres,lift⟩ ac a b s l P R o ha hb h G gen W _ hw
  obtain ⟨_,d,k,hd,hk,all⟩ := gr.2.2.2 ac
  obtain ⟨rfl,rfl⟩ := uniq a d b k ha hd hb hk
  have pos := h.2.2.2.2.2.1
  have closedP := h.2.2.2.2.2.2.1
  have po := (ExternalGround.groundPoset M tr P R o).mp pos
  have old := all P R o G pos closedP gen W hw
  obtain ⟨U,eu,tu,sub,hg,_⟩ := gr.2.2.1 _ _ o.val G P.property R.property po gen.1
  have uw : U = W := ZFSet.ext fun y => (eu y).trans (hw y).symm
  subst U
  obtain ⟨cl,crit⟩ := lift P R o.val G po gen W hw
  have cw := (pres.2 P R o.val G po gen W hw).2 ac
  obtain ⟨f,hf⟩ := cl.union ⟨G,hg⟩
  have un (z) : z ∈ f.val ↔ ∃ p ∈ G, z ∈ p := by
    constructor
    · intro hz
      obtain ⟨p,hp,k⟩ := (hf ⟨z,tu _ f.property _ hz⟩).mp hz
      exact ⟨p.val,hp,k⟩
    rintro ⟨p,hp,k⟩
    have pw := tu _ hg _ hp
    exact (hf ⟨z,tu _ pw _ k⟩).mpr ⟨⟨p,pw⟩,hp,k⟩
  have j := genericUnion tr h gen un
  exact ⟨old,extensionCH tr tu sub h old crit cw f j.1 j.2,f,un,j⟩

open Specs.JointFoundations.FND02 (inputs)

def test (t : Form (Params Empty)) : TupleForm 7 :=
  Core.choiceAx.relabel Empty.elim |>.imp
    ((Core.omegaSet 0).imp ((Core.successorCardinal 0 1).imp
      ((buildF 0 1 2 3 4 5 6).imp (t.relabel (fun j : Params Empty =>
        j.elim (6 : Fin 7) (fun k => k.elim 4 (fun l => l.elim 5 Empty.elim)))))))

def tested (t : Form (Params Empty)) (M : ZFSet.{u}) [Nonempty ↥M] (v : Fin 7 → ↥M) :=
  satisfies (B M) choiceAx default → Omega.leastInductive (B M) (v 0) →
    isSuccessorCardinal (B M) (v 0) (v 1) →
    construction (B M) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) →
    satisfies (B M) t (inputs (v 4) (v 5) (v 6) default)

theorem testReal (t : Form (Params Empty)) (v : Fin 7 → ↥M) :
    satisfies (B M) (test t) v ↔ tested t M v := by
  let _ := interpret (B M)
  have e : v ∘ (Empty.elim : Empty → Fin 7) = default := funext fun i => i.elim
  have i : v ∘ (fun j : Params Empty =>
      j.elim (6 : Fin 7) (fun k => k.elim 4 (fun l => l.elim 5 Empty.elim))) =
      inputs (v 4) (v 5) (v 6) default := by
    funext j
    rcases j with _|(_|(_|j))
    · rfl
    · rfl
    · rfl
    · exact j.elim
  simp only [Core.satisfies,test,tested,Formula.realize_imp,Formula.realize_relabel,
    omReal,succReal,buildReal,e]
  rw [i]

def Top (C : Atomic.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  satisfies (B M) choiceAx default →
    ∀ a b s l P R o : ↥M, Omega.leastInductive (B M) a →
      isSuccessorCardinal (B M) a b → construction (B M) a b s l P R o →
      forces (B M) C P R Set.univ (default : Empty → ↥M) (parse Core.CH) Fin.elim0 o

theorem topSupport (t : Form (Params Empty))
    (fc : Supported.{u} fun M _ => extensionFacts N M ∧ forcingConclusion C N Core.CH t M)
    (valid : Supported.{u} (Valid N)) : Supported.{u} (Top C) := by
  obtain ⟨S,hz,k⟩ := FormulaTruth.join fc valid
  have testAll := LocalTest.liftTest.{u} S (test t) (by
    intro M g v
    let _ := g.1
    obtain ⟨⟨ex,f⟩,ok⟩ := k M g.2.1 g.2.2.2.1
    apply (testReal t v).mpr
    intro ac ha hb h
    have pos := h.2.2.2.2.2.1
    have po := (ExternalGround.groundPoset M g.2.1 _ _ _).mp pos
    have tf := f (v 4) (v 5) (v 6).val po default (fun i => i.elim)
    apply (tf.1 (v 6)).mpr
    apply (tf.2.2.2 g.2.2.1 (v 6) pos.2.1).mpr
    intro G gen _
    obtain ⟨W,hw,_,inc,_⟩ := ex _ _ _ G (v 4).property (v 5).property po gen.1
    let _ : Nonempty ↥W := ⟨image inc (v 0)⟩
    exact ⟨W,hw,default,fun i => i.elim,(ok ac _ _ _ _ _ _ _ ha hb h G gen W hw).2.1⟩)
  refine ⟨S,hz,?_⟩
  intro M _ tr H ac a b s l P R o ha hb h
  have po := (ExternalGround.groundPoset M tr P R o).mp h.2.2.2.2.2.1
  apply (((k M tr H).1.2 P R o.val po default (fun i => i.elim)).1 o).mp
  exact (testReal t ![a,b,s,l,P,R,o]).mp (testAll.1 M tr H _) ac ha hb h

end External
end CollapseProof

open CollapseProof
theorem collapseCH : collapseCH_type.{u} := by
  obtain ⟨C,N,res,gr,fc⟩ := countableClosure.{u}
  refine ⟨C,N,res,?_,fc⟩
  obtain ⟨t,ht⟩ := fc Core.CH
  have valid := validSupport res.1 gr
  have top := topSupport t ht valid
  apply weaken (FormulaTruth.join gr (FormulaTruth.join buildSupported (FormulaTruth.join top valid)))
  rintro M _ _ ⟨g,build,force,after⟩
  refine ⟨g,?_⟩
  intro ac
  obtain ⟨_,a,b,ha,hb,_⟩ := g.2.2.2 ac
  obtain ⟨s,l,P,R,o,h⟩ := build ac a b ha hb
  exact ⟨a,b,s,l,P,R,o,ha,hb,h,force ac _ _ _ _ _ _ _ ha hb h,after ac _ _ _ _ _ _ _ ha hb h⟩

end JointFoundations.FND02
