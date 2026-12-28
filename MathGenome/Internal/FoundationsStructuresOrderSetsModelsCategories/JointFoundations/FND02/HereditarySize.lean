import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HereditarySize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HLevel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Hereditary Core.ClassRec
open private extSet two unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private subsetBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions

namespace HProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k o a b c d x y f h : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)

structure Data (E : M → M → Prop) (k o : M) : Prop where
  z : modelsZF E
  ac : satisfies E choiceAx default
  hk : isInitial E k
  ho : Omega.leastInductive E o
  lt : E o k
  reg : isCofinality E k k

variable (D : Data E k o)
include D

lemma down (i : injectsInto E a b) (sb : small E k b) : small E k a := by
  obtain ⟨l,hl,lk⟩ := sb
  obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E D.z D.ac a
  refine ⟨m,hm,?_⟩
  rcases (cardinalComparison E D.z a b m l hm hl).1.mp i with u|rfl
  · exact D.hk.1.1 l lk m u
  · exact lk

lemma sub (i : setIncl E a b) (sb : small E k b) : small E k a :=
  down D (inclusionInjection D.z i) sb

lemma omegaSmall : small E k o := by
  obtain ⟨l,⟨hl,_⟩,_⟩ := cardinalExists E D.z D.ac o
  refine ⟨l,hl,?_⟩
  rcases (ordinalComparison E D.z l o hl.1 (ordMember D.hk.1 D.lt)).1 with u|u|u
  · exact D.hk.1.1 o D.lt l u
  · exact u.symm ▸ D.lt
  · have i := inclusionInjection D.z (show setIncl E o o from fun _ h => h)
    exact (hl.2.2 o u (cantorBernstein E D.z o o i i)).elim

lemma pairSmall (p : twoSet E x y a) : small E k a := by
  obtain ⟨z,hz,e⟩ := D.ho.1.1
  obtain ⟨s,hs,n⟩ := D.ho.1.2 z hz
  have ne : s ≠ z := by
    rintro rfl
    exact e s ((n s).mpr (.inr rfl))
  let R (t u : M) := (t = x ∧ u = z) ∨ (t ≠ x ∧ u = s)
  let q : Rel 3 := (Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔
    ((Core.eq v1 (↑₂ 0)).not ⊓ Core.eq v0 (↑₂ 2))
  have spec (t u) : instanceRel E q ![x,z,s] t u ↔ R t u := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,q,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,eqReal,Option.elim]
    rfl
  refine down D (buildInjection D.z a o R q ![x,z,s] spec ?_ ?_ ?_).1 (omegaSmall D)
  · intro t _
    by_cases ht : t = x
    · exact ⟨z,.inl ⟨ht,rfl⟩,fun u hu => hu.elim And.right (fun h => (h.1 ht).elim)⟩
    · exact ⟨s,.inr ⟨ht,rfl⟩,fun u hu => hu.elim (fun h => (ht h.1).elim) And.right⟩
  · rintro t u _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact hz
    · exact hs
  · intro t u v ht hu r l
    unfold R at r l
    have := (p t).mp ht
    have := (p u).mp hu
    grind

lemma unite (hf : graphOn E f a) (sa : small E k a)
    (pieces : ∀ j t, graphValue E f j t → small E k t) :
    ∃ u, (∀ x, E x u ↔ ∃ j t, graphValue E f j t ∧ E x t) ∧ small E k u :=
  (smallUnions E D.z D.ac k o D.hk D.ho (D.hk.1.1 o D.lt) D.reg a f hf sa pieces).2

lemma unions (sa : small E k a) (pieces : ∀ j, E j a → small E k j)
    (hu : ∀ x, E x b ↔ ∃ j, E j a ∧ E x j) : small E k b := by
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E D.z (Core.eq v1 v0 : Rel 0) Fin.elim0 a
    (fun x _ => ⟨x,rfl,fun y hy => Eq.symm (show x = y from hy)⟩)
  change ∀ x y, graphValue E f x y ↔ E x a ∧ x = y at v
  obtain ⟨u,r,s⟩ := unite D hf sa (fun j t h => by
    obtain ⟨hj,rfl⟩ := (v j t).mp h
    exact pieces j hj)
  refine sub D (b := u) ?_ s
  intro t ht
  obtain ⟨j,hj,h⟩ := (hu t).mp ht
  exact (r t).mpr ⟨j,j,(v j j).mpr ⟨hj,rfl⟩,h⟩

lemma joinSmall (sa : small E k a) (sb : small E k b) :
    ∃ c, (∀ t, E t c ↔ E t a ∨ E t b) ∧ small E k c := by
  obtain ⟨p,hp⟩ := two D.z a b
  obtain ⟨u,hu⟩ := unionSet D.z p
  refine ⟨u,?_,unions D (pairSmall D hp) (fun j hj => by
    rcases (hp j).mp hj with rfl|rfl
    · exact sa
    · exact sb) hu⟩
  intro t
  rw [hu]
  constructor
  · rintro ⟨j,hj,ht⟩
    rcases (hp j).mp hj with rfl|rfl
    · exact .inl ht
    · exact .inr ht
  · rintro (ht|ht)
    · exact ⟨a,(hp a).mpr (.inl rfl),ht⟩
    · exact ⟨b,(hp b).mpr (.inr rfl),ht⟩


lemma rangeSmall (hf : graphOn E f a) (sa : small E k a) (r : isRange E f b) :
    small E k b := by
  let p : Rel 1 := exist (Core.eval (some (↑₂ 0)) v2 v0 ⊓ Core.unordered v0 v0 v1)
  have spec (x t) : instanceRel E p (fun _ => f) x t ↔
      ∃ y, graphValue E f x y ∧ twoSet E y y t := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      Core.unordered,univClause,Formula.realize_iff,memReal,Formula.realize_sup,eqReal,
      Option.elim,twoSet]
  have tot (x) (hx : E x a) : ∃! t, instanceRel E p (fun _ => f) x t := by
    simp only [spec]
    obtain ⟨y,hy,l⟩ := hf.1.2 x hx
    obtain ⟨t,ht⟩ := two D.z y y
    refine ⟨t,⟨y,hy,ht⟩,?_⟩
    rintro u ⟨z,hz,hu⟩
    obtain rfl := l z hz
    exact extSet D.z fun i => (hu i).trans (ht i).symm
  obtain ⟨g,⟨hg,v⟩,_⟩ := exactGraph E D.z p (fun _ => f) a tot
  simp only [spec] at v
  obtain ⟨u,hu,s⟩ := unite D hg sa (fun j t h => by
    obtain ⟨_,_,_,q⟩ := (v j t).mp h
    exact pairSmall D q)
  refine sub D (b := u) ?_ s
  intro y hy
  obtain ⟨x,hx⟩ := (r y).mp hy
  obtain ⟨t,ht⟩ := two D.z y y
  exact (hu y).mpr ⟨x,t,(v x t).mpr ⟨(hf.1.1 x).mpr ⟨y,hx⟩,y,hx,ht⟩,
    (ht y).mpr (.inl rfl)⟩

omit D in
lemma tcReal (a b : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.TC a b) v ↔ Core.closureGraph E (v a) (v b) :=
  (TCClause E v a b).trans (closureIff _ _).symm

def good (E : M → M → Prop) (k x : M) :=
  ∃ b, Core.closureGraph E x b ∧ small E k b

lemma covered (tr : transSet E b) (i : setIncl E x b) (s : small E k b) : good E k x := by
  obtain ⟨c,hc,_⟩ := closureExists E D.z x
  exact ⟨c,hc,sub D (((closureIff _ _).mp hc).2 b ⟨tr,i⟩) s⟩

lemma realH (v : α → M) (i j : α) (e : v j = k) :
    satisfies E (Core.memHLevel i j) v ↔ good E k (v i) := by
  let _ := interpret E
  simp only [Core.satisfies,Core.memHLevel,existClause,Formula.realize_inf,Core.unordered,
    univClause,Formula.realize_iff,memReal,Formula.realize_sup,eqReal,Core.bex,
    tcReal,realCard,Option.elim,or_self,e]
  constructor
  · rintro ⟨a,ha,b,hb,l,hl,cl⟩
    obtain ⟨⟨tr,inc⟩,_⟩ := (closureIff _ _).mp hb
    exact covered D tr (tr _ (inc _ ((ha _).mpr rfl))) ⟨l,cl,hl⟩
  · rintro ⟨b,hb,s⟩
    obtain ⟨a,ha⟩ := two D.z (v i) (v i)
    obtain ⟨u,hu,su⟩ := joinSmall D (pairSmall D ha) s
    obtain ⟨⟨tr,inc⟩,_⟩ := (closureIff _ _).mp hb
    have tu : transSet E u := by
      intro t ht z hz
      apply (hu z).mpr
      right
      rcases (hu t).mp ht with h|h
      · rcases (ha t).mp h with rfl|rfl <;> exact inc z hz
      · exact tr t h z hz
    obtain ⟨c,hc,l,cl,hl⟩ := covered D tu (show setIncl E a u from
      fun t h => (hu t).mpr (.inl h)) su
    exact ⟨a,fun t => (ha t).trans (by simp),c,hc,l,hl,cl⟩


lemma sizeOfGood (g : good E k a) : small E k a := by
  obtain ⟨b,hb,s⟩ := g
  exact sub D ((closureIff _ _).mp hb).1.2 s

lemma hereditary (g : good E k a) (e : E x a) : good E k x := by
  obtain ⟨b,hb,s⟩ := g
  obtain ⟨⟨tr,i⟩,_⟩ := (closureIff _ _).mp hb
  exact covered D tr (tr x (i x e)) s

lemma gather (s : small E k a) (g : ∀ x, E x a → good E k x) : good E k a := by
  let p : Rel 0 := Core.TC v1 v0
  have spec (x y) : instanceRel E p Fin.elim0 x y ↔ Core.closureGraph E x y :=
    tcReal (E := E) (some none : Option (Option (Fin 0))) none
      (fun i => i.elim y (fun j => j.elim x Fin.elim0))
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E D.z p Fin.elim0 a (fun x _ => by
    simp only [spec]
    exact closureExists E D.z x)
  simp only [spec] at v
  have pieces (j t) (h : graphValue E f j t) : small E k t := by
    obtain ⟨hj,c⟩ := (v j t).mp h
    obtain ⟨u,cu,su⟩ := g j hj
    rwa [(closureExists E D.z j).unique c cu]
  obtain ⟨u,hu,su⟩ := unite D hf s pieces
  obtain ⟨b,hb,sb⟩ := joinSmall D s su
  refine covered D ?_ (fun t ht => (hb t).mpr (.inl ht)) sb
  intro t ht z hz
  apply (hb z).mpr
  right
  apply (hu z).mpr
  rcases (hb t).mp ht with h|h
  · obtain ⟨r,hr,_⟩ := hf.1.2 t h
    exact ⟨t,r,hr,((closureIff _ _).mp ((v t r).mp hr).2).1.2 z hz⟩
  · obtain ⟨j,r,hr,q⟩ := (hu t).mp h
    exact ⟨j,r,hr,((closureIff _ _).mp ((v j r).mp hr).2).1.1 t q z hz⟩

open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

lemma rankBound {n} (p : Rel n) (v : Fin n → M) (r : Rank.ranks E (instanceRel E p v))
    (g : good E k x) (rx : instanceRel E p v x y) : E y k := by
  obtain ⟨a,ha,s⟩ := g
  obtain ⟨⟨tr,i⟩,_⟩ := (closureIff _ _).mp ha
  obtain ⟨f,⟨hf,val⟩,_⟩ := exactGraph E D.z p v a (fun j _ => r.1 j)
  obtain ⟨b,hb,_⟩ := existsRange E D.z f
  obtain ⟨c,hc⟩ := cut D.z b (fun t => E t k) (Core.mem v0 (some (0 : Fin 1)))
    (fun _ => k) (fun _ => Iff.rfl)
  obtain ⟨l,cl,lk⟩ := sub D (a := c) (fun t ht => ((hc t).mp ht).1)
    (rangeSmall D hf s hb)
  obtain ⟨d,dk,cd⟩ := subsetBound D.z D.ac D.hk.1 D.reg
    (show setIncl E c k from fun t ht => ((hc t).mp ht).2) lk (sizeInjections D.z cl.2.1).1
  have step (j z) (ij : setIncl E j a) (rz : instanceRel E p v j z)
      (ih : ∀ t u, E t j → instanceRel E p v t u → E u k) : E z k := by
    have h := r.2 j z rz
    have od := ordMember D.hk.1 dk
    have zd := (h.2.2.2 d od).mpr fun t ht u hu =>
      cd u ((hc u).mpr ⟨(hb u).mpr ⟨t,(val t u).mpr ⟨ij t ht,hu⟩⟩,ih t u ht hu⟩)
    rcases (ordinalComparison E D.z z d h.1 od).2.2.2.1.mp zd with lt|rfl
    · exact D.hk.1.1 d dk z lt
    · exact dk
  let q : Dom 2 := exist (Core.eval (↑₂ 0) v1 v0 ⊓ (Core.mem v0 (↑₂ 1)).not)
  let Bad (t : M) := ∃ u, graphValue E f t u ∧ ¬ E u k
  obtain ⟨w,hw⟩ := cut D.z a Bad q ![f,k] (fun t => by
    let _ := interpret E
    simp only [Core.satisfies,q,existClause,Formula.realize_inf,realEval,
      Formula.realize_not,memReal,Option.elim]
    rfl)
  apply step x y i rx
  intro t u ht hu
  by_contra bad
  obtain ⟨j,hj,m⟩ := minimalMember D.z w
    ⟨t,(hw t).mpr ⟨i t ht,u,(val t u).mpr ⟨i t ht,hu⟩,bad⟩⟩
  obtain ⟨ja,z,hz,nz⟩ := (hw j).mp hj
  apply nz
  apply step j z (tr j ja) ((val j z).mp hz).2
  intro t u ht hu
  by_contra nu
  have ta := tr j ja t ht
  exact m t ((hw t).mpr ⟨ta,u,(val t u).mpr ⟨ta,hu⟩,nu⟩) ht

lemma level : ∃ h, ∀ x, E x h ↔ good E k x := by
  obtain ⟨p,q,hq⟩ := cumulativeHierarchy.{w}
  have r := hq E D.z Fin.elim0
  obtain ⟨a,ha,_⟩ := r.2.2.1 k D.hk.1
  obtain ⟨h,hh⟩ := cut D.z a (good E k) (Core.memHLevel v0 (some (0 : Fin 1)))
    (fun _ => k) (fun t => realH D _ _ _ rfl)
  refine ⟨h,fun x => (hh x).trans (and_iff_right_of_imp ?_)⟩
  intro g
  obtain ⟨y,hy,_⟩ := r.1.1 x
  exact ((r.2.2.2.1 k a ha).2.2.2.2.2 x y hy).mpr (rankBound D p Fin.elim0 r.1 g hy)


abbrev Part (E : M → M → Prop) (h : M) := {x // E x h}
abbrev ed (E : M → M → Prop) (h : M) (a b : Part E h) := E a.val b.val

variable (Lh : ∀ x, E x h ↔ good E k x)
include Lh

lemma tr : transSet E h := fun a ha x hx =>
  (Lh x).mpr (hereditary D ((Lh a).mp ha) hx)

lemma close (s : small E k a) (i : setIncl E a h) : E a h :=
  (Lh a).mpr (gather D s fun t ht => (Lh t).mp (i t ht))

lemma sm (ha : E a h) : small E k a := sizeOfGood D ((Lh a).mp ha)

lemma pairIn (hx : E x h) (hy : E y h) (p : twoSet E x y a) : E a h := by
  apply close D Lh (pairSmall D p)
  intro t ht
  rcases (p t).mp ht with rfl|rfl
  · exact hx
  · exact hy

lemma absolute : tests E h := by
  refine ⟨deltaZeroAbsolute E _ (fun x y e hy => tr D Lh y hy x e),?_⟩
  intro d α p s hs
  let A := Part (ed E h) d
  let B := Part E d.val
  let u : α → A := fun i => ⟨s i,hs i⟩
  let v : α → B := fun i => ⟨(s i).val,hs i⟩
  let _ := interpret (ed (ed E h) d)
  let _ := interpret (ed E d.val)
  let e : A ≃[L] B :=
    { toFun := fun a => ⟨a.val.val,a.property⟩
      invFun := fun b => ⟨⟨b.val,tr D Lh _ d.property _ b.property⟩,b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun f => nomatch f
      map_rel' := fun _ _ => Iff.rfl }
  exact (setInterpretation (ed E h) d p u).symm.trans
    ((StrongHomClass.realize_formula e p (v := u)).symm.trans (setInterpretation E d.val p v))

variable [Nonempty (Part E h)]

lemma sep {n} (p : Dom n) : satisfies (ed E h) (Core.separation p) default := by
  apply (separationSemantics _ p).mpr
  intro a v
  let q : Dom (n+1) := Core.translate (Core.mem v0 (↑₂ 0)) (Option.map Fin.succ) p
  let w : Fin (n+1) → M := Fin.cons h (Subtype.val ∘ v)
  obtain ⟨b,hb,_⟩ := exactSubset E D.z q w a.val
  have i : setIncl E b a.val := fun t ht => ((hb t).mp ht).1
  refine ⟨⟨b,close D Lh (sub D i (sm D Lh a.property))
    (fun t ht => tr D Lh _ a.property _ (i t ht))⟩,fun t => ?_⟩
  refine (hb t.val).trans (and_congr_right' ?_)
  symm
  exact interpretation E {x | E x h} (Core.mem v0 (↑₂ 0)) (Option.map Fin.succ) p
    (fun i => i.elim t v) (fun i => i.elim t.val w)
    (by intro i; cases i <;> simp [w,Option.elim]) (fun _ => Iff.rfl)

-- Form the ambient family of all witnesses in h and apply object-language Choice.
omit [Nonempty (Part E h)] in
lemma selectBy {n} (q : Dom (n+2)) (w : Fin (n+1) → M) (hw : w 0 = h)
    (R : Part E h → Part E h → Prop)
    (test : ∀ x y, R x y ↔ truth E q (fun j => j.elim y.val (Fin.cons x.val w))) (a : Part E h)
    (tot : ∀ x, ed E h x a → ∃ y, R x y) :
    ∃ f, graphOn E f a.val ∧ ∀ x y, graphValue E f x y →
      ∃ hx : E x h, ∃ hy : E y h, R ⟨x,hx⟩ ⟨y,hy⟩ := by
  let P (x y : M) := truth E q (fun j => j.elim y (Fin.cons x w))
  let β := Option (Option (Option (Fin (n+1))))
  let i : β := some (↑₂ 0)
  let u : Option (Fin (n+2)) → β :=
    fun j => j.elim v0 (Fin.cons v2 (fun t => some (↑₂ t)))
  let F : Rel (n+1) := univ ((Core.mem v0 v1).iff (Core.mem v0 i ⊓ Formula.relabel u q))
  have spec (x b) : instanceRel E F w x b ↔ ∀ y, E y b ↔ E y h ∧ P x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,univClause,Formula.realize_iff,
      Formula.realize_inf,memReal,Option.elim,Formula.realize_relabel,i,hw]
    apply forall_congr'
    intro y
    apply iff_congr Iff.rfl
    apply and_congr Iff.rfl
    unfold P truth
    apply iff_of_eq
    congr 1
    funext j
    cases j with
    | none => rfl
    | some t => cases t using Fin.cases <;> simp [u,Option.elim]
  have single (x) (_ : E x a.val) : ∃! b, instanceRel E F w x b := by
    simp only [spec]
    exact exactSubset E D.z q (Fin.cons x w) h
  obtain ⟨g,⟨hg,val⟩,_⟩ := exactGraph E D.z F w a.val single
  simp only [spec] at val
  have ne (x) (hx : E x a.val) (b) (hb : graphValue E g x b) : ∃ y, E y b := by
    obtain ⟨y,hy⟩ := tot ⟨x,tr D Lh _ a.property _ hx⟩ hx
    exact ⟨y.val,(((val x b).mp hb).2 _).mpr ⟨y.property,(test _ _).mp hy⟩⟩
  obtain ⟨f,hf,c⟩ := (choiceSemantics E).mp D.ac _ _ ⟨hg,ne⟩
  refine ⟨f,hf,fun x y hy => ?_⟩
  have hx := (hf.1.1 x).mpr ⟨y,hy⟩
  obtain ⟨b,hb,_⟩ := hg.1.2 x hx
  obtain ⟨z,hz,hf'⟩ := c x hx b hb
  obtain rfl := (hf.1.2 x hx).unique hy hf'
  obtain ⟨yh,py⟩ := (((val x b).mp hb).2 _).mp hz
  exact ⟨tr D Lh _ a.property _ hx,yh,(test _ _).mpr py⟩

lemma select {n} (p : Rel n) (v : Fin n → Part E h) (a : Part E h)
    (tot : ∀ x, ed E h x a → ∃ y, instanceRel (ed E h) p v x y) :
    ∃ f, graphOn E f a.val ∧ ∀ x y, graphValue E f x y →
      ∃ hx : E x h, ∃ hy : E y h, instanceRel (ed E h) p v ⟨x,hx⟩ ⟨y,hy⟩ := by
  let r : Option (Option (Fin n)) → Option (Fin (n+2)) :=
    fun j => j.elim v0 (fun l => some (l.elim 0 (fun t => t.succ.succ)))
  let q : Dom (n+2) := Core.translate (Core.mem v0 (↑₂ 1)) r p
  let w : Fin (n+1) → M := Fin.cons h (Subtype.val ∘ v)
  let P (x y : M) := truth E q (fun j => j.elim y (Fin.cons x w))
  have test (x y : Part E h) : instanceRel (ed E h) p v x y ↔ P x.val y.val :=
    interpretation E {x | E x h} (Core.mem v0 (↑₂ 1)) r p
      (fun j => j.elim y (fun l => l.elim x v)) (fun j => j.elim y.val (Fin.cons x.val w))
      (by intro j; rcases j with (_|_|t) <;> simp [r,w,Option.elim]) (fun _ => Iff.rfl)
  exact selectBy D Lh q w rfl _ test a tot

omit [Nonempty (Part E h)] in
lemma collectBy {n} (q : Dom (n+2)) (w : Fin (n+1) → M) (hw : w 0 = h)
    (R : Part E h → Part E h → Prop)
    (test : ∀ x y, R x y ↔ truth E q (fun j => j.elim y.val (Fin.cons x.val w))) (a : Part E h)
    (tot : ∀ x, ed E h x a → ∃ y, R x y) :
    ∃ b : Part E h, (∀ x, ed E h x a → ∃ y, ed E h y b ∧ R x y) ∧
      ∀ y, ed E h y b → ∃ x, ed E h x a ∧ R x y := by
  obtain ⟨f,hf,val⟩ := selectBy D Lh q w hw R test a tot
  obtain ⟨b,hb,_⟩ := existsRange E D.z f
  have bh := close D Lh (rangeSmall D hf (sm D Lh a.property) hb) (by
    intro y hy
    obtain ⟨x,hx⟩ := (hb y).mp hy
    obtain ⟨_,yh,_⟩ := val x y hx
    exact yh)
  refine ⟨⟨b,bh⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,_⟩ := hf.1.2 x.val hx
    obtain ⟨_,yh,t⟩ := val _ _ hy
    exact ⟨⟨y,yh⟩,(hb _).mpr ⟨_,hy⟩,t⟩
  · intro y hy
    obtain ⟨x,hx⟩ := (hb y.val).mp hy
    obtain ⟨xh,_,t⟩ := val _ _ hx
    exact ⟨⟨x,xh⟩,(hf.1.1 x).mpr ⟨_,hx⟩,t⟩


lemma collect {n} (p : Rel n) (v : Fin n → Part E h) (a : Part E h)
    (tot : ∀ x, ed E h x a → ∃ y, instanceRel (ed E h) p v x y) :
    ∃ b : Part E h, (∀ x, ed E h x a → ∃ y, ed E h y b ∧ instanceRel (ed E h) p v x y) ∧
      ∀ y, ed E h y b → ∃ x, ed E h x a ∧ instanceRel (ed E h) p v x y := by
  let r : Option (Option (Fin n)) → Option (Fin (n+2)) :=
    fun j => j.elim v0 (fun l => some (l.elim 0 (fun t => t.succ.succ)))
  let q : Dom (n+2) := Core.translate (Core.mem v0 (↑₂ 1)) r p
  let w : Fin (n+1) → M := Fin.cons h (Subtype.val ∘ v)
  let P (x y : M) := truth E q (fun j => j.elim y (Fin.cons x w))
  have test (x y : Part E h) : instanceRel (ed E h) p v x y ↔ P x.val y.val :=
    interpretation E {x | E x h} (Core.mem v0 (↑₂ 1)) r p
      (fun j => j.elim y (fun l => l.elim x v)) (fun j => j.elim y.val (Fin.cons x.val w))
      (by intro j; rcases j with (_|_|t) <;> simp [r,w,Option.elim]) (fun _ => Iff.rfl)
  exact collectBy D Lh q w rfl _ test a tot

omit Lh [Nonempty (Part E h)] in
lemma graphSmall (hf : graphOn E f a) (sa : small E k a) : small E k f := by
  let p : Rel 0 := exist (Core.pair v1 v0 v2)
  let R (z x : M) := ∃ y, kuratowski E x y z
  have spec (z x) : instanceRel E p Fin.elim0 z x ↔ R z x := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,existClause]
    apply exists_congr
    intro y
    exact (graphFormulas E (fun i : Option (Option (Option (Fin 0))) =>
      i.elim y (fun j => j.elim x (fun t => t.elim z Fin.elim0))) v1 v0 v2).1
  refine down D (buildInjection D.z f a R p Fin.elim0 spec ?_ ?_ ?_).1 sa
  · intro z hz
    obtain ⟨x,_,y,q⟩ := hf.2 z hz
    refine ⟨x,⟨y,q⟩,?_⟩
    rintro t ⟨u,r⟩
    exact ((pairEquality E D.z _ _ _ _ _ _ r q).mp rfl).1
  · rintro z x hz ⟨y,q⟩
    exact (hf.1.1 x).mpr ⟨y,z,hz,q⟩
  · rintro z t x hz ht ⟨y,q⟩ ⟨u,r⟩
    have hx := (hf.1.1 x).mpr ⟨y,z,hz,q⟩
    exact (pairEquality E D.z _ _ _ _ _ _ q r).mpr
      ⟨rfl,(hf.1.2 x hx).unique ⟨z,hz,q⟩ ⟨t,ht,r⟩⟩

omit [Nonempty (Part E h)] in
lemma twoIff (x y a : Part E h) :
    twoSet (ed E h) x y a ↔ twoSet E x.val y.val a.val := by
  constructor
  · intro p t
    constructor
    · intro ht
      exact ((p ⟨t,tr D Lh _ a.property _ ht⟩).mp ht).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (p x).mpr (.inl rfl)
      · exact (p y).mpr (.inr rfl)
  · intro p t
    exact (p t.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

omit [Nonempty (Part E h)] in
lemma pairIff (x y a : Part E h) :
    kuratowski (ed E h) x y a ↔ kuratowski E x.val y.val a.val := by
  constructor
  · rintro ⟨s,hs,t,ht,u⟩
    exact ⟨_,(twoIff D Lh _ _ _).mp hs,_,(twoIff D Lh _ _ _).mp ht,
      (twoIff D Lh _ _ _).mp u⟩
  · rintro ⟨s,hs,t,ht,u⟩
    let b : Part E h := ⟨s,pairIn D Lh x.property x.property hs⟩
    let c : Part E h := ⟨t,pairIn D Lh x.property y.property ht⟩
    exact ⟨b,(twoIff D Lh _ _ b).mpr hs,c,(twoIff D Lh _ _ c).mpr ht,
      (twoIff D Lh b c a).mpr u⟩

omit [Nonempty (Part E h)] in
lemma valueIff (f x y : Part E h) :
    graphValue (ed E h) f x y ↔ graphValue E f.val x.val y.val := by
  constructor
  · rintro ⟨z,hz,q⟩
    exact ⟨z.val,hz,(pairIff D Lh _ _ _).mp q⟩
  · rintro ⟨z,hz,q⟩
    exact ⟨⟨z,tr D Lh _ f.property _ hz⟩,hz,(pairIff D Lh _ _ _).mpr q⟩

lemma choice : satisfies (ed E h) Core.choiceAx default := by
  apply (choiceSemantics _).mpr
  rintro a g ⟨hg,ne⟩
  let p : Rel 1 := exist (Core.eval (some (↑₂ 0)) v2 v0 ⊓ Core.mem v1 v0)
  let v : Fin 1 → Part E h := fun _ => g
  have spec (x y) : instanceRel (ed E h) p v x y ↔
      ∃ b, graphValue (ed E h) g x b ∧ ed E h y b := by
    let _ := interpret (ed E h)
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      memReal,Option.elim,v]
  have tot (x) (hx : ed E h x a) : ∃ y, instanceRel (ed E h) p v x y := by
    obtain ⟨b,hb,_⟩ := hg.1.2 x hx
    obtain ⟨y,hy⟩ := ne x hx b hb
    exact ⟨y,(spec _ _).mpr ⟨b,hb,hy⟩⟩
  obtain ⟨f,hf,vals⟩ := select D Lh p v a tot
  have entries (z) (hz : E z f) : ∃ x y : Part E h, ed E h x a ∧
      kuratowski E x.val y.val z := by
    obtain ⟨x,hx,y,q⟩ := hf.2 z hz
    obtain ⟨xh,yh,_⟩ := vals x y ⟨z,hz,q⟩
    exact ⟨⟨x,xh⟩,⟨y,yh⟩,hx,q⟩
  have fh := close D Lh (graphSmall D hf (sm D Lh a.property)) (by
    intro z hz
    obtain ⟨x,y,_,s,hs,t,ht,u⟩ := entries z hz
    exact pairIn D Lh (pairIn D Lh x.property x.property hs)
      (pairIn D Lh x.property y.property ht) u)
  let F : Part E h := ⟨f,fh⟩
  have single (x) (hx : ed E h x a) : ∃! y, graphValue (ed E h) F x y := by
    obtain ⟨y,hy,l⟩ := hf.1.2 x.val hx
    obtain ⟨_,yh,_⟩ := vals _ _ hy
    exact ⟨⟨y,yh⟩,(valueIff D Lh F x _).mpr hy,fun t ht =>
      Subtype.ext (l _ ((valueIff D Lh _ _ _).mp ht))⟩
  refine ⟨F,⟨⟨fun x => ⟨fun hx => (single x hx).exists,?_⟩,single⟩,?_⟩,?_⟩
  · rintro ⟨y,hy⟩
    exact (hf.1.1 x.val).mpr ⟨_,(valueIff D Lh _ _ _).mp hy⟩
  · intro z hz
    obtain ⟨x,y,hx,q⟩ := entries z.val hz
    exact ⟨x,hx,y,(pairIff D Lh x y z).mpr q⟩
  · intro x hx b hb
    obtain ⟨y,hy,_⟩ := single x hx
    obtain ⟨_,_,t⟩ := vals _ _ ((valueIff D Lh _ _ _).mp hy)
    obtain ⟨c,hc,yc⟩ := (spec x y).mp t
    obtain rfl := (hg.1.2 x hx).unique hb hc
    exact ⟨y,yc,hy⟩


lemma model (oh : E o h) : modelsMinus (ed E h) := by
  have T := tr D Lh
  obtain ⟨z,hz,empty⟩ := D.ho.1.1
  let O : Part E h := ⟨o,oh⟩
  let Z : Part E h := ⟨z,T o oh z hz⟩
  refine ⟨(extensionalitySemantics _).mpr ?_,(emptySetSemantics _).mpr
    ⟨Z,fun t => empty t.val⟩,(pairingSemantics _).mpr ?_,(unionSemantics _).mpr ?_,
    (infinitySemantics _).mpr ?_,(foundationSemantics _).mpr ?_,choice D Lh,
    fun p => sep D Lh p,?_,?_⟩
  · intro a b eq
    apply Subtype.ext
    apply extSet D.z
    intro t
    exact ⟨fun ht => (eq ⟨t,T _ a.property _ ht⟩).mp ht,
      fun ht => (eq ⟨t,T _ b.property _ ht⟩).mpr ht⟩
  · intro a b
    obtain ⟨c,hc⟩ := two D.z a.val b.val
    exact ⟨⟨c,pairIn D Lh a.property b.property hc⟩,(twoIff D Lh a b _).mpr hc⟩
  · intro a
    obtain ⟨b,hb⟩ := unionSet D.z a.val
    have sb := unions D (sm D Lh a.property)
      (fun j hj => sm D Lh (T _ a.property _ hj)) hb
    have bh := close D Lh sb (by
      intro t ht
      obtain ⟨u,hu,e⟩ := (hb t).mp ht
      exact T u (T _ a.property _ hu) t e)
    refine ⟨⟨b,bh⟩,fun t => (hb t.val).trans ?_⟩
    constructor
    · rintro ⟨u,hu,e⟩
      exact ⟨⟨u,T _ a.property _ hu⟩,hu,e⟩
    · rintro ⟨u,hu,e⟩
      exact ⟨u.val,hu,e⟩
  · refine ⟨O,⟨Z,hz,fun t => empty t.val⟩,?_⟩
    intro t ht
    obtain ⟨u,hu,n⟩ := D.ho.1.2 t.val ht
    exact ⟨⟨u,T _ oh _ hu⟩,hu,fun s =>
      (n s.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  · rintro a ⟨x,hx⟩
    obtain ⟨t,ht,m⟩ := minimalMember D.z a.val ⟨x.val,hx⟩
    exact ⟨⟨t,T _ a.property _ ht⟩,ht,fun y hy ya => m _ ya hy⟩
  · intro n p
    apply (replacementSemantics _ p).mpr
    intro a v total
    obtain ⟨b,c,r⟩ := collect D Lh p v a (fun x hx => (total x hx).exists)
    refine ⟨b,fun y => ⟨r y,?_⟩⟩
    rintro ⟨x,hx,hy⟩
    obtain ⟨t,ht,e⟩ := c x hx
    rwa [(total x hx).unique hy e]
  · intro n p v a total
    obtain ⟨b,c,_⟩ := collect D Lh p v a total
    exact ⟨b,c⟩

omit [Nonempty (Part E h)] in
lemma levelReal (v : α → M) (t z : α) (e : v t = k) :
    satisfies E (Core.hLevel t z) v ↔ v z = h := by
  let _ := interpret E
  simp only [Core.satisfies,Core.hLevel,univClause,Formula.realize_iff,memReal,Option.elim]
  have test (x : M) := realH D (fun i : Option α => i.elim x v) none (some t) e
  constructor
  · intro p
    exact extSet D.z fun x => ((p x).trans (test x)).trans (Lh x).symm
  · intro hz x
    rw [hz]
    exact (Lh x).trans (test x).symm

omit Lh [Nonempty (Part E h)] in
lemma goodIff (c : Core.closureGraph E x b) : good E k x ↔ small E k b := by
  refine ⟨?_,fun s => ⟨b,c,s⟩⟩
  rintro ⟨a,ha,s⟩
  rwa [(closureExists E D.z x).unique c ha]

end HProof
open HProof

theorem hereditarySize : Specs.JointFoundations.FND02.hereditarySize_type.{w} := by
  intro M _ E H ac k o hk ho ok reg
  let D : Data E k o := ⟨H,ac,hk,ho,ok,reg⟩
  obtain ⟨h,Lh⟩ := level D
  have oh := (Lh o).mpr (covered D (ordMember hk.1 ok).1 (fun _ e => e) (omegaSmall D))
  exact ⟨fun s x t e b c => (realH D s x t e).trans (goodIff D c),
    h,fun s t z e => levelReal D Lh s t z e,
    fun x b c => (Lh x).trans (goodIff D c),
    fun p v r x _ hx => rankBound D p v r ((Lh x).mp hx),
    tr D Lh,fun _ => close D Lh,oh,fun _ => model D Lh oh,absolute D Lh⟩

end JointFoundations.FND02


namespace JointFoundations.FND02
open Core Core.Hereditary Core.ClassRec Core.Truth Codes HProof
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
namespace HProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k o h : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))

def changeForm (s i j x y d v : α) : Form α :=
  (Core.eq d i ⊓ Core.eq v x) ⊔ ((Core.eq d i).not ⊓
    ((Core.eq d j ⊓ Core.eq v y) ⊔ ((Core.eq d j).not ⊓ Core.eval s d v)))

lemma changeReal (s i j x y d v : α) (w : α → M) :
    @Formula.Realize L M (interpret E) α (changeForm s i j x y d v) w ↔
      change E (w s) (w i) (w j) (w x) (w y) (w d) (w v) := by
  let _ := interpret E
  simp only [changeForm,change,Formula.realize_sup,Formula.realize_inf,Formula.realize_not,
    eqReal,realEval,ne_eq]

def matrixForm (P : Programs) (o h e c s i j x y : α) : Form α :=
  exist ((functionGraph v0 (u1 o) ⊓ univ (univ
    ((Core.eval v2 v1 v0).iff (Core.mem v1 (u2 (u1 o)) ⊓
      changeForm (u2 (u1 s)) (u2 (u1 i)) (u2 (u1 j)) (u2 (u1 x)) (u2 (u1 y)) v1 v0)))) ⊓
    Formula.relabel ![u1 h,u1 e,u1 h,u1 c,v0] (satisfaction P false 0 1 2 3 4))

lemma matrixReal (P : Programs) (o h e c s i j x y : α) (w : α → M) :
    satisfies E (matrixForm P o h e c s i j x y) w ↔
    matrix E P (w o) (w h) (w e) (w c) (w s) (w i) (w j) (w x) (w y) := by
  let _ := interpret E
  simp only [Core.satisfies,matrixForm,existClause,Formula.realize_inf,univClause,
    Formula.realize_iff,realEval,realGraph,memReal,changeReal,Option.elim,
    Formula.realize_relabel,matrix,updated,TrueAt]
  refine exists_congr fun t => and_congr Iff.rfl ?_
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

variable (D : Data E k o)
include D

lemma updateExists {s x y : M} (hs : Omega.finiteSeq E h o s) (i j : M)
    (hx : E x h) (hy : E y h) :
    ∃ t, updated E o s i j x y t ∧ Omega.finiteSeq E h o t := by
  let p : Rel 5 := changeForm (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0
  let w := ![s,i,j,x,y]
  have spec (d v) : instanceRel E p w d v ↔ change E s i j x y d v :=
    changeReal (E := E) (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0
      (fun l : Option (Option (Fin 5)) => l.elim v (fun m => m.elim d w))
  have total (d) (hd : E d o) : ∃! v, instanceRel E p w d v := by
    simp only [spec,change]
    by_cases hi : d = i
    · simp [hi]
    by_cases hj : d = j
    · subst j; simp [hi]
    simpa [hi,hj] using hs.1.1.2 d hd
  obtain ⟨t,⟨ht,r⟩,_⟩ := exactGraph E D.z p w o total
  simp only [spec] at r
  refine ⟨t,⟨ht,r⟩,ht,fun d v hv => ?_⟩
  rcases ((r d v).mp hv).2 with ⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,g⟩⟩
  · exact hx
  · exact hy
  · exact hs.2 _ _ g

lemma levelGood (l : levelAt E k h) : ∀ x, E x h ↔ good E k x := by
  intro x
  obtain ⟨b,hb,_⟩ := closureExists E D.z x
  exact (l x b hb).trans (goodIff D hb).symm

lemma omegaIn (l : ∀ x, E x h ↔ good E k x) : E o h :=
  (l o).mpr (covered D (ordMember D.hk.1 D.lt).1 (fun _ e => e) (omegaSmall D))
end HProof

theorem codedSchemes : Specs.JointFoundations.FND02.codedSchemes_type.{w} := by
  intro M _ E z ac k o hk ho ok reg h lev A P laws rep
  let D : Data E k o := ⟨z,ac,hk,ho,ok,reg⟩
  have l := levelGood D lev
  have oh := omegaIn D l
  let : Nonempty (Part E h) := ⟨⟨o,oh⟩⟩
  obtain ⟨e,he,memE,_⟩ := setSatGuard E z o ho A P laws rep h (fun v => v o oh)
  refine ⟨e,he,memE,?_⟩
  intro c hc s hs i j
  refine ⟨fun x y => updateExists D hs i.val j.val,?_⟩
  intro a ha
  constructor
  · let p : Dom 6 := matrixForm P (some 0) (some 1) (some 2) (some 3) (some 4)
      (some 5) (some 5) none none
    let w := ![o,h,e,c.val,s,i.val]
    obtain ⟨b,hb,_⟩ := exactSubset E z p w a
    have inc : setIncl E b a := fun x hx => ((hb x).mp hx).1
    refine ⟨b,close D l (sub D inc (sm D l ha)) (fun x hx => tr D l _ ha _ (inc x hx)),
      fun x => (hb x).trans (and_congr_right' ?_)⟩
    exact matrixReal P (some 0) (some 1) (some 2) (some 3) (some 4)
      (some 5) (some 5) none none (fun u : Option (Fin 6) => u.elim x w)
  let R := matrix E P o h e c.val s i.val j.val
  let q : Dom 8 := matrixForm P (some 2) (some 1) (some 3) (some 4)
    (some 5) (some 6) (some 7) (some 0) none
  let w := ![h,o,e,c.val,s,i.val,j.val]
  have test (x y : Part E h) : R x.val y.val ↔
      truth E q (fun u => u.elim y.val (Fin.cons x.val w)) :=
    (matrixReal (E := E) P (some 2) (some 1) (some 3) (some 4)
      (some 5) (some 6) (some 7) (some 0) none
      (fun u : Option (Fin 8) => u.elim y.val (Fin.cons x.val w))).symm
  have get (tot : ∀ x, E x a → ∃ y, E y h ∧ R x y) :=
    collectBy D l (n := 6) q w rfl (fun x y => R x.val y.val) test ⟨a,ha⟩
      (fun x hx => by
        obtain ⟨y,hy,r⟩ := tot x.val hx
        exact ⟨⟨y,hy⟩,r⟩)
  constructor
  · intro tot
    obtain ⟨b,f,_⟩ := get tot
    refine ⟨b.val,b.property,fun x hx => ?_⟩
    obtain ⟨y,hy,r⟩ := f ⟨x,tr D l _ ha _ hx⟩ hx
    exact ⟨y.val,hy,r⟩
  · intro tot
    obtain ⟨b,f,g⟩ := get fun x hx => (tot x hx).exists
    refine ⟨b.val,b.property,fun y => ⟨fun hy => ?_,?_⟩⟩
    · have yh := tr D l _ b.property _ hy
      obtain ⟨x,hx,r⟩ := g ⟨y,yh⟩ hy
      exact ⟨yh,x.val,hx,r⟩
    · rintro ⟨yh,x,hx,r⟩
      obtain ⟨u,hu,ru⟩ := f ⟨x,tr D l _ ha _ hx⟩ hx
      rwa [(tot x hx).unique ⟨yh,r⟩ ⟨u.property,ru⟩]

namespace HProof
open Core.Omega
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k o h x y z : M}
variable (D : Data E k o) (l : ∀ x, E x h ↔ good E k x)
include D l

lemma kp (hx : E x h) (hy : E y h) (p : kuratowski E x y z) : E z h := by
  obtain ⟨a,u,b,v,w⟩ := p
  exact pairIn D l (pairIn D l hx hx u) (pairIn D l hx hy v) w

lemma components (hz : E z h) (p : kuratowski E x y z) : E x h ∧ E y h := by
  obtain ⟨a,_,b,v,w⟩ := p
  have bh := tr D l _ hz b ((w b).mpr (.inr rfl))
  exact ⟨tr D l _ bh x ((v x).mpr (.inl rfl)),tr D l _ bh y ((v y).mpr (.inr rfl))⟩

lemma values {f : M} (hf : E f h) (v : graphValue E f x y) : E x h ∧ E y h := by
  obtain ⟨z,hz,p⟩ := v
  exact components D l (tr D l _ hf z hz) p

lemma seqIn {m n s : M} (hm : E m h) (hn : E n h) (u : finiteSeq E m n s) : E s h := by
  apply close D l (graphSmall D u.1 (sm D l hn))
  intro z hz
  obtain ⟨i,hi,y,p⟩ := u.1.2 z hz
  exact kp D l (tr D l _ hn _ hi) (tr D l _ hm _ (u.2 i y ⟨z,hz,p⟩)) p

local notation "S" => H E h
local notation "R" => edge E h

lemma seqAbs (m n s : S) : finiteSeq R m n s ↔ finiteSeq E m.val n.val s.val := by
  have T := tr D l
  constructor
  · intro u
    have single (x) (hx : E x n.val) : ∃! y, graphValue E s.val x y := by
      let i : S := ⟨x,T _ n.property _ hx⟩
      obtain ⟨y,hy,uniq⟩ := u.1.1.2 i hx
      refine ⟨y.val,(valueIff D l s i y).mp hy,fun v hv => ?_⟩
      let w : S := ⟨v,(values D l s.property hv).2⟩
      exact congrArg Subtype.val (uniq w ((valueIff D l s i w).mpr hv))
    refine ⟨⟨⟨fun x => ⟨fun hx => (single x hx).exists,?_⟩,single⟩,?_⟩,?_⟩
    · rintro ⟨y,hy⟩
      obtain ⟨hx,yh⟩ := values D l s.property hy
      exact (u.1.1.1 ⟨x,hx⟩).mpr ⟨⟨y,yh⟩,(valueIff D l _ _ _).mpr hy⟩
    · intro z hz
      obtain ⟨x,hx,y,p⟩ := u.1.2 ⟨z,T _ s.property _ hz⟩ hz
      exact ⟨x.val,hx,y.val,(pairIff D l _ _ _).mp p⟩
    · intro x y hy
      obtain ⟨hx,yh⟩ := values D l s.property hy
      exact u.2 ⟨x,hx⟩ ⟨y,yh⟩ ((valueIff D l _ _ _).mpr hy)
  · intro u
    have single (x : S) (hx : R x n) : ∃! y, graphValue R s x y := by
      obtain ⟨y,hy,uniq⟩ := u.1.1.2 x.val hx
      exact ⟨⟨y,(values D l s.property hy).2⟩,(valueIff D l _ _ _).mpr hy,
        fun v hv => Subtype.ext (uniq _ ((valueIff D l _ _ _).mp hv))⟩
    refine ⟨⟨⟨fun x => ⟨fun hx => (single x hx).exists,?_⟩,single⟩,?_⟩,?_⟩
    · rintro ⟨y,hy⟩
      exact (u.1.1.1 x.val).mpr ⟨y.val,(valueIff D l _ _ _).mp hy⟩
    · intro z hz
      obtain ⟨x,hx,y,p⟩ := u.1.2 z.val hz
      obtain ⟨xh,yh⟩ := components D l z.property p
      exact ⟨⟨x,xh⟩,hx,⟨y,yh⟩,(pairIff D l _ _ _).mpr p⟩
    · exact fun x y hy => u.2 _ _ ((valueIff D l _ _ _).mp hy)

lemma keyAbs (c s u z : S) : Key R c s u z ↔ Key E c.val s.val u.val z.val := by
  constructor
  · rintro ⟨p,hp,hz⟩
    exact ⟨p.val,(pairIff D l _ _ _).mp hp,(pairIff D l _ _ _).mp hz⟩
  · rintro ⟨p,hp,hz⟩
    exact ⟨⟨p,kp D l s.property u.property hp⟩,(pairIff D l _ _ _).mpr hp,
      (pairIff D l _ _ _).mpr hz⟩

lemma holdsAbs (r c s u : S) : Holds R r c s u ↔ Holds E r.val c.val s.val u.val := by
  constructor
  · rintro ⟨z,hz,p⟩
    exact ⟨z.val,hz,(keyAbs D l _ _ _ _).mp p⟩
  · rintro ⟨z,hz,p⟩
    exact ⟨⟨z,tr D l _ r.property _ hz⟩,hz,(keyAbs D l _ _ _ _).mpr p⟩

lemma lastIn {r c s u : M} (rh : E r h) (p : Holds E r c s u) : E u h := by
  obtain ⟨z,hz,w,a,b⟩ := p
  exact (components D l (components D l (tr D l _ rh _ hz) b).2 a).2

lemma appendAbs (u n y g : S) : appended R u n y g ↔ appended E u.val n.val y.val g.val := by
  constructor
  · intro p z
    constructor
    · intro hz
      let w : S := ⟨z,tr D l _ g.property _ hz⟩
      exact ((p w).mp hz).imp_right (pairIff D l _ _ _).mp
    · rintro (hz|q)
      · exact (p ⟨z,tr D l _ u.property _ hz⟩).mpr (.inl hz)
      · exact (p ⟨z,kp D l n.property y.property q⟩).mpr (.inr ((pairIff D l _ _ _).mpr q))
  · exact fun p z => (p z.val).trans (or_congr Iff.rfl (pairIff D l _ _ _).symm)

variable (oh : E o h) (A : Machine E o)
local notation "N" => Num E o
local notation "F" => numbers (tr D l) oh
local notation "B" => localMachine (tr D l) oh A

lemma exNum {p : Num R ⟨o,oh⟩ → Prop} {q : N → Prop}
    (eq : ∀ i, p (F i) ↔ q i) : (∃ i, p i) ↔ ∃ i, q i :=
  ⟨fun ⟨i,u⟩ => ⟨(F).symm i,(eq _).mp u⟩,fun ⟨i,u⟩ => ⟨F i,(eq _).mpr u⟩⟩

lemma acceptsAbs (b : Bool) (n c : N) :
    (B).accepts b (F n) (F c) ↔ A.accepts b n c :=
  and_congr (F).injective.eq_iff (and_congr Iff.rfl (or_congr Iff.rfl (F).injective.eq_iff))

lemma readAbs (s u v : S) (x : N) :
    readVar B s u (F x) v ↔ readVar A s.val u.val x v.val := by
  unfold readVar
  apply exNum D l oh
  intro i
  exact or_congr (and_congr (F).injective.eq_iff (valueIff D l _ _ _))
    (and_congr (F).injective.eq_iff (valueIff D l _ _ _))

lemma readIn (s u : S) (x : N) (v : M) (p : readVar A s.val u.val x v) : E v h := by
  obtain ⟨i,⟨_,g⟩|⟨_,g⟩⟩ := p
  · exact (values D l s.property g).2
  · exact (values D l u.property g).2

lemma branchAbs (m e a r : S) (n : N) (s u : S) (t x y : N) :
    Branch B m e a r (F n) s u (F t) (F x) (F y) ↔
    Branch A m.val e.val a.val r.val n s.val u.val t x y := by
  have tag (i : ℕ) : F t = (B).ops.num i ↔ t = A.ops.num i := by
    have numEq : (B).ops.num i = F (A.ops.num i) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change (B).ops.succ ((B).ops.num i) = _
        rw [ih]
        rfl
    rw [numEq,(F).injective.eq_iff]
  unfold Branch
  refine or_congr ?_ (or_congr (and_congr (tag 2) ?_) (or_congr
    (and_congr (tag 3) (imp_congr (holdsAbs D l _ _ _ _) (holdsAbs D l _ _ _ _)))
    (and_congr (tag 4) ?_)))
  · constructor
    · rintro ⟨v,w,hv,hw,g⟩
      refine ⟨v.val,w.val,(readAbs D l oh A _ _ _ _).mp hv,
        (readAbs D l oh A _ _ _ _).mp hw,?_⟩
      exact (or_congr (and_congr (tag 0) Subtype.ext_iff)
        (and_congr (tag 1) (valueIff D l e v w))).mp g
    · rintro ⟨v,w,hv,hw,g⟩
      let V : S := ⟨v,readIn D l A s u x v hv⟩
      let W : S := ⟨w,readIn D l A s u y w hw⟩
      exact ⟨V,W,(readAbs D l oh A _ _ _ _).mpr hv,(readAbs D l oh A _ _ _ _).mpr hw,
        (or_congr (and_congr (tag 0) Subtype.ext_iff)
          (and_congr (tag 1) (valueIff D l e V W))).mpr g⟩
  · constructor
    · rintro ⟨v,hv,g⟩
      exact ⟨v.val,hv,(readAbs D l oh A _ _ _ _).mp g⟩
    · rintro ⟨v,hv,g⟩
      exact ⟨⟨v,tr D l _ a.property _ hv⟩,hv,(readAbs D l oh A _ _ _ _).mpr g⟩
  · constructor
    · intro p v hv
      obtain ⟨g,hg,q⟩ := p ⟨v,tr D l _ m.property _ hv⟩ hv
      exact ⟨g.val,(appendAbs D l _ _ _ _).mp hg,(holdsAbs D l _ _ _ _).mp q⟩
    · intro p v hv
      obtain ⟨g,hg,q⟩ := p v.val hv
      exact ⟨⟨g,lastIn D l r.property q⟩,(appendAbs D l _ _ _ _).mpr hg,
        (holdsAbs D l _ _ _ _).mpr q⟩

lemma stepAbs (m e a r : S) (n c : N) (s u : S) :
    Truth.Step B m e a r (F n) (F c) s u ↔
    Truth.Step A m.val e.val a.val r.val n c s.val u.val := by
  unfold Truth.Step
  refine exNum D l oh fun t => exNum D l oh fun x => exNum D l oh fun y => ?_
  exact and_congr ((F).injective.eq_iff (a := A.ops.mkNode t x y) (b := c))
    (branchAbs D l oh A m e a r n s u t x y)

lemma rowsAbs (b : Bool) (m e a r z : S) :
    Rows B b m e a (fun _ => True) r z ↔
    Rows A b m.val e.val a.val (fun _ => True) r.val z.val := by
  unfold Rows
  refine exNum D l oh fun n => exNum D l oh fun c =>
    and_congr (acceptsAbs D l oh A b n c) (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨s,u,p,hs,hu,q⟩
    exact ⟨s.val,u.val,(keyAbs D l _ _ _ _).mp p,(seqAbs D l _ _ _).mp hs,
      (seqAbs D l _ _ _).mp hu,(stepAbs D l oh A _ _ _ _ _ _ _ _).mp q⟩
  · rintro ⟨s,u,p,hs,hu,q⟩
    exact ⟨⟨s,seqIn D l m.property oh hs⟩,
      ⟨u,seqIn D l m.property (F n).val.property hu⟩,(keyAbs D l _ _ _ _).mpr p,
      (seqAbs D l _ _ _).mpr hs,(seqAbs D l _ _ _).mpr hu,
      (stepAbs D l oh A _ _ _ _ _ _ _ _).mpr q⟩

include oh in
lemma rowIn {b : Bool} {m e a r z : M} (hm : E m h)
    (p : Rows A b m e a (fun _ => True) r z) : E z h := by
  obtain ⟨n,c,_,_,s,u,⟨v,hv,hz⟩,hs,hu,_⟩ := p
  exact kp D l (F c).val.property (kp D l (seqIn D l hm oh hs)
    (seqIn D l hm (F n).val.property hu) hv) hz

lemma graphAbs (b : Bool) (m e a r : S) :
    Graph B b m e a r ↔ Graph A b m.val e.val a.val r.val := by
  constructor
  · intro g z
    constructor
    · intro hz
      let v : S := ⟨z,tr D l _ r.property _ hz⟩
      exact (rowsAbs D l oh A b m e a r v).mp ((g v).mp hz)
    · intro p
      let v : S := ⟨z,rowIn D l oh A m.property p⟩
      exact (g v).mpr ((rowsAbs D l oh A b m e a r v).mpr p)
  · exact fun g z => (g z.val).trans (rowsAbs D l oh A b m e a r z).symm

lemma localTable (P : Programs) (laws : A.Laws) (rep : A.represents P)
    (b : Bool) (m e a : S) (hm : StructureOK E b m.val e.val a.val)
    (bound : rowBound E k o m.val) :
    (∃! r, Graph B b m e a r) ∧
    (∀ c s : S, tableTruth B b m e a c s ↔ TrueAt E P b m.val e.val a.val c.val s.val) := by
  obtain ⟨⟨r,g,uniq⟩,spec,_⟩ := internalTruth E D.z o D.ho A P laws rep b _ _ _ hm
  obtain ⟨W,sw,cover⟩ := bound
  have inc : setIncl E r W := by
    intro z hz
    obtain ⟨n,c,_,_,s,u,p,hs,hu,_⟩ := (g z).mp hz
    exact cover n c s u z hs hu p
  have rh := close D l (sub D inc sw) (fun z hz => rowIn D l oh A m.property ((g z).mp hz))
  let r' : S := ⟨r,rh⟩
  have gr := (graphAbs D l oh A b m e a r').mpr g
  refine ⟨⟨r',gr,fun v hv => Subtype.ext (uniq _ ((graphAbs D l oh A b m e a v).mp hv))⟩,?_⟩
  intro c s
  constructor
  · rintro ⟨v,hv,p⟩
    exact (spec v.val ((graphAbs D l oh A b m e a v).mp hv) _ _).mpr
      ((holdsAbs D l _ _ _ _).mp p)
  · exact fun p => ⟨r',gr,(holdsAbs D l _ _ _ _).mpr ((spec r g _ _).mp p)⟩

end HProof

theorem codedAbsolute : Specs.JointFoundations.FND02.codedAbsolute_type.{w} := by
  intro M _ E z ac k o hk ho ok reg h lev A P laws rep
  let D : Data E k o := ⟨z,ac,hk,ho,ok,reg⟩
  have l := levelGood D lev
  have oh := omegaIn D l
  let F := numbers (tr D l) oh
  refine ⟨tr D l,oh,?_⟩
  intro B b m e a hm bound
  obtain ⟨g,p⟩ := localTable D l oh A P laws rep b m e a hm bound
  refine ⟨g,p,fun s => seqIn D l m.property oh,?_⟩
  intro n f u incl' bound'
  have q := (localTable D l oh A P laws rep b n f u incl'.2.1 bound').2
  have C : Truth.Context A P := ⟨z,ho,laws,rep⟩
  refine Iff.trans ?_ (elementaryTruth E z o ho A P laws rep b m.val e.val a.val
    n.val f.val u.val).symm
  refine Iff.trans ?_ (and_iff_right incl').symm
  refine Iff.trans ?_ (finiteAgreement C incl')
  constructor
  · intro t c hc s hs
    let v : H E h := ⟨s,seqIn D l m.property oh hs⟩
    exact (p (F c).val v).symm.trans ((t (F c) ((acceptsAbs D l oh A b _ _).mpr hc)
      v ((seqAbs D l _ _ _).mpr hs)).trans (q (F c).val v))
  · intro t c hc s hs
    exact (p c.val s).trans ((t (F.symm c) ((acceptsAbs D l oh A b _ _).mp hc)
      s.val ((seqAbs D l _ _ _).mp hs)).trans (q c.val s).symm)

end JointFoundations.FND02

namespace JointFoundations.FND02
open Core Core.Hereditary Core.Truth Core.Omega Codes
open private seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- Choose the bounding set before choosing the enclosing regular cardinal.
Its elements use all full assignments and all internally finite bound stacks. -/
theorem assignmentKeys {M : Type w} [Nonempty M] (E : M → M → Prop) (z : modelsZF E)
    (o : M) (ho : leastInductive E o) (m : M) :
    ∃ W, (∀ p, E p W ↔ ∃ n c : Num E o, ∃ s u,
      finiteSeq E m o s ∧ finiteSeq E m n.val u ∧ Key E c.val s u p) ∧
      ∀ k, small E k W → rowBound E k o m := by
  obtain ⟨f,hf,_⟩ := existsMaps E z o m
  obtain ⟨g,hg,_⟩ := (finiteSequences E z o ho m).1
  obtain ⟨a,ha,_⟩ := existsProduct E z f g
  obtain ⟨W,hw,_⟩ := existsProduct E z o a
  have cover (n c : Num E o) (s u p) (hs : finiteSeq E m o s)
      (hu : finiteSeq E m n.val u) (key : Key E c.val s u p) : E p W := by
    obtain ⟨v,hv,hp⟩ := key
    exact (hw p).mpr ⟨_,c.property,v,(ha v).mpr ⟨s,(hf s).mpr ((seqIff z _ _ _).mp hs),
      u,(hg u).mpr ⟨_,n.property,hu⟩,hv⟩,hp⟩
  refine ⟨W,fun p => ⟨fun hp => ?_,?_⟩,fun k sw => ⟨W,sw,cover⟩⟩
  · obtain ⟨c,hc,v,hv,q⟩ := (hw p).mp hp
    obtain ⟨s,hs,u,hu,t⟩ := (ha v).mp hv
    obtain ⟨n,hn,r⟩ := (hg u).mp hu
    exact ⟨⟨n,hn⟩,⟨c,hc⟩,s,u,(seqIff z _ _ _).mpr ((hf s).mp hs),r,v,t,q⟩
  · rintro ⟨n,c,s,u,hs,hu,q⟩
    exact cover n c s u p hs hu q

end JointFoundations.FND02
