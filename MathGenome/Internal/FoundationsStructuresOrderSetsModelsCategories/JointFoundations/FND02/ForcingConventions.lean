import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcingConventions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TopConvention
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.Reduction
open Core Core.ClassRec Core.Recursion Core.Names Core.Forcing Core.Reduction Core.Atomic Core.ForcingSyntax
open NameProof HierarchyProof
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal inductionOn unfoldName recurse predCode predReal domain from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open Specs.JointFoundations.FND02.Reduction

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {P R Q S f x y a b p r : A} {α : Type}
set_option maxHeartbeats 1000000

private def cls (P R x a : α) := exactSet
  (mem v0 (↑₁ P) ⊓ (Core.eval (↑₁ R) v0 (↑₁ x) ⊓ Core.eval (↑₁ R) (↑₁ x) v0)) a

private def ordEntry (R f z : α) :=
  exist (exist (exist (exist (Core.pair v3 v2 (↑₄ z) ⊓
    (Core.eval (↑₄ f) v1 v3 ⊓ (Core.eval (↑₄ f) v0 v2 ⊓ Core.eval (↑₄ R) v1 v0))))))

private theorem construct (H : modelsZF E) (h : isPreorder E P R) :
    ∃ Q S f, Projection E P R Q S f := by
  let c : Rel 2 := cls (↑₂ 0) (↑₂ 1) v1 v0
  have cr (x a : A) : instanceRel E c ![P,R] x a ↔ ∀ y, E y a ↔
      E y P ∧ stronger E R y x ∧ stronger E R x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,c,cls,exactSet,univClause,Formula.realize_iff,
      memReal,Formula.realize_inf,realEval,Option.elim,stronger]
    rfl
  obtain ⟨f,⟨fn,fc⟩,_⟩ := exactGraph E H c ![P,R] P (by
    intro x _
    obtain ⟨a,ha⟩ := cut H P (fun y => stronger E R y x ∧ stronger E R x y)
      (Core.eval (some (0 : Fin 2)) v0 (some 1) ⊓ Core.eval (some 0) (some 1) v0)
      ![R,x] (by
        intro y
        let _ := interpret E
        simp only [Core.satisfies,Formula.realize_inf,realEval,Option.elim,stronger]
        rfl)
    exact ⟨a,(cr x a).mpr ha,fun b hb => extSet H fun y => ((cr x b).mp hb y).trans (ha y).symm⟩)
  obtain ⟨Q,onQ,_⟩ := existsRange E H f
  have src {x a} (l : graphValue E f x a) := ((fc x a).mp l).1
  have dst {x a} (l : graphValue E f x a) := (onQ a).mpr ⟨x,l⟩
  have cl {x a} (l : graphValue E f x a) := (cr x a).mp ((fc x a).mp l).2
  have refl {x a} (l : graphValue E f x a) := h.2.2.1 x (src l)
  have tr {x a y b z d} (l : graphValue E f x a) (m : graphValue E f y b)
      (n : graphValue E f z d) := h.2.2.2 x y z (src l) (src m) (src n)
  have same {x y a} (l : graphValue E f x a) (m : graphValue E f y a) :=
    ((cl m x).mp ((cl l x).mpr ⟨src l,refl l,refl l⟩)).2.1
  obtain ⟨U,hu,_⟩ := existsProduct E H Q Q
  obtain ⟨S,hs⟩ := cut H U (fun z => ∃ a b x y, kuratowski E a b z ∧
    graphValue E f x a ∧ graphValue E f y b ∧ stronger E R x y)
    (ordEntry (some (0 : Fin 2)) (some 1) v0) ![R,f] (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,ordEntry,existClause,pairReal,Formula.realize_inf,realEval,
        Option.elim,stronger]
      rfl)
  have ord {x a y b} (l : graphValue E f x a) (m : graphValue E f y b) :
      stronger E R x y ↔ stronger E S a b := by
    constructor
    · intro k
      obtain ⟨z,hz,_⟩ := pairExists E H a b
      exact ⟨z,(hs z).mpr ⟨(hu z).mpr ⟨a,dst l,b,dst m,hz⟩,a,b,x,y,hz,l,m,k⟩,hz⟩
    · rintro ⟨z,hz,k⟩
      obtain ⟨_,u,v,i,j,hp,g,d,e⟩ := (hs z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k hp).mp rfl
      exact tr l g m (same l g) (tr g d m e (same d m))
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨j,hj⟩ := (fn.1.1 i).mp hi
  refine ⟨Q,S,f,fn,onQ,fun _ _ l => cl l,⟨⟨⟨j,dst hj⟩,fun z hz =>
    (hu z).mp ((hs z).mp hz).1,?_,?_⟩,?_⟩,@ord⟩
  · intro a ha
    obtain ⟨x,l⟩ := (onQ a).mp ha
    exact (ord l l).mp (refl l)
  · intro a b c ha hb hc l m
    obtain ⟨_,u⟩ := (onQ a).mp ha
    obtain ⟨_,v⟩ := (onQ b).mp hb
    obtain ⟨_,w⟩ := (onQ c).mp hc
    exact (ord u w).mp (tr u v w ((ord u v).mpr l) ((ord v w).mpr m))
  · intro a b ha hb l m
    obtain ⟨x,u⟩ := (onQ a).mp ha
    obtain ⟨y,v⟩ := (onQ b).mp hb
    have sub {i j a b} (g : graphValue E f i a) (d : graphValue E f j b)
        (e : stronger E S a b) (k : stronger E S b a) (z) (hz : E z a) : E z b := by
      obtain ⟨hz,t,s⟩ := (cl g z).mp hz
      obtain ⟨_,w⟩ := (fn.1.1 z).mp hz
      exact (cl d z).mpr ⟨hz,tr w g d t ((ord g d).mpr e),tr d g w ((ord d g).mpr k) s⟩
    exact extSet H fun z => ⟨sub u v l m z,sub v u m l z⟩

theorem localTests : local_type.{u} :=
  ⟨LocalTest.setTransfer,LocalTest.classTransfer,LocalTest.liftTest⟩

section
omit [Nonempty A]
variable (j : Projection E P R Q S f)
include j

private theorem src (l : graphValue E f x a) : E x P := (j.fn.1.1 x).mpr ⟨a,l⟩
private theorem dst (l : graphValue E f x a) : E a Q := (j.onto a).mpr ⟨x,l⟩
private theorem toQ (h : E x P) : ∃ a, graphValue E f x a := (j.fn.1.1 x).mp h
private theorem toP (h : E a Q) : ∃ x, graphValue E f x a := (j.onto a).mp h
private theorem uniq (l : graphValue E f x a) (m : graphValue E f x b) : a = b :=
  (j.fn.1.2 x (src j l)).unique l m
private theorem equivLe (l : graphValue E f x a) (m : graphValue E f y a) :
    stronger E R x y := (j.order l m).mpr (j.pos.1.2.2.1 a (dst j l))

private theorem topImage {o} (g : greatest E P R o) (l : graphValue E f o a) :
    isForcing E Q S a := by
  refine ⟨j.pos,dst j l,?_⟩
  intro b hb
  obtain ⟨y,m⟩ := toP j hb
  exact (j.order m l).mp (g.2 y (src j m))

private theorem db {F : A → Prop} {T : A → Prop}
    (e : ∀ {x a}, graphValue E f x a → (F x ↔ T a))
    (l : graphValue E f p a) : denseAt E P R F p ↔ denseAt E Q S T a := by
  constructor
  · intro h b hb k
    obtain ⟨x,m⟩ := toP j hb
    obtain ⟨y,hy,d,t⟩ := h x (src j m) ((j.order m l).mpr k)
    obtain ⟨c,n⟩ := toQ j hy
    exact ⟨c,dst j n,(j.order n m).mp d,(e n).mp t⟩
  · intro h x hx k
    obtain ⟨b,m⟩ := toQ j hx
    obtain ⟨c,hc,d,t⟩ := h b (dst j m) ((j.order m l).mp k)
    obtain ⟨y,n⟩ := toP j hc
    exact ⟨y,src j n,(j.order n m).mpr d,(e n).mpr t⟩

private theorem down {D B} (hd : Omega.incl E D P) (e : elts E B = direct E f (elts E D)) :
    (dense E P R D ↔ dense E Q S B) ∧
    (∀ p a, graphValue E f p a → (denseBelow E P R D p ↔ denseBelow E Q S B a)) ∧
    (isOpen E P R D → isOpen E Q S B ∧ back E f (elts E B) = elts E D) := by
  have im (a) : E a B ↔ ∃ x, E x D ∧ graphValue E f x a := Set.ext_iff.mp e a
  have hb : Omega.incl E B Q := by
    intro a h
    obtain ⟨_,_,l⟩ := (im a).mp h
    exact dst j l
  have step {x a} (l : graphValue E f x a) :
      (∃ y, E y D ∧ stronger E R y x) ↔ ∃ b, E b B ∧ stronger E S b a := by
    constructor
    · rintro ⟨y,h,k⟩
      obtain ⟨b,m⟩ := toQ j (hd y h)
      exact ⟨b,(im b).mpr ⟨y,h,m⟩,(j.order m l).mp k⟩
    · rintro ⟨b,h,k⟩
      obtain ⟨y,t,m⟩ := (im b).mp h
      exact ⟨y,t,(j.order m l).mpr k⟩
  refine ⟨⟨fun h => ⟨hb,?_⟩,fun h => ⟨hd,?_⟩⟩,fun p a l =>
    ⟨fun h => ⟨hb,dst j l,?_⟩,fun h => ⟨hd,src j l,?_⟩⟩,?_⟩
  · intro a ha
    obtain ⟨x,l⟩ := toP j ha
    exact (step l).mp (h.2 x (src j l))
  · intro x hx
    obtain ⟨a,l⟩ := toQ j hx
    exact (step l).mpr (h.2 a (dst j l))
  · intro b h' k
    obtain ⟨x,m⟩ := toP j h'
    exact (step m).mp (h.2.2 x (src j m) ((j.order m l).mpr k))
  · intro x hx k
    obtain ⟨b,m⟩ := toQ j hx
    exact (step m).mpr (h.2.2 b (dst j m) ((j.order m l).mp k))
  · intro o
    refine ⟨⟨hb,?_⟩,Set.ext fun x => ⟨?_,?_⟩⟩
    · intro a b ha h k
      obtain ⟨x,hx,l⟩ := (im a).mp ha
      obtain ⟨y,m⟩ := toP j h
      exact (im b).mpr ⟨y,o.2 x y hx (src j m) ((j.order m l).mpr k),m⟩
    · rintro ⟨a,ha,l⟩
      obtain ⟨y,hy,m⟩ := (im a).mp ha
      exact o.2 y x hy (src j l) (equivLe j l m)
    · intro hx
      obtain ⟨a,l⟩ := toQ j (hd x hx)
      exact ⟨a,(im a).mpr ⟨x,hx,l⟩,l⟩

private theorem inverse {K : Set A} (h : ∀ a ∈ K, E a Q) :
    direct E f (back E f K) = K := by
  ext a
  constructor
  · rintro ⟨x,⟨b,hb,m⟩,l⟩
    exact uniq j m l ▸ hb
  · intro ha
    obtain ⟨x,l⟩ := toP j (h a ha)
    exact ⟨x,⟨a,ha,l⟩,l⟩

private theorem filters {G : Set A} (g : filterOn E P R G) :
    filterOn E Q S (direct E f G) ∧ back E f (direct E f G) = G := by
  obtain ⟨p,hp⟩ := g.2.1
  obtain ⟨a,l⟩ := toQ j (g.1 p hp)
  refine ⟨⟨?_,⟨a,p,hp,l⟩,?_,?_⟩,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro _ ⟨_,_,m⟩
    exact dst j m
  · rintro b ⟨x,hx,m⟩ c hc k
    obtain ⟨y,n⟩ := toP j hc
    exact ⟨y,g.2.2.1 x hx y (src j n) ((j.order m n).mpr k),n⟩
  · rintro b ⟨x,hx,m⟩ c ⟨y,hy,n⟩
    obtain ⟨z,hz,k,t⟩ := g.2.2.2 x hx y hy
    obtain ⟨d,u⟩ := toQ j (g.1 z hz)
    exact ⟨d,⟨z,hz,u⟩,(j.order u m).mp k,(j.order u n).mp t⟩
  · rintro ⟨b,⟨y,hy,n⟩,m⟩
    exact g.2.2.1 y hy x (src j m) (equivLe j n m)
  · intro hx
    obtain ⟨b,m⟩ := toQ j (g.1 x hx)
    exact ⟨b,⟨x,hx,m⟩,m⟩

private theorem inverseFilter {K : Set A} (g : filterOn E Q S K) :
    filterOn E P R (back E f K) := by
  obtain ⟨a,ha⟩ := g.2.1
  obtain ⟨p,l⟩ := toP j (g.1 a ha)
  refine ⟨?_,⟨p,a,ha,l⟩,?_,?_⟩
  · rintro _ ⟨_,_,m⟩
    exact src j m
  · rintro x ⟨b,hb,m⟩ y hy k
    obtain ⟨c,n⟩ := toQ j hy
    exact ⟨c,g.2.2.1 b hb c (dst j n) ((j.order m n).mp k),n⟩
  · rintro x ⟨b,hb,m⟩ y ⟨c,hc,n⟩
    obtain ⟨d,hd,k,t⟩ := g.2.2.2 b hb c hc
    obtain ⟨z,u⟩ := toP j (g.1 d hd)
    exact ⟨z,⟨d,hd,u⟩,(j.order u m).mpr k,(j.order u n).mpr t⟩
end

private theorem images (H : modelsZF E) (j : Projection E P R Q S f) (D : A) :
    representedSet E (direct E f (elts E D)) ∧ representedSet E (back E f (elts E D)) := by
  obtain ⟨U,u⟩ := cut H Q (fun a => ∃ x, E x D ∧ graphValue E f x a)
    (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v0 v1)) ![D,f] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  obtain ⟨V,v⟩ := cut H P (fun x => ∃ a, E a D ∧ graphValue E f x a)
    (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v1 v0)) ![D,f] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  refine ⟨⟨U,Set.ext fun a => (u a).trans (and_iff_right_of_imp ?_)⟩,
          ⟨V,Set.ext fun x => (v x).trans (and_iff_right_of_imp ?_)⟩⟩
  · rintro ⟨_,_,l⟩
    exact dst j l
  · rintro ⟨_,_,l⟩
    exact src j l

private theorem genericImage (H : modelsZF E) (j : Projection E P R Q S f)
    {G} (g : filterOn E P R G) :
    genericOver E P R G ↔ genericOver E Q S (direct E f G) := by
  constructor
  · refine fun h => ⟨(filters j g).1,?_⟩
    intro B hb
    obtain ⟨D,e⟩ := (images H j B).2
    have sub : Omega.incl E D P := by
      intro x hx
      obtain ⟨_,_,l⟩ := (Set.ext_iff.mp e x).mp hx
      exact src j l
    have eq : elts E B = direct E f (elts E D) := by
      rw [e,inverse j (K := elts E B) hb.1]
    obtain ⟨x,hx,t⟩ := h.2 D ((down j sub eq).1.mpr hb)
    obtain ⟨a,ha,l⟩ := (Set.ext_iff.mp e x).mp t
    exact ⟨a,⟨x,hx,l⟩,ha⟩
  · refine fun h => ⟨g,?_⟩
    intro D hd
    obtain ⟨B,e⟩ := (images H j D).1
    obtain ⟨a,⟨x,hx,l⟩,ha⟩ := h.2 B ((down j hd.1 e).1.mp hd)
    obtain ⟨y,hy,m⟩ := (Set.ext_iff.mp e a).mp ha
    exact ⟨y,g.2.2.1 x hx y (src j m) (equivLe j l m),hy⟩

theorem quotientOrder : quotient_type.{w} := by
  intro A _ E H P R o h g
  obtain ⟨Q,S,f,j⟩ := construct H h
  refine ⟨Q,S,f,j,fun _ => topImage j g,images H j,fun _ _ => down j,?_,?_,?_,?_⟩
  · intro B D hb e
    have eq := inverse j (K := elts E B) hb
    refine ⟨by rw [e,eq],fun k => ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨_,_,l⟩ := (Set.ext_iff.mp e x).mp hx
      exact src j l
    · intro x y hx hy t
      obtain ⟨a,ha,l⟩ := (Set.ext_iff.mp e x).mp hx
      obtain ⟨b,m⟩ := toQ j hy
      exact (Set.ext_iff.mp e y).mpr ⟨b,k.2 a b ha (dst j m) ((j.order m l).mp t),m⟩
  · exact fun _ z => ⟨(filters j z).1,(filters j z).2,genericImage H j z⟩
  · intro K z
    have i := inverseFilter j z
    have eq := inverse j z.1
    refine ⟨i,eq,?_⟩
    exact (show genericOver E Q S K ↔ genericOver E P R (back E f K) by
      simpa only [eq] using (genericImage H j i).symm)
  · intro X T pre G z
    refine ⟨fun k D d _ => k.2 D d,fun k => ⟨z,?_⟩⟩
    intro D hd
    obtain ⟨U,u⟩ := cut H X (fun x => ∃ y, E y D ∧ stronger E T x y)
      (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v1 v0)) ![D,T] (by
        intro x
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,
          Option.elim,stronger]
        rfl)
    have sub : Omega.incl E U X := fun x hx => ((u x).mp hx).1
    have den : dense E X T U := by
      refine ⟨sub,?_⟩
      intro x hx
      obtain ⟨y,hy,l⟩ := hd.2 x hx
      exact ⟨y,(u y).mpr ⟨hd.1 y hy,y,hy,pre.2.2.1 y (hd.1 y hy)⟩,l⟩
    obtain ⟨x,hx,t⟩ := k U den ⟨sub,by
      intro x y hx hy l
      obtain ⟨a,b,hb,m⟩ := (u x).mp hx
      exact (u y).mpr ⟨hy,b,hb,pre.2.2.2 y x b hy a (hd.1 b hb) l m⟩⟩
    obtain ⟨_,y,hy,l⟩ := (u x).mp t
    exact ⟨y,z.2.2.1 x hx y (hd.1 y hy) l,hy⟩

open private nameCode nameReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

private def namedF (P x : α) := app nameCode Fin.elim0 P x
private theorem namedReal (P x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (namedF P x) s ↔ isName E (s P) (s x) := by
  unfold namedF
  rw [appReal,show s ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from Subsingleton.elim _ _]
  exact nameReal _ _

private def mapF (c : Rel 1) (f x y : α) := app c (fun _ => f) x y
private theorem mapReal (c : Rel 1) (f x y : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (mapF c f x y) s ↔ trName E c (s f) (s x) (s y) :=
  appReal _ _ _ _ _

private theorem childName (H : modelsZF E) {s} (hx : isName E P x)
    (h : graphValue E x s p) : isName E P s ∧ E p P := by
  obtain ⟨z,hz,k⟩ := h
  obtain ⟨t,ht,q,hq,l⟩ := (unfoldName H P x).mp hx z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k l).mp rfl
  exact ⟨ht,hq⟩

private def label (E : A → A → Prop) (rev : Bool) (f p a : A) :=
  if rev then graphValue E f a p else graphValue E f p a

private def entryF (rev : Bool) (f x g z : α) :=
  exist (exist (exist (exist (Core.eval (↑₄ x) v3 v2 ⊓
    (Core.eval (↑₄ g) v3 v1 ⊓ ((if rev then Core.eval (↑₄ f) v0 v2
      else Core.eval (↑₄ f) v2 v0) ⊓ Core.pair v1 v0 (↑₄ z)))))))

private def item (E : A → A → Prop) (rev : Bool) (f x : A) (F : A → A → Prop) (z : A) :=
  ∃ s p t a, graphValue E x s p ∧ F s t ∧ label E rev f p a ∧ kuratowski E t a z

private theorem entryReal (rev : Bool) (f x g z : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (entryF rev f x g z) s ↔
      item E rev (s f) (s x) (graphValue E (s g)) (s z) := by
  let _ := interpret E
  cases rev <;> simp [entryF,item,label,existClause,Formula.realize_inf,realEval,pairReal,Option.elim]

private def stepCode (rev : Bool) : Rule 1 :=
  exactSet (entryF rev (↑₄ 0) v3 v2 v0) v0

private theorem stepReal (rev : Bool) (f x g y : A) :
    ruleValue E (stepCode rev) (fun _ => f) x g y ↔
      ∀ z, E z y ↔ item E rev f x (graphValue E g) z := by
  let _ := interpret E
  simp only [ruleValue,Core.satisfies,stepCode,exactSet,univClause,Formula.realize_iff,
    memReal,entryReal,Option.elim]

private theorem stepTotal (H : modelsZF E) (rev : Bool) (f x g : A) :
    ∃! y, ruleValue E (stepCode rev) (fun _ => f) x g y := by
  obtain ⟨U,u,_⟩ := existsRange E H g
  have bound : ∃ V, ∀ p a, label E rev f p a → E a V := by
    cases rev
    · obtain ⟨V,v,_⟩ := existsRange E H f
      exact ⟨V,fun p a l => (v a).mpr ⟨p,l⟩⟩
    · obtain ⟨V,v,_⟩ := existsDomain E H f
      exact ⟨V,fun p a l => (v a).mpr ⟨p,l⟩⟩
  obtain ⟨V,v⟩ := bound
  obtain ⟨W,w,_⟩ := existsProduct E H U V
  obtain ⟨y,hy⟩ := cut H W (item E rev f x (graphValue E g))
    (entryF rev (some (0 : Fin 3)) (some 1) (some 2) v0) ![f,x,g] (fun _ => entryReal _ _ _ _ _ _)
  have e (z) : E z y ↔ item E rev f x (graphValue E g) z := by
    rw [hy]
    apply and_iff_right_of_imp
    rintro ⟨s,p,t,a,_,m,l,k⟩
    exact (w z).mpr ⟨t,(u t).mpr ⟨s,m⟩,a,v p a l,k⟩
  exact ⟨y,(stepReal _ _ _ _ _).mpr e,fun b hb => extSet H fun z =>
    ((stepReal _ _ _ _ _).mp hb z).trans (e z).symm⟩

private theorem buildMap (rev : Bool) :
    ∃ c : Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P Q f, (∀ p a, label E rev f p a → E a Q) →
      translates E P Q (label E rev f) (trName E c f) := by
  obtain ⟨c,hc⟩ := classRecursion.{w} ⊤ (predCode 1) (stepCode rev)
  refine ⟨c,?_⟩
  intro A _ E H P Q f bd
  have recu := recurse (predCode 1) (subname E) (fun _ => f) H (predReal _)
    (fun _ _ => Or.inr) (fun y => (existsDomain E H y).exists) (stepCode rev) (stepTotal H rev f)
    (fun a b d => (hc E H (fun _ => f) a b d).1)
  have law {x y} (h : trName E c f x y) (z) :
      E z y ↔ item E rev f x (trName E c f) z := by
    obtain ⟨g,r,e⟩ := recu.2 x y h
    rw [(stepReal _ _ _ _ _).mp r]
    constructor
    · rintro ⟨s,p,t,a,k,l,m,n⟩
      exact ⟨s,p,t,a,k,((e s t).mp l).2,m,n⟩
    · rintro ⟨s,p,t,a,k,l,m,n⟩
      exact ⟨s,p,t,a,k,(e s t).mpr ⟨⟨p,k⟩,l⟩,m,n⟩
  have valid (x) : isName E P x → ∀ y, trName E c f x y → isName E Q y := by
    refine inductionOn H (fun x => isName E P x → ∀ y, trName E c f x y → isName E Q y)
      ((namedF (some (0 : Fin 3)) v0).imp (univ ((mapF c (↑₂ 2) v1 v0).imp
        (namedF (↑₂ 1) v0)))) ![P,Q,f] ?_ ?_ x
    · intro t
      let _ := interpret E
      simp only [point,Core.satisfies,Formula.realize_imp,univClause,namedReal,mapReal,Option.elim]
      rfl
    · intro t ih ht y l
      apply (unfoldName H Q y).mpr
      intro z hz
      obtain ⟨s,p,b,a,k,m,n,u⟩ := (law l z).mp hz
      exact ⟨b,ih s (.inr ⟨p,k⟩) (childName H ht k).1 b m,a,bd p a n,u⟩
  refine ⟨recu.1,fun x y hx l => ⟨valid x hx y l,?_⟩⟩
  intro t a
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨s,p,b,d,m,n,u,v⟩ := (law l z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k v).mp rfl
    exact ⟨s,p,m,n,u⟩
  · rintro ⟨s,p,m,n,u⟩
    obtain ⟨z,k,_⟩ := pairExists E H t a
    exact ⟨z,(law l z).mpr ⟨s,p,t,a,m,n,u,k⟩,k⟩

variable {c d : Rel 1}
private theorem roundTrip (H : modelsZF E) (j : Projection E P R Q S f)
    (push : translates E P Q (graphValue E f) (trName E c f))
    (lift : translates E Q P (fun b p => graphValue E f p b) (trName E d f)) (y) :
    isName E Q y → ∀ x, trName E d f y x → trName E c f x y := by
  refine inductionOn H (fun y => isName E Q y → ∀ x, trName E d f y x → trName E c f x y)
    ((namedF (some (0 : Fin 2)) v0).imp (univ ((mapF d (↑₂ 1) v1 v0).imp
      (mapF c (↑₂ 1) v0 v1)))) ![Q,f] ?_ ?_ y
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,univClause,namedReal,mapReal,Option.elim]
    rfl
  intro t ih ht x l
  obtain ⟨hx,u⟩ := lift.2 t x ht l
  obtain ⟨z,k,_⟩ := push.1 x
  obtain ⟨hz,v⟩ := push.2 x z hx k
  have eq : z = t := by
    apply extSet H
    intro i
    constructor
    · intro h
      obtain ⟨b,_,a,_,m⟩ := (unfoldName H Q z).mp hz i h
      obtain ⟨s,p,n,r,g⟩ := (v b a).mp ⟨i,h,m⟩
      obtain ⟨w,q,o,e,hq⟩ := (u s p).mp n
      have hw := ih w (.inr ⟨q,o⟩) (childName H ht o).1 s e
      obtain rfl := (push.1 s).unique r hw
      obtain rfl := uniq j g hq
      obtain ⟨i',h',m'⟩ := o
      exact (pairExists E H _ _).unique m' m ▸ h'
    · intro h
      obtain ⟨b,_,a,ha,m⟩ := (unfoldName H Q t).mp ht i h
      have o : graphValue E t b a := ⟨i,h,m⟩
      obtain ⟨s,e,_⟩ := lift.1 b
      obtain ⟨p,g⟩ := toP j ha
      have r := ih b (.inr ⟨a,o⟩) (childName H ht o).1 s e
      obtain ⟨i',h',m'⟩ := (v b a).mpr ⟨s,p,(u s p).mpr ⟨b,a,o,e,g⟩,r,g⟩
      exact (pairExists E H _ _).unique m' m ▸ h'
  exact eq ▸ k

section
variable {C : Atomic.Codes} {u v : A}
private def agrees (E : A → A → Prop) (T : Test)
    (P R Q S f x y u v : A) :=
  ∀ p a, graphValue E f p a → (test E T P R x y p ↔ test E T Q S u v a)

variable (H : modelsZF E) (j : Projection E P R Q S f)
  (push : translates E P Q (graphValue E f) (trName E c f))
  (L : clauses E C P R) (U : clauses E C Q S)
include H j push L U

private theorem memberTransfer (hy : isName E P y) (ly : trName E c f y v)
    (ih : ∀ s t, subname E s y → trName E c f s t → agrees E C.equal P R Q S f x s u t) :
    agrees E C.member P R Q S f x y u v := by
  intro p a l
  rw [L.1,U.1]
  unfold memberStep
  refine db j ?_ l
  intro r b m
  constructor
  · rintro ⟨s,q,k,d,e⟩
    obtain ⟨t,h,_⟩ := push.1 s
    obtain ⟨w,n⟩ := toQ j (childName H hy k).2
    exact ⟨t,w,((push.2 y v hy ly).2 t w).mpr ⟨s,q,k,h,n⟩,
      (j.order m n).mp d,(ih s t ⟨q,k⟩ h r b m).mp e⟩
  · rintro ⟨t,w,k,d,e⟩
    obtain ⟨s,q,k',h,n⟩ := ((push.2 y v hy ly).2 t w).mp k
    exact ⟨s,q,k',(j.order m n).mpr d,(ih s t ⟨q,k'⟩ h r b m).mpr e⟩

private theorem subTransfer (hx : isName E P x) (hy : isName E P y)
    (lx : trName E c f x u) (ly : trName E c f y v)
    (ih : ∀ s t b d, subname E s x → subname E t y → trName E c f s b →
      trName E c f t d → agrees E C.equal P R Q S f s t b d) :
    agrees E C.inclusion P R Q S f x y u v := by
  intro p a l
  rw [L.2.1,U.2.1]
  have aux {s b q} (k : graphValue E x s q) (n : trName E c f s b) :=
    memberTransfer H j push L U (x := s) (u := b) hy ly
      (fun t d ht e => ih s t b d ⟨q,k⟩ ht n e)
  constructor
  · intro h b w k z hz d e
    obtain ⟨s,q,k',n,o⟩ := ((push.2 x u hx lx).2 b w).mp k
    obtain ⟨r,m⟩ := toP j hz
    exact (aux k' n r z m).mp (h s q k' r (src j m) ((j.order m l).mpr d) ((j.order m o).mpr e))
  · intro h s q k r hr d e
    obtain ⟨b,n,_⟩ := push.1 s
    obtain ⟨w,o⟩ := toQ j (childName H hx k).2
    obtain ⟨z,m⟩ := toQ j hr
    exact (aux k n r z m).mpr (h b w (((push.2 x u hx lx).2 b w).mpr ⟨s,q,k,n,o⟩)
      z (dst j m) ((j.order m l).mp d) ((j.order m o).mp e))

omit H push in
private theorem flipEq (h : agrees E C.equal P R Q S f x y u v) :
    agrees E C.equal P R Q S f y x v u := by
  intro p a l
  specialize h p a l
  rw [L.2.2 _ _ _ (src j l),U.2.2 _ _ _ (dst j l)] at h ⊢
  exact and_comm.trans (h.trans and_comm)

open SyntaxProof
open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax

private def agreeCode (T : Test) (P R Q S f x y u v : α) :=
  univ (univ ((Core.eval (↑₂ f) v1 v0).imp
    ((Formula.relabel ![↑₂ P,↑₂ R,↑₂ x,↑₂ y,v1] T).iff
     (Formula.relabel ![↑₂ Q,↑₂ S,↑₂ u,↑₂ v,v0] T))))

omit H j push L U in
private theorem agreeReal (T : Test) (P R Q S f x y u v : α) (s : α → A) :
    @Formula.Realize JointFoundations.FND02.L A (interpret E) α (agreeCode T P R Q S f x y u v) s ↔
      agrees E T (s P) (s R) (s Q) (s S) (s f) (s x) (s y) (s u) (s v) := by
  let _ := interpret E
  simp only [agreeCode,univClause,Formula.realize_imp,Formula.realize_iff,realEval,
    atomAt,Option.elim,agrees]

private theorem eqTransfer (x) : isName E P x → ∀ y u v, isName E P y →
    trName E c f x u → trName E c f y v → agrees E C.equal P R Q S f x y u v := by
  let code : Dom 5 := (namedF (some 0) v0).imp (univ (univ (univ (
    (namedF (↑₄ 0) v2).imp ((mapF c (↑₄ 4) v3 v1).imp ((mapF c (↑₄ 4) v2 v0).imp
      (agreeCode C.equal (↑₄ 0) (↑₄ 1) (↑₄ 2) (↑₄ 3) (↑₄ 4) v3 v2 v1 v0)))))))
  refine inductionOn H (fun x => isName E P x → ∀ y u v, isName E P y →
    trName E c f x u → trName E c f y v → agrees E C.equal P R Q S f x y u v)
    code ![P,R,Q,S,f] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,code,Formula.realize_imp,univClause,namedReal,mapReal,
      agreeReal,Option.elim]
    rfl
  intro t ih ht y u v hy lt ly p a l
  have small {z s} (h : isName E P z) (k : subname E s z) : isName E P s := by
    obtain ⟨_,k⟩ := k
    exact (childName H h k).1
  have aux {s r b d} (k : subname E s t) (m : subname E r y)
      (n : trName E c f s b) (o : trName E c f r d) :=
    ih s (.inr k) (small ht k) r b d (small hy m) n o
  rw [L.2.2 _ _ _ (src j l),U.2.2 _ _ _ (dst j l)]
  exact and_congr (subTransfer H j push L U ht hy lt ly
    (fun _ _ _ _ => aux) p a l) (subTransfer H j push L U hy ht ly lt
      (fun _ _ _ _ m k o n => flipEq j L U (aux k m n o)) p a l)
end

private theorem treeTransfer (H : modelsZF E) (j : Projection E P R Q S f)
    (m : maps E P Q f c d) {C : Atomic.Codes} (l : clauses E C P R) (k : clauses E C Q S)
    {n} (t : Tree α n) (v w : α → A)
    (vw : ∀ i, isName E P (v i) ∧ trName E c f (v i) (w i))
    (b e : Fin n → A) (be : ∀ i, isName E P (b i) ∧ trName E c f (b i) (e i))
    (p a) (h : graphValue E f p a) :
    forces E C P R Set.univ v t b p ↔ forces E C Q S Set.univ w t e a := by
  induction t generalizing p a with
  | bot => simp only [forces]
  | equal x y =>
    have u (i) : isName E P (Sum.elim v b i) ∧
        trName E c f (Sum.elim v b i) (Sum.elim w e i) := by
      cases i with
      | inl i => exact vw i
      | inr i => exact be i
    rw [forces,forces]
    exact eqTransfer H j m.1 l k _ (u x).1 _ _ _ (u y).1 (u x).2 (u y).2 p a h
  | member x y =>
    have u (i) : isName E P (Sum.elim v b i) ∧
        trName E c f (Sum.elim v b i) (Sum.elim w e i) := by
      cases i with
      | inl i => exact vw i
      | inr i => exact be i
    rw [forces,forces]
    apply memberTransfer H j m.1 l k (u y).1 (u y).2 _ p a h
    rintro s t ⟨q,g⟩ r
    exact eqTransfer H j m.1 l k _ (u x).1 _ _ _ (childName H (u y).1 g).1 (u x).2 r
  | conj t z ih iz =>
    rw [forces,forces]
    exact and_congr (ih b e be p a h) (iz b e be p a h)
  | neg t ih =>
    rw [forces,forces]
    constructor
    · intro r y hy o g
      obtain ⟨x,d⟩ := toP j hy
      exact r x (src j d) ((j.order d h).mpr o) ((ih b e be x y d).mpr g)
    · intro r x hx o g
      obtain ⟨y,d⟩ := toQ j hx
      exact r y (dst j d) ((j.order d h).mp o) ((ih b e be x y d).mp g)
  | ex t ih =>
    rw [forces,forces]
    refine db j ?_ h
    intro r z o
    have step (x y) (nx : isName E P x) (g : trName E c f x y) :=
      ih (Fin.snoc b x) (Fin.snoc e y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx g
        | cast i => simpa only [Fin.snoc_castSucc] using be i) r z o
    constructor
    · rintro ⟨x,nx,_,g⟩
      obtain ⟨y,u,_⟩ := m.1.1 x
      exact ⟨y,(m.1.2 x y nx u).1,Set.mem_univ _,(step x y nx u).mp g⟩
    · rintro ⟨y,ny,_,g⟩
      obtain ⟨x,u,_⟩ := m.2.1.1 y
      have nx := (m.2.1.2 y x ny u).1
      exact ⟨x,nx,Set.mem_univ _,(step x y nx (m.2.2 y x ny u)).mpr g⟩

theorem transport : transport_type.{w} := by
  obtain ⟨c,hc⟩ := buildMap.{w} false
  obtain ⟨d,hd⟩ := buildMap.{w} true
  refine ⟨c,d,?_⟩
  intro A _ E H P R Q S f _ j
  have push : translates E P Q (graphValue E f) (trName E c f) :=
    hc E H P Q f (fun _ _ l => dst j l)
  have lift : translates E Q P (fun b p => graphValue E f p b) (trName E d f) :=
    hd E H Q P f (fun _ _ l => src j l)
  have m : maps E P Q f c d := ⟨push,lift,fun y x ny => roundTrip H j push lift y ny x⟩
  refine ⟨m,?_⟩
  intro C l k α φ v w vw
  exact treeTransfer H j m l k (parse φ) v w vw Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)

open private graphUp graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
section
variable {M G K : ZFSet.{u}} [Nonempty ↥M] {N : Names.Codes}
  {P R Q S f : ↥M}

private theorem sameValue (tr : transSet Vmem M) (H : modelsZF (B M))
    (law : laws (M := ZFSet.{u}) Vmem N)
    (j : Projection (B M) P R Q S f)
    (push : translates (B M) P Q (graphValue (B M) f) (trName (B M) c f))
    (g : filterOn (B M) P R {x | x.val ∈ G})
    (e : {a : ↥M | a.val ∈ K} = direct (B M) f {x | x.val ∈ G})
    (z : ZFSet.{u}) :
    ∀ (x y : ↥M), isName (B M) P x → trName (B M) c f x y →
    ∀ w, val Vmem N G x.val z → val Vmem N K y.val w → z = w := by
  have vg := law.2.2.2.2.1 G
  have vk := law.2.2.2.2.1 K
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    intro x y hx l w vz vw
    have step := (push.2 x y hx l).2
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      obtain ⟨s,⟨p,hp,k⟩,vs⟩ := (vg.2 _ _ vz t).mp ht
      obtain ⟨hs,mp,k'⟩ := graphDown tr (x := x) k
      obtain ⟨ns,pp⟩ := childName H hx k'
      obtain ⟨a,m⟩ := toQ j pp
      obtain ⟨b,n,_⟩ := push.1 ⟨s,hs⟩
      have ha : a.val ∈ K := (Set.ext_iff.mp e a).mpr ⟨⟨p,mp⟩,hp,m⟩
      obtain ⟨u,vu,_⟩ := vk.1 b.val
      have eq := ih t ht _ _ ns n u vs vu
      exact (vk.2 _ _ vw t).mpr ⟨b.val,⟨a.val,ha,graphUp tr ((step b a).mpr
        ⟨_,_,k',n,m⟩)⟩,eq.symm ▸ vu⟩
    · intro ht
      obtain ⟨b,⟨a,ha,k⟩,vb⟩ := (vk.2 _ _ vw t).mp ht
      obtain ⟨hb,ma,k'⟩ := graphDown tr (x := y) k
      obtain ⟨s,p,r,n,m⟩ := (step _ _).mp k'
      have hp : p.val ∈ G := (Set.ext_iff.mp (filters j g).2 p).mp
        ⟨⟨a,ma⟩,(Set.ext_iff.mp e _).mp ha,m⟩
      obtain ⟨u,vu,_⟩ := vg.1 s.val
      have hu := (vg.2 _ _ vz u).mpr ⟨s.val,⟨p.val,hp,graphUp tr r⟩,vu⟩
      have eq := ih u hu _ _ (childName H hx r).1 n t vu vb
      exact eq ▸ hu
end

theorem actual : actual_type.{u} := by
  obtain ⟨C,N,law,h⟩ := forcingTheorem.{u}
  refine ⟨C,N,law,?_⟩
  intro α φ
  obtain ⟨code,T,sub,k⟩ := h φ
  refine ⟨code,T,sub,?_,?_⟩
  · intro M g _
    exact ((k M g.2.1).2 g.2.2.2.1).2.2.2
  intro M _ tr H P R o Q S f pre top j c d m inv G gen
  obtain ⟨cl,na,_,truthQ⟩ := (k M tr).1 H
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  have gi := (genericImage H j g.1).mp g
  let K := ZFSet.sep (fun a => ∃ h : a ∈ M, (⟨a,h⟩ : ↥M) ∈
    direct (B M) f {p | p.val ∈ G}) Q.val
  have e : {a : ↥M | a.val ∈ K} = direct (B M) f {p | p.val ∈ G} := by
    ext a
    exact ZFSet.mem_sep.trans ⟨fun h => h.2.choose_spec,fun h => ⟨gi.1.1 a h,a.property,h⟩⟩
  have genK := (ExternalGround.groundGeneric M tr Q S K
    (fun _ h => (ZFSet.mem_sep.mp h).1)).mp (by rw [e]; exact gi)
  have valEq (x y : ↥M) (nx : isName (B M) P x) (l : trName (B M) c f x y) (z) :
      val Vmem N G x.val z ↔ val Vmem N K y.val z := by
    constructor
    · intro vz
      obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 K).1 y.val
      exact (sameValue tr H law j m.1 g.1 e z x y nx l w vz vw).symm ▸ vw
    · intro vz
      obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 G).1 x.val
      exact sameValue tr H law j m.1 g.1 e w x y nx l z vw vz ▸ vw
  have liftEq (y x : ↥M) (ny : isName (B M) Q y) (l : trName (B M) d f y x) (z) :=
    (valEq x y (m.2.1.2 y x ny l).1 (m.2.2 y x ny l) z).symm
  have extEq (z) : (∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z) ↔
      ∃ y ∈ M, name Vmem N Q.val y ∧ val Vmem N K y z := by
    constructor
    · rintro ⟨x,hx,n,v⟩
      have nx := (na P ⟨x,hx⟩).mpr n
      obtain ⟨y,l,_⟩ := m.1.1 ⟨x,hx⟩
      exact ⟨y.val,y.property,(na Q y).mp (m.1.2 _ _ nx l).1,(valEq _ _ nx l z).mp v⟩
    · rintro ⟨y,hy,n,v⟩
      have ny := (na Q ⟨y,hy⟩).mpr n
      obtain ⟨x,l,_⟩ := m.2.1.1 ⟨y,hy⟩
      exact ⟨x.val,x.property,(na P x).mp (m.2.1.2 _ _ ny l).1,(liftEq _ _ ny l z).mp v⟩
  refine ⟨K,genK,e,valEq,liftEq,extEq,?_⟩
  intro v nv
  choose w hw using fun i => (m.1.1 (v i)).exists
  obtain ⟨a,l⟩ := toQ j top.1
  have pos := (ExternalGround.groundPoset M tr Q S a).mp (topImage j top l)
  have tq := (truthQ Q S a.val pos w
    (fun i => (na Q _).mp (m.1.2 _ _ (nv i) (hw i)).1)).2.2.1 K genK
  have defeq : Specs.JointFoundations.FND02.inExtension N M P.val G v φ ↔
      Specs.JointFoundations.FND02.inExtension N M Q.val K w φ := by
    constructor
    · rintro ⟨W,u,b,t,r⟩
      exact ⟨W,fun z => (u z).trans (extEq z),b,fun i =>
        (valEq _ _ (nv i) (hw i) _).mp (t i),r⟩
    · rintro ⟨W,u,b,t,r⟩
      exact ⟨W,fun z => (u z).trans (extEq z).symm,b,fun i =>
        (valEq _ _ (nv i) (hw i) _).mpr (t i),r⟩
  refine defeq.trans (tq.trans ?_)
  have iffF := inv C (cl P R) (cl Q S) φ v w (fun i => ⟨nv i,hw i⟩)
  constructor
  · rintro ⟨b,hb,t⟩
    obtain ⟨p,hp,m⟩ := (Set.ext_iff.mp e b).mp hb
    exact ⟨p,hp,(iffF p b m).mpr t⟩
  · rintro ⟨p,hp,t⟩
    obtain ⟨b,m⟩ := toQ j (g.1.1 p hp)
    exact ⟨b,(Set.ext_iff.mp e b).mpr ⟨p,hp,m⟩,(iffF p b m).mp t⟩

open Specs.JointFoundations.FND02.LocalTest

/-- Use the finite support supplied by actual. The test may enlarge T to S
to include the ground facts used to identify a particular quotient. -/
theorem quotientTest {C : Atomic.Codes} {N : Names.Codes} {φ : Form α}
    {code : Form (Specs.JointFoundations.FND02.Params α)} {T S : Finset L.Sentence}
    (support : ∀ M : ZFSet.{u}, Ground T M → ∀ [Nonempty ↥M],
      Specs.JointFoundations.FND02.forcingConclusion C N φ code M)
    (sub : T ⊆ S) {n} (ψ : TupleForm n)
    (checkTest : ∀ M : ZFSet.{u}, Ground S M → ∀ [Nonempty ↥M],
      (∀ (Q R : ↥M) o, isForcing Vmem Q.val R.val o →
        ∀ v : α → ↥M, (∀ i, name Vmem N Q.val (v i).val) →
        ∀ p : ↥M, p.val ∈ Q.val →
        (Core.satisfies (B M) code (Specs.JointFoundations.FND02.inputs Q R p v) ↔
          ∀ K, isGeneric Vmem M Q.val R.val K → p.val ∈ K →
            Specs.JointFoundations.FND02.inExtension N M Q.val K v φ)) →
      ∀ v, Core.truth (B M) ψ v) :
    (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (∀ σ ∈ S, Core.truth (B M) σ default) → ∀ v, Core.truth (B M) ψ v) ∧
    ((∀ σ ∈ S, Core.truth (M := ZFSet.{u}) Vmem σ default) →
      ∀ v : Fin n → ZFSet.{u}, Core.truth Vmem ψ v) := by
  apply LocalTest.liftTest S ψ
  intro M g
  let := g.1
  have small : Ground T M := ⟨g.1,g.2.1,g.2.2.1,
    fun σ h => g.2.2.2.1 σ (sub h),g.2.2.2.2⟩
  apply checkTest M g
  intro Q R o pos v nv p hp
  have t := support M small Q R o pos v nv
  exact (t.1 p).trans (t.2.2.2 g.2.2.1 p hp)

end JointFoundations.FND02.Reduction
