import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BernsteinTrees
import Batteries.Tactic.OpenPrivate
namespace PC2D1.FND06.Bernstein.Trees
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
universe u
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open Reflection

theorem separate (H : modelsZF E) (A : M) (Q : M → Prop)
    (h : Reflection.D E (fun s : Unit → M => Q (s ()))) :
    ∃ B, ∀ x, E x B ↔ E x A ∧ Q x := by
  obtain ⟨_,f,v,hf⟩ := Reflection.one (P := Q) h
  exact cut H A Q f v hf

section Definability
variable (E : M → M → Prop) {α : Type}

theorem eqD (x y : α) : Reflection.D E (fun s => s x = s y) :=
  ⟨Bool,inferInstance,Core.eq true false,fun b => .inl (if b then x else y),fun _ => Iff.rfl⟩

theorem nextD (x y : α) : Reflection.D E (fun s => Next E (s x) (s y)) := by
  unfold Next
  apply Reflection.D.all
  have a := Reflection.D.mem E none (some y)
  have b := Reflection.D.mem E none (some x)
  have c := eqD E none (some x)
  have k := (b.neg.imp c).cong (Q := fun s => E (s none) (s (some x)) ∨ s none = s (some x))
    (fun _ => by tauto)
  exact ((a.imp k).and (k.imp a)).cong fun _ => iff_iff_implies_and_implies.symm

theorem voidD (x : α) : Reflection.D E (fun s => voidSet E (s x)) := by
  unfold voidSet
  apply Reflection.D.all
  exact (Reflection.D.mem E none (some x)).neg

theorem graphOnD (x y : α) : Reflection.D E (fun s => graphOn E (s x) (s y)) := by
  refine ⟨Bool,inferInstance,Core.functionGraph true false,
    fun b => .inl (if b then x else y),fun s => ?_⟩
  exact (graphFormulas E (fun b : Bool => s (if b then x else y)) true false true).2.2.1

end Definability
local macro "proveDef" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply nextD
    | with_reducible apply eqD
    | with_reducible apply voidD
    | with_reducible apply graphOnD
    | with_reducible apply Reflection.graphD
    | dsimp only [Function.comp_apply]))

section Definability
variable (E : M → M → Prop) {α : Type}
set_option maxHeartbeats 1000000 in
theorem doubleD (x y : α) : Reflection.D E (fun s => Double E (s x) (s y)) := by
  unfold Double
  proveDef

set_option maxHeartbeats 1000000 in
theorem prefixD (x n k : α) : Reflection.D E (fun s => Prefix E (s x) (s n) (s k)) := by
  unfold Prefix
  proveDef
  all_goals apply doubleD
end Definability
open private indBy extendGraph gap nextEq closeNext voidEq naturalFacts
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def Iter (E : M → M → Prop) (start : M → M → Prop) (step : M → M → M → Prop) (n k : M) :=
  ∃ d f, Next E n d ∧ graphOn E f d ∧ graphValue E f n k ∧
    (∀ i, voidSet E i → start f i) ∧
    ∀ i j a b, E i n → Next E i j → graphValue E f i a → graphValue E f j b → step i a b

private theorem appendVal (H : modelsZF E) {f n y g}
    (app : appended E f n y g) (i x) :
    graphValue E g i x ↔ graphValue E f i x ∨ i = n ∧ x = y := by
  constructor
  · rintro ⟨z,hz,h⟩
    rcases (app z).mp hz with m | m
    · exact .inl ⟨z,m,h⟩
    · exact .inr ((pairEquality E H i x n y z z h m).mp rfl)
  · rintro (⟨z,hz,h⟩|⟨rfl,rfl⟩)
    · exact ⟨z,(app z).mpr (.inl hz),h⟩
    · obtain ⟨z,hz,_⟩ := pairExists E H i x
      exact ⟨z,(app z).mpr (.inr hz),hz⟩

theorem iterTotal (H : modelsZF E) (ho : leastInductive E o)
    (start : M → M → Prop) (step : M → M → M → Prop)
    (defn : Reflection.D E (fun s : Unit → M => ∃ k, E k o ∧ Iter E start step (s ()) k))
    (base : ∀ i, voidSet E i → ∃ a, E a o ∧ ∀ f, graphValue E f i a → start f i)
    (mono : ∀ i f g, (∀ j x, graphValue E f j x → graphValue E g j x) → start f i → start g i)
    (succ : ∀ i a, E i o → E a o → ∃ b, E b o ∧ step i a b) :
    ∀ n, E n o → ∃ k, E k o ∧ Iter E start step n k := by
  obtain ⟨_,p,v,hp⟩ := Reflection.one (P := fun n => ∃ k, E k o ∧ Iter E start step n k) defn
  refine indBy H ho _ p v hp ?_ ?_
  · intro i hi
    obtain ⟨a,ha,sa⟩ := base i hi
    have empty : graphOn E i i := by
      refine ⟨⟨fun x => iff_of_false (hi x) ?_,fun x h => (hi x h).elim⟩,fun z h => (hi z h).elim⟩
      rintro ⟨_,z,hz,_⟩
      exact hi z hz
    obtain ⟨z,hz,h0⟩ := ho.1.1
    obtain ⟨d,_,hd⟩ := ho.1.2 i (voidEq H h0 hi ▸ hz)
    obtain ⟨f,hf,gf⟩ := extendGraph H empty hd a
    have val := (appendVal H hf i a).mpr (.inr ⟨rfl,rfl⟩)
    refine ⟨a,ha,d,f,hd,gf,val,?_,fun j _ _ _ h => (hi j h).elim⟩
    intro j hj
    rw [voidEq H hj hi]
    exact sa f val
  · rintro n d hn hd ⟨a,ha,u,f,hu,gf,val,s0,st⟩
    obtain rfl : u = d := nextEq H hu hd
    obtain ⟨e,_,he⟩ := ho.1.2 u (closeNext H ho.1 hn hd)
    obtain ⟨b,hb,bs⟩ := succ n a hn ha
    obtain ⟨g,hg,gg⟩ := extendGraph H gf he b
    have add := appendVal H hg
    have keep (j x) (h : graphValue E f j x) := (add j x).mpr (.inl h)
    have same (j x) (hj : E j u) (h : graphValue E g j x) : graphValue E f j x := by
      obtain ⟨y,hy⟩ := (gf.1.2 j hj).exists
      have eq := (gg.1.2 j ((he j).mpr (.inl hj))).unique h (keep j y hy)
      exact eq.symm ▸ hy
    have last := (add u b).mpr (.inr ⟨rfl,rfl⟩)
    refine ⟨b,hb,e,g,he,gg,last,fun i hi => mono i f g keep (s0 i hi),?_⟩
    intro i j x y hi hj vx vy
    rcases (hd i).mp hi with l | rfl
    · have inU : E j u := (hd j).mpr (Or.symm (gap H ho hj n hn l))
      exact st i j x y l hj (same i x hi vx) (same j y inU vy)
    · obtain rfl : j = u := nextEq H hj hd
      obtain rfl := (gf.1.2 i hi).unique (same i x hi vx) val
      obtain rfl := (gg.1.2 j ((he j).mpr (.inr rfl))).unique vy last
      exact bs

def Plus (E : M → M → Prop) (a n k : M) :=
  Iter E (fun f i => graphValue E f i a) (fun _ x y => Next E x y) n k

theorem plusD (E : M → M → Prop) {α : Type} (a n k : α) :
    Reflection.D E (fun s => Plus E (s a) (s n) (s k)) := by
  unfold Plus Iter
  proveDef

theorem plusTotal (H : modelsZF E) (ho : leastInductive E o) {a} (ha : E a o) :
    ∀ n, E n o → ∃ k, E k o ∧ Plus E a n k := by
  refine iterTotal H ho (fun f i => graphValue E f i a) (fun _ x y => Next E x y)
    ?_ (fun _ _ => ⟨a,ha,fun _ => id⟩) (fun i _ _ keep => keep i a)
    (fun _ x _ hx => ho.1.2 x hx)
  apply Reflection.D.ex
  apply Reflection.D.and
  · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr o)
  exact (plusD E (0 : Fin 3) 1 2).sub ![.inr a,.inl (some ()),.inl none]

theorem prefixTotal (H : modelsZF E) (ho : leastInductive E o) (x : M) :
    ∀ n, E n o → ∃ k, E k o ∧ Prefix E x n k := by
  refine iterTotal H ho (fun f i => ∃ j, Next E i j ∧ graphValue E f i j)
    (fun i a b => ∃ c, Double E a c ∧ (E i x → Next E c b) ∧ (¬ E i x → c = b))
    ?_ ?_ ?_ ?_
  · apply Reflection.D.ex
    apply Reflection.D.and
    · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr o)
    exact (prefixD E (0 : Fin 3) 1 2).sub ![.inr x,.inl (some ()),.inl none]
  · intro i hi
    obtain ⟨z,hz,h0⟩ := ho.1.1
    obtain ⟨j,hj,n⟩ := ho.1.2 i (voidEq H h0 hi ▸ hz)
    exact ⟨j,hj,fun _ h => ⟨j,n,h⟩⟩
  · rintro i _ _ keep ⟨j,hj,h⟩
    exact ⟨j,hj,keep i j h⟩
  · intro i a _ ha
    obtain ⟨c,hc,p⟩ := plusTotal H ho ha a ha
    by_cases h : E i x
    · obtain ⟨d,hd,n⟩ := ho.1.2 c hc
      exact ⟨d,hd,c,p,fun _ => n,fun hn => (hn h).elim⟩
    · exact ⟨c,hc,c,p,fun e => (h e).elim,fun _ => rfl⟩


open private restrOn comparable noLoop closeZero
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

section Arithmetic
variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem natInd (Q : M → Prop) (d : Reflection.D E (fun s : Unit → M => Q (s ())))
    (base : ∀ i, voidSet E i → Q i)
    (step : ∀ i j, E i o → Next E i j → Q i → Q j) :
    ∀ i, E i o → Q i := by
  obtain ⟨_,f,v,hf⟩ := Reflection.one (P := Q) d
  exact indBy H ho Q f v hf base step

omit ho in
theorem iterPrev {start : M → M → Prop} {step : M → M → M → Prop}
    (mono : ∀ f g i, voidSet E i →
      (∀ x, graphValue E f i x → graphValue E g i x) → start f i → start g i)
    {n j b} (nj : Next E n j) (h : Iter E start step j b) :
    ∃ a, Iter E start step n a ∧ step n a b := by
  obtain ⟨d,f,jd,gf,vb,z,s⟩ := h
  have nj' := (nj n).mpr (.inr rfl)
  have sub : Core.Omega.incl E j d := fun x hx => (jd x).mpr (.inl hx)
  obtain ⟨a,va⟩ := (gf.1.2 n (sub n nj')).exists
  obtain ⟨g,hg,_⟩ := existsRestriction E H f j
  have keep (i) (hi : E i j) (x) (v : graphValue E f i x) : graphValue E g i x := by
    obtain ⟨w,hw,k⟩ := v
    exact ⟨w,(hg w).mpr ⟨hw,i,hi,x,k⟩,k⟩
  have old (i x) (v : graphValue E g i x) : graphValue E f i x := by
    obtain ⟨w,hw,k⟩ := v
    exact ⟨w,((hg w).mp hw).1,k⟩
  refine ⟨a,⟨j,g,nj,restrOn H gf sub hg,keep n nj' a va,?_,?_⟩,s n j a b nj' nj va vb⟩
  · intro i hi
    apply mono f g i hi _ (z i hi)
    intro x hx
    have id' := (gf.1.1 i).mpr ⟨x,hx⟩
    rcases (jd i).mp id' with l|rfl
    · exact keep i l x hx
    · exact (hi n nj').elim
  · intro i k x y l ik vx vy
    exact s i k x y ((nj i).mpr (.inl l)) ik (old i x vx) (old k y vy)

omit ho H [Nonempty M] in
theorem plusZero {a n k} (z : voidSet E n) (p : Plus E a n k) : k = a := by
  obtain ⟨d,f,nd,gf,vk,h,_⟩ := p
  exact (gf.1.2 n ((nd n).mpr (.inr rfl))).unique vk (h n z)

omit ho in
theorem plusPrev {a n j k} (nj : Next E n j) (p : Plus E a j k) :
    ∃ x, Plus E a n x ∧ Next E x k :=
  iterPrev H (start := fun f i => graphValue E f i a) (step := fun _ x y => Next E x y)
    (fun _ _ _ _ keep => keep a) nj p

theorem plusCompare : ∀ n, E n o → ∀ a b x y, E a o → E b o →
    Plus E a n x → Plus E b n y → E x o ∧ (a = b → x = y) ∧ (E a b → E x y) := by
  apply natInd H ho
  · suffices d : Reflection.D E (fun s : Bool → M => ∀ a b x y, E a (s true) → E b (s true) →
        Plus E a (s false) x → Plus E b (s false) y →
        E x (s true) ∧ (a = b → x = y) ∧ (E a b → E x y)) from
      d.sub (fun t => if t then .inr o else .inl ())
    proveDef
    all_goals apply plusD
  · intro i hi a b x y ha hb px py
    rw [plusZero hi px,plusZero hi py]
    exact ⟨ha,id,id⟩
  · intro i j hi ij ih a b x y ha hb px py
    obtain ⟨u,pu,ux⟩ := plusPrev H ij px
    obtain ⟨v,pv,vy⟩ := plusPrev H ij py
    obtain ⟨hu,eq,lt⟩ := ih a b u v ha hb pu pv
    refine ⟨closeNext H ho.1 hu ux,fun e => nextEq H ux (eq e ▸ vy),fun l => ?_⟩
    exact (vy x).mpr (Or.symm (gap H ho ux v (ih b a v u hb ha pv pu).1 (lt l)))

theorem plusNat {n a x} (hn : E n o) (ha : E a o) (p : Plus E a n x) : E x o :=
  (plusCompare H ho n hn a a x x ha ha p p).1

theorem plusStrict : ∀ n, E n o → ∀ a i x y, E a o → E i n →
    Plus E a i x → Plus E a n y → E x y := by
  apply natInd H ho
  · suffices d : Reflection.D E (fun s : Bool → M => ∀ a i x y, E a (s true) → E i (s false) →
        Plus E a i x → Plus E a (s false) y → E x y) from
      d.sub (fun t => if t then .inr o else .inl ())
    proveDef
    all_goals apply plusD
  · intro n hn a i _ _ _ hi
    exact (hn i hi).elim
  · intro n j hn nj ih a i x y ha hi px py
    obtain ⟨v,pv,vy⟩ := plusPrev H nj py
    apply (vy x).mpr
    rcases (nj i).mp hi with l|rfl
    · exact .inl (ih a i x v ha l px pv)
    · exact .inr ((plusCompare H ho i hn a a x v ha ha px pv).2.1 rfl)

end Arithmetic


def Child (E : M → M → Prop) (a k : M) (bit : Prop) :=
  ∃ c, Double E a c ∧ (bit → Next E c k) ∧ (¬ bit → c = k)

section Prefixes
variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

omit ho in
theorem prefixPrev {x n j k} (nj : Next E n j) (p : Prefix E x j k) :
    ∃ a, Prefix E x n a ∧ Child E a k (E n x) := by
  apply iterPrev H (start := fun f i => ∃ a, Next E i a ∧ graphValue E f i a)
    (step := fun i a b => Child E a b (E i x)) _ nj p
  rintro _ _ _ _ keep ⟨a,ha,v⟩
  exact ⟨a,ha,keep a v⟩

omit H ho [Nonempty M] in
theorem prefixZero {x n k} (hn : voidSet E n) (p : Prefix E x n k) : Next E n k := by
  obtain ⟨d,f,nd,gf,vk,h,_⟩ := p
  obtain ⟨a,ha,v⟩ := h n hn
  rwa [(gf.1.2 n ((nd n).mpr (.inr rfl))).unique vk v]

theorem childLarger {a k z} {bit : Prop} (ha : E a o) (hz : voidSet E z)
    (pos : E z a) (p : Child E a k bit) : E k o ∧ E a k := by
  obtain ⟨c,d,l,r⟩ := p
  have hc := plusNat H ho ha ha d
  obtain ⟨v,_,pv⟩ := plusTotal H ho ha z (closeZero H ho.1 hz)
  have ac : E a c := plusZero hz pv ▸ plusStrict H ho a ha a z v c ha pos pv d
  by_cases b : bit
  · exact ⟨closeNext H ho.1 hc (l b), (l b a).mpr (.inl ac)⟩
  · exact r b ▸ And.intro hc ac

theorem childrenLt {a b x y} {i j : Prop} (ha : E a o) (hb : E b o)
    (ab : E a b) (p : Child E a x i) (q : Child E b y j) : E x y := by
  obtain ⟨c,dc,l,r⟩ := p
  obtain ⟨d,dd,l',r'⟩ := q
  obtain ⟨u,hu,pu⟩ := plusTotal H ho hb a ha
  have cu := (plusCompare H ho a ha a b c u ha hb dc pu).2.2 ab
  have ud := plusStrict H ho b hb b a u d hb ab pu dd
  have xd : E x d := by
    have du := (naturalFacts H ho d (plusNat H ho hb hb dd)).2.1 u ud
    by_cases h : i
    · exact (gap H ho (l h) u hu cu).elim (fun e => e.symm ▸ ud) (du x)
    · exact r h ▸ du c cu
  by_cases h : j
  · exact (l' h x).mpr (.inl xd)
  · exact r' h ▸ xd

theorem childDecode {a b k} {i j : Prop} (ha : E a o) (hb : E b o)
    (p : Child E a k i) (q : Child E b k j) : a = b ∧ (i ↔ j) := by
  have eq : a = b := by
    rcases comparable H ho a ha b hb with lt|e|gt
    · exact (noLoop H k (childrenLt H ho hb ha lt q p)).elim
    · exact e.symm
    · exact (noLoop H k (childrenLt H ho ha hb gt p q)).elim
  subst b
  obtain ⟨c,dc,l,r⟩ := p
  obtain ⟨d,dd,l',r'⟩ := q
  obtain rfl := (plusCompare H ho a ha a a c d ha ha dc dd).2.1 rfl
  have ne (n : Next E c k) (e : c = k) : False := noLoop H k (e ▸ (n c).mpr (.inr rfl))
  exact ⟨rfl,fun h => Classical.byContradiction fun t => ne (l h) (r' t),
    fun h => Classical.byContradiction fun t => ne (l' h) (r t)⟩

theorem prefixPositive : ∀ n, E n o → ∀ x k, Prefix E x n k →
    E k o ∧ ∀ z, voidSet E z → E z k := by
  apply natInd H ho
  · suffices d : Reflection.D E (fun s : Bool → M => ∀ x k, Prefix E x (s false) k →
        E k (s true) ∧ ∀ z, voidSet E z → E z k) from
      d.sub (fun b => if b then .inr o else .inl ())
    proveDef
    all_goals apply prefixD
  · intro n hn x k p
    have nk := prefixZero hn p
    exact ⟨closeNext H ho.1 (closeZero H ho.1 hn) nk,
      fun z hz => (nk z).mpr (.inr (voidEq H hz hn))⟩
  · intro n j hn nj ih x k p
    obtain ⟨a,pa,ak⟩ := prefixPrev H nj p
    obtain ⟨ha,pos⟩ := ih x a pa
    obtain ⟨z,_,hz⟩ := ho.1.1
    obtain ⟨hk,l⟩ := childLarger H ho ha hz (pos z hz) ak
    exact ⟨hk,fun i hi => (naturalFacts H ho k hk).2.1 a l i (pos i hi)⟩

end Prefixes


theorem nearbyD (E : M → M → Prop) {α : Type} (x y n : α) :
    Reflection.D E (fun s => Nearby E (s x) (s y) (s n)) := by
  unfold Nearby
  apply Reflection.D.all
  apply Reflection.D.imp (Reflection.D.mem E none (some n))
  have a := Reflection.D.mem E none (some x)
  have b := Reflection.D.mem E none (some y)
  exact ((a.imp b).and (b.imp a)).cong fun _ => iff_iff_implies_and_implies.symm

theorem decodePrefix (H : modelsZF E) (ho : leastInductive E o) :
    ∀ n, E n o → ∀ m x y k, E m o → Prefix E x n k → Prefix E y m k →
      n = m ∧ Nearby E x y n := by
  apply natInd H ho
  · suffices d : Reflection.D E (fun s : Bool → M => ∀ m x y k, E m (s true) →
        Prefix E x (s false) k → Prefix E y m k → s false = m ∧ Nearby E x y (s false)) from
      d.sub (fun b => if b then .inr o else .inl ())
    proveDef
    all_goals first | apply prefixD | apply nearbyD
  · intro n hn m x y k hm px py
    rcases (naturalFacts H ho m hm).2.2 with z|⟨i,hi,im⟩
    · exact ⟨voidEq H hn z,fun i l => (hn i l).elim⟩
    obtain ⟨a,pa,ak⟩ := prefixPrev H im py
    obtain ⟨ha,pos⟩ := prefixPositive H ho i hi y a pa
    have l := (childLarger H ho ha hn (pos n hn) ak).2
    rcases (prefixZero hn px a).mp l with e|e
    · exact (hn a e).elim
    · exact (hn n (e ▸ pos n hn)).elim
  · intro n j hn nj ih m x y k hm px py
    obtain ⟨a,pa,ak⟩ := prefixPrev H nj px
    obtain ⟨ha,pos⟩ := prefixPositive H ho n hn x a pa
    rcases (naturalFacts H ho m hm).2.2 with z|⟨i,hi,im⟩
    · have l := (childLarger H ho ha z (pos m z) ak).2
      rcases (prefixZero z py a).mp l with e|e
      · exact (z a e).elim
      · exact (z m (e ▸ pos m z)).elim
    obtain ⟨b,pb,bk⟩ := prefixPrev H im py
    obtain ⟨rfl,bits⟩ := childDecode H ho ha (prefixPositive H ho i hi y b pb).1 ak bk
    obtain ⟨rfl,prev⟩ := ih i x y a hi pa pb
    refine ⟨nextEq H nj im,?_⟩
    intro t ht
    rcases (nj t).mp ht with e|rfl
    · exact prev t e
    · exact bits

variable {x y z n j k t : M}

omit [Nonempty M] in
theorem move (p : Prefix E x n k) (a : Nearby E x y n) : Prefix E y n k := by
  obtain ⟨d,f,h,g,v,b,s⟩ := p
  refine ⟨d,f,h,g,v,b,?_⟩
  intro i l u w hi hl hu hw
  rw [← a i hi]
  exact s i l u w hi hl hu hw

def Hit (E : M → M → Prop) (t x n : M) := ∃ k, Prefix E x n k ∧ E k t

def Fork (E : M → M → Prop) (o t x n : M) :=
  ∃ j y z, E j o ∧ E n j ∧ Hit E t y j ∧ Hit E t z j ∧
    Nearby E x y n ∧ Nearby E x z n ∧ ¬ Nearby E y z j

def TestTree (E : M → M → Prop) (o t : M) :=
  (∃ k, E k t) ∧ ∀ k, E k t → ∃ n x, E n o ∧ Prefix E x n k ∧
    (∀ i, E i n → Hit E t x i) ∧ Fork E o t x n

omit [Nonempty M] in
theorem carryHit (h : Hit E t x n) (a : Nearby E x y n) : Hit E t y n :=
  h.elim fun k hk => ⟨k,move hk.1 a,hk.2⟩

theorem adjoin (hp : Core.satisfies E Core.pairingAx default)
    (hu : Core.satisfies E Core.unionAx default) (x i : M) :
    ∃ y, ∀ a, E a y ↔ E a x ∨ a = i := by
  have pair := (pairingSemantics E).mp hp
  obtain ⟨s,hs⟩ := pair i i
  obtain ⟨p,hp⟩ := pair x s
  obtain ⟨y,hy⟩ := (unionSemantics E).mp hu p
  refine ⟨y,fun a => (hy a).trans ?_⟩
  simp only [hp]
  constructor
  · rintro ⟨u,rfl|rfl,h⟩
    · exact .inl h
    · exact .inr (Or.elim ((hs a).mp h) id id)
  · rintro (h|rfl)
    · exact ⟨x,.inl rfl,h⟩
    · exact ⟨s,.inr rfl,(hs a).mpr (.inl rfl)⟩

section
variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem facts (test : TestTree E o t) (hn : E n o) (hit : Hit E t x n) :
    (∀ i, E i n → Hit E t x i) ∧ Fork E o t x n := by
  obtain ⟨k,p,hk⟩ := hit
  obtain ⟨m,y,hm,q,anc,j,u,v,hj,l,a,b,c,d,e⟩ := test.2 k hk
  obtain ⟨rfl,s⟩ := decodePrefix H ho n hn m x y k hm p q
  refine ⟨fun i hi => carryHit (anc i hi) (fun r hr =>
    (s r ((naturalFacts H ho n hn).2.1 i hi r hr)).symm),
    j,u,v,hj,l,a,b,fun r hr => (s r hr).trans (c r hr),
    fun r hr => (s r hr).trans (d r hr),e⟩

theorem testOfGood (g : Good E o t) : TestTree E o t := by
  constructor
  · obtain ⟨x,_,p⟩ := g.1.1
    obtain ⟨i,hi,_⟩ := ho.1.1
    obtain ⟨k,_,h⟩ := p i hi
    exact ⟨k,h⟩
  intro k hk
  obtain ⟨x,n,hx,p,hn,a⟩ := g.2 k hk
  obtain ⟨y,⟨hy,q⟩,ne,b⟩ := g.1.2.2.2 x ⟨hx,p⟩ n hn
  have diff : ∃ i, E i o ∧ ¬ (E i x ↔ E i y) := by
    by_contra! bad
    apply ne
    apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
    intro i
    exact ⟨fun h => (bad i (hy i h)).mpr h,fun h => (bad i (hx i h)).mp h⟩
  obtain ⟨i,hi,di⟩ := diff
  obtain ⟨j,hj,s⟩ := ho.1.2 i hi
  have nj : E n j := by
    rcases comparable H ho n hn i hi with l|e|l
    · exact (di (b i l)).elim
    · exact (s n).mpr (.inr e.symm)
    · exact (s n).mpr (.inl l)
  exact ⟨n,x,hn,a,fun r hr => p r ((naturalFacts H ho n hn).1 r hr),
    j,x,y,hj,nj,p j hj,q j hj,fun _ _ => Iff.rfl,b,
    fun h => di (h i ((s i).mpr (.inr rfl)))⟩

end

def Greedy (E : M → M → Prop) (o t x n y j : M) :=
  E j o ∧ Hit E t y j ∧ ∀ i, E i j →
    (E i n → (E i x → E i y) ∧ (E i y → E i x)) ∧
    (¬ E i n → E i y → ∀ l z, E l o → E i l → Hit E t z l → Nearby E y z i → E i z)

theorem hitD (E : M → M → Prop) {α : Type} (t x n : α) :
    Reflection.D E (fun s => Hit E (s t) (s x) (s n)) := by
  unfold Hit
  proveDef
  all_goals apply prefixD

set_option maxHeartbeats 2000000 in
theorem greedyD (E : M → M → Prop) {α : Type} (o t x n y j : α) :
    Reflection.D E (fun s => Greedy E (s o) (s t) (s x) (s n) (s y) (s j)) := by
  unfold Greedy
  proveDef
  all_goals first | apply hitD | apply nearbyD

section
variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem runs (test : TestTree E o t) (hn : E n o) (p : Hit E t x n) :
    ∀ j, E j o → ∃ y, Greedy E o t x n y j := by
  apply natInd H ho
  · apply Reflection.D.ex
    exact (greedyD E (0 : Fin 6) 1 2 3 4 5).sub
      ![.inr o,.inr t,.inr x,.inr n,.inl none,.inl (some ())]
  · intro j hj
    have h := closeZero H ho.1 hj
    refine ⟨x,h,?_,fun i hi => (hj i hi).elim⟩
    rcases comparable H ho n hn j h with l|e|l
    · exact (facts H ho test hn p).1 j l
    · exact e.symm ▸ p
    · exact (hj n l).elim
  · rintro i j hi ij ⟨y,_,a,b⟩
    have hj := closeNext H ho.1 hi ij
    by_cases l : E i n
    · have sub : setIncl E j n := fun r hr =>
        ((ij r).mp hr).elim ((naturalFacts H ho n hn).2.1 i l r) (fun e => e.symm ▸ l)
      refine ⟨x,hj,?_,fun r hr => ⟨fun _ => ⟨id,id⟩,fun h => (h (sub r hr)).elim⟩⟩
      exact (gap H ho ij n hn l).elim (fun e => e.symm ▸ p) ((facts H ho test hn p).1 j)
    have pick : ∃ m z, E m o ∧ E i m ∧ Hit E t z m ∧ Nearby E y z i ∧
        (E i z → ∀ r w, E r o → E i r → Hit E t w r → Nearby E y w i → E i w) := by
      by_cases h : ∃ r w, E r o ∧ E i r ∧ Hit E t w r ∧ Nearby E y w i ∧ ¬ E i w
      · obtain ⟨r,w,hr,ir,hw,near,no⟩ := h
        exact ⟨r,w,hr,ir,hw,near,fun e => (no e).elim⟩
      obtain ⟨m,z,_,hm,im,hz,_,near,_⟩ := (facts H ho test hi a).2
      exact ⟨m,z,hm,im,hz,near,fun _ r w hr ir hw d =>
        Classical.byContradiction fun e => h ⟨r,w,hr,ir,hw,d,e⟩⟩
    obtain ⟨m,z,hm,im,hz,d,choice⟩ := pick
    refine ⟨z,hj,(gap H ho ij m hm im).elim (fun e => e.symm ▸ hz)
      ((facts H ho test hm hz).1 j),?_⟩
    intro r hr
    rcases (ij r).mp hr with lt|rfl
    · refine ⟨fun rn => ⟨fun e => (d r lt).mp ((b r lt).1 rn |>.1 e),
        fun e => ((b r lt).1 rn).2 ((d r lt).mpr e)⟩,?_⟩
      intro rn rz v w hv rv hw ne
      exact (b r lt).2 rn ((d r lt).mpr rz) v w hv rv hw fun u hu =>
        (d u ((naturalFacts H ho i hi).2.1 r lt u hu)).trans (ne u hu)
    · exact ⟨fun e => (l e).elim,fun _ e r w hr ir hw ne =>
        choice e r w hr ir hw fun u hu => (d u hu).trans (ne u hu)⟩

theorem consistent {m} (a : Greedy E o t x n y j) (b : Greedy E o t x n z m)
    {i} (ij : E i j) (im : E i m) : E i y ↔ E i z := by
  obtain ⟨d,hd⟩ := separate H j (fun r => ¬ (E r y ↔ E r z)) (by
    apply Reflection.D.neg
    have f : Reflection.D E (fun s : Unit → M => E (s ()) y) :=
      (Reflection.D.mem E true false).sub (fun l => if l then .inl () else .inr y)
    have g : Reflection.D E (fun s : Unit → M => E (s ()) z) :=
      (Reflection.D.mem E true false).sub (fun l => if l then .inl () else .inr z)
    exact ((f.imp g).and (g.imp f)).cong fun _ => iff_iff_implies_and_implies.symm)
  by_contra bad
  obtain ⟨c,hc⟩ := separate H d (fun r => E r m) (by
    exact (Reflection.D.mem E true false).sub (fun l => if l then .inl () else .inr m))
  obtain ⟨r,h,least⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) c
    ⟨i,(hc i).mpr ⟨(hd i).mpr ⟨ij,bad⟩,im⟩⟩
  obtain ⟨rd,rm⟩ := (hc r).mp h
  obtain ⟨rj,ne⟩ := (hd r).mp rd
  have near : Nearby E y z r := fun u hu => Classical.byContradiction fun e =>
    least u hu ((hc u).mpr ⟨(hd u).mpr ⟨(naturalFacts H ho j a.1).2.1 r rj u hu,e⟩,
      (naturalFacts H ho m b.1).2.1 r rm u hu⟩)
  apply ne
  by_cases l : E r n
  · obtain ⟨f,g⟩ := (a.2.2 r rj).1 l
    obtain ⟨p,q⟩ := (b.2.2 r rm).1 l
    exact ⟨p ∘ g,f ∘ q⟩
  exact ⟨fun e => (a.2.2 r rj).2 l e m z b.1 rm b.2.1 near,
    fun e => (b.2.2 r rm).2 l e j y a.1 rj a.2.1 fun u hu => (near u hu).symm⟩

theorem extendHit (test : TestTree E o t) (hn : E n o) (p : Hit E t x n) :
    ∃ y, (setIncl E y o ∧ Path E o t y) ∧ Nearby E x y n := by
  obtain ⟨y,hy⟩ := separate H o (fun i => ∃ j z, Greedy E o t x n z j ∧ E i j ∧ E i z) (by
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact (greedyD E (0 : Fin 6) 1 2 3 4 5).sub
        ![.inr o,.inr t,.inr x,.inr n,.inl none,.inl (some none)]
    proveDef)
  have agree (j z) (h : Greedy E o t x n z j) : Nearby E z y j := by
    intro i hi
    refine ⟨fun e => (hy i).mpr ⟨(naturalFacts H ho j h.1).1 i hi,j,z,h,hi,e⟩,?_⟩
    intro e
    obtain ⟨_,m,w,g,l,b⟩ := (hy i).mp e
    exact (consistent H ho h g hi l).mpr b
  refine ⟨y,⟨fun i hi => ((hy i).mp hi).1,?_⟩,?_⟩
  · intro j hj
    obtain ⟨z,h⟩ := runs H ho test hn p j hj
    exact carryHit h.2.1 (agree j z h)
  · obtain ⟨z,h⟩ := runs H ho test hn p n hn
    intro i hi
    obtain ⟨f,g⟩ := (h.2.2 i hi).1 hi
    exact Iff.trans ⟨f,g⟩ (agree n z h i hi)

theorem goodIff : Good E o t ↔ TestTree E o t := by
  refine ⟨testOfGood H ho,fun test => ?_⟩
  have pruned : ∀ k, E k t → ∃ x n, setIncl E x o ∧ Path E o t x ∧ E n o ∧ Prefix E x n k := by
    intro k hk
    obtain ⟨n,x,hn,p,_⟩ := test.2 k hk
    obtain ⟨y,⟨hy,q⟩,d⟩ := extendHit H ho test hn (x := x) ⟨k,p,hk⟩
    exact ⟨y,n,hy,q,hn,move p d⟩
  refine ⟨⟨?_,fun _ h => h.1,?_,?_⟩,pruned⟩
  · obtain ⟨k,hk⟩ := test.1
    obtain ⟨x,_,a,b,_⟩ := pruned k hk
    exact ⟨x,a,b⟩
  · intro x hx h
    refine ⟨hx,fun n hn => ?_⟩
    obtain ⟨y,⟨_,p⟩,d⟩ := h n hn
    exact carryHit (p n hn) (fun i hi => (d i hi).symm)
  · rintro x ⟨_,p⟩ n hn
    obtain ⟨j,y,z,hj,l,a,b,c,d,e⟩ := (facts H ho test hn (x := x) (p n hn)).2
    obtain ⟨u,hu,uy⟩ := extendHit H ho test hj a
    obtain ⟨v,hv,vz⟩ := extendHit H ho test hj b
    have sub := (naturalFacts H ho j hj).2.1 n l
    by_cases eq : u = x
    · subst u
      refine ⟨v,hv,?_,fun i hi => (d i hi).trans (vz i (sub i hi))⟩
      rintro rfl
      exact e fun i hi => (uy i hi).trans (vz i hi).symm
    exact ⟨u,hu,eq,fun i hi => (c i hi).trans (uy i (sub i hi))⟩

theorem prefixUnique : ∀ n, E n o → ∀ x a b, Prefix E x n a → Prefix E x n b → a = b := by
  apply natInd H ho
  · proveDef
    all_goals apply prefixD
  · intro i hi x a b p q
    exact nextEq H (prefixZero hi p) (prefixZero hi q)
  · intro i j hi ij ih x a b p q
    obtain ⟨u,pu,c,dc,l,r⟩ := prefixPrev H ij p
    obtain ⟨v,pv,d,dd,s,t⟩ := prefixPrev H ij q
    obtain rfl := ih x u v pu pv
    have h := (prefixPositive H ho i hi x u pu).1
    obtain rfl := (plusCompare H ho u h u u c d h h dc dd).2.1 rfl
    by_cases e : E i x
    · exact nextEq H (l e) (s e)
    exact (r e).symm.trans (t e)
end

section Syntax
open Codes.Grid
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

theorem graphReal (s : α → M) (f d : α) :
    Core.satisfies E (Core.functionGraph f d) s ↔ graphOn E (s f) (s d) :=
  (graphFormulas E s f d d).2.2.1

def doubleStep (a f : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ ((Core.mem v3 (↑₄ a)).imp
    ((Core.successor v3 v2).imp ((Core.eval (↑₄ f) v3 v1).imp
    ((Core.eval (↑₄ f) v2 v0).imp (Core.successor v1 v0))))))))

def doubleF (a b : α) : Form α :=
  Core.exist (Core.exist (Core.successor (↑₂ a) v1 ⊓ (Core.functionGraph v0 v1 ⊓
    (Core.eval v0 (↑₂ a) (↑₂ b) ⊓
    (Core.univ ((Core.empty v0).imp (Core.eval v1 v0 (↑₃ a))) ⊓ doubleStep (↑₂ a) v0)))))

theorem doubleReal (s : α → M) (a b : α) :
    Core.satisfies E (doubleF a b) s ↔ Double E (s a) (s b) := by
  simp only [doubleF,doubleStep,sat_ex,sat_inf,Compiler.sat_succ,graphReal,sat_eval,
    sat_all,sat_imp,sat_empty,memClause,Option.elim,Double,Next,nextSet]

def childF (x i a b : α) : Form α :=
  Core.exist (doubleF (↑₁ a) v0 ⊓ (((Core.mem (↑₁ i) (↑₁ x)).imp (Core.successor v0 (↑₁ b))) ⊓
    ((Core.mem (↑₁ i) (↑₁ x)).not.imp (Core.eq v0 (↑₁ b)))))

def prefixStep (x n f : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ ((Core.mem v3 (↑₄ n)).imp
    ((Core.successor v3 v2).imp ((Core.eval (↑₄ f) v3 v1).imp
    ((Core.eval (↑₄ f) v2 v0).imp (childF (↑₄ x) v3 v1 v0))))))))

def prefixF (x n k : α) : Form α :=
  Core.exist (Core.exist (Core.successor (↑₂ n) v1 ⊓ (Core.functionGraph v0 v1 ⊓
    (Core.eval v0 (↑₂ n) (↑₂ k) ⊓
    (Core.univ ((Core.empty v0).imp (Core.exist (Core.successor v1 v0 ⊓ Core.eval v2 v1 v0))) ⊓
    prefixStep (↑₂ x) (↑₂ n) v0)))))

theorem prefixReal (s : α → M) (x n k : α) :
    Core.satisfies E (prefixF x n k) s ↔ Prefix E (s x) (s n) (s k) := by
  simp only [prefixF,prefixStep,childF,sat_ex,sat_inf,Compiler.sat_succ,graphReal,sat_eval,
    sat_all,sat_imp,sat_empty,memClause,Option.elim,Prefix,Next,nextSet,doubleReal,sat_eq,sat_not]

def supplyF : L.Sentence :=
  Core.univ ((omegaForm v0).imp (Core.univ (Core.univ ((Core.mem v0 v2).imp
    (Core.exist (prefixF v2 v1 v0))))))

theorem supplyReal : Core.satisfies E supplyF default ↔
    ∀ o, leastInductive E o → ∀ x n, E n o → ∃ k, Prefix E x n k := by
  simp only [supplyF,sat_all,sat_imp,omegaReal,memClause,sat_ex,prefixReal,Option.elim]

def hitF (t x n : α) : Form α :=
  Core.exist (prefixF (↑₁ x) (↑₁ n) v0 ⊓ Core.mem v0 (↑₁ t))

theorem hitReal (s : α → M) (t x n : α) :
    Core.satisfies E (hitF t x n) s ↔ Hit E (s t) (s x) (s n) := by
  simp only [hitF,sat_ex,sat_inf,prefixReal,memClause,Option.elim,Hit]

def nearF (x y n : α) : Form α :=
  Core.univ ((Core.mem v0 (↑₁ n)).imp
    (((Core.mem v0 (↑₁ x)).imp (Core.mem v0 (↑₁ y))) ⊓
     ((Core.mem v0 (↑₁ y)).imp (Core.mem v0 (↑₁ x)))))

theorem nearReal (s : α → M) (x y n : α) :
    Core.satisfies E (nearF x y n) s ↔ Nearby E (s x) (s y) (s n) := by
  simp only [nearF,sat_all,sat_imp,sat_inf,memClause,Option.elim,Nearby,
    ← iff_iff_implies_and_implies]

def forkF (o t x n : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.mem v2 (↑₃ o) ⊓ (Core.mem (↑₃ n) v2 ⊓
    (hitF (↑₃ t) v1 v2 ⊓ (hitF (↑₃ t) v0 v2 ⊓
    (nearF (↑₃ x) v1 (↑₃ n) ⊓ (nearF (↑₃ x) v0 (↑₃ n) ⊓ (nearF v1 v0 v2).not))))))))

theorem forkReal (s : α → M) (o t x n : α) :
    Core.satisfies E (forkF o t x n) s ↔ Fork E (s o) (s t) (s x) (s n) := by
  simp only [forkF,sat_ex,sat_inf,sat_not,memClause,hitReal,nearReal,Option.elim,Fork]

def treeF (o t : α) : Form α :=
  Core.exist (Core.mem v0 (↑₁ t)) ⊓ Core.univ ((Core.mem v0 (↑₁ t)).imp
    (Core.exist (Core.exist (Core.mem v1 (↑₃ o) ⊓ (prefixF v0 v1 v2 ⊓
      (Core.univ ((Core.mem v0 v2).imp (hitF (↑₄ t) v1 v0)) ⊓ forkF (↑₃ o) (↑₃ t) v0 v1))))))

theorem treeReal (s : α → M) (o t : α) :
    Core.satisfies E (treeF o t) s ↔ TestTree E (s o) (s t) := by
  simp only [treeF,sat_ex,sat_inf,sat_all,sat_imp,memClause,hitReal,prefixReal,forkReal,
    Option.elim,TestTree]

def realForm : Form (Fin 1) :=
  Core.exist (omegaForm v0 ⊓ Core.univ ((Core.mem v0 (↑₂ 0)).imp (Core.mem v0 v1)))

def goodForm : Form (Fin 1) :=
  Core.exist (omegaForm v0 ⊓ treeF v0 (↑₁ 0))

def pathForm : Form (Fin 2) :=
  Core.exist (omegaForm v0 ⊓ Core.univ ((Core.mem v0 v1).imp (hitF (↑₂ 0) (↑₂ 1) v0)))

theorem formSemantics (ho : leastInductive E o)
    (uniq : ∀ w, leastInductive E w → w = o) :
    (∀ z, Core.satisfies E realForm ![z] ↔ setIncl E z o) ∧
    (∀ t, Core.satisfies E goodForm ![t] ↔ TestTree E o t) ∧
    ∀ t z, Core.satisfies E pathForm ![t,z] ↔ Path E o t z := by
  have elim (Q : M → Prop) : (∃ w, leastInductive E w ∧ Q w) ↔ Q o :=
    ⟨fun ⟨w,h,q⟩ => uniq w h ▸ q,fun q => ⟨o,ho,q⟩⟩
  refine ⟨fun z => ?_,fun t => ?_,fun t z => ?_⟩
  · simp only [realForm,sat_ex,sat_inf,omegaReal,sat_all,sat_imp,memClause,Option.elim]
    exact elim (setIncl E z)
  · simp only [goodForm,sat_ex,sat_inf,omegaReal,treeReal,Option.elim]
    exact elim (fun w => TestTree E w t)
  · simp only [pathForm,sat_ex,sat_inf,omegaReal,sat_all,sat_imp,memClause,hitReal,Option.elim]
    exact elim (fun w => Path E w t z)
end Syntax

section Transfer
variable {S : Set M} (d : Down E S)
include d
omit [Nonempty M]
local notation "J" => sub E S

omit d in
theorem nextDown {i j : S} (h : Next E i.val j.val) : Next J i j := by
  intro r
  exact (h r.val).trans (or_congr Iff.rfl Subtype.val_inj)

theorem liftStep {f i a j b : M} (hf : f ∈ S)
    (v : graphValue E f i a) (w : graphValue E f j b) :
    a ∈ S ∧ j ∈ S ∧ b ∈ S :=
  ⟨(valueMem d (f := ⟨f,hf⟩) v).2,valueMem d (f := ⟨f,hf⟩) w⟩

theorem doubleUp (zero : ∀ i, voidSet E i → i ∈ S) {a b : S} (h : Double J a b) : Double E a.val b.val := by
  obtain ⟨r,f,s,g,v,base,step⟩ := h
  refine ⟨r.val,f.val,nextUp d s,(graphIff d f r).mp g,(valueIff d f a b).mp v,?_,?_⟩
  · intro i hi
    have mem := zero i hi
    let u : S := ⟨i,mem⟩
    exact (valueIff d f u a).mp (base u (fun z => hi z.val))
  intro i j x y hi ij vx vy
  have mi := d _ _ hi a.property
  obtain ⟨mx,mj,my⟩ := liftStep d f.property vx vy
  exact nextUp d (i := ⟨x,mx⟩) (j := ⟨y,my⟩)
    (step ⟨i,mi⟩ ⟨j,mj⟩ ⟨x,mx⟩ ⟨y,my⟩ hi (nextDown ij)
      ((valueIff d _ _ _).mpr vx) ((valueIff d _ _ _).mpr vy))

theorem prefixUp (zero : ∀ i, voidSet E i → i ∈ S) {x n k : S}
    (h : Prefix J x n k) : Prefix E x.val n.val k.val := by
  obtain ⟨r,f,s,g,v,base,step⟩ := h
  refine ⟨r.val,f.val,nextUp d s,(graphIff d f r).mp g,(valueIff d f n k).mp v,?_,?_⟩
  · intro i hi
    let u : S := ⟨i,zero i hi⟩
    obtain ⟨j,hj,w⟩ := base u (fun z => hi z.val)
    exact ⟨j.val,nextUp d hj,(valueIff d f u j).mp w⟩
  intro i j a b hi ij va vb
  have mi := d _ _ hi n.property
  obtain ⟨ma,mj,mb⟩ := liftStep d f.property va vb
  obtain ⟨c,dc,l,r⟩ := step ⟨i,mi⟩ ⟨j,mj⟩ ⟨a,ma⟩ ⟨b,mb⟩ hi (nextDown ij)
    ((valueIff d _ _ _).mpr va) ((valueIff d _ _ _).mpr vb)
  exact ⟨c.val,doubleUp d zero dc,fun e => nextUp d (l e),fun e => congrArg Subtype.val (r e)⟩

theorem nearIff (x y n : S) : Nearby J x y n ↔ Nearby E x.val y.val n.val :=
  ⟨fun h i hi => h ⟨i,d _ _ hi n.property⟩ hi,fun h i hi => h i.val hi⟩
end Transfer

section Approximation
variable {m : M} (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem approx (hm : E o m) (tr : Core.transSet E m)
    (add : ∀ x i, E x m → E i m → ∃ y, E y m ∧ ∀ a, E a y ↔ E a x ∨ a = i)
    (x : M) : ∀ n, E n o → ∃ y, E y m ∧ setIncl E y x ∧ Nearby E x y n := by
  apply natInd H ho
  · apply Reflection.D.ex
    apply Reflection.D.and
    · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr m)
    apply Reflection.D.and
    · have inc : Reflection.D E (fun s : Bool → M => setIncl E (s true) (s false)) := by
        unfold setIncl
        proveDef
      exact inc.sub (fun b => if b then .inl none else .inr x)
    exact (nearbyD E (0 : Fin 3) 1 2).sub ![.inr x,.inl none,.inl (some ())]
  · exact fun i hi => ⟨i,tr o hm i (closeZero H ho.1 hi),
      fun a ha => (hi a ha).elim,fun r hr => (hi r hr).elim⟩
  · rintro i j hi ij ⟨y,hy,inc,d⟩
    by_cases e : E i x
    · obtain ⟨w,hw,h⟩ := add y i hy (tr o hm i hi)
      refine ⟨w,hw,fun a ha => ((h a).mp ha).elim (inc a) (fun eq => eq.symm ▸ e),?_⟩
      intro a ha
      rw [h]
      rcases (ij a).mp ha with l|rfl
      · exact (d a l).trans (or_iff_left (fun (eq : a = i) => noLoop H i (eq ▸ l))).symm
      · exact iff_of_true e (.inr rfl)
    refine ⟨y,hy,inc,?_⟩
    intro a ha
    rcases (ij a).mp ha with l|rfl
    · exact d a l
    · exact ⟨fun h => (e h).elim,inc a⟩
end Approximation

section Agreement
variable {S : Set M} (H : modelsZF E) (d : Down E S) {w : S}
    (ho : leastInductive E w.val)
local notation "J" => sub E S
variable (total : ∀ x n : S, (sub E S) n w → ∃ k, Prefix (sub E S) x n k)
include H d ho total

theorem prefixIff (x n k : S) (hn : J n w) :
    Prefix J x n k ↔ Prefix E x.val n.val k.val := by
  have up := fun {k : S} => prefixUp d (fun i hi => d _ _ (closeZero H ho.1 hi) w.property)
    (x := x) (n := n) (k := k)
  refine ⟨up,fun p => ?_⟩
  obtain ⟨a,h⟩ := total x n hn
  have e : a = k := Subtype.ext (prefixUnique H ho n.val hn x.val a.val k.val (up h) p)
  exact e ▸ h

theorem hitIff (t x n : S) (hn : J n w) : Hit J t x n ↔ Hit E t.val x.val n.val := by
  constructor
  · rintro ⟨k,p,h⟩
    exact ⟨k.val,(prefixIff H d ho total x n k hn).mp p,h⟩
  · rintro ⟨k,p,h⟩
    exact ⟨⟨k,d _ _ h t.property⟩,(prefixIff H d ho total x n _ hn).mpr p,h⟩

theorem pathIff (t x : S) : Path J w t x ↔ Path E w.val t.val x.val := by
  constructor
  · intro h n hn
    let i : S := ⟨n,d _ _ hn w.property⟩
    exact (hitIff H d ho total t x i hn).mp (h i hn)
  · intro h n hn
    exact (hitIff H d ho total t x n hn).mpr (h n.val hn)

theorem treeIff (approximate : ∀ x n, E n w.val → ∃ y : S, Nearby E x y.val n)
    (t : S) : TestTree J w t ↔ TestTree E w.val t.val := by
  constructor
  · rintro ⟨⟨k,h⟩,test⟩
    refine ⟨⟨k.val,h⟩,?_⟩
    intro a ha
    let b : S := ⟨a,d _ _ ha t.property⟩
    obtain ⟨n,x,hn,p,anc,j,y,z,hj,l,u,v,c,e,f⟩ := test b ha
    refine ⟨n.val,x.val,hn,(prefixIff H d ho total x n b hn).mp p,?_,
      j.val,y.val,z.val,hj,l,(hitIff H d ho total t y j hj).mp u,
      (hitIff H d ho total t z j hj).mp v,(nearIff d x y n).mp c,
      (nearIff d x z n).mp e,fun h => f ((nearIff d y z j).mpr h)⟩
    intro i hi
    let r : S := ⟨i,d _ _ hi n.property⟩
    exact (hitIff H d ho total t x r ((naturalFacts H ho n.val hn).1 i hi)).mp (anc r hi)
  · rintro ⟨⟨k,h⟩,test⟩
    refine ⟨⟨⟨k,d _ _ h t.property⟩,h⟩,?_⟩
    intro a ha
    obtain ⟨n,x,hn,p,anc,j,y,z,hj,l,u,v,c,e,f⟩ := test a.val ha
    let N : S := ⟨n,d _ _ hn w.property⟩
    let L : S := ⟨j,d _ _ hj w.property⟩
    obtain ⟨X,dx⟩ := approximate x n hn
    obtain ⟨Y,dy⟩ := approximate y j hj
    obtain ⟨Z,dz⟩ := approximate z j hj
    have subn := (naturalFacts H ho j hj).2.1 n l
    refine ⟨N,X,hn,(prefixIff H d ho total X N a hn).mpr (move p dx),?_,
      L,Y,Z,hj,l,(hitIff H d ho total t Y L hj).mpr (carryHit u dy),
      (hitIff H d ho total t Z L hj).mpr (carryHit v dz),
      (nearIff d X Y N).mpr (fun i hi =>
        (dx i hi).symm.trans ((c i hi).trans (dy i (subn i hi)))),
      (nearIff d X Z N).mpr (fun i hi =>
        (dx i hi).symm.trans ((e i hi).trans (dz i (subn i hi)))),?_⟩
    · intro i hi
      exact (hitIff H d ho total t X i ((naturalFacts H ho n hn).1 i.val hi)).mpr
        (carryHit (anc i.val hi) (fun r hr => dx r ((naturalFacts H ho n hn).2.1 i.val hi r hr)))
    · intro eq
      exact f fun i hi => (dy i hi).trans (((nearIff d Y Z L).mp eq i hi).trans (dz i hi).symm)
end Agreement

theorem fragment :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ Core.ZF ∧
      ∀ {X : Type u} [Nonempty X] (R : X → X → Prop), Models R T →
        Core.satisfies R Core.pairingAx default ∧ Core.satisfies R Core.unionAx default ∧
        Core.satisfies R supplyF default := by
  classical
  obtain ⟨T,hT,useT⟩ := Core.Absolute.extract.{u} supplyF (by
    intro X _ R H
    apply supplyReal.mpr
    intro o ho x n hn
    obtain ⟨k,_,p⟩ := prefixTotal H ho x n hn
    exact ⟨k,p⟩)
  refine ⟨insert Core.pairingAx (insert Core.unionAx T),?_,?_⟩
  · intro σ h
    rcases Finset.mem_insert.mp h with rfl|h
    · simp [memZF]
    rcases Finset.mem_insert.mp h with rfl|h
    · simp [memZF]
    exact hT h
  intro X _ R h
  exact ⟨h _ (Finset.mem_insert_self _ _),
    h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    useT R (fun σ l => h σ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem l)))⟩

end PC2D1.FND06.Bernstein.Trees

namespace PC2D1.FND06.Bernstein
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Omega Trees
universe u

theorem treeAgreement : Expected.treeAgreement.{u} := by
  obtain ⟨T,hT,useT⟩ := Trees.fragment.{u}
  refine ⟨T,realForm,goodForm,pathForm,hT,?_⟩
  intro M _ E H o ho m tr hm
  let S : Set M := {z | E z m}
  letI : Nonempty S := ⟨⟨o,hm⟩⟩
  let J := sub E S
  let w : S := ⟨o,hm⟩
  have d : Down E S := fun x y h hy => tr y hy x h
  intro _ _ models hω
  obtain ⟨hp,hu,hs⟩ := useT J models
  have total := (supplyReal.mp hs) w hω
  have uniq : ∀ v, leastInductive J v → v = w := by
    intro v hv
    apply Subtype.ext
    apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
    exact fun i => ⟨(inclIff d v w).mp (hv.2 w hω.1) i,
      (inclIff d w v).mp (hω.2 v hv.1) i⟩
  have add : ∀ x i, E x m → E i m → ∃ y, E y m ∧ ∀ a, E a y ↔ E a x ∨ a = i := by
    intro x i hx hi
    let X : S := ⟨x,hx⟩
    let I : S := ⟨i,hi⟩
    obtain ⟨y,h⟩ := Trees.adjoin hp hu X I
    refine ⟨y.val,y.property,fun a => ⟨?_,?_⟩⟩
    · intro ha
      exact ((h ⟨a,tr y.val y.property a ha⟩).mp ha).imp id (congrArg Subtype.val)
    · rintro (ha|rfl)
      · exact (h ⟨a,tr x hx a ha⟩).mpr (.inl ha)
      · exact (h I).mpr (.inr rfl)
  have ap : ∀ x n, E n o → ∃ y : S, Nearby E x y.val n := by
    intro x n hn
    obtain ⟨y,hy,_,a⟩ := Trees.approx H ho hm tr add x n hn
    exact ⟨⟨y,hy⟩,a⟩
  obtain ⟨real,good,path⟩ := formSemantics hω uniq
  exact ⟨fun z => (real z).trans (inclIff d z w),
    fun t _ => (good t).trans ((treeIff H d (w := w) ho total ap t).trans (goodIff H ho).symm),
    fun t x _ _ => (path t x).trans (pathIff H d (w := w) ho total t x)⟩

end PC2D1.FND06.Bernstein
