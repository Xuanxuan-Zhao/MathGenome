import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.DenseEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.Dense
open Core Core.ClassRec Core.Recursion Core.Names Core.Forcing Core.Reduction Core.Atomic Core.ForcingSyntax
open Core.Dense NameProof HierarchyProof AtomicProof Reduction
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal inductionOn graphUp graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private buildMap label childName namedF namedReal mapF mapReal agrees agreeCode agreeReal
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open Specs.JointFoundations.FND02.Dense

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {P R Q S f g x y a b p r : A} {α : Type}
set_option maxHeartbeats 1000000

section
variable (j : Emb E P R Q S f)
include j
omit [Nonempty A] in
private theorem sourceOf (l : graphValue E f p a) : E p P := (j.fn.1.1 p).mpr ⟨a,l⟩
omit [Nonempty A] in
private theorem imageOf (h : E p P) : ∃ a, graphValue E f p a := (j.fn.1.1 p).mp h
omit [Nonempty A] in
private theorem uniqueOf (l : graphValue E f p a) (m : graphValue E f p b) : a = b :=
  (j.fn.1.2 p (sourceOf j l)).unique l m

private theorem labels (H : modelsZF E) : ∃ g, inverseLabels E Q S f g := by
  obtain ⟨U,hu,_⟩ := existsProduct E H P Q
  obtain ⟨g,hg⟩ := cut H U (fun z => ∃ p b a, kuratowski E p b z ∧
    graphValue E f p a ∧ stronger E S a b)
    (exist (exist (exist (Core.pair v2 v1 v3 ⊓
      (Core.eval (↑₄ (0 : Fin 2)) v2 v0 ⊓ Core.eval (↑₄ 1) v0 v1))))) ![f,S] (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,existClause,pairReal,Formula.realize_inf,realEval,Option.elim,stronger]
      rfl)
  refine ⟨g,?_⟩
  intro p b
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨u,x,y,a,l,m,d⟩ := (hg z).mp h
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k l).mp rfl
    obtain ⟨x,_,y,hy,t⟩ := (hu z).mp u
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k t).mp rfl
    exact ⟨hy,a,m,d⟩
  · rintro ⟨hb,a,l,d⟩
    obtain ⟨z,k,_⟩ := pairExists E H p b
    exact ⟨z,(hg z).mpr ⟨(hu z).mpr ⟨p,sourceOf j l,b,hb,k⟩,p,b,a,k,l,d⟩,k⟩

private theorem forward (H : modelsZF E) (ig : inverseLabels E Q S f g)
    (G : Set A) (h : genericOver E P R G) :
    genericOver E Q S (upward E Q S f G) ∧ back E f (upward E Q S f G) = G := by
  have t := j.right.2.2.2
  have im {p a} (hp : p ∈ G) (l : graphValue E f p a) : a ∈ upward E Q S f G :=
    ⟨j.dst l,p,hp,a,l,j.right.2.2.1 a (j.dst l)⟩
  refine ⟨⟨⟨fun _ k => k.1,?_,?_,?_⟩,?_⟩,?_⟩
  · obtain ⟨p,hp⟩ := h.1.2.1
    obtain ⟨a,l⟩ := imageOf j (h.1.1 _ hp)
    exact ⟨a,im hp l⟩
  · rintro b ⟨hb,p,hp,a,l,d⟩ c hc e
    exact ⟨hc,p,hp,a,l,t a b c (j.dst l) hb hc d e⟩
  · rintro b ⟨hb,p,hp,a,l,d⟩ c ⟨hc,q,hq,z,m,e⟩
    obtain ⟨r,hr,u,v⟩ := h.1.2.2.2 p hp q hq
    obtain ⟨w,n⟩ := imageOf j (h.1.1 _ hr)
    exact ⟨w,im hr n,t w a b (j.dst n) (j.dst l) hb ((j.order n l).mp u) d,
      t w z c (j.dst n) (j.dst m) hc ((j.order n m).mp v) e⟩
  · intro D hd
    obtain ⟨B,k⟩ := cut H P (fun p => ∃ b, E b D ∧ graphValue E g p b)
      (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v1 v0)) ![D,g] (by
        intro z
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    obtain ⟨r,hr,u⟩ := h.2 B ⟨fun p hp => ((k p).mp hp).1,by
      intro p hp
      obtain ⟨a,l⟩ := imageOf j hp
      obtain ⟨b,hb,d⟩ := hd.2 a (j.dst l)
      obtain ⟨q,z,m,e⟩ := j.below (hd.1 _ hb)
      exact ⟨q,(k q).mpr ⟨sourceOf j m,b,hb,(ig q b).mpr ⟨hd.1 _ hb,z,m,e⟩⟩,
        (j.order m l).mpr (t z b a (j.dst m) (hd.1 _ hb) (j.dst l) e d)⟩⟩
    obtain ⟨_,b,hb,m⟩ := (k r).mp u
    obtain ⟨hz,a,l,d⟩ := (ig r b).mp m
    exact ⟨b,⟨hz,r,hr,a,l,d⟩,hb⟩
  · ext p
    constructor
    · rintro ⟨b,⟨_,q,hq,a,l,d⟩,m⟩
      exact h.1.2.2.1 q hq p (sourceOf j m) ((j.order l m).mpr d)
    · intro hp
      obtain ⟨a,l⟩ := imageOf j (h.1.1 _ hp)
      exact ⟨a,im hp l,l⟩

private theorem reverseGeneric (H : modelsZF E) (K : Set A) (h : genericOver E Q S K) :
    genericOver E P R (back E f K) ∧ upward E Q S f (back E f K) = K := by
  have t := j.right.2.2.2
  have cofinal (b) (hb : b ∈ K) : ∃ p a, a ∈ K ∧ graphValue E f p a ∧ stronger E S a b := by
    obtain ⟨D,k⟩ := cut H Q (fun a => ((∃ p, graphValue E f p a) ∧ stronger E S a b) ∨
        incompatible E Q S a b)
      (((exist (Core.eval (↑₂ (0 : Fin 4)) v0 v1)) ⊓ Core.eval (some 1) v0 (some 2)) ⊔
        (Core.bex (some 3) (Core.eval (↑₂ 1) v0 v1 ⊓ Core.eval (↑₂ 1) v0 (↑₂ 2))).not)
      ![f,S,b,Q] (by
        intro z
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,Formula.realize_sup,
          Formula.realize_not,memReal,realEval,Option.elim]
        rfl)
    obtain ⟨a,ha,u⟩ := h.2 D ⟨fun a ha => ((k a).mp ha).1,by
      intro x hx
      by_cases c : compatible E Q S x b
      · obtain ⟨y,hy,d,e⟩ := c
        obtain ⟨p,z,l,r⟩ := j.below hy
        exact ⟨z,(k z).mpr ⟨j.dst l,.inl ⟨⟨p,l⟩,t z y b (j.dst l) hy (h.1.1 _ hb) r e⟩⟩,
          t z y x (j.dst l) hy hx r d⟩
      exact ⟨x,(k x).mpr ⟨hx,.inr c⟩,j.right.2.2.1 x hx⟩⟩
    obtain ⟨y,hy,d,e⟩ := h.1.2.2.2 a ha b hb
    obtain ⟨⟨p,l⟩,r⟩ := ((k a).mp u).2.resolve_right (fun n => n ⟨y,h.1.1 _ hy,d,e⟩)
    exact ⟨p,a,ha,l,r⟩
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  · rintro p ⟨a,_,l⟩
    exact sourceOf j l
  · obtain ⟨b,hb⟩ := h.1.2.1
    obtain ⟨p,a,ha,l,_⟩ := cofinal b hb
    exact ⟨p,a,ha,l⟩
  · rintro p ⟨a,ha,l⟩ q hq d
    obtain ⟨b,m⟩ := imageOf j hq
    exact ⟨b,h.1.2.2.1 a ha b (j.dst m) ((j.order l m).mp d),m⟩
  · rintro p ⟨a,ha,l⟩ q ⟨b,hb,m⟩
    obtain ⟨y,hy,d,e⟩ := h.1.2.2.2 a ha b hb
    obtain ⟨r,z,hz,n,u⟩ := cofinal y hy
    exact ⟨r,⟨z,hz,n⟩,(j.order n l).mpr (t z y a (j.dst n) (h.1.1 _ hy) (j.dst l) u d),
      (j.order n m).mpr (t z y b (j.dst n) (h.1.1 _ hy) (j.dst m) u e)⟩
  · intro D hd
    obtain ⟨B,k⟩ := cut H Q (fun a => ∃ p, E p D ∧ graphValue E f p a)
      (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v0 v1)) ![D,f] (by
        intro z
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    obtain ⟨a,ha,u⟩ := h.2 B ⟨fun a ha => ((k a).mp ha).1,by
      intro b hb
      obtain ⟨p,z,l,d⟩ := j.below hb
      obtain ⟨q,hq,e⟩ := hd.2 p (sourceOf j l)
      obtain ⟨w,m⟩ := imageOf j (hd.1 _ hq)
      exact ⟨w,(k w).mpr ⟨j.dst m,q,hq,m⟩,t w z b (j.dst m) (j.dst l) hb ((j.order m l).mp e) d⟩⟩
    obtain ⟨_,p,hp,l⟩ := (k a).mp u
    exact ⟨p,⟨a,ha,l⟩,hp⟩
  · ext b
    constructor
    · rintro ⟨hb,p,⟨z,hz,m⟩,a,l,d⟩
      exact h.1.2.2.1 a (uniqueOf j m l ▸ hz) b hb d
    · intro hb
      obtain ⟨p,a,ha,l,d⟩ := cofinal b hb
      exact ⟨h.1.1 _ hb,p,⟨a,ha,l⟩,a,l,d⟩
end

variable {c d : Rel 1} {u v : A}
private structure Bridge (E : A → A → Prop) [Nonempty A] (P R Q S f g : A) (c d : Rel 1) : Prop where
  emb : Emb E P R Q S f
  inv : inverseLabels E Q S f g
  push : translates E P Q (graphValue E f) (trName E c f)
  pull : translates E Q P (fun b p => graphValue E g p b) (trName E d g)

section
variable (H : modelsZF E) (m : Bridge E P R Q S f g c d)
include m
private theorem rightName (hx : isName E P x) : ∃ y, linked E P Q f g c d x y := by
  obtain ⟨y,l,_⟩ := m.push.1 x
  exact ⟨y,hx,(m.push.2 _ _ hx l).1,.inl l⟩

private theorem leftName (hy : isName E Q y) : ∃ x, linked E P Q f g c d x y := by
  obtain ⟨x,l,_⟩ := m.pull.1 y
  exact ⟨x,(m.pull.2 _ _ hy l).1,hy,.inr l⟩

include H
private theorem toRight (h : linked E P Q f g c d x u) (l : graphValue E f p a)
    {s q} (k : graphValue E x s q) (e : stronger E R p q) :
    ∃ t b, graphValue E u t b ∧ stronger E S a b ∧ linked E P Q f g c d s t := by
  obtain ⟨ns,hq⟩ := childName H h.1 k
  rcases h with ⟨nx,nu,r|r⟩
  · obtain ⟨b,o⟩ := imageOf m.emb hq
    obtain ⟨t,w,_⟩ := m.push.1 s
    exact ⟨t,b,((m.push.2 _ _ nx r).2 t b).mpr ⟨s,q,k,w,o⟩,(m.emb.order l o).mp e,
      ns,(m.push.2 _ _ ns w).1,.inl w⟩
  · obtain ⟨t,b,z,w,o⟩ := ((m.pull.2 _ _ nu r).2 s q).mp k
    obtain ⟨hb,y,i,j⟩ := (m.inv q b).mp o
    exact ⟨t,b,z,m.emb.right.2.2.2 a y b (m.emb.dst l) (m.emb.dst i) hb
      ((m.emb.order l i).mp e) j,ns,(childName H nu z).1,.inr w⟩

private theorem toLeft (h : linked E P Q f g c d x u) (l : graphValue E f p a)
    {t b} (k : graphValue E u t b) (e : stronger E S a b) :
    ∃ s q, graphValue E x s q ∧ stronger E R p q ∧ linked E P Q f g c d s t := by
  obtain ⟨nt,hb⟩ := childName H h.2.1 k
  rcases h with ⟨nx,nu,r|r⟩
  · obtain ⟨s,q,z,w,o⟩ := ((m.push.2 _ _ nx r).2 t b).mp k
    exact ⟨s,q,z,(m.emb.order l o).mpr e,(childName H nx z).1,nt,.inl w⟩
  · obtain ⟨s,w,_⟩ := m.pull.1 t
    exact ⟨s,p,((m.pull.2 _ _ nu r).2 s p).mpr ⟨t,b,k,w,(m.inv p b).mpr ⟨hb,a,l,e⟩⟩,
      m.emb.left.2.2.1 p (sourceOf m.emb l),(m.pull.2 _ _ nt w).1,nt,.inr w⟩
end

section
variable (j : Emb E P R Q S f)
include j
omit [Nonempty A]
private theorem denseIff {F T : A → Prop} (l : graphValue E f p a)
    (mono : ∀ x y, E x Q → E y Q → stronger E S y x → T x → T y)
    (h : ∀ r b, graphValue E f r b → (F r ↔ T b)) :
    denseAt E P R F p ↔ denseAt E Q S T a := by
  have tr := j.right.2.2.2
  constructor
  · intro k z hz d
    obtain ⟨q,b,m,e⟩ := j.below hz
    obtain ⟨r,hr,u,v⟩ := k q (sourceOf j m) ((j.order m l).mpr
      (tr b z a (j.dst m) hz (j.dst l) e d))
    obtain ⟨y,n⟩ := imageOf j hr
    exact ⟨y,j.dst n,tr y b z (j.dst n) (j.dst m) hz ((j.order n m).mp u) e,(h r y n).mp v⟩
  · intro k q hq d
    obtain ⟨b,m⟩ := imageOf j hq
    obtain ⟨z,hz,u,v⟩ := k b (j.dst m) ((j.order m l).mp d)
    obtain ⟨r,y,n,e⟩ := j.below hz
    exact ⟨r,sourceOf j n,(j.order n m).mpr (tr y z b (j.dst n) hz (j.dst m) e u),
      (h r y n).mpr (mono z y hz (j.dst n) e v)⟩
end

section
variable (H : modelsZF E) (m : Bridge E P R Q S f g c d)
  {C : Atomic.Codes} (L : clauses E C P R) (U : clauses E C Q S)
include H m L U

private theorem memberIff (h : linked E P Q f g c d y v)
    (ih : ∀ s t, subname E s y → linked E P Q f g c d s t → agrees E C.equal P R Q S f x s u t) :
    agrees E C.member P R Q S f x y u v := by
  intro p a l
  rw [L.1,U.1]
  unfold memberStep
  refine denseIff m.emb l ?_ ?_
  · rintro z w hz hw e ⟨t,b,k,o,i⟩
    exact ⟨t,b,k,m.emb.right.2.2.2 w z b hw hz (childName H h.2.1 k).2 e o,
      ((regularity H m.emb.right C U).2.2 u t).2.1 z w hz hw e i⟩
  intro r b n
  constructor
  · rintro ⟨s,q,k,o,i⟩
    obtain ⟨t,w,z,e,j⟩ := toRight H m h n k o
    exact ⟨t,w,z,e,(ih s t ⟨q,k⟩ j r b n).mp i⟩
  · rintro ⟨t,w,z,e,i⟩
    obtain ⟨s,q,k,o,j⟩ := toLeft H m h n z e
    exact ⟨s,q,k,o,(ih s t ⟨q,k⟩ j r b n).mpr i⟩

private theorem subIff (hx : linked E P Q f g c d x u) (hy : linked E P Q f g c d y v)
    (ih : ∀ s t b z, subname E s x → subname E t y → linked E P Q f g c d s b →
      linked E P Q f g c d t z → agrees E C.equal P R Q S f s t b z) :
    agrees E C.inclusion P R Q S f x y u v := by
  intro p a l
  rw [L.2.1,U.2.1]
  have aux {s b q} (k : graphValue E x s q) (n : linked E P Q f g c d s b) :=
    memberIff H m L U (x := s) (u := b) hy (fun t z ht e => ih s t b z ⟨q,k⟩ ht n e)
  constructor
  · intro h b w k z hz i e
    apply (((regularity H m.emb.right C U).1 b v).2.2 z hz).mp
    intro y hy' yz
    obtain ⟨r,t,n,o⟩ := m.emb.below hy'
    have tr := m.emb.right.2.2.2
    have tz := tr t y z (m.emb.dst n) hy' hz o yz
    obtain ⟨s,q,k',e',j⟩ := toLeft H m hx n k (tr t z w (m.emb.dst n) hz
      (childName H hx.2.1 k).2 tz e)
    exact ⟨t,m.emb.dst n,o,(aux k' j r t n).mp (h s q k' r (sourceOf m.emb n)
      ((m.emb.order n l).mpr (tr t z a (m.emb.dst n) hz (m.emb.dst l) tz i)) e')⟩
  · intro h s q k r hr i e
    obtain ⟨z,n⟩ := imageOf m.emb hr
    obtain ⟨b,w,k',e',j⟩ := toRight H m hx n k e
    exact (aux k j r z n).mpr (h b w k' z (m.emb.dst n) ((m.emb.order n l).mp i) e')

private def linkCode (c d : Rel 1) (P Q f g x y : α) :=
  namedF P x ⊓ (namedF Q y ⊓ (mapF c f x y ⊔ mapF d g y x))

private theorem equalIff (x) : ∀ y u v, linked E P Q f g c d x u →
    linked E P Q f g c d y v → agrees E C.equal P R Q S f x y u v := by
  let code : Dom 6 := univ (univ (univ (
    (linkCode c d (↑₄ 0) (↑₄ 2) (↑₄ 4) (↑₄ 5) v3 v1).imp
      ((linkCode c d (↑₄ 0) (↑₄ 2) (↑₄ 4) (↑₄ 5) v2 v0).imp
        (agreeCode C.equal (↑₄ 0) (↑₄ 1) (↑₄ 2) (↑₄ 3) (↑₄ 4) v3 v2 v1 v0)))))
  refine inductionOn H (fun x => ∀ y u v, linked E P Q f g c d x u →
    linked E P Q f g c d y v → agrees E C.equal P R Q S f x y u v)
    code ![P,R,Q,S,f,g] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,code,linkCode,linked,Formula.realize_imp,univClause,
      Formula.realize_inf,Formula.realize_sup,namedReal,mapReal,agreeReal,Option.elim]
    rfl
  intro t ih y u v ht hy p a l
  rw [L.2.2 _ _ _ (sourceOf m.emb l),U.2.2 _ _ _ (m.emb.dst l)]
  refine and_congr (subIff H m L U ht hy (fun s r b z k _ => ih s (.inr k) r b z) p a l)
    (subIff H m L U hy ht ?_ p a l)
  intro r s z b _ k n o q w i
  have h := ih s (.inr k) r b z o n q w i
  rw [L.2.2 _ _ _ (sourceOf m.emb i),U.2.2 _ _ _ (m.emb.dst i)] at h ⊢
  exact and_comm.trans (h.trans and_comm)
end

private theorem formulaIff (H : modelsZF E) (m : Bridge E P R Q S f g c d)
    {C : Atomic.Codes} (L : clauses E C P R) (U : clauses E C Q S)
    {n} (t : Tree α n) (v w : α → A) (vw : ∀ i, linked E P Q f g c d (v i) (w i))
    (b e : Fin n → A) (be : ∀ i, linked E P Q f g c d (b i) (e i))
    (p a) (h : graphValue E f p a) :
    forces E C P R Set.univ v t b p ↔ forces E C Q S Set.univ w t e a := by
  have reg := regularity H m.emb.right C U
  have mono := fun {k} (z : Tree α k) (s : Fin k → A) =>
    (forcingLaws E Q S m.emb.right C reg.1 reg.2.2 Set.univ w z s).1
  have bothSlots {k} {b e : Fin k → A} (r : ∀ i, linked E P Q f g c d (b i) (e i))
      (i : α ⊕ Fin k) : linked E P Q f g c d (Sum.elim v b i) (Sum.elim w e i) := by
    cases i with
    | inl i => exact vw i
    | inr i => exact r i
  induction t generalizing p a with
  | bot => simp only [forces]
  | equal x y =>
    rw [forces,forces]
    exact equalIff H m L U _ _ _ _ (bothSlots be x) (bothSlots be y) p a h
  | member x y =>
    rw [forces,forces]
    apply memberIff H m L U (bothSlots be y) _ p a h
    exact fun _ _ _ r => equalIff H m L U _ _ _ _ (bothSlots be x) r
  | conj t z ih iz =>
    rw [forces,forces]
    exact and_congr (ih b e be p a h) (iz b e be p a h)
  | neg t ih =>
    rw [forces,forces]
    constructor
    · intro r y hy o z
      obtain ⟨x,u,l,i⟩ := m.emb.below hy
      exact r x (sourceOf m.emb l) ((m.emb.order l h).mpr
        (m.emb.right.2.2.2 u y a (m.emb.dst l) hy (m.emb.dst h) i o))
        ((ih b e be x u l).mpr (mono t e y u hy (m.emb.dst l) i z))
    · intro r x hx o z
      obtain ⟨y,l⟩ := imageOf m.emb hx
      exact r y (m.emb.dst l) ((m.emb.order l h).mp o) ((ih b e be x y l).mp z)
  | ex t ih =>
    rw [forces,forces]
    refine denseIff m.emb h ?_ ?_
    · rintro z y hz hy o ⟨s,ns,u,l⟩
      exact ⟨s,ns,u,mono t _ z y hz hy o l⟩
    intro r z o
    have step (x y) (l : linked E P Q f g c d x y) :=
      ih (Fin.snoc b x) (Fin.snoc e y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using l
        | cast i => simpa only [Fin.snoc_castSucc] using be i) r z o
    constructor
    · rintro ⟨x,nx,_,i⟩
      obtain ⟨y,l⟩ := rightName m nx
      exact ⟨y,l.2.1,Set.mem_univ _,(step x y l).mp i⟩
    · rintro ⟨y,ny,_,i⟩
      obtain ⟨x,l⟩ := leftName m ny
      exact ⟨x,l.1,Set.mem_univ _,(step x y l).mpr i⟩

theorem ground : ground_type.{w} := by
  obtain ⟨c,hc⟩ := buildMap.{w} false
  obtain ⟨d,hd⟩ := buildMap.{w} true
  refine ⟨c,d,?_⟩
  intro A _ E H P R Q S f j
  obtain ⟨g,ig⟩ := labels j H
  have m : Bridge E P R Q S f g c d := by
    refine ⟨j,ig,hc E H P Q f (fun _ _ l => j.dst l),hd E H Q P g ?_⟩
    intro b p h
    obtain ⟨_,a,l,_⟩ := (ig p b).mp h
    exact sourceOf j l
  refine ⟨forward j H ig,reverseGeneric j H,g,ig,m.push,m.pull,?_⟩
  intro C L U α φ v w vw
  exact formulaIff H m L U (parse φ) v w vw Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
section
variable {M G K : ZFSet.{u}} [Nonempty ↥M] {N : Names.Codes}
  {P R Q S f g : ↥M}

omit [Nonempty ↥M] in
private theorem realizeGeneric (tr : transSet Vmem M) {J : Set ↥M}
    (h : genericOver (B M) P R J) :
    ∃ G, isGeneric Vmem M P.val R.val G ∧ {x : ↥M | x.val ∈ G} = J := by
  let G := ZFSet.sep (fun x => ∃ hx : x ∈ M, (⟨x,hx⟩ : ↥M) ∈ J) P.val
  have e : {x : ↥M | x.val ∈ G} = J := by
    ext x
    exact ZFSet.mem_sep.trans ⟨fun u => u.2.choose_spec,fun u => ⟨h.1.1 x u,x.property,u⟩⟩
  exact ⟨G,(ExternalGround.groundGeneric M tr P R G
    (fun _ k => (ZFSet.mem_sep.mp k).1)).mp (by rw [e]; exact h),e⟩

private theorem evalUnique (tr : transSet Vmem M) (H : modelsZF (B M))
    (law : laws (M := ZFSet.{u}) Vmem N)
    (m : Bridge (B M) P R Q S f g c d)
    (gen : genericOver (B M) P R {p | p.val ∈ G})
    (e : {a : ↥M | a.val ∈ K} = upward (B M) Q S f {p | p.val ∈ G})
    (z : ZFSet.{u}) :
    ∀ (x y : ↥M), linked (B M) P Q f g c d x y →
      ∀ w, val Vmem N G x.val z → val Vmem N K y.val w → z = w := by
  have vg := law.2.2.2.2.1 G
  have vk := law.2.2.2.2.1 K
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    intro x y h w vz vw
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      obtain ⟨s,⟨p,hp,k⟩,vs⟩ := (vg.2 _ _ vz t).mp ht
      obtain ⟨hs,mp,k'⟩ := graphDown tr (x := x) k
      have pp := (childName H h.1 k').2
      obtain ⟨a,l⟩ := imageOf m.emb pp
      obtain ⟨b,q,o,r,n⟩ := toRight H m h l k' (m.emb.left.2.2.1 _ pp)
      have hq : q.val ∈ K := (Set.ext_iff.mp e q).mpr
        ⟨(childName H h.2.1 o).2,⟨p,mp⟩,hp,a,l,r⟩
      obtain ⟨u,vu,_⟩ := vk.1 b.val
      have eq := ih t ht _ _ n u vs vu
      exact (vk.2 _ _ vw t).mpr ⟨b.val,⟨q.val,hq,graphUp tr o⟩,eq.symm ▸ vu⟩
    · intro ht
      obtain ⟨b,⟨a,ha,k⟩,vb⟩ := (vk.2 _ _ vw t).mp ht
      obtain ⟨hb,ma,k'⟩ := graphDown tr (x := y) k
      obtain ⟨_,p,hp,r,l,d⟩ := (Set.ext_iff.mp e ⟨a,ma⟩).mp ha
      obtain ⟨s,q,o,i,n⟩ := toLeft H m h l k' d
      have hq : q.val ∈ G := gen.1.2.2.1 p hp q (childName H h.1 o).2 i
      obtain ⟨u,vu,_⟩ := vg.1 s.val
      have hu := (vg.2 _ _ vz u).mpr ⟨s.val,⟨q.val,hq,graphUp tr o⟩,vu⟩
      exact ih u hu _ _ n t vu vb ▸ hu

private theorem pairGeneric (tr : transSet Vmem M) (H : modelsZF (B M))
    (law : laws (M := ZFSet.{u}) Vmem N)
    (na : ∀ P x : ↥M, isName (B M) P x ↔ name Vmem N P.val x.val)
    (j : Emb (B M) P R Q S f)
    (gen : isGeneric Vmem M P.val R.val G)
    (genK : isGeneric Vmem M Q.val S.val K)
    (e : {a : ↥M | a.val ∈ K} = upward (B M) Q S f {p | p.val ∈ G})
    (i : {p : ↥M | p.val ∈ G} = back (B M) f {a | a.val ∈ K}) :
    paired N M P R Q S f G K := by
  have gen' := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  have eq (g c d) (m : Core.Dense.transport (B M) P R Q S f g c d)
      (x y : ↥M) (h : linked (B M) P Q f g c d x y) (z) :
      val Vmem N G x.val z ↔ val Vmem N K y.val z := by
    have br : Bridge (B M) P R Q S f g c d := ⟨j,m.1,m.2.1,m.2.2.1⟩
    constructor
    · intro vz
      obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 K).1 y.val
      exact (evalUnique tr H law br gen' e z x y h w vz vw).symm ▸ vw
    · intro vz
      obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 G).1 x.val
      exact evalUnique tr H law br gen' e w x y h z vw vz ▸ vw
  refine ⟨gen,genK,e,i,?_,eq⟩
  obtain ⟨c,d,r⟩ := ground.{u+1}
  obtain ⟨g,m⟩ := (r (B M) H P R Q S f j).2.2
  have br : Bridge (B M) P R Q S f g c d := ⟨j,m.1,m.2.1,m.2.2.1⟩
  intro z
  constructor
  · rintro ⟨x,hx,n,v⟩
    obtain ⟨y,l⟩ := rightName br ((na P ⟨x,hx⟩).mpr n)
    exact ⟨y.val,y.property,(na Q y).mp l.2.1,(eq g c d m _ _ l z).mp v⟩
  · rintro ⟨y,hy,n,v⟩
    obtain ⟨x,l⟩ := leftName br ((na Q ⟨y,hy⟩).mpr n)
    exact ⟨x.val,x.property,(na P x).mp l.1,(eq g c d m _ _ l z).mpr v⟩
end

theorem actual : actual_type.{u} := by
  obtain ⟨C,N,law,h⟩ := forcingTheorem.{u}
  refine ⟨C,N,law,?_,?_⟩
  · intro α φ
    obtain ⟨code,T,sub,k⟩ := h φ
    exact ⟨code,T,sub,fun M r _ => ((k M r.2.1).2 r.2.2.2.1).2.2.2⟩
  intro M _ tr H P R Q S f j
  obtain ⟨_,_,_,k⟩ := h (⊥ : Form Empty)
  have na := ((k M tr).1 H).2.1
  obtain ⟨_,_,r⟩ := ground.{u+1}
  obtain ⟨fw,bw,_⟩ := r (B M) H P R Q S f j
  constructor
  · intro G gen
    obtain ⟨gi,i⟩ := fw _ ((ExternalGround.groundGeneric M tr P R G
      (fun _ h => gen.1.1 _ h)).mpr gen)
    obtain ⟨K,gk,e⟩ := realizeGeneric tr gi
    exact ⟨K,pairGeneric tr H law na j gen gk e (by rw [e,i])⟩
  · intro K gen
    obtain ⟨gi,i⟩ := bw _ ((ExternalGround.groundGeneric M tr Q S K
      (fun _ h => gen.1.1 _ h)).mpr gen)
    obtain ⟨G,gg,e⟩ := realizeGeneric tr gi
    exact ⟨G,pairGeneric tr H law na j gg gen (by rw [e,i]) e⟩

open Specs.JointFoundations.FND02 Specs.JointFoundations.FND02.LocalTest

/-- At a local test, forcing on the source can be tested by all target
generics through the image. Only the target needs a greatest element here. -/
theorem imageTest {C : Atomic.Codes} {N : Names.Codes} {φ : Form α}
    {code : Form (Params α)} {T : Finset L.Sentence}
    (support : ∀ M : ZFSet.{u}, Ground T M → ∀ [Nonempty ↥M],
      forcingConclusion C N φ code M)
    {M : ZFSet.{u}} [Nonempty ↥M] (localGround : Ground T M)
    {P R Q S f g : ↥M} {o} (pos : isForcing Vmem Q.val S.val o)
    (j : Emb (B M) P R Q S f)
    (m : Core.Dense.transport (B M) P R Q S f g c d)
    (L : clauses (B M) C P R) (U : clauses (B M) C Q S)
    (v w : α → ↥M) (h : ∀ i, linked (B M) P Q f g c d (v i) (w i))
    (nw : ∀ i, name Vmem N Q.val (w i).val)
    (p a : ↥M) (l : graphValue (B M) f p a) :
    forces (B M) C P R Set.univ v (parse φ) Fin.elim0 p ↔
      ∀ K, isGeneric Vmem M Q.val S.val K → a.val ∈ K →
        inExtension N M Q.val K w φ :=
  (m.2.2.2 C L U φ v w h p a l).trans
    ((support M localGround Q S o pos w nw).2.2.2 localGround.2.2.1 a (j.dst l))

end JointFoundations.FND02.Dense
