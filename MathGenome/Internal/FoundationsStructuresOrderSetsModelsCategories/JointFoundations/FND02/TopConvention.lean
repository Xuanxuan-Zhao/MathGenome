import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TopConvention
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Posets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Top
open Core Core.Omega Core.Forcing Core.Forcing.Top
open private two unionSet extSet graphExt memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noLoop cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {P R Q S t : M}

private theorem joinSets (H : modelsZF E) (a b : M) :
    ∃ u, ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨d,hd⟩ := two H a b
  obtain ⟨u,hu⟩ := unionSet H d
  refine ⟨u, fun x => (hu x).trans ⟨?_,?_⟩⟩
  · rintro ⟨y,hy,h⟩
    rcases (hd y).mp hy with rfl | rfl
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨a,(hd a).mpr (.inl rfl),h⟩
    · exact ⟨b,(hd b).mpr (.inr rfl),h⟩

private theorem add (H : modelsZF E) (a b : M) :
    ∃ u, ∀ x, E x u ↔ E x a ∨ x = b := by
  obtain ⟨d,hd⟩ := two H b b
  obtain ⟨u,hu⟩ := joinSets H a d
  exact ⟨u,fun x => (hu x).trans (or_congr_right ((hd x).trans or_self_iff))⟩

private theorem inter (H : modelsZF E) (a b : M) :
    ∃ u, ∀ x, E x u ↔ E x a ∧ E x b :=
  cut H a (fun x => E x b) (k := 1) (Core.mem none (some 0)) (fun _ => b)
    (fun _ => Iff.rfl)

private theorem ends (H : modelsZF E) (h : isPreorder E P R) {x y : M}
    (l : stronger E R x y) : E x P ∧ E y P := by
  obtain ⟨z,hz,k⟩ := l
  obtain ⟨a,ha,b,hb,p⟩ := h.2.1 z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k p).mp rfl
  exact ⟨ha,hb⟩

omit [Nonempty M] in
private theorem old (e : Extension E P R Q S t) {x y : M} (hy : E y P)
    (l : stronger E S x y) : stronger E R x y := by
  rcases (e.order x y).mp l with h | ⟨_,rfl⟩
  · exact h
  · exact (e.fresh hy).elim

omit [Nonempty M] in
private theorem liftLe (e : Extension E P R Q S t) {x y : M}
    (l : stronger E R x y) : stronger E S x y := (e.order x y).mpr (.inl l)

omit [Nonempty M] in
private theorem sub (e : Extension E P R Q S t) : incl E P Q :=
  fun x h => (e.carrier x).mpr (.inl h)

theorem adjoin : Specs.JointFoundations.FND02.Top.adjoin_type.{w} := by
  intro M _ E H P R h
  obtain ⟨Q,c⟩ := add H P P
  obtain ⟨d,hd⟩ := two H P P
  obtain ⟨B,b,_⟩ := existsProduct E H Q d
  obtain ⟨S,s⟩ := joinSets H R B
  have top := (c P).mpr (.inr rfl)
  have i : incl E P Q := fun x k => (c x).mpr (.inl k)
  have ord (x y : M) : stronger E S x y ↔ stronger E R x y ∨ (E x Q ∧ y = P) := by
    constructor
    · rintro ⟨z,hz,k⟩
      rcases (s z).mp hz with l|l
      · exact .inl ⟨z,l,k⟩
      obtain ⟨u,hu,v,hv,p⟩ := (b z).mp l
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k p).mp rfl
      exact .inr ⟨hu,or_self_iff.mp ((hd _).mp hv)⟩
    · rintro (⟨z,hz,k⟩|⟨hx,rfl⟩)
      · exact ⟨z,(s z).mpr (.inl hz),k⟩
      obtain ⟨z,k,_⟩ := pairExists E H x y
      exact ⟨z,(s z).mpr (.inr ((b z).mpr ⟨x,hx,y,(hd y).mpr (.inl rfl),k⟩)),k⟩
  have g : greatest E Q S P := ⟨top,fun x k => (ord x P).mpr (.inr ⟨k,rfl⟩)⟩
  have pre : isPreorder E Q S := by
    refine ⟨⟨P,top⟩,?_,?_,?_⟩
    · intro z hz
      rcases (s z).mp hz with l|l
      · obtain ⟨x,hx,y,hy,k⟩ := h.2.1 z l
        exact ⟨x,i x hx,y,i y hy,k⟩
      obtain ⟨x,hx,y,hy,k⟩ := (b z).mp l
      rw [or_self_iff.mp ((hd y).mp hy)] at k
      exact ⟨x,hx,P,top,k⟩
    · intro x hx
      rcases (c x).mp hx with k|rfl
      · exact (ord x x).mpr (.inl (h.2.2.1 x k))
      · exact g.2 _ hx
    · intro x y z hx _ _ l m
      rcases (ord y z).mp m with n|⟨_,rfl⟩
      · rcases (ord x y).mp l with k|⟨_,rfl⟩
        · exact (ord x z).mpr (.inl (h.2.2.2 x y z (ends H h k).1
            (ends H h k).2 (ends H h n).2 k n))
        · exact (noLoop H _ (ends H h n).1).elim
      · exact g.2 x hx
  have e : Extension E P R Q S P := ⟨noLoop H P,c,ord,pre,g⟩
  refine ⟨Q,S,P,e,fun hp => ⟨⟨pre,?_⟩,g⟩⟩
  intro x y hx hy l m
  rcases (c x).mp hx with a|rfl
  · have k := old e a m
    exact hp.2 x y a (ends H h k).1 (old e (ends H h k).1 l) k
  rcases (ord x y).mp l with k|k
  · exact (e.fresh (ends H h k).1).elim
  · exact k.2.symm

private theorem small (H : modelsZF E) (A : M)
    (k : ∀ x y, E x A → E y A → x = y) : atMostCountable E A := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨n,hn,_⟩ := ho.1.1
  obtain ⟨d,hd⟩ := two H n n
  obtain ⟨f,hf,_⟩ := existsProduct E H A d
  have v (x y : M) : graphValue E f x y ↔ E x A ∧ y = n := by
    constructor
    · rintro ⟨z,hz,p⟩
      obtain ⟨u,hu,w,hw,q⟩ := (hf z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ p q).mp rfl
      exact ⟨hu,or_self_iff.mp ((hd _).mp hw)⟩
    · rintro ⟨hx,rfl⟩
      obtain ⟨z,p,_⟩ := pairExists E H x y
      exact ⟨z,(hf z).mpr ⟨x,hx,y,(hd y).mpr (.inl rfl),p⟩,p⟩
  refine ⟨o,ho,f,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro x
    exact ⟨fun h => ⟨n,(v _ _).mpr ⟨h,rfl⟩⟩,fun ⟨_,h⟩ => ((v _ _).mp h).1⟩
  · exact fun x h => ⟨n,(v _ _).mpr ⟨h,rfl⟩,fun _ l => ((v _ _).mp l).2⟩
  · intro z hz
    obtain ⟨x,hx,y,_,p⟩ := (hf z).mp hz
    exact ⟨x,hx,y,p⟩
  · intro x y l
    rwa [((v _ _).mp l).2]
  · exact fun x y _ l m => k x y ((v _ _).mp l).1 ((v _ _).mp m).1

private theorem chainCondition (H : modelsZF E) (h : isPreorder E P R)
    (e : Extension E P R Q S t) : ccc E P R ↔ ccc E Q S := by
  constructor
  · intro c A a
    by_cases ht : E t A
    · have allTop (x : M) (hx : E x A) : x = t := by
        by_contra ne
        have u := a.1 x hx
        exact a.2 x t hx ht ne ⟨x,u,e.pre.2.2.1 x u,e.top.2 x u⟩
      exact small H A fun x y u v => (allTop x u).trans (allTop y v).symm
    apply c A
    constructor
    · intro x hx
      exact ((e.carrier x).mp (a.1 x hx)).resolve_right (fun eq => ht (eq ▸ hx))
    · rintro x y hx hy ne ⟨z,hz,l,m⟩
      exact a.2 x y hx hy ne ⟨z,sub e z hz,liftLe e l,liftLe e m⟩
  · intro c A a
    apply c A
    refine ⟨fun x hx => sub e x (a.1 x hx),?_⟩
    rintro x y hx hy ne ⟨z,_,l,m⟩
    have k := old e (a.1 x hx) l
    exact a.2 x y hx hy ne ⟨z,(ends H h k).1,k,old e (a.1 y hy) m⟩

theorem transfer : Specs.JointFoundations.FND02.Top.transfer_type.{w} := by
  intro M _ E H P R Q S t h e
  obtain ⟨p,hp⟩ := h.1
  have up (D : M) (d : dense E P R D) : dense E Q S D := by
    refine ⟨fun x hx => sub e x (d.1 x hx),?_⟩
    intro q hq
    rcases (e.carrier q).mp hq with k|eq
    · obtain ⟨r,hr,l⟩ := d.2 q k
      exact ⟨r,hr,liftLe e l⟩
    · obtain ⟨r,hr,_⟩ := d.2 p hp
      rw [eq]
      exact ⟨r,hr,e.top.2 r (sub e r (d.1 r hr))⟩
  have dp := up P ⟨fun _ a => a,fun q a => ⟨q,a,h.2.2.1 q a⟩⟩
  have extend (G : Set M) (g : filterOn E P R G) :
      filterOn E Q S (insert t G) ∧ meets E (insert t G) P ∧
      (∀ x, x ∈ insert t G ↔ ∃ y ∈ G, stronger E S y x) ∧
      (∀ D, meets E G D → meets E (insert t G) D) := by
    obtain ⟨a,ha⟩ := g.2.1
    have inc : G ⊆ insert t G := Set.subset_insert _ _
    have mem (x : M) (hx : x ∈ insert t G) : E x Q := by
      rcases hx with eq|k
      · exact (e.carrier x).mpr (.inr eq)
      · exact sub e x (g.1 x k)
    have iffUp (x : M) : x ∈ insert t G ↔ ∃ y ∈ G, stronger E S y x := by
      constructor
      · rintro (eq|k)
        · exact ⟨a,ha,(e.order a x).mpr (.inr ⟨sub e a (g.1 a ha),eq⟩)⟩
        · exact ⟨x,k,liftLe e (h.2.2.1 x (g.1 x k))⟩
      · rintro ⟨y,k,l⟩
        rcases (e.order y x).mp l with m|m
        · exact inc (g.2.2.1 y k x (ends H h m).2 m)
        · exact Set.mem_insert_iff.mpr (.inl m.2)
    refine ⟨⟨mem,⟨a,inc ha⟩,?_,?_⟩,⟨a,inc ha,g.1 a ha⟩,iffUp,
      fun _ ⟨x,hx,k⟩ => ⟨x,inc hx,k⟩⟩
    · intro x hx y hy l
      obtain ⟨z,hz,k⟩ := (iffUp x).mp hx
      exact (iffUp y).mpr ⟨z,hz,e.pre.2.2.2 z x y (mem z (inc hz)) (mem x hx) hy k l⟩
    · intro x hx y hy
      obtain ⟨u,hu,k⟩ := (iffUp x).mp hx
      obtain ⟨v,hv,l⟩ := (iffUp y).mp hy
      obtain ⟨z,hz,m,n⟩ := g.2.2.2 u hu v hv
      have tr := e.pre.2.2.2
      exact ⟨z,inc hz,tr z u x (mem z (inc hz)) (mem u (inc hu)) (mem x hx) (liftLe e m) k,
        tr z v y (mem z (inc hz)) (mem v (inc hv)) (mem y hy) (liftLe e n) l⟩
  have restrict (K : Set M) (k : filterOn E Q S K) (hit : meets E K P) :
      filterOn E P R {x | x ∈ K ∧ E x P} ∧
      insert t {x | x ∈ K ∧ E x P} = K ∧
      (∀ D, dense E P R D → meets E K D → meets E {x | x ∈ K ∧ E x P} D) := by
    obtain ⟨a,ha,b⟩ := hit
    refine ⟨⟨fun _ hx => hx.2,⟨a,ha,b⟩,?_,?_⟩,?_,
      fun D d ⟨x,hx,j⟩ => ⟨x,⟨hx,d.1 x j⟩,j⟩⟩
    · exact fun x hx y hy l => ⟨k.2.2.1 x hx.1 y (sub e y hy) (liftLe e l),hy⟩
    · intro x hx y hy
      obtain ⟨z,hz,l,m⟩ := k.2.2.2 x hx.1 y hy.1
      have n := old e hx.2 l
      exact ⟨z,⟨hz,(ends H h n).1⟩,n,old e hy.2 m⟩
    · ext x
      rw [Set.mem_insert_iff,Set.mem_ofPred_eq]
      constructor
      · rintro (eq|j)
        · rw [eq]
          exact k.2.2.1 a ha t e.top.1 (e.top.2 a (k.1 a ha))
        · exact j.1
      · intro hx
        exact ((e.carrier x).mp (k.1 x hx)).elim (fun j => .inr ⟨hx,j⟩) Or.inl
  refine ⟨dp,up,?_,extend,restrict,?_,?_,fun G => add H G t,fun K => inter H K P,
    chainCondition H h e⟩
  · intro F
    obtain ⟨B,b⟩ := add H F P
    refine ⟨B,b,?_⟩
    intro d D hd
    rcases (b D).mp hd with k|eq
    · exact up D (d D k)
    · rwa [eq]
  · intro G g
    refine ⟨(extend G g.1).1,?_⟩
    intro D d
    obtain ⟨B,b⟩ := inter H D P
    have db : dense E P R B := by
      refine ⟨fun x hx => ((b x).mp hx).2,?_⟩
      intro x hx
      obtain ⟨y,hy,l⟩ := d.2 x (sub e x hx)
      have k := old e hx l
      exact ⟨y,(b y).mpr ⟨hy,(ends H h k).1⟩,k⟩
    obtain ⟨x,hx,j⟩ := g.2 B db
    exact ⟨x,Set.mem_insert_of_mem _ hx,((b x).mp j).1⟩
  · intro K k
    have m := k.2 P dp
    have r := restrict K k.1 m
    exact ⟨m,r.1,fun D d => r.2.2 D d (k.2 D (up D d))⟩

-- The sole parameter is the ordered pair (t,t).
private def attachFormula : Form (Option (Option (Fin 1))) :=
  exactSet (Core.mem none (some (some none)) ⊔
    Core.eq none (some (some (some 0)))) none

private theorem attachSpec (z f g : M) :
    instanceRel E attachFormula (fun _ => z) f g ↔
      ∀ x, E x g ↔ E x f ∨ x = z := by
  let _ := Core.interpret E
  simp only [instanceRel, attachFormula, exactSet, Core.satisfies, univClause,
    Formula.realize_iff, Formula.realize_sup, memReal, eqReal, Option.elim]

omit [Nonempty M] in
private theorem source {x y f : M} (a : auto E P R f) (v : graphValue E f x y) :
    E x P := (a.1.1.1 x).mpr ⟨y,v⟩

omit [Nonempty M] in
private theorem target {x y f : M} (a : auto E P R f) (v : graphValue E f x y) :
    E y P := (a.2.1 y).mpr ⟨x,v⟩

private theorem extendAuto (H : modelsZF E) (h : isPreorder E P R)
    (e : Extension E P R Q S t) {f g z : M} (a : auto E P R f)
    (pair : kuratowski E t t z) (b : ∀ x, E x g ↔ E x f ∨ x = z) :
    fixesTop E t f g ∧ auto E Q S g ∧ (identityLaw E f → identityLaw E g) := by
  have v : fixesTop E t f g := by
    intro x y
    constructor
    · rintro ⟨w,hw,k⟩
      rcases (b w).mp hw with j|j
      · exact .inl ⟨w,j,k⟩
      · exact .inr ((pairEquality E H _ _ _ _ _ _ k pair).mp j)
    · rintro (⟨w,hw,k⟩|⟨hx,hy⟩)
      · exact ⟨w,(b w).mpr (.inl hw),k⟩
      · rw [hx,hy]
        exact ⟨z,(b z).mpr (.inr rfl),pair⟩
  have fix := (v t t).mpr (.inr ⟨rfl,rfl⟩)
  have dom (x : M) : E x Q ↔ ∃ y, graphValue E g x y := by
    rw [e.carrier,a.1.1.1]
    constructor
    · rintro (⟨y,k⟩|eq)
      · exact ⟨y,(v x y).mpr (.inl k)⟩
      · exact ⟨t,(v x t).mpr (.inr ⟨eq,rfl⟩)⟩
    · rintro ⟨y,k⟩
      exact ((v x y).mp k).elim (fun u => .inl ⟨y,u⟩) (fun u => .inr u.1)
  refine ⟨v,⟨⟨⟨dom,?_⟩,?_⟩,?_,?_,?_⟩,?_⟩
  · intro x hx
    rcases (e.carrier x).mp hx with j|eq
    · obtain ⟨y,k,u⟩ := a.1.1.2 x j
      refine ⟨y,(v x y).mpr (.inl k),?_⟩
      intro w l
      rcases (v x w).mp l with m|m
      · exact u w m
      · exact (e.fresh (m.1 ▸ j)).elim
    · rw [eq]
      refine ⟨t,fix,?_⟩
      intro w l
      rcases (v t w).mp l with m|m
      · exact (e.fresh (source a m)).elim
      · exact m.2
  · intro w hw
    rcases (b w).mp hw with k|eq
    · obtain ⟨x,hx,y,p⟩ := a.1.2 w k
      exact ⟨x,sub e x hx,y,p⟩
    · rw [eq]
      exact ⟨t,e.top.1,t,pair⟩
  · intro y
    rw [e.carrier,a.2.1]
    constructor
    · rintro (⟨x,k⟩|eq)
      · exact ⟨x,(v x y).mpr (.inl k)⟩
      · exact ⟨t,(v t y).mpr (.inr ⟨rfl,eq⟩)⟩
    · rintro ⟨x,k⟩
      exact ((v x y).mp k).elim (fun u => .inl ⟨x,u⟩) (fun u => .inr u.2)
  · intro x y w l m
    rcases (v x w).mp l with i|i <;> rcases (v y w).mp m with j|j
    · exact a.2.2.1 x y w i j
    · exact (e.fresh (j.2 ▸ target a i)).elim
    · exact (e.fresh (i.2 ▸ target a j)).elim
    · exact i.1.trans j.1.symm
  · intro x y u w l m
    rcases (v x u).mp l with i|i <;> rcases (v y w).mp m with j|j
    · exact ⟨fun k => liftLe e ((a.2.2.2 x y u w i j).mp (old e (source a j) k)),
        fun k => liftLe e ((a.2.2.2 x y u w i j).mpr (old e (target a j) k))⟩
    · rw [j.1,j.2]
      exact iff_of_true (e.top.2 x (sub e x (source a i))) (e.top.2 u (sub e u (target a i)))
    · rw [i.1,i.2]
      exact iff_of_false (fun k => e.fresh (ends H h (old e (source a j) k)).1)
        (fun k => e.fresh (ends H h (old e (target a j) k)).1)
    · rw [i.1,i.2,j.1,j.2]
  · intro id x y k
    exact ((v x y).mp k).elim (id x y) (fun j => j.1.trans j.2.symm)

theorem actions : Specs.JointFoundations.FND02.Top.actions_type.{w} := by
  intro M _ E H P R Q S t h e A a
  obtain ⟨z,pair,_⟩ := pairExists E H t t
  have total (f : M) (_ : E f A) : ∃! g, instanceRel E attachFormula (fun _ => z) f g := by
    obtain ⟨g,b⟩ := add H f z
    refine ⟨g,(attachSpec z f g).mpr b,?_⟩
    intro u j
    exact extSet H fun x => ((attachSpec z f u).mp j x).trans (b x).symm
  obtain ⟨L,⟨onL,v⟩,_⟩ := exactGraph E H attachFormula (fun _ => z) A total
  obtain ⟨B,r,_⟩ := existsRange E H L
  have extn (f g : M) (k : graphValue E L f g) :=
    extendAuto H h e (a f ((v f g).mp k).1) pair ((attachSpec z f g).mp ((v f g).mp k).2)
  refine ⟨L,B,onL,r,extn,?_,?_⟩
  · intro f g j u w d l m n comp x y b i k
    apply ((extn j d n).1 x b).mpr
    rcases ((extn f u l).1 x y).mp i with s|s <;>
      rcases ((extn g w m).1 y b).mp k with q|q
    · exact .inl (comp x y b s q)
    · exact (e.fresh (q.1 ▸ target (a f ((v f u).mp l).1) s)).elim
    · exact (e.fresh (s.2 ▸ source (a g ((v g w).mp m).1) q)).elim
    · exact .inr ⟨s.1,q.2⟩
  · intro f g u l m
    have af := a f ((v f u).mp l).1
    have ag := a g ((v g u).mp m).1
    apply graphExt H af.1 ag.1
    intro x y
    have k := ((extn f u l).1 x y).symm.trans ((extn g u m).1 x y)
    exact ⟨fun i => (k.mp (.inl i)).resolve_right (fun j => e.fresh (j.1 ▸ source af i)),
      fun i => (k.mpr (.inl i)).resolve_right (fun j => e.fresh (j.1 ▸ source ag i))⟩

end JointFoundations.FND02.Top
