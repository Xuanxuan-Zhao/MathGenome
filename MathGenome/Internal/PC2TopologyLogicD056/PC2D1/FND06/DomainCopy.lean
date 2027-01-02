import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DomainCopy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SeedOrdinal

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v t w z
namespace PC2D1.FND06.DomainCopy
noncomputable section
variable {M : Type u} {Q : Type v} {N : Type t} {B : Base M Q} {C : Base M N}
variable {E : Short B} {F : Short C} {R : Q → N → Prop}

section
variable {s : Q → Q → Prop} {r : N → N → Prop} (D : Diagram s r R)
include D

theorem Diagram.rev : Diagram r s (flip R) :=
  ⟨fun h g => (D.eq h g).symm, fun h g => (D.mem h g).symm, D.right, D.left⟩

/-- Comparison becomes literal equality under transitive collapses
into a common extensional universe. Only local accessibility is needed. -/
theorem Diagram.collapse (e : M → M → Prop)
    (ext : ∀ x y, (∀ z, e z x ↔ e z y) → x = y)
    (c : Q → M) (d : N → M)
    (hc : ∀ x, Acc s x → ∀ z, e z (c x) ↔ ∃ a, s a x ∧ c a = z)
    (hd : ∀ y, Acc r y → ∀ z, e z (d y) ↔ ∃ b, r b y ∧ d b = z)
    {x y} (h : R x y) (u : Acc s x) (v : Acc r y) : c x = d y := by
  induction u generalizing y with
  | intro x w ih =>
    apply ext
    intro z
    rw [hc x (.intro x w),hd y v]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,k⟩ := D.left h a ha
      have hb := (D.mem k h).mp ha
      exact ⟨b,hb,(ih a ha k (v.inv hb)).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,k⟩ := D.right h b hb
      have ha := (D.mem k h).mpr hb
      exact ⟨a,ha,ih a ha k (v.inv hb)⟩

theorem Diagram.two {x y a b p q} (h : R x y) (k : R a b) (l : R p q)
    (e : Core.twoSet s x a p) : Core.twoSet r y b q := by
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := D.right l z hz
    exact ((e i).mp ((D.mem hi l).mpr hz)).imp (D.eq hi h).mp (D.eq hi k).mp
  · rintro (rfl|rfl)
    · exact (D.mem h l).mp ((e _).mpr (.inl rfl))
    · exact (D.mem k l).mp ((e _).mpr (.inr rfl))

theorem Diagram.pair {p q x y} (l : R p q) (e : Core.kuratowski s x y p) :
    ∃ a b, R x a ∧ R y b ∧ Core.kuratowski r a b q := by
  obtain ⟨i,hi,j,hj,h⟩ := e
  obtain ⟨i',u⟩ := D.left l i ((h _).mpr (.inl rfl))
  obtain ⟨j',v⟩ := D.left l j ((h _).mpr (.inr rfl))
  obtain ⟨a,ha⟩ := D.left v x ((hj _).mpr (.inl rfl))
  obtain ⟨b,hb⟩ := D.left v y ((hj _).mpr (.inr rfl))
  exact ⟨a,b,ha,hb,i',D.two ha ha u hi,j',D.two ha hb v hj,D.two u v l h⟩

theorem Diagram.val {f g x y} (l : R f g) (e : Core.graphValue s f x y) :
    ∃ a b, R x a ∧ R y b ∧ Core.graphValue r g a b := by
  obtain ⟨p,hp,h⟩ := e
  obtain ⟨q,hq⟩ := D.left l p hp
  obtain ⟨a,b,u,v,t⟩ := D.pair hq h
  exact ⟨a,b,u,v,q,(D.mem hq l).mp hp,t⟩

theorem Diagram.graph {f g x y} (l : R f g) (k : R x y) (e : Core.graphOn s f x) :
    Core.graphOn r g y := by
  have total (a) (ha : r a y) : ∃! b, Core.graphValue r g a b := by
    obtain ⟨i,hi⟩ := D.right k a ha
    have m := e.1.2 i ((D.mem hi k).mpr ha)
    obtain ⟨c,b,u,v,t⟩ := D.val l m.choose_spec.1
    rw [← (D.eq u hi).mp rfl]
    refine ⟨b,t,?_⟩
    intro d hd
    obtain ⟨i',j',w,z,o⟩ := D.rev.val l hd
    rw [(D.eq w u).mpr rfl] at o
    exact (D.eq z v).mp (m.unique o m.choose_spec.1)
  refine ⟨⟨fun a => ⟨fun ha => (total a ha).exists,?_⟩,total⟩,?_⟩
  · rintro ⟨b,h⟩
    obtain ⟨i,j,u,_,t⟩ := D.rev.val l h
    exact (D.mem u k).mp ((e.1.1 i).mpr ⟨j,t⟩)
  · intro q h
    obtain ⟨p,hp⟩ := D.right l q h
    obtain ⟨i,hi,j,t⟩ := e.2 p ((D.mem hp l).mpr h)
    obtain ⟨a,b,u,_,o⟩ := D.pair hp t
    exact ⟨a,(D.mem u k).mp hi,b,o⟩
end

theorem fromGraphs (D : Diagram B.s C.s R) (k : B.K ≃ C.K) (cut : R B.cut C.cut)
    (coord : ∀ i, R (ground i) (ground (k i))) {V}
    (graphs : ∀ f : Fn B, Within f V → ∃ g, R f.val g) :
    Common (B := B) (C := C) k R V := by
  intro f hf
  obtain ⟨g,hg⟩ := graphs f hf
  let G : Fn C := ⟨g,D.graph hg cut f.property⟩
  refine ⟨G,fun i => ?_⟩
  obtain ⟨a,b,u,v,t⟩ := D.val hg (readVal f i)
  rw [(D.eq u (coord i)).mp rfl] at t
  rwa [← (G.property.1.2 _ (C.identify (k i)).property).unique t (readVal G _)]

theorem graphBound {f : Fn B} {A P T U : Q}
    (cut : Sub B.s B.cut A) (hf : Within f A)
    (p : ∀ x, Sub B.s x A → B.s x P) (q : ∀ x, Sub B.s x P → B.s x T)
    (r : ∀ x, Sub B.s x T → B.s x U) : B.s f.val U := by
  apply r
  intro z hz
  obtain ⟨x,hx,y,h⟩ := f.property.2 z hz
  let i := B.identify.symm ⟨x,hx⟩
  have e : ground i = x := congrArg Subtype.val (B.identify.apply_symm_apply _)
  have m := readVal f i
  rw [e] at m
  have hy : B.s y A := (f.property.1.2 _ hx).unique m ⟨z,hz,h⟩ ▸ hf i
  obtain ⟨a,ha,b,hb,o⟩ := h
  apply q
  intro t ht
  rcases (o t).mp ht with rfl|rfl
  · apply p
    intro l hl
    rcases (ha l).mp hl with rfl|rfl <;> exact cut _ hx
  · apply p
    intro l hl
    rcases (hb l).mp hl with rfl|rfl
    · exact cut _ hx
    · exact hy

theorem Tower.bound {V} (T : Tower B V) (n) (f : Fn B) (hf : Within f (V n)) :
    B.s f.val (V (n+3)) := by
  have h (m) : Sub B.s B.cut (V m) := by
    induction m with
    | zero => exact T.start
    | succ m ih => exact fun x hx => T.mono m x (ih x hx)
  exact graphBound (h n) hf (T.power n) (T.power _) (T.power _)

theorem LimitRank.bound {α V} (L : LimitRank B α V) (H : Fragment B)
    (f : Fn B) (hf : Within f V) : B.s f.val V := by
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ := Core.interpret B.s
  let p : Form (Option (Fin 1 ⊕ Fin 3)) :=
    Core.mem none (some (.inr 0)) ⊓
    Core.exist (Core.exist
      ((Core.eval (some (some (some (.inr 1)))) (some (some none)) (some none) ⊓
        Core.eval (some (some (some (.inr 2)))) (some (some (some (.inl 0)))) none) ⊓
        Core.mem none (some none)))
  let a := ![α,L.table,f.val]
  have aux (t : Fin 1 → B.K) (y : Q) :
      Core.truth B.s p (fun j => j.elim y (Sum.elim (ground ∘ t) a)) ↔
      ∃ i, y = i.val ∧ B.s (value f (t 0)) (L.stage i) := by
    unfold Core.truth p
    simp only [Formula.realize_inf,existClause,evalReal]
    change (B.s y α ∧ ∃ x z, (Core.graphValue B.s L.table y x ∧
      Core.graphValue B.s f.val (ground (t 0)) z) ∧ B.s z x) ↔ _
    constructor
    · rintro ⟨hy,x,z,⟨hx,hz⟩,m⟩
      let i : Below B.s α := ⟨y,hy⟩
      rw [(L.lookup i x).mp hx,
        (f.property.1.2 _ (B.identify (t 0)).property).unique hz (readVal f _)] at m
      exact ⟨i,rfl,m⟩
    · rintro ⟨i,rfl,m⟩
      exact ⟨i.property,_,_,⟨(L.lookup i _).mpr rfl,readVal f _⟩,m⟩
  obtain ⟨_,g,hg,h⟩ := H.select (n := 0) p a (by
    intro t
    obtain ⟨i,hi⟩ := (L.cover _).mp (hf (t 0))
    exact ⟨_,(aux t _).mpr ⟨i,rfl,hi⟩⟩)
  let G : Fn B := ⟨g,hg⟩
  have m (x : B.K) : ∃ i, value G x = i.val ∧ B.s (value f x) (L.stage i) := by
    obtain ⟨y,_,hy,e⟩ := h (fun _ => x)
    rw [(hg.1.2 _ (B.identify x).property).unique (readVal G x) hy]
    exact (aux _ _).mp e
  obtain ⟨j,hj,b⟩ := L.regular G (by
    intro x
    obtain ⟨i,e,_⟩ := m x
    rw [e]
    exact i.property)
  have w : Within f (L.stage j) := by
    intro x
    obtain ⟨i,e,o⟩ := m x
    exact L.mono i j (e ▸ b x) _ o
  obtain ⟨k,p₁⟩ := L.power j
  obtain ⟨l,p₂⟩ := L.power k
  obtain ⟨n,p₃⟩ := L.power l
  exact (L.cover _).mpr ⟨n,graphBound (L.base j hj) w p₁ p₂ p₃⟩

variable (S : Shared E F R) (H : Fragment B) (K : Fragment C)
include S H K in
theorem atoms (r : Q → Q → Prop) (s : N → N → Prop) (p : TupleForm 2)
    (hr : ∀ v, Core.truth B.s p v ↔ r (v 0) (v 1))
    (hs : ∀ v, Core.truth C.s p v ↔ s (v 0) (v 1))
    (rel : ∀ {x y a b}, R x y → R a b → (r x a ↔ s y b))
    {f g m n} (u : ∀ i, R (value f i) (value g (S.k i)))
    (v : ∀ i, R (value m i) (value n (S.k i))) (a b : B.Lg) :
    atom E r (f,a) (m,b) ↔ atom F s (g,S.l a) (n,S.l b) := by
  obtain ⟨D,d⟩ := mapsAll H E p ![f,m]
  obtain ⟨T,t⟩ := mapsAll K F p ![g,n]
  have dr : B.Maps E.image 2 (fun i => r (value f (i 0)) (value m (i 1))) D := by
    simp_rw [hr] at d
    exact d
  have ts : C.Maps F.image 2 (fun i => s (value g (i 0)) (value n (i 1))) T := by
    simp_rw [hs] at t
    exact t
  rw [atomIff H E r p hr,atomIff K F s p hs]
  refine (SeedOrdinal.transferTest E dr ![a,b]).trans
    (Iff.trans ?_ (SeedOrdinal.transferTest F ts ![S.l a,S.l b]).symm)
  obtain ⟨X,hx,dx⟩ := dr
  obtain ⟨Y,hy,dy⟩ := ts
  rw [dx,dy]
  apply S.images X Y _ a b
  intro i j
  exact (hx ![i,j]).symm.trans ((rel (u i) (v j)).trans (hy ![S.k i,S.k j]))

variable (ρ : Rep B → Ordinal.{w}) (σ : Rep C → Ordinal.{z})
variable {V : Q} {W : N}

include H in
theorem boundedName (c : Q → Fn B) (hc : ∀ q i, value (c q) i = q)
    {f : Fn B} {b : B.Lg} {x : Ult E ρ}
    (hx : edge E ρ x (name E ρ (f,b))) (hf : ∀ i, Sub B.s (value f i) V) :
    ∃ g : Fn B, ∃ a, x = name E ρ (g,a) ∧ Within g V := by
  obtain ⟨_,⟨m,a⟩,rfl⟩ := x
  obtain ⟨w,h⟩ := ((memIff H E (m,a) (f,b)).mp ((member H E ρ _ _).mp hx)).point
  have d : B.s (value m (w a)) V := hf (w b) _ h
  obtain ⟨g,u,e,p⟩ := SeedOrdinal.restrictRep H E ρ c hc f b _ hx (value m (w a))
  refine ⟨g,u,e,fun i => ?_⟩
  rcases p i with o|⟨j,o⟩
  · exact o.symm ▸ d
  · exact hf j _ o

def matchName (V : Q) (W : N) (x : Ult E ρ) (y : Ult F σ) :=
  ∃ (f : Fn B) (g : Fn C) (a : B.Lg),
    x = name E ρ (f,a) ∧ y = name F σ (g,S.l a) ∧
    (∀ i, R (value f i) (value g (S.k i))) ∧
    (∀ i, Sub B.s (value f i) V) ∧ ∀ i, Sub C.s (value g i) W

include H K in
theorem compareSegment (c : Q → Fn B) (d : N → Fn C)
    (j : Q → Ult E ρ) (h : N → Ult F σ)
    (hc : ∀ q i, value (c q) i = q) (hj : ∀ q a, j q = name E ρ (c q,a))
    (hd : ∀ q i, value (d q) i = q) (hh : ∀ q a, h q = name F σ (d q,a))
    (T : Segment B C R V W) (U : Common (B := B) (C := C) S.k R V)
    (U' : Common (B := C) (C := B) S.k.symm (flip R) W) :
    Compared S V W ρ σ j h := by
  let D := matchName S ρ σ V W
  have pair (f : Fn B) (g : Fn C) (hf : Within f V)
      (u : ∀ i, R (value f i) (value g (S.k i))) (a : B.Lg) :
      D (name E ρ (f,a)) (name F σ (g,S.l a)) := by
    refine ⟨f,g,a,rfl,rfl,u,fun i => T.trans _ (hf i),?_⟩
    intro i
    obtain ⟨i,rfl⟩ := S.k.surjective i
    exact T.trans' _ ((S.common.mem (u i) T.related).mp (hf i))
  have const (x y) (m : R x y) (p : Sub B.s x V) (q : Sub C.s y W) : D (j x) (h y) := by
    let a : B.Lg := ⟨B.κ,B.lt⟩
    refine ⟨c x,d y,a,hj x a,hh y _,?_,?_,?_⟩
    · intro i
      rw [hc,hd]
      exact m
    · intro i
      rw [hc]
      exact p
    · intro i
      rw [hd]
      exact q
  refine ⟨D,?_,const _ _ T.related (fun _ e => e) (fun _ e => e),const,
    fun x y m p => const x y m (T.trans _ p)
      (T.trans' _ ((S.common.mem m T.related).mp p)),pair⟩
  constructor
  · rintro _ _ _ _ ⟨f,g,a,rfl,rfl,u,_⟩ ⟨m,n,b,rfl,rfl,v,_⟩
    rw [same H,same K]
    exact atoms S H K Eq Eq (Core.eq 0 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      S.common.eq u v a b
  · rintro _ _ _ _ ⟨f,g,a,rfl,rfl,u,_⟩ ⟨m,n,b,rfl,rfl,v,_⟩
    rw [member H,member K]
    exact atoms S H K B.s C.s (Core.mem 0 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      S.common.mem u v a b
  · rintro _ _ ⟨f,g,a,rfl,rfl,_,hf,_⟩ x hx
    obtain ⟨m,b,rfl,p⟩ := boundedName H ρ c hc hx hf
    obtain ⟨n,v⟩ := U m p
    exact ⟨_,pair m n p v b⟩
  · rintro _ _ ⟨f,g,a,rfl,rfl,_,_,hg⟩ y hy
    obtain ⟨n,b,rfl,p⟩ := boundedName K σ d hd hy hg
    obtain ⟨m,v⟩ := U' n p
    have e (i) : R (value m i) (value n (S.k i)) := by
      simpa only [flip,Equiv.symm_apply_apply] using v (S.k i)
    obtain ⟨b,rfl⟩ := S.l.surjective b
    exact ⟨_,pair m n (fun i => (S.common.mem (e i) T.related).mpr (p _)) e b⟩

theorem compareRanks : expected.{u,v,t,w,z} := by
  intro M Q N B C E F R S H K ρ σ c d j h hc hj hd hh
  have main := fun {V W} (T : Segment B C R V W) =>
    compareSegment S H K ρ σ c d j h hc hj hd hh T
  have rev (i) : flip R (ground (B := C) i) (ground (B := B) (S.k.symm i)) := by
    simpa only [flip,Equiv.apply_symm_apply] using S.coord (S.k.symm i)
  refine ⟨fun _ _ T => main T,?_,?_⟩
  · intro V W P T A n
    apply main (A n)
    · apply fromGraphs S.common S.k S.cut S.coord
      exact fun f hf => S.common.left (A (n+3)).related _ (P.bound n f hf)
    · apply fromGraphs S.common.rev S.k.symm S.cut rev
      exact fun f hf => S.common.right (A (n+3)).related _ (T.bound n f hf)
  · intro α β V W P T m A
    obtain ⟨D,o,r,s,t,_⟩ := main A
      (fromGraphs S.common S.k S.cut S.coord
        (fun f hf => S.common.left A.related _ (P.bound H f hf)))
      (fromGraphs S.common.rev S.k.symm S.cut rev
        (fun f hf => S.common.right A.related _ (T.bound K f hf)))
    exact ⟨D,o,r,s α β m P.ordinals T.ordinals,t⟩
end
end PC2D1.FND06.DomainCopy
